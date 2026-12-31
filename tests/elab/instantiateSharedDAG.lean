import Lean

/-! Check substitution through shared subterms under different binders.
Reversing the row visits the same cells after the traversal table grows. -/

open Lean

private def row (varAt : Nat → Expr) : Expr :=
  let pieces := (Array.range 48).map fun i => mkApp (varAt i) (varAt (i+1))
  mkApp (mkAppN (mkConst `f) pieces) (mkAppN (mkConst `g) pieces.reverse)

private def shape (a b c : Expr) : Expr :=
  mkLet `x a (mkLambda `y .default a b)
    (mkForall `z .default (mkMData {} b) (mkProj `S 0 c))

private def expected (args : Array Expr) (depth idx : Nat) : Expr := Id.run do
  if idx < depth then return mkBVar idx
  match args[idx-depth]? with
  | none => return mkBVar (idx - args.size)
  | some (.bvar i) => return mkBVar (i + depth)
  | some value => return value

run_meta do
  let shared := row mkBVar
  let term := shape shared shared shared
  let pool := (Array.range 52).map fun i => if i % 2 == 0 then mkBVar i else mkRawNatLit i
  for n in [0, 1, 2, 17, 32, 49, 50] do
    let args := pool.extract 2 (n+2)
    let atDepth := fun d => row (expected args d)
    let want := shape (atDepth 0) (atDepth 1) (atDepth 2)
    let got := term.instantiateRange 2 (n+2) pool
    unless Expr.equal want got && Expr.equal want (term.instantiateRev args.reverse) do
      throwError "incorrect substitution at width {n}"
