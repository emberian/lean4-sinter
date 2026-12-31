import Lean.Elab.BuiltinEvalCommand

open Lean Meta

run_meta do
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  let x := mkBVar 0
  let y := mkBVar 1
  let z := mkBVar 2
  let a := mkRawNatLit 7
  let b := mkRawNatLit 9
  let pair := mkApp2 add x y
  let shared := mkApp2 add pair pair
  let args := #[z, a, b, x]
  unless shared.instantiateRange 1 3 args == mkApp2 add (mkApp2 add a b) (mkApp2 add a b) do
    throwError "forward substitution"
  unless pair.instantiateRevRange 1 3 args == mkApp2 add b a do
    throwError "reverse substitution"
  unless shared.instantiateRevRange 2 2 args == shared do throwError "empty range"
  unless (mkApp2 add x z).instantiate1 a == mkApp2 add a y do throwError "index shift"
  -- The same node appears at two depths. Only the outer occurrence of x is loose.
  let lam := mkLambda `v .default nat pair
  let e := mkApp pair lam
  let expected := mkApp (mkApp2 add a x) (mkLambda `v .default nat (mkApp2 add x a))
  unless e.instantiateRev #[x, a] == expected do throwError "shared open term"
  unless lam.instantiate1 y == mkLambda `v .default nat (mkApp2 add x z) do
    throwError "capture under binder"

run_meta do
  let nat := mkConst ``Nat
  let motive := mkLambda `n .default nat nat
  let step := mkLambda `i .default nat (mkLambda `r .default nat (mkBVar 0))
  let recApp := mkApp3 (mkConst ``Nat.rec [.succ .zero]) motive (mkRawNatLit 0) step
  let m ← mkFreshExprMVar nat
  unless (← getStuckMVar? (mkApp recApp m)) == some m.mvarId! do
    throwError "direct blocker"
  withLetDecl `x nat m fun x => do
    withLetDecl `y nat x fun y => do
      unless (← getStuckMVar? (mkApp recApp y)) == some m.mvarId! do
        throwError "blocker hidden by local definitions"
  withLocalDeclD `x nat fun x => do
    unless (← getStuckMVar? (mkApp recApp (mkApp recApp x))).isNone do
      throwError "rigid major"

run_meta do
  let nat := mkConst ``Nat
  let m ← mkFreshExprMVar nat
  withLocalDeclD `x nat fun x => do
    let pair := mkApp2 (mkConst ``Nat.add) x m
    unless pair.abstractRange 1 #[x, m] == mkApp2 (mkConst ``Nat.add) (mkBVar 0) m do
      throwError "free variable range"
    unless pair.abstract #[m] == mkApp2 (mkConst ``Nat.add) x (mkBVar 0) do
      throwError "metavariable range"
    unless pair.abstract #[x, m, x] == mkApp2 (mkConst ``Nat.add) (mkBVar 0) (mkBVar 1) do
      throwError "mixed abstraction with duplicate"
    m.mvarId!.assign x
    unless (← instantiateMVars pair) == mkApp2 (mkConst ``Nat.add) x x do
      throwError "assignment in final argument"
  let u ← mkFreshLevelMVar
  let f := mkApp (mkConst ``id [u]) nat
  assignLevelMVar u.mvarId! (.succ .zero)
  unless (← instantiateMVars (mkApp f (mkRawNatLit 5))) ==
      mkApp2 (mkConst ``id [.succ .zero]) nat (mkRawNatLit 5) do
    throwError "level assignment in application prefix"
