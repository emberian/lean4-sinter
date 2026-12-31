import Lean
/-! Kernel conversion and inference on shared dependent applications. -/
set_option Elab.async false
universe u v
def applyDep {α : Sort u} {β : α → Sort v} (f : ∀ x, β x) (a : α) : β a := f a
theorem shared {α : Sort u} {β : α → Sort v} (f : ∀ a, β a) (x : α) :
    applyDep f x = f x := rfl
theorem neutral {α : Type} (f : Nat → α) (n : Nat) :
    f ((fun k => k) n) = f n := rfl
theorem eta (f : Nat → Nat) : (fun x => f x) = f := rfl
theorem irrelevant (p : Prop) (a b : p) (f : p → Nat) : f a = f b := rfl
theorem zeta (n : Nat) : (let x := n; (fun y => x + y) 0) = n := rfl
theorem proj (p : Nat × Nat) : (p.1,p.2) = p := rfl
theorem closedHead : @id (Nat → Nat) Nat.succ 2 = 3 := rfl
example {α : Type u} (a b : α) : (fun x y : α => (x,y)) a b = (a,b) := rfl
example (f : (n : Nat) → Fin (n+1)) : (fun n => f n) = f := rfl

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let check := fun (name : Name) (type value : Expr) =>
    env.addDeclCore 0 0 (.defnDecl {
      name, levelParams := [], type, value, hints := .abbrev, safety := .safe }) none
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  let zero := mkRawNatLit 0
  let no := mkConst ``Bool.false
  for arg in #[mkApp2 add no zero, mkApp2 add zero no, mkApp (mkApp2 add zero zero) zero] do
    if let .ok _ := check `badArg nat arg then throwError "accepted an invalid application"
  let ty := mkForall `x .default nat (mkForall `y .default nat
    (mkApp3 (mkConst ``Eq [Level.one]) nat (mkApp (mkConst ``Nat.succ) (.bvar 1))
      (mkApp (mkConst ``Nat.succ) (.bvar 0))))
  let val := mkLambda `x .default nat (mkLambda `y .default nat
    (mkApp2 (mkConst ``Eq.refl [Level.one]) nat (mkApp (mkConst ``Nat.succ) (.bvar 1))))
  if let .ok _ := check `mixedLocals ty val then throwError "identified distinct locals"

  -- Check both the reported subapplication and its instantiated Pi type.
  let pref := mkApp2 (mkConst ``id [Level.one]) nat no
  match check `badPrefix nat (mkApp pref zero) with
  | .error (.appTypeMismatch _ _ app fnTy argTy) =>
    unless app == pref && fnTy.isForall && fnTy.bindingDomain! == nat &&
        fnTy.bindingBody! == nat && argTy == mkConst ``Bool do
      throwError "incorrect application mismatch payload"
  | _ => throwError "missing application mismatch"
  for bad in #[mkConst ``id [], mkConst ``id [.param `unbound]] do
    if let .ok _ := check `badLevel nat (mkApp2 bad nat zero) then
      throwError "accepted an invalid universe"
  let plus := mkApp add zero
  let twice := mkApp2 add (mkApp plus zero) (mkApp plus (mkRawNatLit 4))
  if let .error _ := check `sharedAdd nat twice then throwError "shared prefix failed"

def arrows (α : Type) := α → α
def depArrow (α : Type) : arrows α := fun x => x
example : depArrow Nat 5 = 5 := rfl
example (p : Bool) : (fun (_ : (true || p) = true) => p) (eagerReduce (Eq.refl true)) = p := rfl
example (α : Type) (a : α) : @id α (@id α a) = a := rfl


open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let nat := mkConst ``Nat
  let mut fnTy := nat
  let mut body := mkBVar 0
  for _ in [:1024] do
    fnTy := mkForall `x .default nat fnTy
    body := mkApp body (mkRawNatLit 0)
  let form := mkLambda `f .default fnTy body
  let t ← ofExceptKernelException (Kernel.check env {} form)
  unless t == mkForall `f .default fnTy nat do throwError "incorrect long telescope result"

-- Independent branches can introduce the same name with different meanings.
-- A checked extension of one branch preserves that branch's earlier entries.
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let add := fun (env : Environment) (name : Name) (v : Nat) =>
    env.addDeclCore 0 0 (.defnDecl {
      name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit v,
      hints := .abbrev, safety := .safe }) none
  let left ← ofExceptKernelException (add env `branchValue 20)
  let right ← ofExceptKernelException (add env `branchValue 21)
  let lhs := mkApp2 (mkConst ``Nat.add) (mkConst `branchValue) (mkRawNatLit 1)
  let rhs := mkRawNatLit 21
  let eq := fun env => ofExceptKernelException (Kernel.isDefEq env {} lhs rhs)
  unless ← eq left do throwError "left branch rejected"
  let child ← ofExceptKernelException (add left `moreData 0)
  unless ← eq child do throwError "extension rejected"
  if ← eq right then throwError "reused a sibling declaration"
  unless ← eq left do throwError "stale negative answer"
