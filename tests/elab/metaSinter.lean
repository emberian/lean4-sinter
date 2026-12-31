import Lean.Elab.BuiltinEvalCommand
/-! The elaborator's resident reducer must respect transparency, pending assignments and caches. -/

open Lean Meta
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def spin (n : Nat) (b : Bool) : Bool := Nat.rec b (fun _ r => Bool.not (Bool.not r)) n
@[irreducible] def hiddenBit : Bool := spin 80 true
def wrappedBit : Bool := spin 80 hiddenBit
def regularBit : Bool := spin 80 true
opaque sealedBit : Bool := true
def replicateIndex (n : Nat) (x : Nat) : Nat := Nat.rec x (fun _ r => Nat.add r 0) n

run_meta do
  let yes := mkConst ``Bool.true
  let no := mkConst ``Bool.false
  let plain := mkConst ``regularBit
  let hidden := mkConst ``wrappedBit
  let term := mkApp (mkConst ``spin) (mkRawNatLit 80)
  let large := mkApp2 (mkConst ``spin) (mkRawNatLit 720) no
  unless ← isDefEq no large do throwError "reversed Bool conversion"
  unless (← whnf large) == no do throwError "incorrect cached bit"
  if ← isDefEq large yes then throwError "wrong Bool constructor"
  unless (← whnf (mkApp term no)) == no do throwError "incorrect false result"
  unless (← whnf plain) == yes && (← isDefEq yes plain) do throwError "regular definition"
  withTransparency .all do
    unless (← whnf hidden) == yes && (← isDefEq hidden yes) do throwError "full transparency"
  -- Warm caches at greater transparency first, then try to reuse them.
  for mode in [TransparencyMode.reducible, .instances, .implicit, .none] do
    withTransparency mode do
      for e in [plain, hidden] do
        if (← whnf e) == yes || (← isDefEq e yes) then throwError "unexpected unfolding in {mode}"
  if (← whnf hidden) == yes || (← isDefEq hidden yes) then throwError "unfolded nested irreducible"
  withTransparency .all do
    if ← isDefEq (mkApp term (mkConst ``sealedBit)) yes then throwError "unfolded opaque"
  withConfig (fun c => { c with iota := false }) do
    if (← whnf plain) == yes then throwError "ignored iota"
  withReader (fun ctx : Meta.Context => {ctx with customCanUnfoldPredicate? := some fun _ _ => pure false}) do
    if (← whnf plain) == yes || (← isDefEq plain yes) then throwError "ignored predicate"
  let m ← mkFreshExprMVar (mkConst ``Bool)
  let stuck ← whnf (mkApp term m)
  if !stuck.hasMVar || (← m.mvarId!.isAssigned) then
    throwError "reduced an unknown bit"
  unless ← isDefEq m no do throwError "failed assignment"
  unless (← whnf (mkApp term m)) == no do throwError "stale result after assignment"
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let lhs := mkApp2 (mkConst ``replicateIndex) (mkRawNatLit 80) x
    let fin := mkConst ``Fin
    unless ← isDefEq (mkApp fin lhs) (mkApp fin x) do throwError "dependent index"
    if ← isDefEq lhs (mkApp (mkConst ``Nat.succ) x) then throwError "unequal indices"

theorem decided : spin 768 true = true := by decide
theorem simplified (n : Nat) : (if spin 768 false = true then 0 else n) = n := by simp +decide

inductive Indexed : Bool → Type where
  | mk (b : Bool) : Indexed b

run_meta do
  let nat := mkConst ``Nat
  let cons := mkApp (mkConst ``List.cons [.zero]) nat
  let mut xs := mkApp (mkConst ``List.nil [.zero]) nat
  for i in [:160] do xs := mkApp2 cons (mkRawNatLit (i + 1)) xs
  let all := mkApp (mkConst ``List.all [.zero]) nat
  let pred := mkApp (mkConst ``Nat.ble) (mkRawNatLit 1)
  let family (ys : Expr) := mkApp (mkConst ``Indexed) (mkApp2 all ys pred)
  withLocalDeclD `tail (mkApp (mkConst ``List [.zero]) nat) fun tail => do
    let lhs := family (mkApp3 (mkConst ``List.append [.zero]) nat xs tail)
    unless ← isDefEq lhs (family tail) do throwError "open dependent conversion"
    withLocalDeclD `other (mkApp (mkConst ``List [.zero]) nat) fun other => do
      if ← isDefEq lhs (family other) then throwError "identified distinct locals"
