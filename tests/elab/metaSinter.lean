import Lean.Elab.BuiltinEvalCommand
/-! The elaborator's resident reducer must respect transparency, pending assignments and caches. -/

open Lean Meta
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Packet where
  payload : Nat
  flag : Bool

def spin (n : Nat) (b : Bool) : Bool := Nat.rec b (fun _ r => Bool.not (Bool.not r)) n
@[irreducible] def hiddenBit : Bool := spin 80 true
def wrappedBit : Bool := spin 80 hiddenBit
def regularBit : Bool := spin 80 true
opaque sealedBit : Bool := true
def replicateIndex (n : Nat) (x : Nat) : Nat := Nat.rec x (fun _ r => Nat.add r 0) n

inductive Indexed : Bool → Type where
  | mk (b : Bool) : Indexed b

def keepBit (n : Nat) (b : Bool) : Bool := Nat.rec b (fun _ r => r) n
def skipField (α : Type) (_ : α) (n : Nat) : Bool := spin n false
def applyAt (f : Nat → Bool) (n : Nat) := f n
@[irreducible] def hiddenTail (xs : List Nat) := xs

def projectPacket (n : Nat) : Bool :=
  let pair := (Option.some (n, true)).getD (0, false)
  let packet : Packet := ⟨pair.1, pair.2⟩
  Nat.casesOn (motive := fun _ => Bool) (nat_lit 5) false (fun _ => packet.flag)

def summarize (n : Nat) : Nat :=
  let xs := List.map Nat.succ [n, 2]
  Nat.add (List.length xs) (List.foldl (fun r _ => Nat.add r 1) 0 xs)

theorem decided : spin 768 true = true := by decide
theorem simplified (n : Nat) : (if spin 768 false = true then 0 else n) = n := by simp +decide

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

run_meta do
  let nat := mkConst ``Nat
  let list := mkApp (mkConst ``List [.zero]) nat
  let cons := mkApp (mkConst ``List.cons [.zero]) nat
  let mut xs := mkApp (mkConst ``List.nil [.zero]) nat
  for i in [:256] do xs := mkApp2 cons (mkRawNatLit (i + 1)) xs
  let pred := mkApp (mkConst ``Nat.ble) (mkRawNatLit 1)
  let idx (ys : Expr) := mkApp (mkConst ``Indexed) (mkApp3 (mkConst ``List.all [.zero]) nat ys pred)
  let lhs (ys : Expr) := idx (mkApp3 (mkConst ``List.append [.zero]) nat xs ys)
  let tail ← mkFreshExprMVar list
  let other ← mkFreshExprMVar list
  let fn ← mkFreshExprMVar (← mkArrow nat list)
  unless ← isDefEq (lhs tail) (idx tail) do throwError "atomic neutral"
  unless ← isDefEq (lhs (mkApp fn (mkRawNatLit 1))) (idx (mkApp fn (mkRawNatLit 1))) do
    throwError "repeated spine"
  if ← withNewMCtxDepth <| isDefEq (lhs tail) (idx other) then throwError "merged metavariables"
  if ← withNewMCtxDepth <| isDefEq (lhs (mkApp fn (mkRawNatLit 1))) (idx (mkApp fn (mkRawNatLit 2))) then
    throwError "merged arguments"
  let hidden := mkApp (mkConst ``hiddenTail) tail
  withTransparency .all do
    unless ← isDefEq (lhs hidden) (idx tail) do throwError "full transparency with a neutral"
  if ← withNewMCtxDepth <| isDefEq (lhs hidden) (idx tail) then throwError "ignored irreducibility"
  if ← withTransparency .reducible (isDefEq (lhs tail) (idx tail)) then
    throwError "leaked conversion across transparency modes"
  for v in [tail, other, fn] do
    if ← v.mvarId!.isAssigned then throwError "assigned a rigid metavariable"
  let bit := mkConst ``Bool
  let g ← mkFreshExprMVar (← mkArrow nat bit)
  let atN (n : Nat) := mkApp2 (mkConst ``applyAt)
    (mkLambda `x .default nat (mkApp g (mkBVar 0))) (mkRawNatLit n)
  if ← withNewMCtxDepth <| isDefEq (atN 0) (atN 1) then throwError "captured a bound argument"
  let m ← mkFreshExprMVar bit
  let stuck := mkApp2 (mkConst ``keepBit) (mkRawNatLit 1600) m
  unless ← isDefEq stuck (mkConst ``Bool.true) do throwError "decline prevented assignment"
  unless (← instantiateMVars m).isConstOf ``Bool.true do throwError "lost assignment"
  unless (← whnf stuck).isConstOf ``Bool.true do throwError "assigned WHNF"

run_meta do
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let repeated := mkApp2 (mkConst ``replicateIndex) (mkRawNatLit 1800) n
  unless ← isDefEq n repeated do throwError "failed occurs-check retry"
  unless ← isDefEq (mkApp (mkConst ``projectPacket) n) (mkConst ``Bool.true) do
    throwError "structure or cases reduction"
  unless ← isDefEq (mkApp (mkConst ``summarize) n) (mkRawNatLit 4) do
    throwError "mapped list reduction"
  if ← n.mvarId!.isAssigned then throwError "forced an unused field"
  let check := mkApp2 (mkConst ``spin) (mkRawNatLit 1000) (mkApp (mkConst ``projectPacket) n)
  unless (← whnf check).isConstOf ``Bool.true do throwError "open Bool WHNF"
  if ← n.mvarId!.isAssigned then throwError "WHNF assigned an unused field"
  let a ← mkFreshExprMVar (mkSort (.succ .zero))
  let x ← mkFreshExprMVar a
  let skip := mkApp3 (mkConst ``skipField) a x (mkRawNatLit 1000)
  unless (← whnf skip).isConstOf ``Bool.false do throwError "dependent neutral type"
  if (← a.mvarId!.isAssigned) || (← x.mvarId!.isAssigned) then throwError "assigned hidden field"
  -- Instantiate a previous assignment before choosing the closed Bool channel.
  let assigned ← mkFreshExprMVar (mkConst ``Bool)
  assigned.mvarId!.assign (mkConst ``Bool.true)
  let ground := mkApp2 (mkConst ``spin) (mkRawNatLit 1100) assigned
  unless (← whnf ground).isConstOf ``Bool.true do throwError "assigned argument"
