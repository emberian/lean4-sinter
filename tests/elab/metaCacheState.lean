import Lean
open Lean Meta Elab Command

/-! Each check warms the caches in one state, changes the state, checks, rolls back and checks again. -/
def expect (tag : String) (b : Bool) : MetaM Unit := unless b do throwError "FAILED {tag}"

-- `Function.comp`, `id` and `Nat.lt` are imported; their status lives in the two reducibility extensions.
def unfolds (n : Name) (e : Expr) (m : TransparencyMode) : MetaM Bool := do
  let r ← withTransparency m <| unfoldDefinition? e
  let _ := n
  return r.isSome

def idNat : Expr := mkApp2 (mkConst ``id [1]) (mkConst ``Nat) (mkNatLit 3)
def ltNat : Expr := mkApp2 (mkConst ``Nat.lt) (mkNatLit 3) (mkNatLit 4)

def setStatus (n : Name) (s : String) (k : AttributeKind) : MetaM Unit := do
  let stx ← match s with
    | "irreducible" => `(attr| irreducible) | "reducible" => `(attr| reducible) | _ => `(attr| semireducible)
  liftM (m := CoreM) <| withOptions (·.setBool `allowUnsafeReducibility true) <| Attribute.add n s.toName stx k

-- 1. reducibility, warmed, changed, rolled back, 200 times over
run_meta do
  for i in [0:200] do
    expect s!"warm {i}" (← unfolds ``Nat.lt ltNat .default)
    expect s!"warm red {i}" !(← unfolds ``Nat.lt ltNat .reducible)
    let s ← saveState
    setStatus ``Nat.lt "irreducible" .local
    expect s!"irreducible {i}" !(← unfolds ``Nat.lt ltNat .default)
    expect s!"irreducible all {i}" (← unfolds ``Nat.lt ltNat .all)
    let s' ← saveState
    setStatus ``Nat.lt "reducible" .local
    expect s!"reducible {i}" (← unfolds ``Nat.lt ltNat .reducible)
    s'.restore
    expect s!"back to irreducible {i}" !(← unfolds ``Nat.lt ltNat .default)
    s.restore
    expect s!"restored {i}" (← unfolds ``Nat.lt ltNat .default)
    expect s!"restored red {i}" !(← unfolds ``Nat.lt ltNat .reducible)

-- 2. the same between commands
example : Nat.lt 3 4 = Nat.le 4 4 := rfl
section
attribute [local irreducible] Nat.lt
run_meta do
  expect "section" !(← unfolds ``Nat.lt ltNat .default)
  expect "section defeq" !(← isDefEq ltNat (mkApp2 (mkConst ``Nat.le) (mkNatLit 4) (mkNatLit 4)))
end
run_meta do
  expect "after section" (← unfolds ``Nat.lt ltNat .default)
  expect "after section defeq" (← isDefEq ltNat (mkApp2 (mkConst ``Nat.le) (mkNatLit 4) (mkNatLit 4)))

-- 3. a smart unfolding declaration for an imported constant, added after its absence was cached
run_meta do
  let target := mkApp2 (mkConst ``Nat.le) (mkNatLit 4) (mkNatLit 4)
  for i in [0:20] do
    let some r ← unfoldDefinition? ltNat | throwError "FAILED plain {i}"
    expect s!"plain value {i}" (r != mkConst ``True)
    let s ← saveState
    let nat := mkConst ``Nat
    let val := Expr.lam `n nat (.lam `m nat (mkAnnotation `sunfoldMatchAlt (mkConst ``True)) .default) .default
    let type := Expr.forallE `n nat (.forallE `m nat (mkSort 0) .default) .default
    addDecl <| .defnDecl (mkDefinitionValEx (``Nat.lt ++ `_sunfold) [] type val .abbrev .safe [])
    let some r' ← unfoldDefinition? ltNat | throwError "FAILED smart {i}"
    expect s!"smart value {i}: {r'}" (r'.consumeMData == mkConst ``True)
    s.restore
    let some r'' ← unfoldDefinition? ltNat | throwError "FAILED plain again {i}"
    expect s!"plain again {i}" (r'' == r)
    let _ := target

-- 4. metavariable assignments, depth, local definitions and transparency around identical terms
run_meta do
  for i in [0:200] do
    let m ← mkFreshExprMVar (mkConst ``Nat)
    let t := mkApp2 (mkConst ``Nat.lt) m (mkNatLit 4)
    expect s!"ptr {i}" (← isDefEq t t)
    expect s!"unassigned {i}" !(← m.mvarId!.isAssigned)
    let s ← saveState
    expect s!"assign {i}" (← isDefEq m (mkNatLit i))
    expect s!"whnf assigned {i}" ((← whnf m).rawNatLit? == some i)
    expect s!"infer {i}" (← isDefEq (← inferType t) (mkSort 0))
    s.restore
    expect s!"whnf restored {i}" (← whnf m).isMVar
    let deep ← withNewMCtxDepth <| isDefEq m (mkNatLit i)
    expect s!"depth {i}" !deep
    withLetDecl `x (mkConst ``Nat) (mkNatLit i) fun x => do
      expect s!"let {i}" ((← whnf x).rawNatLit? == some i)
      expect s!"let type {i}" ((← inferType x) == mkConst ``Nat)
      let r ← withConfig ({ · with zetaDelta := false }) <| whnf x
      expect s!"let zetaDelta {i}" (r == x)
    withLocalDeclD `x (mkConst ``Nat) fun x => do
      expect s!"cdecl {i}" ((← whnf x) == x)
      expect s!"cdecl type {i}" ((← inferType x) == mkConst ``Nat)

-- 5. universe instances: same constant at many levels, with and without metavariables
run_meta do
  for i in [0:10000] do
    let u := mkLevelSucc (mkLevelParam (Name.num `u (i % 5000)))
    let c := mkConst ``List.map [u, if i % 3 == 0 then Level.zero else u]
    let ty ← inferType c
    let info ← getConstInfo ``List.map
    let v := if i % 3 == 0 then Level.zero else u
    -- `Expr.replace` does not go through `instantiateLevelParams`
    let ref := info.type.replace fun
      | .sort l => some (.sort (l.substParams fun n => if n == info.levelParams[0]! then some u else some v))
      | .const n ls => some (.const n (ls.map (·.substParams fun n => if n == info.levelParams[0]! then some u else some v)))
      | _ => none
    expect s!"levels {i}" (ty == ref)

