import Lean

/-! Write unchecked declarations to test the replay boundary, including error ordering. -/
open Lean

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init.Prelude}] {}
  let emit (mod : Name) (decls : List Declaration) : IO Unit := do
    let mut env := base.setMainModule mod
    for d in decls do
      let .ok next := env.addDeclCore 0 0 d none (doCheck := false)
        | throw (IO.userError s!"cannot construct {mod}")
      env := next
    writeModule env (System.FilePath.mk dir / s!"{mod}.olean")
  let proof (name : Name) (value : Expr) := Declaration.thmDecl {
    name, levelParams := [], type := mkConst ``True, value }
  let opaqueNat (name : Name) (value : Expr) := Declaration.opaqueDecl {
    name, levelParams := [], type := mkConst ``Nat, value, isUnsafe := false }
  emit `SelfProof [proof `selfProof (mkConst `selfProof)]
  emit `ProofCycle [proof `cycleA (mkConst `cycleB), proof `cycleB (mkConst `cycleA)]
  -- Conversion in the consumer can unfold a theorem via False.elim. It must
  -- never reduce the provisional self-reference, even if checking overlaps.
  let nat := mkConst ``Nat
  let zero := mkRawNatLit 0
  let impossible := mkApp2 (mkConst ``False.elim [.one]) nat (mkConst `loopProof)
  emit `UnfoldCycle [
    .thmDecl { name := `loopProof, levelParams := [], type := mkConst ``False, value := mkConst `loopProof },
    .thmDecl {
      name := `consumer, levelParams := [],
      type := mkApp3 (mkConst ``Eq [.one]) nat impossible zero,
      value := mkApp2 (mkConst ``Eq.refl [.one]) nat zero }]
  emit `NonProp [.thmDecl { name := `nonProp, levelParams := [], type := nat, value := zero }]
  emit `WrongProof [proof `wrongProof (mkConst ``Bool.true)]
  emit `BadLevel [proof `badLevel (mkConst ``Eq.refl [.param `undeclared])]
  emit `BadOpaque [opaqueNat `badOpaque (mkConst ``Bool.true)]
  emit `SelfOpaque [opaqueNat `selfOpaque (mkConst `selfOpaque)]
  let defNat (name : Name) (value : Expr) := Declaration.defnDecl {
    name, levelParams := [], type := nat, value, hints := .abbrev, safety := .safe }
  emit `BadDef [defNat `badDef (mkConst ``Bool.true)]
  emit `DefCycle [defNat `cycleX (mkConst `cycleY), defNat `cycleY (mkConst `cycleX)]
  emit `BadHeader [.thmDecl { name := `badHeader, levelParams := [], type := zero, value := zero }]
  emit `DuplicateLevel [.thmDecl {
    name := `duplicateLevel, levelParams := [`u, `u],
    type := mkConst ``True, value := mkConst ``True.intro }]
  -- Modify only the stored kernel output, leaving the inductive input valid.
  emit `GoodInduct [.inductDecl [] 0 [{
    name := `ReplayUnit, type := mkSort .one,
    ctors := [{ name := `ReplayUnit.mk, type := mkConst `ReplayUnit }] }] false]
  let (data, _) ← readModuleData (System.FilePath.mk dir / "GoodInduct.olean")
  for mod in [`BadCtor, `BadRec] do
    let constants := data.constants.map fun ci => match ci with
      | .ctorInfo v => if mod == `BadCtor then .ctorInfo { v with cidx := 1 } else ci
      | .recInfo v => if mod == `BadRec then .recInfo { v with rules := [] } else ci
      | _ => ci
    saveModuleDataParts mod #[(System.FilePath.mk dir / s!"{mod}.olean",
      { data with constants, constTrie? := none })]
  -- Force the earlier body to be visited before the invalid theorem header.
  emit `TwoErrors [proof `earlier (mkConst ``Bool.true),
    .thmDecl { name := `later, levelParams := [], type := mkConst ``Nat, value := mkConst `earlier }]
  let many := (List.range 1024).map fun i => proof (.num `valid i) (mkConst ``True.intro)
  emit `GoodBodies <| many ++ [defNat `three (mkRawNatLit 3), defNat `aliasThree (mkConst `three),
    proof `baseProof (mkConst ``True.intro), proof `useProof (mkConst `baseProof),
    opaqueNat `baseNat (mkRawNatLit 3), opaqueNat `useNat (mkConst `baseNat)]
  -- Exceed the inline argument buffer. The thirteenth de Bruijn index
  -- selects 10, then the remaining argument applies to the partial sum.
  let pick := (List.range 24).foldl
    (fun f _ => mkLambda `x .default nat f) (mkApp (mkConst ``Nat.add) (mkBVar 13))
  let args := (List.range 24).toArray.map mkRawNatLit
  let partialSum := mkAppN pick args
  let wide (expected : Nat) := Declaration.thmDecl {
    name := `wide, levelParams := [],
    type := mkApp3 (mkConst ``Eq [.one]) nat (mkApp partialSum (mkRawNatLit 7)) (mkRawNatLit expected)
    value := mkApp2 (mkConst ``Eq.refl [.one]) nat (mkRawNatLit expected) }
  emit `GoodWide [wide 17]
  emit `BadOrder [wide 20]
  emit `BadUnusedArg [defNat `unusedArg <| mkApp
    (mkAppN pick (args.set! 18 (mkConst ``Bool.true))) (mkRawNatLit 7)]
