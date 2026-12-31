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
  -- Force the earlier body to be visited before the invalid theorem header.
  emit `TwoErrors [proof `earlier (mkConst ``Bool.true),
    .thmDecl { name := `later, levelParams := [], type := mkConst ``Nat, value := mkConst `earlier }]
  let many := (List.range 1024).map fun i => proof (.num `valid i) (mkConst ``True.intro)
  emit `GoodBodies <| many ++ [proof `baseProof (mkConst ``True.intro), proof `useProof (mkConst `baseProof),
    opaqueNat `baseNat (mkRawNatLit 3), opaqueNat `useNat (mkConst `baseNat)]
