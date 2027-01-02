import Lean
open Lean Meta Elab Command
/-! Environments whose regions are unmapped while this process keeps elaborating, on this and other threads. -/
def work (env : Environment) : CoreM Nat := do
  let mut n := 0
  for name in [``Nat.lt, ``Function.comp, ``id, ``List.map, ``Nat.add, ``Prod.fst, ``Eq.mpr, ``HAdd.hAdd] do
    let some info := env.find? name | continue
    let e := mkConst name (info.levelParams.map fun _ => Level.one)
    let r ← MetaM.run' do
      let ty ← inferType e
      forallTelescopeReducing ty fun xs _ => do
        let app := mkAppN e xs
        let a ← whnf app; let b ← inferType app
        return (if ← isDefEq a app then 1 else 0) + b.approxDepth.toNat
    n := n + r
  return n
def inFresh (i : Nat) : IO Nat := unsafe do
  let mods : Array Import := if i % 2 == 0 then #[{ module := `Init.Data.List.Basic }] else #[{ module := `Init.Core }, { module := `Init.Data.Nat.Basic }]
  withImportModules mods {} fun env => do
    let (r, _) ← (work env).toIO { fileName := "", fileMap := default } { env }
    return r
run_cmd liftCoreM do
  let here ← work (← getEnv)
  let a ← inFresh 0; let b ← inFresh 1
  for i in [0:12] do
    let ts ← (List.range 4).mapM fun j => IO.asTask (prio := if j == 0 then .dedicated else .default) (inFresh (i + j))
    for (t, j) in ts.zipIdx do
      let r ← IO.ofExcept t.get
      unless r == (if (i + j) % 2 == 0 then a else b) do throwError "FAILED region {i} {j}: {r}"
    unless (← work (← getEnv)) == here do throwError "FAILED own environment {i}"
