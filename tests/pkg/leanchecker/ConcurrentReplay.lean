import Lean.CoreM
import Lean.Replay

/-! Replay a shared import tree concurrently, then free its regions and repeat
with a different import. Cached misses must not retain names from the first tree. -/

open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  for (mod, expect) in [(`GoodBodies, true), (`WrongProof, false), (`BadRec, false),
                        (`DefCycle, false), (`GoodInduct, true)] do
    Lean.withImportModules #[{module := mod}] {} fun env => do
      let tree := env.constants.map₁
      let tasks ← (List.range 6).mapM fun _ => IO.asTask (Kernel.Environment.replayFresh tree)
      let results ← tasks.mapM fun t => IO.wait t
      for r in results do
        match r with
        | .ok () => unless expect do throw (IO.userError s!"accepted {mod}")
        | .error ex => if expect then throw ex
