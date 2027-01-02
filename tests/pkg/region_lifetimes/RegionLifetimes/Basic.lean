import RegionLifetimes.Helper
/-!
Objects that outlive the region they came from:
1. An interpreter keeps the code and counters of declarations it has found, also when regions of another
   environment are unmapped by itself or by another thread, and it then finds further declarations.
2. The process-wide table of native symbols is keyed by names, also by those of an environment that is gone.
-/
open Lean Helper

def unmapOne : IO Unit := unsafe
  withImportModules #[{ module := `Init.Core }] {} fun env => do
    unless env.contains ``id do throw <| .userError "FAILED import"

def rounds (act : Nat → IO Unit) : IO Nat := do
  let mut r := 1
  for i in [0:48] do
    for _ in [0:40] do r := step i r
    r ← around act 3 r
    for j in [0:i] do r := step j r
  return r

-- 2. This must come first, before this environment has looked up `c0` to `c7`.
run_cmd do
  let eval (env : Environment) (i : Nat) : IO Nat := unsafe do
    let f ← IO.ofExcept <| env.evalConst (Nat → Nat) {} (`Helper ++ .mkSimple s!"c{i}")
    return f i
  let mut rs := #[]
  for i in [0:8] do
    rs := rs.push (← unsafe withImportModules #[{ module := `RegionLifetimes.Helper }] {} (eval · i))
  for i in [0:8] do
    unless (← eval (← getEnv) i) == rs[i]! do throwError "FAILED symbol {i}"

-- 1.
run_cmd do
  let expected ← rounds fun _ => pure ()
  let same ← rounds fun _ => unmapOne
  unless same == expected do throwError "FAILED same thread: {same} {expected}"
  let stop ← IO.mkRef false
  let others ← (List.range 3).mapM fun _ => IO.asTask (prio := .dedicated) do
    while !(← stop.get) do unmapOne
  for i in [0:12] do
    let r ← rounds fun _ => IO.sleep 1
    unless r == expected do throwError "FAILED other thread {i}: {r} {expected}"
  stop.set true
  for t in others do IO.ofExcept t.get
