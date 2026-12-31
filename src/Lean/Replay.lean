/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
import Init.System.Platform
import Lean.CoreM
public import Lean.AddDecl
import Lean.Util.FoldConsts

/-!
# `Lean.Kernel.Environment.replay`

`replay env constantMap` will "replay" all the constants in `constantMap : HashMap Name ConstantInfo` into `env`,
sending each declaration to the kernel for checking.

`replay` does not send constructors or recursors in `constantMap` to the kernel,
but rather checks that they are identical to constructors or recursors generated in the environment
after replaying any inductive definitions occurring in `constantMap`.

`replay` can be used either as:
* a verifier for a `Kernel.Environment`, by sending everything to the kernel, or
* a mechanism to safely transfer constants from one `Kernel.Environment` to another.

-/

namespace Lean.Kernel.Environment

namespace Replay

-- A successful header alone must never escape replay. The body receives the
-- predecessor, even if other declarations have already used this signature.
@[extern "lean_replay_add_header"]
private opaque addHeader (env : @& Kernel.Environment) (d : @& Declaration) :
  BaseIO (Except Kernel.Exception (Kernel.Environment × Declaration))

abbrev BodyTask := Task (Except Kernel.Exception Unit)

-- Only theorem values can be delta-reduced. The registry is keyed by the
-- fresh declaration returned by addHeader, never by a possibly shadowed name.
@[extern "lean_replay_watch"]
private opaque watch (d : @& Declaration) (task : @& BodyTask) : BaseIO Unit

@[extern "lean_replay_retire"]
private opaque retire (d : @& Declaration) : BaseIO Unit

@[extern "lean_replay_check_body"]
private opaque checkBody (env : @& Kernel.Environment) (d : @& Declaration) :
  BaseIO (Except Kernel.Exception Unit)

structure Body where
  names : List Name
  decl : Declaration
  result : BodyTask

structure Context where
  newConstants : Std.HashMap Name ConstantInfo
  maxJobs : Nat
  enclosing : List Name := []

structure State where
  env : Kernel.Environment
  remaining : Std.HashSet Name := {}
  jobs : Array Body := #[]
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT Context <| StateRefT State IO

/-- Check if a `Name` still needs processing. If so, move it from `remaining` to `pending`. -/
def isTodo (name : Name) : M Bool := do
  if (← get).remaining.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

/-- Use the current `Environment` to throw a `Kernel.Exception`. -/
def throwKernelException (ex : Kernel.Exception) : M Unit := do
  throw <| .userError <| (← ex.toMessageData {} |>.toString)

/-- Add a declaration, possibly throwing a `Kernel.Exception`. -/
def addDecl (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 0 d (cancelTk? := none) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throwKernelException ex

private def replayError (name : Name) (ex : IO.Error) : IO.Error :=
  .userError s!"while replaying declaration '{name}':\n{ex}"

/-- Always join every reader of the imported regions. Earlier body errors take
precedence over later failures in the traversal, independent of completion order. -/
def finishBodies : M Unit := do
  let mut first := none
  for job in (← get).jobs do
    if let .error ex ← IO.wait job.result then
      if first.isNone then first := some (job.names, ex)
  -- Keep even failed proofs fenced until the last speculative reader stops.
  for job in (← get).jobs do retire job.decl
  if let some (names, ex) := first then
    let err := IO.userError (← ex.toMessageData {} |>.toString)
    throw (names.foldl (fun e n => replayError n e) err)

/-- Retire successful jobs without waiting behind a single expensive proof. -/
def makeRoom : M Unit := do
  let jobs := (← get).jobs
  if jobs.size < (← read).maxJobs then return
  let tasks := jobs.toList.map (·.result)
  if h : tasks.length > 0 then discard <| IO.waitAny tasks h
  let mut keep := #[]
  for job in jobs do
    if ← IO.hasFinished job.result then
      -- Leave the original queue intact on error. The finalizer reports the first failure.
      if let .error ex ← IO.wait job.result then throwKernelException ex
      retire job.decl
    else
      keep := keep.push job
  modify fun s => { s with jobs := keep }

def addWithBody (name : Name) (d : Declaration) : M Unit := do
  if (← read).maxJobs == 0 then return ← addDecl d
  makeRoom
  let preEnv := (← get).env
  match ← addHeader preEnv d with
  | .error ex => throwKernelException ex
  | .ok (env, decl) =>
    -- The runtime marks the closure (including preEnv, d and both expressions)
    -- multi-threaded before publication to the ordinary Lean task pool.
    let result ← BaseIO.asTask (checkBody preEnv decl)
    watch decl result
    let names := name :: (← read).enclosing
    modify fun s => { s with env, jobs := s.jobs.push { names, decl, result } }

mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

The construct the `Declaration` from its stored `ConstantInfo`,
and add it to the environment.
-/
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    -- Check that this name is still pending: a mutual block may have taken care of it.
    if (← get).pending.contains name then
      try
        match ci with
        | .defnInfo   info =>
          addDecl (Declaration.defnDecl   info)
        | .thmInfo    info =>
          -- Ignore duplicate theorems. This code is identical to that in `finalizeImport` before it
          -- added extended duplicates support for the module system, which is not relevant for us
          -- here as we always load all .olean information. We need this case *because* of the module
          -- system -- as we have more data loaded than it, we might encounter duplicate private
          -- theorems where elaboration under the module system would have only one of them in scope.
          if let some (.thmInfo info') := (← get).env.find? ci.name then
            if info.name == info'.name &&
              info.type == info'.type &&
              info.levelParams == info'.levelParams &&
              info.all == info'.all
            then
              return
          addWithBody name (.thmDecl info)
        | .axiomInfo  info =>
          addDecl (Declaration.axiomDecl  info)
        | .opaqueInfo info =>
          addWithBody name (.opaqueDecl info)
        | .inductInfo info =>
          let lparams := info.levelParams
          let nparams := info.numParams
          let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
          for o in all do
            modify fun s =>
              { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
          let ctorInfo ← all.mapM fun ci => do
            pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do
              pure ((← read).newConstants[n]!))
          -- Make sure we are really finished with the other types and the constructors.
          withReader (fun ctx => { ctx with enclosing := name :: ctx.enclosing }) do
            for (ci, ctors) in ctorInfo do
              replayConstants ci.getUsedConstantsAsSet
              for ctor in ctors do
                replayConstants ctor.getUsedConstantsAsSet
          let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
            { name := ci.name
              type := ci.type
              ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
          addDecl (Declaration.inductDecl lparams nparams types false)
        -- We postpone checking constructors,
        -- and at the end make sure they are identical
        -- to the constructors generated when we replay the inductives.
        | .ctorInfo info =>
          modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
        -- Similarly we postpone checking recursors.
        | .recInfo info =>
          modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
        | .quotInfo _ =>
          -- `Quot.lift` and `Quot.ind` have types that reference `Eq`,
          -- so we need to ensure `Eq` is replayed before adding the quotient declaration.
          withReader (fun ctx => { ctx with enclosing := name :: ctx.enclosing }) do
            replayConstant `Eq
          addDecl (Declaration.quotDecl)
        modify fun s => { s with pending := s.pending.erase name }
      catch ex =>
        throw (replayError name ex)

/-- Replay a set of constants one at a time. -/
partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

/--
Check that all postponed constructors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

/--
Check that all postponed recursors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

end Replay

open Replay

private def replayWithJobs (newConstants : @& Std.HashMap Name ConstantInfo)
    (env : Kernel.Environment) (maxJobs : Nat) : IO Kernel.Environment := do
  let mut remaining := Std.HashSet.emptyWithCapacity newConstants.size
  for (n, ci) in newConstants do
    -- We skip unsafe constants, and also partial constants.
    -- Later we may want to handle partial constants.
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  -- Keep the original NameSet order while using hash lookups on dependency edges.
  let order := remaining.toArray.qsort Name.quickLt
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := { newConstants, maxJobs }) do
      try
        -- The kernel unfolds string literals to `String.ofList [Char.ofNat n, ...]`
        -- (see `string_lit_to_constructor`), so these constants are needed to check any declaration
        -- that reduces a string literal, but `getUsedConstants` does not report them.
        -- Replay them (if present) before anything else.
        replayConstant ``String.ofList
        replayConstant ``Char.ofNat
        for n in order do
          replayConstant n
      finally
        finishBodies
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

private def replayThreads (fresh : Bool) : IO Nat := do
  if let some threads := (← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat? then
    return threads
  let cores := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  -- A full checker per worker can oversubscribe shared hosts and multiply
  -- peak memory. Dedicated hosts can request more via LEAN_NUM_THREADS.
  return if fresh then min cores 8 else cores

/--
"Replay" some constants into a `Kernel.Environment`, sending them to the kernel for checking.

Throws a `IO.userError` if the kernel rejects a constant,
or if there are malformed recursors or constructors for inductive types.
-/
public def replay (newConstants : @& Std.HashMap Name ConstantInfo) (env : Kernel.Environment) :
    IO Kernel.Environment := do
  let threads ← replayThreads false
  let maxJobs := if threads ≤ 1 || env.isDiagnosticsEnabled then 0 else max 256 (16 * threads)
  replayWithJobs newConstants env maxJobs

@[extern "lean_replay_constants_parallel"]
private opaque replayParallel (env : @& Kernel.Environment) (tree : @& ImportedTree ConstantInfo)
    (same : @& (ConstantInfo → ConstantInfo → Bool)) (threads : USize) : BaseIO Bool

/-- Verify the resolved import closure in an empty environment. No environment or
worker may outlive the caller's compacted regions. On any failure, replay in
the original order to recover the precise kernel error and enclosing names. -/
public def replayFresh (imported : ImportedConsts ConstantInfo) : IO Unit := do
  -- An empty import owns its lookup cache. A shared empty map would retain
  -- negative lookup keys pointing into regions the caller is about to free.
  let env := (← finalizeImport default #[] {} 0 false false).toKernelEnv
  let threads ← replayThreads true
  if threads > 1 then
    if ← replayParallel env imported.tree (· == ·) (min threads 64).toUSize then return
  let m := imported.foldl (fun m n c => m.insert n c) ({} : Std.HashMap Name ConstantInfo)
  discard <| replayWithJobs m env 0

end Kernel.Environment

@[deprecated Kernel.Environment.replay +typeChanged (since := "2026-07-14")]
public def Environment.replay (newConstants : @& Std.HashMap Name ConstantInfo) (env : Environment) :
    IO Environment := do
  return .ofKernelEnv (← env.toKernelEnv.replay newConstants)
