/-
Copyright (c) 2022 Mac Malone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module

prelude
public import Lake.Config.FacetConfig
import Lake.Build.Job.Register
import Lake.Build.Target.Fetch
import Lake.Build.Common
import Lake.Build.Infos
import Lake.Build.Module
import Lean.Data.Json

namespace Lake
open System (FilePath)

/-! # Lean Executable Build
The build function definition for a Lean executable.
-/

private def LeanExe.buildWithLeanc (self : LeanExe) : FetchM (Job FilePath) := do
  let infoJob ←
    if self.supportInterpreter
    then self.root.linkInfoExport.fetch
    else self.root.linkInfoNoExport.fetch
  infoJob.mapM fun info => do
    let args := self.exeOnlyLinkArgs ++ info.args
    addPureTrace self.exeOnlyLinkArgs "LeanExe.exeOnlyLinkArgs"
    buildLeanExeSync self.file info.objs info.libs args self.sharedLean

private def sinterWorker? : FetchM (Option FilePath) := do
  if (← IO.getEnv "LAKE_SINTER_BACKEND") == some "off" then return none
  let sysroot ← getLeanSysroot
  let worker := match ← IO.getEnv "LEAN_SINTER_WORKER" with
    | some path => FilePath.mk path
    | none => sysroot / "providers" / "bin" / "sinterc"
  if worker.isAbsolute && (← worker.pathExists) then return some worker
  return none

private def sinterJobs : IO Nat := do
  let threads := (← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?
  return max 1 (threads.getD (System.Platform.Internal.getHardwareConcurrency ()).toNat)

-- Allow bounded concurrent speculative planner preloads so multi-executable
-- builds overlap without spawning an unbounded number of planner processes.
private initialize preloadSlots : Std.Mutex Nat ← Std.Mutex.new 0

/-- The optional planner's input belongs to
    the job, so dropping the job closes the pipe and cancels the wait.
    The background tasks drain both streams and reap the child. -/
private structure PlannerStart where
  input : IO.FS.Handle
  ready : Task (Except IO.Error String)
  miss : Task (Option Bool)
  result : Task (Except IO.Error IO.Process.Output)

private def startPlanner? (planner : FilePath) : FetchM (Option PlannerStart) := do
  let env := #[("LEAN_PATH", some (← getLeanPath).toString),
    ("LEAN_SYSROOT", some (← getLeanSysroot).toString)]
  let limit := min 4 (max 2 ((← sinterJobs) / 2))
  let acquired ← preloadSlots.atomically (modifyGet fun active =>
    if active ≥ limit then (false, active) else (true, active + 1))
  unless acquired do return none
  let .ok child ← (IO.Process.spawn {
    cmd := planner.toString, args := #["--await-lake"], stdin := .piped,
    stdout := .piped, stderr := .piped, env }).toBaseIO
    | preloadSlots.atomically (modify (· - 1))
      return none
  let (input,child) ← child.takeStdin
  let ready ← IO.asTask (prio := .dedicated) child.stdout.getLine
  let miss : IO.Promise Bool ← IO.Promise.new
  let result ← IO.asTask (prio := .dedicated) do try
    let out ← IO.asTask (prio := .dedicated) do
      discard <| IO.ofExcept ready.get
      let first ← child.stdout.getLine
      miss.resolve (first == "SINTER_LAKE_MISS 1\n")
      return first ++ (← child.stdout.readToEnd)
    let err ← child.stderr.readToEnd.toBaseIO
    let status ← child.wait
    return (⟨status,← IO.ofExcept out.get,← IO.ofExcept err⟩ : IO.Process.Output)
  finally
    preloadSlots.atomically (modify (· - 1))
  return some ⟨input,ready,miss.result?,result⟩

private def PlannerStart.call (s : PlannerStart) (args : Array String) : IO IO.Process.Output := do
  s.input.putStrLn (Lean.toJson args).compress
  s.input.flush
  -- Only a negative response is final before exit. Every successful
  -- plan still needs an exit status and a completed executable.
  if (← IO.wait s.miss) == some true then
    return ⟨1,"","optimization failed · search produced no checked replacement"⟩
  IO.ofExcept (← IO.wait s.result)

private structure SinterPlanner where
  started : Option PlannerStart
  path : FilePath
  binary : Job Hash
  modules : Job Hash

/-- Executables go straight to `sinterc`. `LAKE_SINTER_PLANNER=on` (or `1`)
    runs the `Lean.Meta` source search in front of it. -/
private def sinterPlanner? (worker : FilePath) (early : Bool) : FetchM (Option SinterPlanner) := do
  unless (← IO.getEnv "LAKE_SINTER_PLANNER").any (["on", "1"].contains ·) do return none
  let providers := (← getLeanSysroot) / "providers"
  let bundled := providers / "bin" / "sinterc"
  let planner := providers / "bin" / "sinter-optimize"
  let identity := providers / "planner.sha256"
  unless (← planner.pathExists) && (← identity.pathExists) && (← bundled.pathExists) do return none
  unless (← IO.FS.realPath worker) == (← IO.FS.realPath bundled) do return none
  let started ← if early then startPlanner? planner else pure none
  return some ⟨started, planner, ← sinterWorkerHash planner, ← sinterWorkerHash identity⟩

private def LeanExe.planSinter (started : Option PlannerStart) (self : LeanExe) (planner worker : FilePath)
    (inputs : Array FilePath) (output : FilePath) (ffiArgs : Array String) : JobM Bool := do
  let app := self.root.name.toString
  if app.toName != self.root.name || inputs.any (·.toString.contains '\n') then return false
  let manifest := output.addExtension "inputs"
  IO.FS.writeFile manifest (String.join (inputs.toList.map (fun p => p.toString ++ "\n")))
  let args := #["--lake-inputs", manifest.toString, app, "--entry", "main", "--explore",
    "--require-change", "--brief", "--allow-partial", "--sinterc", worker.toString,
    "--jobs", toString (← sinterJobs), "-o", output.toString] ++ ffiArgs
  let env := #[("LEAN_PATH", some (← getLeanPath).toString),
    ("LEAN_SYSROOT", some (← getLeanSysroot).toString)]
  -- Old bundled planners and failed preloads use the ordinary invocation.
  -- After the handshake, a refusal takes the existing native fallback.
  let ready := started.filter fun s => s.ready.get.toOption == some "SINTER_LAKE_READY 1\n"
  let result ← match ready with
    | some s => (s.call args).toBaseIO
    | none => (IO.Process.output {cmd := planner.toString, args, env}).toBaseIO
  match result with
  | .ok out =>
    if out.exitCode == 0 && (← output.pathExists) then
      logVerbose s!"sinter-optimize selected sinterOptimized for {app}.main: {out.stdout.trimAscii}"
      return true
    logVerbose s!"sinter-optimize declined {app}.main: {out.stderr.trimAscii}"
  | .error e => logVerbose s!"sinter-optimize unavailable: {e}"
  return false

private def runSinter (worker libDir : FilePath) (hash : Hash) (inputs : Array FilePath)
    (output : FilePath) (ffiArgs : Array String) : IO Unit := do
  let jobs ← sinterJobs
  let compile := fun (manifest : FilePath) => do
    let args := #["compile-olean", "--lib-list", manifest.toString] ++ inputs.map toString ++
      #["--allow-partial", "--jobs", toString jobs, "--exe", "-o", output.toString] ++ ffiArgs
    let catalog := libDir / "sinter-catalog.bin"
    let args := if ← catalog.pathExists then args ++ #["--catalog", catalog.toString] else args
    let result ← runSinterWorker worker hash args output
    unless result.exitCode == 0 && (← output.pathExists) do
      throw <| IO.userError s!"sinterc exited with {result.exitCode}: {result.stderr.trimAscii}"
  let manifest := libDir / "sinter-oleans.txt"
  if ← manifest.pathExists then
    compile manifest
  else
    -- A standalone worker can also be used with a source-built sysroot.
    IO.FS.withTempFile fun handle path => do
      for name in ["Init", "Std", "Lean", "Lake"] do
        let root ← IO.FS.realPath (libDir / name)
        for file in ← root.walkDir do
          if file.extension == some "olean" then handle.putStrLn file.toString
        handle.putStrLn (← IO.FS.realPath (libDir / s!"{name}.olean")).toString
      handle.flush
      compile path

private def sharedObject (path : FilePath) : Bool :=
  path.fileName.any fun name => name.endsWith ".so" || name.contains ".so."

/-- Only forward link options with an exact representation in the ELF writer.
Fetch prebuilt shared objects directly. Lake's shared facet would relink a
static archive using the C toolchain. -/
private def LeanExe.sinterLinkArgs (self : LeanExe) (libs : Array FilePath) :
    JobM (Option (Array String)) := do
  let flags := self.weakLinkArgs ++ self.linkArgs
  unless System.Platform.isLinux && System.Platform.target.startsWith "x86_64" do
    return if flags.isEmpty && libs.isEmpty then some #[] else none
  let mut dirs := #[]
  let mut paths := libs
  let mut args := #["--allow-ffi"]
  for flag in flags do
    if flag.startsWith "-L" && flag.utf8ByteSize > 2 then
      dirs := dirs.push (FilePath.mk (flag.drop 2).copy)
  for flag in flags do
    if flag.startsWith "-L" && flag.utf8ByteSize > 2 then continue
    if flag.startsWith "-l" && flag.utf8ByteSize > 2 then
      let name := (flag.drop 2).copy
      unless name.all (fun c => c.isAlphanum || c == '_' || c == '-') do return none
      let some file ← (dirs.map (· / s!"lib{name}.so")).findM? (·.pathExists)
        | args := args ++ #["--link-lib", name]; continue
      paths := paths.push file
    else if !flag.startsWith "-" && sharedObject flag then
      paths := paths.push flag
    else return none
  for path in paths do
    unless sharedObject path && (← path.pathExists) do return none
    let file ← IO.FS.realPath path
    addTrace (← fetchFileTrace file)
    args := args ++ #["--link-lib",file.toString]
  return some args

private def wantSeparateMods (mods : Array Module) : IO Bool := do
  match ← IO.getEnv "LAKE_SINTER_SEPARATE" with
  | some "on" => return true
  | some "off" => return false
  | _ =>
    -- Skip per-module object compilation on fresh builds where no cached
    -- `.sinter.o` artifacts exist on disk, going directly to catalog-backed
    -- whole-program `compile-olean`. One object is enough to stay incremental:
    -- a new module or one that was refused before has none yet.
    if mods.size ≤ 1 then return false
    mods.anyM fun m => (m.irPath "sinter.o").pathExists

private def LeanExe.linkSinterMods (self : LeanExe) (worker : FilePath) (hash : Hash)
    (mods : Array Module) (tmp : FilePath) : JobM Bool := do
  let jobs ← mods.mapM fun m => m.sinterO.fetch
  let job := Job.collectArray jobs "Sinter objects"
  let some objects ← job.waitUnlessCanceled? | do
    logVerbose s!"{self.name}: module compilation unavailable, falling back to compile-olean"
    return false
  discard <| job.await
  let args := #["link-mods"] ++ objects.map toString ++ #["--entry", "main", "-o", tmp.toString]
  let result ← (runSinterWorker worker hash args tmp).toBaseIO
  unless result.toOption.any (·.exitCode == 0) && (← tmp.pathExists) do
    logVerbose s!"{self.name}: link-mods refused, falling back to compile-olean"
    return false
  return true

private def LeanExe.trySinter (self : LeanExe) (worker : FilePath) (workerJob : Job Hash)
    (planner : Option SinterPlanner)
    (mods : Array Module) (inputs libs : Array FilePath) : JobM (Option FilePath) := do
  let some ffiArgs ← self.sinterLinkArgs libs | return none
  addPureTrace ffiArgs "Sinter shared libraries"
  addLeanTrace
  addPlatformTrace
  -- Share provider hashes across targets without writing into the toolchain.
  if let some plan := planner then
    let some binary ← plan.binary.waitUnlessCanceled? | return none
    let some modules ← plan.modules.waitUnlessCanceled? | return none
    addTrace (.ofHash binary plan.path.toString)
    addTrace (.ofHash modules "Sinter planner modules")
    addPureTrace "sinter-optimize --explore --require-change"
  addPureTrace "sinterc compile-mod + link-mods or compile-olean --allow-partial --exe"
  let some hash ← workerJob.waitUnlessCanceled? | return none
  addTrace (.ofHash hash worker.toString)
  -- The module system can change a private definition without changing
  -- the public olean. Sinter reads both companions when they are present.
  for input in inputs do
    for ext in ["server", "private"] do
      let file := input.addExtension ext
      if ← file.pathExists then
        addTrace (← fetchFileTrace file)
  let saved ← readTraceFile (self.file.addExtension "trace")
  if ← saved.replayIfUpToDate self.file (← getTrace) then
    setTrace (← fetchFileTrace self.file)
    return some self.file
  if ← getNoBuild then return none
  -- Keep a previous leanc output and its trace intact on compiler refusal.
  IO.FS.withTempDir fun dir => do
    let planned := dir / "planned"
    let linked := dir / "linked"
    let whole := dir / "whole"
    let selected ← match planner with
      | some plan => self.planSinter plan.started plan.path worker inputs planned ffiArgs
      | none => pure false
    -- link-mods has a static x86-64 process ABI and no external libraries.
    -- Only take it when existing `.sinter.o` caches make incremental linking
    -- profitable, or when `LAKE_SINTER_SEPARATE=on` is requested.
    let separate ← if !selected && ffiArgs == #["--allow-ffi"] && (← wantSeparateMods mods) then
        self.linkSinterMods worker hash mods linked
      else pure false
    unless selected || separate do
      let libDir ← getLeanLibDir
      if let .error e ← (runSinter worker libDir hash inputs whole ffiArgs).toBaseIO then
        logVerbose s!"{self.name}: {e}, falling back to leanc"
        return none
    let art ← buildArtifactUnlessUpToDate self.file (ext := FilePath.exeExtension)
        (exe := true) (restore := true) do
      if selected then
        logVerbose s!"{worker} verified planned executable -o {self.file}"
      else if separate then
        logVerbose s!"{worker} link-mods ({mods.size} modules) --entry main -o {self.file}"
      else
        logVerbose s!"{worker} compile-olean ({inputs.size} modules) --exe -o {self.file}"
      createParentDirs self.file
      copyFile (if selected then planned else if separate then linked else whole) self.file
      let rx := {read := true, execution := true : IO.AccessRight}
      IO.setAccessRights self.file ⟨{rx with write := true}, rx, rx⟩
    return some art.path

def LeanExe.recBuildExe (self : LeanExe) : FetchM (Job FilePath) :=
  withRegisterJob s!"{self.name}:exe" <| withCurrPackage self.pkg do
  let root := self.root
  if self.supportInterpreter || !root.lib.moreLinkObjs.isEmpty || !self.moreLinkObjs.isEmpty then
    return ← self.buildWithLeanc
  let some worker ← sinterWorker? | return ← self.buildWithLeanc
  -- Fetching link info schedules the entire native build. Defer it until refusal.
  let rootJob ← root.olean.fetch
  let imports ← (← root.transImports.fetch).await
  if imports.any (fun mod => !mod.lib.moreLinkObjs.isEmpty) then return ← self.buildWithLeanc
  -- Hash the compiler while Lean elaborates the imports and entry module.
  let workerJob ← sinterWorkerHash worker
  -- Do not start a process on the up-to-date path or under a single-job budget.
  let early := !(← self.file.pathExists) && (← sinterJobs) > 1 &&
    (← IO.getEnv "LAKE_SINTER_PRELOAD") != some "off"
  let planner ← sinterPlanner? worker early
  let libs := (imports.push root).foldl (·.insert ·.lib) OrdHashSet.empty |>.toArray
  let mut shared := #[]
  for lib in libs do
    for link in lib.moreLinkLibs do
      shared := shared.push (← link.fetchIn lib.pkg)
  let mut external := #[]
  for pkg in (← (← root.pkg.transDeps.fetch).await).push root.pkg do
    for lib in pkg.externLibs do
      external := external.push (← lib.static.fetch)
  let sharedJob := Job.collectArray shared "Sinter shared libraries"
  let externalJob := Job.collectArray external "Sinter external libraries"
  let jobs ← imports.mapM fun mod => mod.olean.fetch
  -- The last input determines the entry point.
  sharedJob.bindM (sync := true) fun dynlibs =>
  externalJob.bindM (sync := true) fun externs =>
  (Job.collectArray (jobs.push rootJob) "oleans").bindM fun inputs => do
    let libs := dynlibs.map (·.path) ++ externs
    if let some file ← self.trySinter worker workerJob planner (imports.push root) inputs libs then
      return .ofTask <| .pure <| .ok file {trace := ← getTrace}
    newTrace
    self.buildWithLeanc

/-- The facet configuration for the builtin `LeanExe.exeFacet`. -/
public def LeanExe.exeFacetConfig : LeanExeFacetConfig exeFacet :=
  mkFacetJobConfig recBuildExe

def LeanExe.recBuildDefault (lib : LeanExe) : FetchM (Job FilePath) :=
  lib.exe.fetch

/-- The facet configuration for the builtin `ExternLib.dynlibFacet`. -/
public def LeanExe.defaultFacetConfig : LeanExeFacetConfig defaultFacet :=
  mkFacetJobConfig recBuildDefault (memoize := false)

/--
A name-configuration map for the initial set of
Lean executable facets (e.g., `exe`).
-/
public def LeanExe.initFacetConfigs : DNameMap LeanExeFacetConfig :=
  DNameMap.empty
  |>.insert defaultFacet defaultFacetConfig
  |>.insert exeFacet exeFacetConfig
