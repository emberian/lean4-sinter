/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner, Sebastian Ullrich, Mac Malone
-/
module

prelude
public import Init.System.IO
import Lake.DSL -- shake: keep (registers builtins)
import Lake.CLI.Main
import Lake.Build.Module
import Lake.Build.Run

private def buildBatch (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    IO.println "Usage: lake build-batch [build options] [targets...]"
    IO.println "Send 'build' on stdin to rebuild. Read OK or ERR <code> on stdout."
    IO.println "Build logs go to stderr. Send 'quit' or close stdin to stop."
    IO.println "Use one toolchain per session. A failed request sets the final exit status to 1."
    return 0
  if args.contains "--no-build" then
    IO.eprintln "Use lake build --no-build for a single status check."
    return 2
  let input ← IO.getStdin
  let output ← IO.getStdout
  let logs ← IO.getStderr
  Lake.withBatchCompiler <| Lake.withSinterBatch do
    let mut failed := false
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      match line.trimAscii.toString with
      | "quit" => break
      | "build" =>
        let rc ← IO.withStdout logs <| Lake.cli ("build" :: args)
        failed := failed || rc != 0
        output.putStrLn (if rc == 0 then "OK" else s!"ERR {rc}")
      | _ =>
        failed := true
        output.putStrLn "ERR 2"
      output.flush
    return if failed then 1 else 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | "build-batch" :: rest => buildBatch rest
  | _ => Lake.cli args
