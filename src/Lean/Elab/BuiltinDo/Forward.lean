/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Elab.Do.Basic
meta import Lean.Parser.Do
import Lean.Elab.Do.Control
import Lean.Elab.Do.InferControlInfo
import Lean.Elab.Binders

namespace Lean.Elab.Do

open Lean.Parser.Term
open Lean.Meta

@[builtin_term_elab Lean.Parser.Term.doForward]
public def elabDoForward : Term.TermElab := fun stx _ => do
  let `(doForward| do $cfg:posConfigItem $_) := stx | throwUnsupportedSyntax
  if let `(posConfigItem| +$id:ident) := cfg then
    if id.getId != `forward then
      throwError "unknown `do` flag `+{id.getId}`; the only supported flag is `+forward`"
  throwError "\
    `do +forward` may only appear as the last argument of a function application \
    inside an enclosing `do` block, optionally inside a `fun` binder"

private def elabForwardArg (forwarder : EffectForwarder) (arg : ForwardArg) : DoElabM Term := do
  controlAtTermElabM fun runInBase => do
    Term.elabFunBinders (arg.binders.map (·.raw)) none fun bsExpr _ => runInBase do
      let inner ← forwarder.lift (elabDoSeq arg.body)
      let e ← mkLambdaFVars bsExpr inner
      Term.exprToSyntax e

/--
Elaborate `e` as an application whose last argument is a `do +forward` body,
performing the effect forwarding. Returns `none` if `e` doesn't have that shape.
-/
public def tryElabForwardApp? (e : Term) (dec : DoElemCont) : DoElabM (Option Expr) := do
  let some (headApp, arg) := Forward.matchApp? e | return none
  let bodyInfo ← InferControlInfo.ofSeq arg.body
  let forwarder ← EffectForwarder.ofCont bodyInfo dec
  let liftedArg ← elabForwardArg forwarder arg
  let appStx ← `($headApp $liftedArg)
  let expected ← mkMonadApp forwarder.liftedDoBlockResultType
  let result ← Term.elabTermEnsuringType appStx expected
  -- NB: No `withDeadCode` wrap on `restoreCont`'s result, because it is unclear whether `body` is
  --     even called.
  return some (← (← forwarder.restoreCont).mkBindUnlessPure result)

end Lean.Elab.Do
