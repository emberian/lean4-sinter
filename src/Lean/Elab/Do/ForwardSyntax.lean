/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Parser.Term
import Lean.Elab.Term.TermElabM
meta import Lean.Parser.Do

namespace Lean.Elab.Do

open Lean.Parser.Term

/--
A `do +forward body` marker, possibly wrapped in `fun` binders.
`binders` is empty when the marker is bare.
-/
public structure ForwardArg where
  binders : Array (TSyntax ``funBinder)
  body    : TSyntax ``doSeq

/-- Try to parse `e` as a (possibly `fun`-wrapped) `do +forward body` marker. -/
private def Forward.isMarker? (e : Term) : Option ForwardArg :=
  let e : Term := ⟨dropParens e.raw⟩
  let isForward (cfg : TSyntax ``posConfigItem) : Bool :=
    if let `(posConfigItem| +$id:ident) := cfg then id.getId == `forward else false
  if let `(doForward| do $cfg:posConfigItem $body) := e then
    if isForward cfg then some ⟨#[], body⟩ else none
  else if let `(fun $bs:funBinder* => $rest) := e then
    let rest : Term := ⟨dropParens rest.raw⟩
    if let `(doForward| do $cfg:posConfigItem $body) := rest then
      if isForward cfg then some ⟨bs, body⟩ else none
    else none
  else none

/--
If `e` is an application whose last argument is a `do +forward` marker, return
the application head (sans last argument) together with the parsed marker.
-/
public def Forward.matchApp? (e : Term) : Option (Term × ForwardArg) := do
  let e : Term := ⟨dropParens e.raw⟩
  let `($head $args*) := e | none
  let last ← args.back?
  let arg ← Forward.isMarker? ⟨last⟩
  let preArgs := args.pop
  let head' : Term :=
    if preArgs.isEmpty then head
    else ⟨mkNode ``Lean.Parser.Term.app #[head, mkNullNode preArgs]⟩
  some (head', arg)

end Lean.Elab.Do
