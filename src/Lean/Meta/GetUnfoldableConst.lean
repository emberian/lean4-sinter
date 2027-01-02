/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Basic
public import Lean.Meta.Match.MatchPatternAttr
import all Lean.Environment
import all Lean.ReducibilityAttrs
public section
namespace Lean.Meta

@[extern "lean_meta_fact_get"]
private opaque statusFactGet (kind : UInt8) (entries : @& Array (Array (Name × ReducibilityStatus)))
    (extra : @& SMap Name ReducibilityStatus) (n : @& Name) : BaseIO UInt8
@[extern "lean_meta_fact_set"]
private opaque statusFactSet (kind : UInt8) (entries : @& Array (Array (Name × ReducibilityStatus)))
    (extra : @& SMap Name ReducibilityStatus) (n : @& Name) (val : UInt8) : BaseIO Unit

/--
`getReducibilityStatusCore`, remembering the status of imported constants. It only depends on the
imported entries of `reducibilityCoreExt` and the state of `reducibilityExtraExt`, which also holds
scoped and local attributes.
-/
private def getStatus (env : Environment) (n : Name) : BaseIO ReducibilityStatus := do
  let extra := reducibilityExtraExt.getState env
  -- safety: as in `PersistentEnvExtension.getModuleEntries`
  let entries := unsafe
    (reducibilityCoreExt.toEnvExtension.getStateImpl env.base.private.extensions).importedEntries
  match ← statusFactGet 1 entries extra n with
  | 1 => return .reducible
  | 2 => return .semireducible
  | 3 => return .irreducible
  | 4 => return .implicitReducible
  | 5 => return .instanceReducible
  | _ =>
    let heartbeats ← IO.getNumHeartbeats
    let status := getReducibilityStatusCore env n
    if env.isImportedConst n then
      statusFactSet 1 entries extra n <| match status with
        | .reducible => 1
        | .semireducible => 2
        | .irreducible => 3
        | .implicitReducible => 4
        | .instanceReducible => 5
      IO.setNumHeartbeats heartbeats
    return status

/--
Implements the `TransparencyMode` hierarchy for unfolding decisions.
See `TransparencyMode` and `ReducibilityStatus` for the design rationale.
-/
def canUnfoldDefault (cfg : Config) (info : ConstantInfo) : CoreM Bool := do
  match cfg.transparency with
  | .none => return false
  | .all  => return true
  | .default => return (← getStatus (← getEnv) info.name) != .irreducible
  | m =>
    let status ← getStatus (← getEnv) info.name
    if status == .reducible then
      return true
    else if status == .instanceReducible && (m == .instances || m == .implicit) then
      return true
    else if status == .implicitReducible && m == .implicit then
      return true
    else
      return false

/--
Alternative can-unfold predicate used inside `whnfMatcher`.
See module comment above `unfoldNestedDIte` in `Lean.Meta.WHNF`.
-/
def canUnfoldAtMatcher (cfg : Config) (info : ConstantInfo) : CoreM Bool := do
  if (← canUnfoldDefault cfg info) then
    return true
  /- Beyond what the normal transparency allows, we additionally unfold
     certain definitions to expose constructors in match discriminants. -/
  if hasMatchPatternAttribute (← getEnv) info.name then
    return true
  return info.name == ``OfNat.ofNat -- needed to reduce numeric literals in match discriminants
   || info.name == ``NatCast.natCast -- needed for `↑m` in match discriminants (pervasive in Int proofs)
   || info.name == ``Zero.zero || info.name == ``One.one -- needed for `0`/`1` in match discriminants
   || info.name == ``decEq
   || info.name == ``Nat.decEq
   || info.name == ``Char.ofNat   || info.name == ``Char.ofNatAux
   || info.name == ``String.decEq || info.name == ``List.hasDecEq
   || info.name == ``Fin.ofNat -- needed for Fin literal reduction in match discriminants
   || info.name == ``UInt8.ofNat  || info.name == ``UInt8.decEq
   || info.name == ``UInt16.ofNat || info.name == ``UInt16.decEq
   || info.name == ``UInt32.ofNat || info.name == ``UInt32.decEq
   || info.name == ``UInt64.ofNat || info.name == ``UInt64.decEq
   /- `Fin.ofNat` reduces to `⟨a % n, _⟩`, so we also need to unfold `%` (i.e., `HMod.hMod`
      and `Mod.mod`) to expose the `Fin.mk` constructor in match discriminants. -/
   || info.name == ``HMod.hMod || info.name == ``Mod.mod

def canUnfold (info : ConstantInfo) : MetaM Bool := do
  let ctx ← read
  let cfg ← getConfig
  match ctx.customCanUnfoldPredicate? with
  | some f => f cfg info
  | none =>
    match ctx.config.canUnfoldPredicateConfig with
    | .default => canUnfoldDefault cfg info
    | .atMatcher => canUnfoldAtMatcher cfg info

/--
Look up a constant name, returning the `ConstantInfo`
if it is a def/theorem that should be unfolded at the current reducibility settings,
or `none` otherwise.

This is part of the implementation of `whnf`.
External users wanting to look up names should be using `Lean.getConstInfo`.
-/
def getUnfoldableConst? (constName : Name) : MetaM (Option ConstantInfo) := do
  let env ← getEnv
  -- Imported constants are complete, so there is no need to allocate the tasks of an
  -- `AsyncConstantInfo`. This is the lookup `findAsync?` starts with.
  if let some info := env.base.get env |>.constants.map₁.findConstCached? constName then
    let .defnInfo _ := info | return none
    return if (← canUnfold info) then some info else none
  let some ainfo := env.findAsync? constName | throwUnknownConstantAt (← getRef) constName
  match ainfo.kind with
  | .thm => return none
  | .defn => if (← canUnfold ainfo.toConstantInfo) then return ainfo.toConstantInfo else return none
  | _ => return none

/--
As with `getUnfoldableConst?` but return `none` instead of failing if the constant is not found.
-/
def getUnfoldableConstNoEx? (constName : Name) : MetaM (Option ConstantInfo) := do
  match (← getEnv).find? constName with
  | some (.thmInfo _)          => return none
  | some (info@(.defnInfo _)) => if (← canUnfold info) then return info else return none
  | some (.axiomInfo _)       => recordUnfoldAxiom constName; return none
  | _                         => return none

end Meta
