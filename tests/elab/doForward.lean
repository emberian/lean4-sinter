/-!
Behavioural tests for `do +forward`, the effect-forwarding marker that lets
ordinary continuation-taking wrappers (`withReader`, `withFinalizer`, …)
participate in the surrounding `do` block's control flow.
-/

set_option backward.do.legacy false

namespace DoForwardTest

/-- An arity-0 wrapper: applies a `fin` action after the body. -/
def withFinalizer [Monad m] (fin : m Unit) (body : m α) : m α := do
  let r ← body
  fin
  return r

/-- An arity-1 cps wrapper: passes `x` into a continuation. -/
def withInjected [Monad m] (x : α) (k : α → m β) : m β := do
  k x

/-- A wrapper that ignores its body; the body is never invoked. -/
def withDiscard [Pure m] (_body : m α) : m Unit :=
  pure ()

-- Arity-0 wrapper, outer mut var, body reassigns it: mutation visible after.
/-- info: 5 -/
#guard_msgs in
#eval show IO Nat from do
  let mut x := 0
  withFinalizer (pure ()) (do +forward
    x := x + 5)
  return x

-- Arity-1 cps wrapper, body uses the bound parameter.
/-- info: 14 -/
#guard_msgs in
#eval show IO Nat from do
  let mut x := 0
  withInjected 7 (fun y => do +forward
    x := y * 2)
  return x

-- Body containing `break` inside an enclosing `for`.
/-- info: 6 -/
#guard_msgs in
#eval show IO Nat from do
  let mut total := 0
  for i in [1, 2, 3, 4, 5] do
    withInjected i (fun y => do +forward
      if y > 3 then break
      total := total + y)
  return total

-- Early `return` from inside the forwarded body. The wrapper calls the body
-- unconditionally and the body always early-returns; nevertheless the doExpr
-- handler conservatively treats the surrounding continuation as live because
-- we cannot inspect what `withFinalizer` does with its argument.
/-- info: 42 -/
#guard_msgs in
#eval show IO Nat from do
  withFinalizer (pure ()) (do +forward
    return 42)
  return 0

-- Same idea with an arity-1 cps wrapper.
/-- info: 99 -/
#guard_msgs in
#eval show IO Nat from do
  withInjected 99 (fun y => do +forward
    return y)
  return 0

/-! ### Control-info assertions -/

-- The `do +forward` body has an early `return 99`, but `withDiscard` never
-- calls it. The trailing `return 1` is reachable. This exercises the doExpr
-- handler's `noFallthrough := false` override (and the matching override on
-- the lifter): without it the elaborator would flag `return 1` as dead code.
/-- info: 1 -/
#guard_msgs in
#eval show IO Nat from do
  withDiscard (do +forward return 99)
  return 1

-- The `do +forward` body has two regular exits (both `if` branches fall
-- through). The doExpr handler clamps `numRegularExits := 1`, so the outer
-- `do` block treats the application as a single-exit element and inlines the
-- do element continuation `s := "after-" ++ s; return s` (no join point is introduced for it).
/--
info: have this :=
  let s := "";
  do
  let p ←
    withFinalizer (pure ())
        (if true = true then
          let s := "then";
          pure () s
        else
          let s := "else";
          pure () s)
  let s : String := p.snd
  let s : String := "after-" ++ s
  pure s;
this : IO String
-/
#guard_msgs in
#check show IO String from do
  let mut s := ""
  withFinalizer (pure ()) (do +forward
    if true then s := "then" else s := "else")
  s := "after-" ++ s
  return s

-- Negative: `do +forward` outside an application context.
/--
error: `do +forward` may only appear as the last argument of a function application inside an enclosing `do` block, optionally inside a `fun` binder
-/
#guard_msgs in
example : IO Unit := do +forward pure ()

-- Negative: unknown `do +flag`.
/--
error: unknown `do` flag `+sldkfjsdlk`; the only supported flag is `+forward`
-/
#guard_msgs in
example : IO Unit := withDiscard (do +sldkfjsdlk pure ())

end DoForwardTest
