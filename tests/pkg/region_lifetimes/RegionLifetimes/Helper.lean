import Lean
/-! Declarations without native code, so that the interpreter finds them in an imported region. -/
open Lean

namespace Helper

def mix (a b : Nat) : Nat := (a * 31 + b) % 1000003

/-- A tail call that runs `act` in the middle, while the interpreter holds on to this frame. -/
partial def around (act : Nat → IO Unit) (n acc : Nat) : IO Nat := do
  if n == 0 then return acc
  act n
  around act (n - 1) (mix acc n)

def f0 (x : Nat) : Nat := Id.run do
  let mut r := x + 0
  for j in [0:3] do r := mix r (j + 0)
  return r

def f1 (x : Nat) : Nat := Id.run do
  let mut r := x + 1
  for j in [0:4] do r := mix r (j + 1)
  return r

def f2 (x : Nat) : Nat := Id.run do
  let mut r := x + 2
  for j in [0:5] do r := mix r (j + 2)
  return r

def f3 (x : Nat) : Nat := Id.run do
  let mut r := x + 3
  for j in [0:6] do r := mix r (j + 3)
  return r

def f4 (x : Nat) : Nat := Id.run do
  let mut r := x + 4
  for j in [0:7] do r := mix r (j + 4)
  return r

def f5 (x : Nat) : Nat := Id.run do
  let mut r := x + 5
  for j in [0:3] do r := mix r (j + 5)
  return r

def f6 (x : Nat) : Nat := Id.run do
  let mut r := x + 6
  for j in [0:4] do r := mix r (j + 6)
  return r

def f7 (x : Nat) : Nat := Id.run do
  let mut r := x + 7
  for j in [0:5] do r := mix r (j + 7)
  return r

def f8 (x : Nat) : Nat := Id.run do
  let mut r := x + 8
  for j in [0:6] do r := mix r (j + 8)
  return r

def f9 (x : Nat) : Nat := Id.run do
  let mut r := x + 9
  for j in [0:7] do r := mix r (j + 9)
  return r

def f10 (x : Nat) : Nat := Id.run do
  let mut r := x + 10
  for j in [0:3] do r := mix r (j + 10)
  return r

def f11 (x : Nat) : Nat := Id.run do
  let mut r := x + 11
  for j in [0:4] do r := mix r (j + 11)
  return r

def f12 (x : Nat) : Nat := Id.run do
  let mut r := x + 12
  for j in [0:5] do r := mix r (j + 12)
  return r

def f13 (x : Nat) : Nat := Id.run do
  let mut r := x + 13
  for j in [0:6] do r := mix r (j + 13)
  return r

def f14 (x : Nat) : Nat := Id.run do
  let mut r := x + 14
  for j in [0:7] do r := mix r (j + 14)
  return r

def f15 (x : Nat) : Nat := Id.run do
  let mut r := x + 15
  for j in [0:3] do r := mix r (j + 15)
  return r

def f16 (x : Nat) : Nat := Id.run do
  let mut r := x + 16
  for j in [0:4] do r := mix r (j + 16)
  return r

def f17 (x : Nat) : Nat := Id.run do
  let mut r := x + 17
  for j in [0:5] do r := mix r (j + 17)
  return r

def f18 (x : Nat) : Nat := Id.run do
  let mut r := x + 18
  for j in [0:6] do r := mix r (j + 18)
  return r

def f19 (x : Nat) : Nat := Id.run do
  let mut r := x + 19
  for j in [0:7] do r := mix r (j + 19)
  return r

def f20 (x : Nat) : Nat := Id.run do
  let mut r := x + 20
  for j in [0:3] do r := mix r (j + 20)
  return r

def f21 (x : Nat) : Nat := Id.run do
  let mut r := x + 21
  for j in [0:4] do r := mix r (j + 21)
  return r

def f22 (x : Nat) : Nat := Id.run do
  let mut r := x + 22
  for j in [0:5] do r := mix r (j + 22)
  return r

def f23 (x : Nat) : Nat := Id.run do
  let mut r := x + 23
  for j in [0:6] do r := mix r (j + 23)
  return r

def f24 (x : Nat) : Nat := Id.run do
  let mut r := x + 24
  for j in [0:7] do r := mix r (j + 24)
  return r

def f25 (x : Nat) : Nat := Id.run do
  let mut r := x + 25
  for j in [0:3] do r := mix r (j + 25)
  return r

def f26 (x : Nat) : Nat := Id.run do
  let mut r := x + 26
  for j in [0:4] do r := mix r (j + 26)
  return r

def f27 (x : Nat) : Nat := Id.run do
  let mut r := x + 27
  for j in [0:5] do r := mix r (j + 27)
  return r

def f28 (x : Nat) : Nat := Id.run do
  let mut r := x + 28
  for j in [0:6] do r := mix r (j + 28)
  return r

def f29 (x : Nat) : Nat := Id.run do
  let mut r := x + 29
  for j in [0:7] do r := mix r (j + 29)
  return r

def f30 (x : Nat) : Nat := Id.run do
  let mut r := x + 30
  for j in [0:3] do r := mix r (j + 30)
  return r

def f31 (x : Nat) : Nat := Id.run do
  let mut r := x + 31
  for j in [0:4] do r := mix r (j + 31)
  return r

def f32 (x : Nat) : Nat := Id.run do
  let mut r := x + 32
  for j in [0:5] do r := mix r (j + 32)
  return r

def f33 (x : Nat) : Nat := Id.run do
  let mut r := x + 33
  for j in [0:6] do r := mix r (j + 33)
  return r

def f34 (x : Nat) : Nat := Id.run do
  let mut r := x + 34
  for j in [0:7] do r := mix r (j + 34)
  return r

def f35 (x : Nat) : Nat := Id.run do
  let mut r := x + 35
  for j in [0:3] do r := mix r (j + 35)
  return r

def f36 (x : Nat) : Nat := Id.run do
  let mut r := x + 36
  for j in [0:4] do r := mix r (j + 36)
  return r

def f37 (x : Nat) : Nat := Id.run do
  let mut r := x + 37
  for j in [0:5] do r := mix r (j + 37)
  return r

def f38 (x : Nat) : Nat := Id.run do
  let mut r := x + 38
  for j in [0:6] do r := mix r (j + 38)
  return r

def f39 (x : Nat) : Nat := Id.run do
  let mut r := x + 39
  for j in [0:7] do r := mix r (j + 39)
  return r

def f40 (x : Nat) : Nat := Id.run do
  let mut r := x + 40
  for j in [0:3] do r := mix r (j + 40)
  return r

def f41 (x : Nat) : Nat := Id.run do
  let mut r := x + 41
  for j in [0:4] do r := mix r (j + 41)
  return r

def f42 (x : Nat) : Nat := Id.run do
  let mut r := x + 42
  for j in [0:5] do r := mix r (j + 42)
  return r

def f43 (x : Nat) : Nat := Id.run do
  let mut r := x + 43
  for j in [0:6] do r := mix r (j + 43)
  return r

def f44 (x : Nat) : Nat := Id.run do
  let mut r := x + 44
  for j in [0:7] do r := mix r (j + 44)
  return r

def f45 (x : Nat) : Nat := Id.run do
  let mut r := x + 45
  for j in [0:3] do r := mix r (j + 45)
  return r

def f46 (x : Nat) : Nat := Id.run do
  let mut r := x + 46
  for j in [0:4] do r := mix r (j + 46)
  return r

def f47 (x : Nat) : Nat := Id.run do
  let mut r := x + 47
  for j in [0:5] do r := mix r (j + 47)
  return r

def table : Array (Nat → Nat) := #[f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15
  , f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31
  , f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47]

/-- Calls through closures, so compiling this function does not already find the declarations behind them. -/
def step (i x : Nat) : Nat := mix (table[i]! x) i

def c0 (x : Nat) : Nat := f0 (x + 100)

def c1 (x : Nat) : Nat := f1 (x + 101)

def c2 (x : Nat) : Nat := f2 (x + 102)

def c3 (x : Nat) : Nat := f3 (x + 103)

def c4 (x : Nat) : Nat := f4 (x + 104)

def c5 (x : Nat) : Nat := f5 (x + 105)

def c6 (x : Nat) : Nat := f6 (x + 106)

def c7 (x : Nat) : Nat := f7 (x + 107)

/- Without the memory mapping, which another import of this module occupies, the region is a heap buffer.
This makes it large enough to be returned to the system when it is freed. -/
run_cmd Elab.Command.liftCoreM <| addDecl <| .defnDecl {
  name := `Helper.padding, levelParams := [], type := mkConst ``String
  value := mkStrLit ("".pushn 'x' 1000000), hints := .opaque, safety := .safe }

end Helper
