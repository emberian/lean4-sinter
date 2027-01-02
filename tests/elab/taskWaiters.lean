/-! Threads blocked in `Task.get`, `IO.wait` and `IO.waitAny` are each woken by the task they wait for. -/

def waiters (n : Nat) : IO Unit := do
  let ps ← (Array.range n).mapM fun _ => IO.Promise.new (α := Nat)
  -- more threads than condition variables, all blocked at once, with two for every task
  let ts ← (ps ++ ps).mapM fun p => IO.asTask (prio := .dedicated) do return (← IO.wait p.result!) + 1
  let anys ← (Array.range 4).mapM fun i => IO.asTask (prio := .dedicated) do
    let l := (ps.extract (i * (n / 4)) ((i + 1) * (n / 4))).toList.map (·.result!)
    if h : l.length > 0 then IO.waitAny l h else return 0
  IO.sleep 20
  for i in [0:n] do
    let j := (i * 37 + 11) % n
    if let some p := ps[j]? then p.resolve j
  for t in ts, i in [0:2 * n] do
    let r ← IO.ofExcept t.get
    unless r == i % n + 1 do throw <| .userError s!"waiter {i}: {r}"
  for t in anys, i in [0:4] do
    let r ← IO.ofExcept t.get
    unless i * (n / 4) ≤ r && r < (i + 1) * (n / 4) do throw <| .userError s!"waitAny {i}: {r}"

-- `i * 37 + 11` visits every index
#eval waiters 100

-- pool tasks that wait for each other
#eval show IO Unit from do
  let mut t : Task Nat := .pure 0
  for i in [0:300] do
    let prev := t
    let next ← IO.asTask do
      if i % 3 == 0 then IO.sleep 1
      return prev.get + 1
    t := next.map fun r => r.toOption.getD 0
  unless t.get == 300 do throw <| .userError s!"chain: {t.get}"
