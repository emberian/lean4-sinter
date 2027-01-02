module
meta import all Lean.ConstTrie
meta import Lean.Environment
public meta import Lean.Elab.Command

/-!
Compares the native functions on constant tries (`src/library/const_trie.cpp`) with definitions in
Lean, and checks the grouping of module entries (`src/library/module_entries.cpp`).
-/

open Lean

meta section

abbrev Trees := Array (Nat × ConstTrie Nat)

def first? (es : Array (Nat × Nat)) : Option (Nat × Nat) := es[0]?

/-- `ImportedConsts.collectDupsAux`, which only runs natively. -/
partial def dupsRef (covered : Array UInt64) (key : Name) (cands : Trees)
    (acc : Array (ImportedConsts.Duplicate Nat)) : Array (ImportedConsts.Duplicate Nat) := Id.run do
  unless covered.isEmpty do
    if cands.foldl (fun (c : UInt64) (i, _) => c &&& covered[i]!) 0xFFFFFFFFFFFFFFFF != 0 then return acc
  let entries := cands.filterMap fun (i, t) => t.val?.map (·, i)
  let acc := if entries.size > 1 then acc.push { name := key, entries } else acc
  ImportedConsts.foldChildGroups cands acc (fun acc _ _ => acc)
    fun acc g _ _ => dupsRef covered g[0]!.2.key g acc

mutual
/-- `ImportedConsts.mergeLazy`, expanded everywhere. -/
partial def mergeRef (key : Name) (cands : Trees) : ImportedTree Nat :=
  if cands.size == 1 then .mod cands[0]!.1 cands[0]!.2
  else
    let entries := cands.filterMap fun (i, t) => t.val?.map (·, i)
    .merged key (first? entries) (expandRef cands)

partial def expandRef (cands : Trees) : Array (ImportedTree Nat) :=
  ImportedConsts.foldChildGroups cands #[] (fun cs i c => cs.push (.mod i c))
    fun cs g _ _ => cs.push (mergeRef g[0]!.2.key g)
end

partial def sameTrie (a b : ConstTrie Nat) : Bool :=
  a.key == b.key && a.val? == b.val? && a.children.size == b.children.size &&
    (a.children.zip b.children).all fun (a, b) => sameTrie a b

/--
Whether the trees agree up to the order of children with the same hash, which `foldChildGroups`
leaves to an unstable sort if they are from the same module.
-/
partial def sameTree : ImportedTree Nat → ImportedTree Nat → Bool
  | .mod i s, .mod j t => i == j && sameTrie s t
  | .lazy k e cs, .merged k' e' cs' =>
    let cs := cs.get
    k == k' && e == e' && cs.map (·.key.hash) == cs'.map (·.key.hash) &&
      cs.all fun c => cs'.any fun c' => c.key == c'.key && sameTree c c'
  | _, _ => false

def check (tag : String) (mods : Array (Array Name)) (covered : Array UInt64 := #[]) : IO Unit := do
  let expect (what : String) (b : Bool) : IO Unit := unless b do throw <| .userError s!"{tag}: {what}"
  let trees : Trees := mods.mapIdx fun i ns => (i, .ofArrays ns (ns.mapIdx fun j _ => 1000 * i + j))
  let t := ImportedConsts.mergeModuleTreesLazy trees first?
  -- lookups expand nodes, so they come first
  let mut spec : Std.HashMap Name (Nat × Nat) := {}
  for (i, tree) in trees do
    spec := tree.foldlM (m := Id) (init := spec) fun m n v => m.insertIfNew n (v, i)
  for (n, e) in spec do
    expect s!"entry of {n}" (t.findEntry? n == some e)
    expect s!"value of {n}" (t.find? n == some e.1)
    for n in [n.str "missing", n.num 17, n.num (2^64 + 1), n.num (2^64 + 99), n.getPrefix, n.getPrefix.str "x"] do
      expect s!"lookup of {n}" (t.findEntry? n == spec[n]?)
  expect "tree" (sameTree t.tree (mergeRef .anonymous trees))
  expect "size" (t.size == spec.size)
  let same (a b : Array (ImportedConsts.Duplicate Nat)) :=
    a.size == b.size && a.all fun d => b.any fun d' => d.name == d'.name && d.entries == d'.entries
  expect "duplicates" (same (ImportedConsts.collectDuplicates trees covered)
    (if trees.size < 2 then #[] else dupsRef covered .anonymous trees #[]))
  let count := trees.foldl (init := ({} : Std.HashMap Name Nat)) fun m (_, tree) =>
    tree.foldlM (m := Id) (init := m) fun m n _ => m.insert n (m.getD n 0 + 1)
  if covered.isEmpty then
    expect "duplicate names" ((ImportedConsts.collectDuplicates trees).size ==
      (count.toList.filter (·.2 > 1)).length)

def name (g : StdGen) (width : Nat) : Name × StdGen := Id.run do
  let (depth, g) := randNat g 0 4
  let mut g := g
  let mut n := Name.anonymous
  for _ in [0:depth + 1] do
    let (k, g') := randNat g 0 width
    let (c, g') := randNat g' 0 9
    g := g'
    -- `num p 17` and all `num p k` with `2^64 ≤ k` have the same hash
    n := if c == 0 then n.num (2^64 + k % 3) else if c == 1 then n.num 17
      else if c == 2 then n.num k else n.str s!"n{k}"
  return (n, g)

def modules (seed mods size width : Nat) : Array (Array Name) := Id.run do
  let mut g := mkStdGen seed
  let mut r := #[]
  for _ in [0:mods] do
    let mut ns : Array Name := #[]
    for _ in [0:size] do
      let (n, g') := name g width
      g := g'
      ns := ns.push n
    r := r.push ns
  return r

run_cmd
  check "no modules" #[]
  check "empty module" #[#[]]
  check "one module" #[#[`a, `a.b, `c.d.e]]
  check "collisions" #[#[.num `p 17, .num `p (2^64), .num `p (2^64 + 1)], #[.num `p (2^64 + 1), .num `p 17, `p],
    #[.num `p (2^64 + 2)], #[.str (.num `p (2^64)) "q", .num `p 17]]
  for seed in [0:60] do check s!"small {seed}" (modules seed (seed % 7) 12 4)
  for seed in [0:6] do
    check s!"wide {seed}" (modules seed 5 1500 3000)
    check s!"many {seed}" (modules seed 90 25 12)
    let masks := (Array.range 20).map fun i => (UInt64.ofNat (seed + 1) <<< UInt64.ofNat (i % 3)) &&& 7
    check s!"covered {seed}" (modules seed 20 40 6) masks
  let deep := (List.range 3000).foldl (fun n i => .str n s!"{i % 2}") Name.anonymous
  check "deep" #[#[deep, `x], #[deep.getPrefix, deep]]

/-! Every extension sees exactly the entries that the imported modules have for it. -/

run_cmd
  let env ← getEnv
  let data := env.header.moduleData
  let mut some := 0
  for ext in ← persistentEnvExtensionsRef.get do
    for h : i in *...data.size do
      let got := ext.getModuleEntries env i
      let want := (data[i].entries.filter (·.1 == ext.name)).back?.elim #[] (·.2)
      unless got.size == want.size && (got.zip want).all fun (a, b) => unsafe ptrEq a b do
        throwError "entries of {ext.name} in module {i}"
      some := some + got.size
  unless some > 10000 do throwError "only {some} entries"
