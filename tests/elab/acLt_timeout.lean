axiom sumRange (n : Nat) (f : Nat → Nat) : Nat
axiom sumRange_add (m n) (f : Nat → Nat) :
  sumRange (m + n) f = sumRange m f + sumRange n (f <| m + ·)

-- Ordered rewriting compares the nested lambdas below. Without reusing the results for shared pairs
-- of subterms, this takes exponentially many steps and exceeds the heartbeat limit.
/--
error: unsolved goals
k : Nat
a : Fin (1 + k + 1) → Nat
⊢ 0 ≤
    (sumRange 1 fun i => if h : i < 1 + (k + 1) then a ⟨i, ⋯⟩ else 0) +
      ((sumRange k fun x => if h : x + 1 < 1 + (k + 1) then a ⟨x + 1, ⋯⟩ else 0) +
        sumRange 1 fun x => if h : k + x + 1 < 1 + (k + 1) then a ⟨k + x + 1, ⋯⟩ else 0)
-/
#guard_msgs in
example (k : Nat) (a : Fin (1 + k + 1) → Nat) :
    0 ≤ sumRange (1 + k + 1) (fun i =>
        if h : i < 1 + k + 1 then a ⟨i, h⟩ else 0) := by
  simp only [Nat.add_comm, sumRange_add]
