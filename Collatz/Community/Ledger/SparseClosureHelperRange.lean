import Collatz.Community.Ledger.SparseClosureSoundness

/-!
# Only in-S helpers below `B` matter at the sparse rank (n-8d37252836)

At the sparse rank `V = rank fuel rays K` of `TriplingOneFamilySparseRequests`, and for a
sparse buyer `B` (so `V B = B`), every closure jump `d` with `V d < V B` falls into one of
two cases:
* `d` is itself sparse and `d < B` (an in-S helper);
* or `K·(9d−1) ≤ V B`, so the jump is tiny and its endpoints are already cash-joined
  (`SparseClosureSoundness.tiny_inert`).

So for a sparse buyer, the closure's helper menu reduces to in-S helpers `d < B`.
-/

namespace CollatzConjecture.SparseClosureHelperRange

open TriplingOneFamilySparseRequests SparseClosureSoundness

theorem helper_range {fuel : ℕ → ℕ} {rays : List RequestRay} {K B d : ℕ}
    (hB : sparse fuel rays B = true)
    (lt : rank fuel rays K d < rank fuel rays K B) :
    (sparse fuel rays d = true ∧ d < B) ∨ K * (9 * d - 1) ≤ rank fuel rays K B := by
  rw [rank_at_sparse hB] at lt ⊢
  cases hd : sparse fuel rays d with
  | true => rw [rank_at_sparse hd] at lt; exact Or.inl ⟨rfl, lt⟩
  | false =>
      right
      have e : rank fuel rays K d = 9 * K * d := by simp [rank, hd]
      rw [e] at lt
      have : K * (9 * d - 1) ≤ K * (9 * d) := Nat.mul_le_mul_left K (Nat.sub_le _ _)
      have e2 : K * (9 * d) = 9 * K * d := by ring
      omega

/-- A helper outside `S` or not below `B` contributes only a cash-joined jump. -/
theorem inert_or_inS {fuel : ℕ → ℕ} {rays : List RequestRay} {K B d : ℕ}
    (hB : sparse fuel rays B = true) (pd : 0 < d)
    (lt : rank fuel rays K d < rank fuel rays K B) :
    (sparse fuel rays d = true ∧ d < B) ∨
      Relation.EqvGen (CashEdge (rank fuel rays K) K B) d (9 * d - 1) := by
  rcases helper_range hB lt with h | h
  · exact Or.inl h
  · exact Or.inr (tiny_inert pd h)

end CollatzConjecture.SparseClosureHelperRange
