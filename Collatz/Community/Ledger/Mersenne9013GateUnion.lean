import Mathlib
import Collatz.Community.Ledger.Mersenne9013GateCount

/-!
# Union bound over a finite family of deep gates on the 9013 cylinder (n-c0bca94b4a)

For any finite family `W` of fixed gates `2^(u i) X ≡ q i mod 3^(j i)` with
`14 ≤ j i ≤ 14 + m`, the number of parameters `t < 3^m` (where `X t = 2^(1238169+3188646t+1)`)
meeting at least one gate is at most `∑ i ∈ W, 3^(14+m-j i)`.  No independence between gates
is used.  This is the exact finite-precision form of the note's union bound; which gates
occur (word semantics, root bounds, frontier `F`) is not formalized here.
-/

namespace CollatzConjecture.Mersenne9013GateUnion

open Mersenne9013Transfer Mersenne9013GateCount Finset

theorem count_gate_le (m u q j : ℕ) (hj1 : 14 ≤ j) (hj2 : j ≤ 14 + m) :
    ((range (3 ^ m)).filter (fun t => (2 ^ u * X t) % 3 ^ j = q % 3 ^ j)).card ≤
      3 ^ (14 + m - j) := by
  rcases count_gate m u q j hj1 hj2 with h | h
  · rw [h]; exact Nat.zero_le _
  · exact h.le

theorem count_gates_union {ι : Type*} (m : ℕ) (W : Finset ι) (u q j : ι → ℕ)
    (hj1 : ∀ i ∈ W, 14 ≤ j i) (hj2 : ∀ i ∈ W, j i ≤ 14 + m) :
    ((range (3 ^ m)).filter
        (fun t => ∃ i ∈ W, (2 ^ u i * X t) % 3 ^ j i = q i % 3 ^ j i)).card ≤
      ∑ i ∈ W, 3 ^ (14 + m - j i) := by
  calc _ ≤ (W.biUnion (fun i => (range (3 ^ m)).filter
            (fun t => (2 ^ u i * X t) % 3 ^ j i = q i % 3 ^ j i))).card := by
        apply card_le_card
        intro t ht
        simp only [mem_filter, mem_range] at ht
        obtain ⟨htm, i, hi, h⟩ := ht
        simp only [mem_biUnion, mem_filter, mem_range]
        exact ⟨i, hi, htm, h⟩
    _ ≤ ∑ i ∈ W, ((range (3 ^ m)).filter
            (fun t => (2 ^ u i * X t) % 3 ^ j i = q i % 3 ^ j i)).card := card_biUnion_le
    _ ≤ ∑ i ∈ W, 3 ^ (14 + m - j i) :=
        sum_le_sum (fun i hi => count_gate_le m (u i) (q i) (j i) (hj1 i hi) (hj2 i hi))

end CollatzConjecture.Mersenne9013GateUnion
