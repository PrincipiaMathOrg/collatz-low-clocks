import Mathlib

/- All-zero suffix + Lemma B-prime stage 6 (lean-280ba41f576b).
Counting core, abstract only: binary choice strings of length s-1
number 2^(s-1) (cardinality of Fin (s-1) -> Bool), doubling
recurrence 2^s = 2 * 2^(s-1) for s >= 1, and the geometric sum
sum_{i<s} 2^i = 2^s - 1. These are the counting ingredients for a
2^(s-1) family; no bijection with any predecessor family is proved.
NOT established: coin-BFS predecessor characterization, sw = 0 for
all-zero-suffix states, the counting bijection itself, mu/Gamma.
Abstract-conditional only. -/

namespace SuffixBPrimeStage6

theorem card_bool_fun (s : ℕ) :
    Fintype.card (Fin (s - 1) → Bool) = 2 ^ (s - 1) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

theorem two_pow_succ_pred {s : ℕ} (hs : 1 ≤ s) :
    2 ^ s = 2 * 2 ^ (s - 1) := by
  obtain ⟨t, ht⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [ht]
  simp [pow_succ]
  ring

theorem geom_two_sum (s : ℕ) :
    ∑ i ∈ Finset.range s, 2 ^ i = 2 ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hpos : 0 < 2 ^ s := pow_pos (by norm_num) s
    omega

end SuffixBPrimeStage6
