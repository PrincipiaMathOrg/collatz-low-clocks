import Mathlib

/-!
# Averaging step of brief §5 D: a 61% violation forces 1/40 of blocks at 60%

`many_biased`: let `c i ≤ ℓ` be the odd-departure counts of the blocks `i ∈ s` (each of length
`ℓ > 0`). If `61 · |s| · ℓ ≤ 100 · ∑ c i` (at least 61% odd departures overall), then at least
`|s| / 40` blocks have `100 c i ≥ 60 ℓ`: `|s| ≤ 40 · #{i ∈ s : 60 ℓ ≤ 100 c i}`.
-/

namespace CollatzConjecture.AverageBlocks


open Finset

theorem many_biased {ι : Type*} (s : Finset ι) (c : ι → ℕ) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hc : ∀ i ∈ s, c i ≤ ℓ) (hsum : 61 * s.card * ℓ ≤ 100 * ∑ i ∈ s, c i) :
    s.card ≤ 40 * (s.filter fun i => 60 * ℓ ≤ 100 * c i).card := by
  classical
  set big := s.filter fun i => 60 * ℓ ≤ 100 * c i with hbig
  set small := s.filter fun i => ¬ (60 * ℓ ≤ 100 * c i) with hsmall
  have hsplit : ∑ i ∈ s, c i = ∑ i ∈ big, c i + ∑ i ∈ small, c i :=
    (sum_filter_add_sum_filter_not s _ c).symm
  have hcard : big.card + small.card = s.card := by
    have := sum_filter_add_sum_filter_not s (fun i => 60 * ℓ ≤ 100 * c i) (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at this
    exact this
  have hb : ∑ i ∈ big, c i ≤ big.card * ℓ := by
    calc ∑ i ∈ big, c i ≤ ∑ _i ∈ big, ℓ :=
          sum_le_sum fun i hi => hc i (mem_filter.mp hi).1
      _ = big.card * ℓ := by rw [sum_const, smul_eq_mul]
  have hs : 100 * ∑ i ∈ small, c i ≤ small.card * (60 * ℓ) := by
    rw [mul_sum]
    calc ∑ i ∈ small, 100 * c i ≤ ∑ _i ∈ small, 60 * ℓ :=
          sum_le_sum fun i hi => by
            have := (mem_filter.mp hi).2
            omega
      _ = small.card * (60 * ℓ) := by rw [sum_const, smul_eq_mul]
  rw [hsplit] at hsum
  rw [← hcard] at hsum ⊢
  have key : (big.card + small.card) * ℓ ≤ 40 * big.card * ℓ := by nlinarith
  exact Nat.le_of_mul_le_mul_right key hℓ

end CollatzConjecture.AverageBlocks
