import Mathlib
import Collatz.Community.Ledger.BulkSlice

/-!
# Ones-slice partition of Bernoulli mass and the pigeonhole slice

Bulk ratio assembly, denominator side: the ones-slices `k = 0..H`
partition the length-`H` Bool words, so their Bernoulli masses sum to
`1` (landed `sum_mu_allWords`), and some slice has mass at least
`1 / (H + 1)`.  In exact form (landed `sum_mu_ones_slice`) some
`k ≤ H` has `1 / (H + 1) ≤ card(slice k) * p^k * (1-p)^(H-k)`.
Which slice the concrete assembly needs, and any binomial lower bound
for its cardinality, remains paper-only.
-/

namespace TiltWeight

/-- Slice masses partition the total Bernoulli mass. -/
theorem sum_slice_mu (p : ℝ) (H : ℕ) :
    (∑ k ∈ Finset.range (H + 1),
      ∑ w ∈ (allWords H).filter (fun w => ones w = k), mu p w) = 1 := by
  have hkey : ∀ w ∈ allWords H, ones w ∈ Finset.range (H + 1) := by
    intro w hw
    rw [Finset.mem_range]
    have hlen : w.length = H := mem_allWords.mp hw
    have := ones_le_length w
    omega
  rw [Finset.sum_fiberwise_of_maps_to hkey (mu p)]
  exact sum_mu_allWords p H

/-- Some ones-slice has Bernoulli mass at least `1 / (H + 1)`. -/
theorem exists_slice_mu_ge (p : ℝ) (H : ℕ) :
    ∃ k ≤ H, 1 / (H + 1 : ℝ) ≤
      ∑ w ∈ (allWords H).filter (fun w => ones w = k), mu p w := by
  by_contra h
  push_neg at h
  have hsum := sum_slice_mu p H
  have hlt : (∑ k ∈ Finset.range (H + 1),
        ∑ w ∈ (allWords H).filter (fun w => ones w = k), mu p w) <
      ∑ _k ∈ Finset.range (H + 1), 1 / (H + 1 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos H)⟩
    · intro k hk
      exact h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hpos : ((H : ℝ) + 1) ≠ 0 := by positivity
  have hcast : ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
  rw [hcast, mul_one_div_cancel hpos] at hlt
  linarith [hsum, hlt]

/-- Exact-card form of the pigeonhole slice. -/
theorem exists_slice_card_mul_pow_ge (p : ℝ) (H : ℕ) :
    ∃ k ≤ H, 1 / (H + 1 : ℝ) ≤
      ((allWords H).filter (fun w => ones w = k)).card *
        (p ^ k * (1 - p) ^ (H - k)) := by
  obtain ⟨k, hk, hge⟩ := exists_slice_mu_ge p H
  refine ⟨k, hk, ?_⟩
  rw [sum_mu_ones_slice p _ ?_] at hge
  · exact hge
  · intro w hw
    obtain ⟨hwH, hwk⟩ := Finset.mem_filter.mp hw
    exact ⟨mem_allWords.mp hwH, hwk⟩

end TiltWeight
