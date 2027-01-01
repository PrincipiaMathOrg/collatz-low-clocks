import Mathlib

namespace BoundedGapsAbstract

/-- Finite initial segments of a rational sequence are bounded above. -/
theorem exists_bound_initial (h : ℕ → ℚ) (N : ℕ) :
    ∃ H : ℚ, ∀ i < N, h i ≤ H := by
  induction N with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨H, hH⟩ := ih
    refine ⟨max H (h N), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact le_trans (hH i hi) (le_max_left _ _)
    · exact le_max_right _ _

/-- Abstract bounded-gaps corollary.

Exact extra hypothesis needed beyond an eventual finite cost bound:
a threshold property `hT` saying every index whose height exceeds the
threshold `T` (in the mixed-tie application `T = (1 + 8 * B) / 3`, to be
supplied by the interval bound 92 on high intervals) has cost `F i > B`.
Under that hypothesis and `F i ≤ B` eventually, heights are bounded
everywhere: eventually by `T`, and on the finite initial segment by
`exists_bound_initial`. The interval-bound derivation of `hT` from
`MixedTieHighInterval.high_interval_le_92_conditional` is NOT proved
here; it is the named unproved link. -/
theorem bounded_of_eventual_cost_bound
    (F h : ℕ → ℚ) (B T : ℚ)
    (hT : ∀ i, T < h i → B < F i)
    (hB : ∃ N, ∀ i ≥ N, F i ≤ B) :
    ∃ H : ℚ, ∀ i, h i ≤ H := by
  obtain ⟨N, hN⟩ := hB
  obtain ⟨H₀, hH₀⟩ := exists_bound_initial h N
  refine ⟨max H₀ T, fun i => ?_⟩
  by_cases hi : i < N
  · exact le_trans (hH₀ i hi) (le_max_left _ _)
  · have hle : h i ≤ T := by
      by_contra hgt
      push_neg at hgt
      exact absurd (hN i (Nat.le_of_not_lt hi)) (not_le_of_gt (hT i hgt))
    exact le_trans hle (le_max_right _ _)

/-- Gap version: if actual gaps `g i` are controlled by heights,
`g i ≤ h i + C` (in the application from `e i ≤ h i + 3` type bounds),
then bounded heights give bounded gaps. -/
theorem bounded_gaps_of_eventual_cost_bound
    (F h g : ℕ → ℚ) (B T C : ℚ)
    (hT : ∀ i, T < h i → B < F i)
    (hB : ∃ N, ∀ i ≥ N, F i ≤ B)
    (hg : ∀ i, g i ≤ h i + C) :
    ∃ G : ℚ, ∀ i, g i ≤ G := by
  obtain ⟨H, hH⟩ := bounded_of_eventual_cost_bound F h B T hT hB
  exact ⟨H + C, fun i => by linarith [hg i, hH i]⟩

/-- Threshold form with `T = (1 + 8 * B) / 3` spelled out, matching the
paper route in n-1c99f3c9e2. The hypothesis that heights above this
threshold force `F i > B` is exactly what the interval bound 92 must
supply; it is assumed here, not derived. -/
theorem bounded_of_threshold_1_add_8B_div_3
    (F h g : ℕ → ℚ) (B C : ℚ)
    (hT : ∀ i, (1 + 8 * B) / 3 < h i → B < F i)
    (hB : ∃ N, ∀ i ≥ N, F i ≤ B)
    (hg : ∀ i, g i ≤ h i + C) :
    (∃ H : ℚ, ∀ i, h i ≤ H) ∧ ∃ G : ℚ, ∀ i, g i ≤ G :=
  ⟨bounded_of_eventual_cost_bound F h B ((1 + 8 * B) / 3) hT hB,
   bounded_gaps_of_eventual_cost_bound F h g B ((1 + 8 * B) / 3) C hT hB hg⟩

end BoundedGapsAbstract
