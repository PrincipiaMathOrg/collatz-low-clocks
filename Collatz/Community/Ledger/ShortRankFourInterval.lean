import Collatz.Ledger.RankChanges
import Collatz.Community.Ledger.SharpRankDifferences

namespace CollatzConjecture.ShortRankFourInterval

open RankLift RankSign RankIntervals

theorem block_strict : (2 : ℚ) ^ 18 * ((4 / 3 : ℚ) ^ 4 - 1) < (3 : ℚ) ^ 13 := by
  norm_num

/-- The four-interval gap follows from the universal short-difference bound.
Only a period above fifteen is needed for the sharp forcing certificate. -/
theorem centered_four_interval_gap {k s width : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1))
    (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hshort : 15 < k + 1)
    (hsep : ModularSeparation k s (width + 15) 17)
    (hsupport : ∀ r, forcing C hcop 0 r ≠ 1 →
      r ∈ translates (predecessor k s) (initialInterval k width) 4)
    (hFmax : ∀ r, forcing C hcop 0 r ≤ 4)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ 4 / ((k + 1 : ℕ) : ℝ) ^ 15 := by
  have hF (r : Fin (k + 1)) : 1 ≤ forcing C hcop 0 r ∧ forcing C hcop 0 r ≤ 4 :=
    ⟨one_le_pow₀ (by norm_num), hFmax r⟩
  have hsharp (r : Fin (k + 1)) :
      |((dyadicDifference ^ 15) (forcing C hcop 0)) r| ≤ (2 : ℤ) ^ 18 := by
    have hAbs (z : Fin (k + 1)) : |forcing C hcop 0 z| ≤ 4 := by
      rw [abs_of_nonneg (by have := (hF z).1; omega)]
      exact (hF z).2
    have hb := SharpRankDifferences.difference_power_abs_le_short
      (m := 15) (A := (4 : ℤ)) (by norm_num) hAbs hshort r
    norm_num at hb ⊢
    exact hb
  have he : (phaseRank k s hcop).symm 0 = 0 := by
    apply (phaseRank k s hcop).injective
    simp [phaseRank_apply, rankAt]
  have hF0 : forcing C hcop 0 0 = 1 := by
    simp [forcing, he, height, C.cumulative_zero, clock_zero]
  have hsup := difference_power_support_of_eq_one
    (show 0 < (4 : ℕ) by decide) (show 0 < (15 : ℕ) by decide) hsupport
  have hHB (r : Fin (k + 1)) :
      |(((dyadicDifference ^ 15) (forcing C hcop 0)) r : ℚ)| ≤ (2 : ℚ) ^ 18 := by
    exact_mod_cast hsharp r
  obtain ⟨hpos, hgap⟩ := RankChanges.gap_of_supported_stencil
    (recurrence_centered C hcop hcenter) hcop hslo hshi
    (show 0 < (4 : ℕ) by decide) hsep hsup hF hF0 (liftedState_positive C hcop 0)
    (show (0 : ℚ) ≤ 2 ^ 18 by positivity) hHB block_strict hw hω
  have hn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsmall : ω - 1 ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    have h := Nat.cast_le_pow_sub_div_sub hw (k + 1)
    rw [hω, show (2 : ℝ) - 1 = 1 by norm_num] at h
    apply (le_div_iff₀ hn).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (sub_pos.mpr hw)).mp h
  norm_num only [Int.cast_ofNat] at hgap
  refine ⟨hpos, hgap.trans ?_⟩
  simpa only [div_pow, one_pow, mul_one_div] using
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hw.le) hsmall 15) (show (0 : ℝ) ≤ 4 by norm_num)

/-- A pointwise logarithmic lower bound is an outside hypothesis.
The strict numerical comparison is separate; no analytic estimate is asserted here. -/
theorem not_supported_of_log_lower_bound {k s width : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1))
    (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hshort : 15 < k + 1)
    (hsep : ModularSeparation k s (width + 15) 17)
    (hFmax : ∀ r, forcing C hcop 0 r ≤ 4)
    {ω logLower : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2)
    (hlog : logLower ≤ |(s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3|)
    (hcompare : 4 / ((k + 1 : ℕ) : ℝ) ^ 15 <
      3 * logLower / ((k + 1 : ℕ) : ℝ)) :
    ¬ ∀ r, forcing C hcop 0 r ≠ 1 →
      r ∈ translates (predecessor k s) (initialInterval k width) 4 := by
  intro hsupport
  obtain ⟨hpos, hup⟩ := centered_four_interval_gap C hcop hslo hshi hcenter hshort
    hsep hsupport hFmax hw hω
  have hlo := RankChanges.spectral_gap_of_log_lower_bound
    (show 0 < k + 1 by omega) hw hω hpos hlog
  exact (not_lt_of_ge (hlo.trans hup)) hcompare

#print axioms centered_four_interval_gap
#print axioms not_supported_of_log_lower_bound

end CollatzConjecture.ShortRankFourInterval
