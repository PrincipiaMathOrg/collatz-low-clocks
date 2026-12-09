import Collatz.Ledger.RankChanges
import Collatz.Community.Ledger.SharpRankDifferences
import Collatz.Community.Ledger.RankDifferenceLogBounds

namespace CollatzConjecture.HV10SharpSupport

open RankLift RankSign RankIntervals

/-- The sharp short-stencil bound uses the actual stencil order `m`.
Support of the first difference expands by only `m - 1` ranks. -/
theorem first_difference_gap_of_interval
    {k s width q L m : ℕ} {G F : Fin (k + 1) → ℤ} {A : ℤ}
    (hrec : Recurrence (predecessor k s) (fun r => (2 : ℤ) ^ wrap k s r) G F)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hL : 0 < L) (hm : 0 < m) (hshort : m < k + 1)
    (hsep : ModularSeparation k s (width + (m - 1)) (L + q))
    (hsupport : ∀ r, dyadicDifference F r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L)
    (hF : ∀ r, 1 ≤ F r ∧ F r ≤ A) (hFzero : F 0 = 1) (hG : ∀ r, 0 < G r)
    (hstrict : ((2 : ℚ) ^ (m + 1) * (A : ℚ)) *
      ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) * (ω - 1) ^ m := by
  have hA : 0 ≤ A := by
    have := (hF (0 : Fin (k + 1))).1.trans (hF 0).2
    omega
  have hB : (0 : ℚ) ≤ (2 : ℚ) ^ (m + 1) * (A : ℚ) := by
    have : (0 : ℚ) ≤ (A : ℚ) := by exact_mod_cast hA
    positivity
  refine RankChanges.gap_of_supported_stencil hrec hcop hslo hshi hL hsep
    (RankChanges.support_of_first_difference hm hsupport) hF hFzero hG
    hB ?_ hstrict hw hω
  intro r
  have hbound := SharpRankDifferences.difference_power_abs_le_short (V := F) (m := m) hA
    (fun i => by
      rw [abs_of_nonneg (by have := (hF i).1; omega)]
      exact (hF i).2) hshort r
  exact_mod_cast hbound

/-- Actual centered integral cycle data inherit the sharp first-difference gap.
This theorem has no logarithmic or transcendence input. -/
theorem centered_cycle_first_difference_gap
    {k s width q L m : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hL : 0 < L) (hm : 0 < m) (hshort : m < k + 1)
    (hsep : ModularSeparation k s (width + (m - 1)) (L + q))
    (hsupport : ∀ r, dyadicDifference (forcing C hcop 0) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L)
    {A : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hstrict : ((2 : ℚ) ^ (m + 1) * (A : ℚ)) *
      ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤ (A : ℝ) / ((k + 1 : ℕ) : ℝ) ^ m := by
  have hF (r : Fin (k + 1)) : 1 ≤ forcing C hcop 0 r ∧ forcing C hcop 0 r ≤ A :=
    ⟨one_le_pow₀ (by norm_num), hA r⟩
  have he : (phaseRank k s hcop).symm 0 = 0 := by
    apply (phaseRank k s hcop).injective
    simp [phaseRank_apply, rankAt]
  have hF0 : forcing C hcop 0 0 = 1 := by
    simp [forcing, he, height, C.cumulative_zero, clock_zero]
  obtain ⟨hpos, hgap⟩ := first_difference_gap_of_interval
    (recurrence_centered C hcop hcenter) hcop hslo hshi hL hm hshort hsep
    hsupport hF hF0 (liftedState_positive C hcop 0) hstrict hw hω
  have hn : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hωsmall : ω - 1 ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    have h := Nat.cast_le_pow_sub_div_sub hw (k + 1)
    rw [hω, show (2 : ℝ) - 1 = 1 by norm_num] at h
    apply (le_div_iff₀ hn).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (sub_pos.mpr hw)).mp h
  have hA₀ : (0 : ℝ) ≤ (A : ℝ) := by
    exact_mod_cast (zero_le_one.trans ((hF 0).1.trans (hF 0).2))
  refine ⟨hpos, hgap.trans ?_⟩
  simpa only [div_pow, one_pow, mul_one_div] using
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hw.le) hωsmall m) hA₀

/-- A derived separation certificate and explicit logarithmic lower bound rule out
the proposed support whenever the height budget is small enough.
The logarithmic estimate is retained as a hypothesis. -/
theorem exists_first_difference_outside_of_separation
    {k s width q L m : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hL : 0 < L) (hm : 0 < m) (hshort : m < k + 1)
    (hsep : ModularSeparation k s (width + (m - 1)) (L + q))
    {A : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hstrict : ((2 : ℚ) ^ (m + 1) * (A : ℚ)) *
      ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω c τ : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2)
    (hlower : c / ((k + 1 : ℕ) : ℝ) ^ τ ≤
      (s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3)
    (hbudget : (A : ℝ) * ((k + 1 : ℕ) : ℝ) ^ τ ≤
      3 * c * ((k + 1 : ℕ) : ℝ) ^ (m - 1)) :
    ∃ r, dyadicDifference (forcing C hcop 0) r ≠ 0 ∧
      r ∉ translates (predecessor k s) (initialInterval k width) L := by
  classical
  by_contra hnone
  have hsupp : ∀ r, dyadicDifference (forcing C hcop 0) r ≠ 0 →
      r ∈ translates (predecessor k s) (initialInterval k width) L := by
    intro r hr
    by_contra hout
    exact hnone ⟨r, hr, hout⟩
  obtain ⟨hgap, hupper⟩ := centered_cycle_first_difference_gap C hcop hslo hshi
    hcenter hL hm hshort hsep hsupp hA hstrict hw hω
  have horder : m - 1 + 1 = m := by omega
  have hupper' : ω ^ s - 3 ≤ (A : ℝ) /
      ((k + 1 : ℕ) : ℝ) ^ (m - 1 + 1) := by
    simpa only [horder] using hupper
  have hb := RankDifferenceSupport.gap_height_budget_of_log_bound
    (by omega : 0 < k + 1) hw hω hgap hupper' hlower
  exact (not_lt_of_ge hbudget) hb

/-- Explicit finite logarithmic margins may be used to derive, rather than assume,
the separation certificate. No numerical margin is asserted by this adapter. -/
theorem exists_first_difference_outside_of_log_bounds
    {k s width q L m : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1)) (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hL : 0 < L) (hm : 0 < m) (hshort : m < k + 1)
    {A : ℤ} (hA : ∀ r, forcing C hcop 0 r ≤ A)
    (hstrict : ((2 : ℚ) ^ (m + 1) * (A : ℚ)) *
      ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ q)
    {ω c τ : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2)
    (lower : ℕ → ℝ)
    (hform : ∀ d : ℕ, 0 < d → d < L + q → ∀ b : ℕ,
      lower d ≤ |(b : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3|)
    (hmargin : ∀ d : ℕ, 0 < d → d < L + q →
      ((width + (m - 1) : ℕ) : ℝ) * Real.log 2 +
        (d : ℝ) * |(s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3| <
      ((k + 1 : ℕ) : ℝ) * lower d)
    (hlower : c / ((k + 1 : ℕ) : ℝ) ^ τ ≤
      (s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3)
    (hbudget : (A : ℝ) * ((k + 1 : ℕ) : ℝ) ^ τ ≤
      3 * c * ((k + 1 : ℕ) : ℝ) ^ (m - 1)) :
    ∃ r, dyadicDifference (forcing C hcop 0) r ≠ 0 ∧
      r ∉ translates (predecessor k s) (initialInterval k width) L := by
  have hsep := RankDifferenceSupport.modularSeparation_of_log_bounds lower hform hmargin
  exact exists_first_difference_outside_of_separation C hcop hslo hshi hcenter
    hL hm hshort hsep hA hstrict hw hω hlower hbudget

#print axioms first_difference_gap_of_interval
#print axioms centered_cycle_first_difference_gap
#print axioms exists_first_difference_outside_of_separation
#print axioms exists_first_difference_outside_of_log_bounds

end CollatzConjecture.HV10SharpSupport
