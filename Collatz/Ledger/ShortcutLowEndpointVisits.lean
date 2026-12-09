import Collatz.Ledger.ShortcutPoweredSurvival

/-! # A finite bound on survival-weighted visits to low shortcut endpoints -/

namespace CollatzConjecture

open Finset Function

/-- The number of doublings still allowed below the cutoff, with value zero
above the cutoff. -/
def shortcutLowEndpointDepth (R n : ℕ) : ℕ :=
  Nat.log2 (R / n)

/-- A nonnegative potential that pays for a visit at or below the cutoff
after the next survival factor is applied. -/
noncomputable def shortcutLowEndpointPotential (R n : ℕ) : ℝ :=
  4 * (R : ℝ) - (shortcutLowEndpointDepth R n : ℝ)

private theorem shortcutLowEndpointPotential_nonneg (R n : ℕ) :
    0 ≤ shortcutLowEndpointPotential R n := by
  have h : shortcutLowEndpointDepth R n ≤ R :=
    (Nat.log2_le_self _).trans (Nat.div_le_self _ _)
  have hR : (shortcutLowEndpointDepth R n : ℝ) ≤ R := by exact_mod_cast h
  unfold shortcutLowEndpointPotential
  linarith

private theorem shortcutLowEndpointDepth_eq_zero {R n : ℕ} (h : R < n) :
    shortcutLowEndpointDepth R n = 0 := by
  simp [shortcutLowEndpointDepth, Nat.div_eq_of_lt h]

private theorem shortcutLowEndpointDepth_even (R : ℕ) {n : ℕ} (hn : 0 < n)
    (he : Even n) :
    shortcutLowEndpointDepth R (shortcutStep n) =
      shortcutLowEndpointDepth R n + (if n ≤ R then 1 else 0) := by
  rw [shortcutStep, ite_eq_left he]
  have hmul : n / 2 * 2 = n := by
    rw [Nat.even_iff] at he
    omega
  have hhalf : 0 < n / 2 := by omega
  have hdiv : R / (n / 2) / 2 = R / n := by
    rw [Nat.div_div_eq_div_mul, hmul]
  have htwo : 2 ≤ R / (n / 2) ↔ n ≤ R := by
    rw [Nat.le_div_iff_mul_le hhalf, Nat.mul_comm 2, hmul]
  unfold shortcutLowEndpointDepth
  by_cases h : n ≤ R
  · rw [Nat.log2_def (R / (n / 2)), ite_eq_left (htwo.mpr h), hdiv, ite_eq_left h]
  · rw [Nat.log2_def (R / (n / 2)), ite_eq_right (fun h' => h (htwo.mp h')), ite_eq_right h,
      Nat.div_eq_of_lt (lt_of_not_ge h)]
    decide

private theorem succ_le_two_pow_for_low_endpoint (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ]
    omega

private theorem shortcutLowEndpointDepth_mul_le {R n : ℕ} (hn : 0 < n) (h : n ≤ R) :
    (shortcutLowEndpointDepth R n + 1) * (3 * n + 1) ≤ 4 * R := by
  let d := shortcutLowEndpointDepth R n
  have hquot : 0 < R / n := Nat.div_pos h hn
  have hpow : 2 ^ d ≤ R / n := (Nat.le_log2 hquot.ne').mp le_rfl
  have hcap : 2 ^ d * n ≤ R := (Nat.le_div_iff_mul_le hn).mp hpow
  change (d + 1) * (3 * n + 1) ≤ 4 * R
  calc
    _ ≤ 2 ^ d * (4 * n) := Nat.mul_le_mul (succ_le_two_pow_for_low_endpoint d) (by omega)
    _ = 4 * (2 ^ d * n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 hcap

/-- One shortcut step pays for its low-state indicator from the potential
drop, incorporating the survival factor in the next endpoint's potential. -/
theorem shortcutLowEndpointPotential_step (R : ℕ) {n : ℕ} (hn : 0 < n) :
    (if n ≤ R then (1 : ℝ) else 0) ≤ shortcutLowEndpointPotential R n -
      shortcutSurvival 1 n * shortcutLowEndpointPotential R (shortcutStep n) := by
  by_cases he : Even n
  · have hsurv : shortcutSurvival 1 n = 1 := by
      simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]
    rw [hsurv, one_mul, shortcutLowEndpointPotential, shortcutLowEndpointPotential,
      shortcutLowEndpointDepth_even R hn he, Nat.cast_add]
    split <;> simp
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    have hy : 2 * shortcutStep n = 3 * n + 1 := by
      rw [shortcutStep, ite_eq_right he]
      have hnodd := Nat.odd_iff.mp ho
      omega
    have hyR : 2 * (shortcutStep n : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast hy
    have hsurv := shortcutSurvival_one_eq_odd_image_factor ho
    rw [hyR] at hsurv
    have hprod : 0 ≤ shortcutSurvival 1 n * (shortcutLowEndpointDepth R (shortcutStep n) : ℝ) :=
      mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
    have hbalance : shortcutLowEndpointPotential R n -
        shortcutSurvival 1 n * shortcutLowEndpointPotential R (shortcutStep n) =
        4 * (R : ℝ) / (3 * (n : ℝ) + 1) - (shortcutLowEndpointDepth R n : ℝ) +
          shortcutSurvival 1 n * (shortcutLowEndpointDepth R (shortcutStep n) : ℝ) := by
      unfold shortcutLowEndpointPotential
      rw [hsurv]
      ring
    rw [hbalance]
    by_cases h : n ≤ R
    · rw [ite_eq_left h]
      have hmul := shortcutLowEndpointDepth_mul_le hn h
      have hR : ((shortcutLowEndpointDepth R n : ℝ) + 1) * (3 * (n : ℝ) + 1) ≤
          4 * (R : ℝ) := by exact_mod_cast hmul
      have hquot := (le_div_iff₀ (by positivity : 0 < 3 * (n : ℝ) + 1)).mpr hR
      linarith
    · rw [ite_eq_right h, shortcutLowEndpointDepth_eq_zero (lt_of_not_ge h), Nat.cast_zero, sub_zero]
      exact add_nonneg (by positivity) hprod

/-- The survival weight at time `t` when the shortcut endpoint is at most `R`. -/
noncomputable def shortcutLowEndpointVisitWeight (R t n : ℕ) : ℝ :=
  if shortcutStep^[t] n ≤ R then shortcutSurvival t n else 0

private theorem shortcutLowEndpointVisitWeight_succ (R t n : ℕ) :
    shortcutLowEndpointVisitWeight R (t + 1) n =
      shortcutSurvival 1 n * shortcutLowEndpointVisitWeight R t (shortcutStep n) := by
  unfold shortcutLowEndpointVisitWeight
  rw [iterate_succ_apply, shortcutSurvival_succ_start]
  split <;> simp

/-- The total survival-weighted low occupation of any finite positive
shortcut trajectory is bounded by its initial potential. -/
theorem sum_shortcutLowEndpointVisitWeight_le_potential (R M : ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ t ∈ range M, shortcutLowEndpointVisitWeight R t n) ≤ shortcutLowEndpointPotential R n := by
  induction M generalizing n with
  | zero => simpa using shortcutLowEndpointPotential_nonneg R n
  | succ M ih =>
    have hpos : 0 < shortcutStep n := by
      obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 n
      have h := iterate_collatzStep_pos hn i
      simpa [hi] using h
    have hscaled := mul_le_mul_of_nonneg_left (ih hpos)
      (show 0 ≤ shortcutSurvival 1 n from (Real.exp_pos _).le)
    have hstep := shortcutLowEndpointPotential_step R hn
    rw [sum_range_succ']
    simp_rw [shortcutLowEndpointVisitWeight_succ, ← mul_sum]
    have hzero : shortcutLowEndpointVisitWeight R 0 n =
        if n ≤ R then (1 : ℝ) else 0 := by
      simp [shortcutLowEndpointVisitWeight, shortcutSurvival, shortcutPrefixCorrection]
    rw [hzero]
    linarith

/-- A uniform finite low occupation bound independent of the source and horizon. -/
theorem sum_shortcutLowEndpointVisitWeight_le (R M : ℕ) {n : ℕ} (hn : 0 < n) :
    (∑ t ∈ range M, shortcutLowEndpointVisitWeight R t n) ≤ 4 * (R : ℝ) := by
  exact (sum_shortcutLowEndpointVisitWeight_le_potential R M hn).trans
    (sub_le_self _ (Nat.cast_nonneg _))

/-- The finite reciprocal-endpoint sums can discard low endpoints at cost
at most four times the cutoff times the harmonic mass of the source range. -/
theorem sum_shortcutLowEndpointVisits_le_harmonic (R M : ℕ) :
    (∑ t ∈ range M, ∑ n ∈ Icc 1 (2 ^ t),
      shortcutLowEndpointVisitWeight R t n / (n : ℝ)) ≤
      4 * (R : ℝ) * (∑ n ∈ Icc (1 : ℕ) (2 ^ M), (1 : ℝ) / (n : ℝ)) := by
  calc
    _ ≤ ∑ t ∈ range M, ∑ n ∈ Icc 1 (2 ^ M),
        shortcutLowEndpointVisitWeight R t n / (n : ℝ) := by
      apply sum_le_sum
      intro t ht
      have hpow : (2 : ℕ) ^ t ≤ 2 ^ M :=
        Nat.pow_le_pow_right (by decide) (le_of_lt (mem_range.mp ht))
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hpow⟩
      · intro n _ _
        unfold shortcutLowEndpointVisitWeight shortcutSurvival
        split <;> positivity
    _ = ∑ n ∈ Icc 1 (2 ^ M),
        (∑ t ∈ range M, shortcutLowEndpointVisitWeight R t n) / (n : ℝ) := by
      rw [sum_comm]
      simp only [sum_div]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (sum_shortcutLowEndpointVisitWeight_le R M (mem_Icc.mp hn).1) (Nat.cast_nonneg _)

end CollatzConjecture

#print axioms CollatzConjecture.shortcutLowEndpointPotential_step
#print axioms CollatzConjecture.sum_shortcutLowEndpointVisitWeight_le_potential
#print axioms CollatzConjecture.sum_shortcutLowEndpointVisitWeight_le
#print axioms CollatzConjecture.sum_shortcutLowEndpointVisits_le_harmonic
