import Mathlib

/-!
Finite E consumer transfer and law-range sharpness.

Abstract finite probability laws only: no census constants, no identification,
and no persistence assertion.  The transfer bound is Cauchy--Schwarz applied to
`(q - q0) / sqrt q0` and `sqrt q0 * (v - E0)`.  Dirac laws show that, without
an additional route law, the full finite range of `v` is attainable.
-/

namespace FiniteEConsumerTransfer

open Finset

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Exact finite transfer bound: changing the law from `q0` to `q` moves the
expectation of `v` by at most `sqrt chi2 * sqrt Var`, where `chi2` and `Var`
are taken with respect to `q0`. -/
theorem expectation_sub_le_sqrt_chi2_mul_sqrt_var
    (q0 q v : I → ℝ)
    (hq0 : ∀ i, 0 < q0 i)
    (hsum0 : ∑ i, q0 i = 1)
    (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i = 1) :
    |∑ i, q i * v i - ∑ i, q0 i * v i| ≤
      Real.sqrt (∑ i, (q i - q0 i) ^ 2 / q0 i) *
        Real.sqrt (∑ i, q0 i * (v i - ∑ j, q0 j * v j) ^ 2) := by
  classical
  set E0 : ℝ := ∑ i, q0 i * v i with hE0
  set chi2 : ℝ := ∑ i, (q i - q0 i) ^ 2 / q0 i with hchi2
  set Var : ℝ := ∑ i, q0 i * (v i - E0) ^ 2 with hVar
  have hchi2_nonneg : 0 ≤ chi2 := by
    rw [hchi2]
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (le_of_lt (hq0 i))
  have hVar_nonneg : 0 ≤ Var := by
    rw [hVar]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_of_lt (hq0 i)) (sq_nonneg _)
  have hdiff_sum : ∑ i, (q i - q0 i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, hsum0, sub_self]
  have hidentity :
      ∑ i, q i * v i - E0 =
        ∑ i, ((q i - q0 i) / Real.sqrt (q0 i)) *
          (Real.sqrt (q0 i) * (v i - E0)) := by
    have hterm : ∀ i : I,
        ((q i - q0 i) / Real.sqrt (q0 i)) *
            (Real.sqrt (q0 i) * (v i - E0)) =
          (q i - q0 i) * (v i - E0) := by
      intro i
      have hs : Real.sqrt (q0 i) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (hq0 i)
      field_simp
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    have hexpand :
        ∑ i, (q i - q0 i) * (v i - E0) =
          (∑ i, (q i - q0 i) * v i) - (∑ i, (q i - q0 i)) * E0 := by
      rw [Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexpand, hdiff_sum, zero_mul, sub_zero]
    have hqv : ∑ i, (q i - q0 i) * v i =
        (∑ i, q i * v i) - E0 := by
      rw [hE0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hqv]
  have hcauchy :
      (∑ i, ((q i - q0 i) / Real.sqrt (q0 i)) *
          (Real.sqrt (q0 i) * (v i - E0))) ^ 2 ≤ chi2 * Var := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => (q i - q0 i) / Real.sqrt (q0 i))
      (fun i => Real.sqrt (q0 i) * (v i - E0))
    have ha : ∑ i, ((q i - q0 i) / Real.sqrt (q0 i)) ^ 2 = chi2 := by
      rw [hchi2]
      exact Finset.sum_congr rfl fun i _ => by
        rw [div_pow, Real.sq_sqrt (le_of_lt (hq0 i))]
    have hb : ∑ i, (Real.sqrt (q0 i) * (v i - E0)) ^ 2 = Var := by
      rw [hVar]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (hq0 i))]
    rwa [ha, hb] at h
  have hsq : (∑ i, q i * v i - E0) ^ 2 ≤ chi2 * Var := by
    rwa [hidentity]
  calc
    |∑ i, q i * v i - ∑ i, q0 i * v i|
        = Real.sqrt ((∑ i, q i * v i - E0) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (chi2 * Var) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt chi2 * Real.sqrt Var :=
          Real.sqrt_mul hchi2_nonneg Var
    _ = Real.sqrt (∑ i, (q i - q0 i) ^ 2 / q0 i) *
          Real.sqrt (∑ i, q0 i * (v i - ∑ j, q0 j * v j) ^ 2) := rfl

/-- Range sharpness, upper end: a Dirac law attains `max_i v i`.  Hence no
smaller range bound is available without an additional route law. -/
theorem exists_law_expectation_eq_max (v : I → ℝ) :
    ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
      ∑ i, q i * v i =
        Finset.univ.sup' Finset.univ_nonempty v := by
  classical
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨(Pi.single i (1 : ℝ) : I → ℝ), ?_, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  · simp
  · have hsum : ∑ j, (Pi.single i (1 : ℝ) : I → ℝ) j * v j = v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp
    rw [hsum]
    apply le_antisymm
    · exact Finset.le_sup' v (Finset.mem_univ i)
    · exact Finset.sup'_le Finset.univ_nonempty v fun j _ => hi j (Finset.mem_univ j)

/-- Range sharpness, lower end: a Dirac law attains `min_i v i`. -/
theorem exists_law_expectation_eq_min (v : I → ℝ) :
    ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
      ∑ i, q i * v i =
        Finset.univ.inf' Finset.univ_nonempty v := by
  classical
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  refine ⟨(Pi.single i (1 : ℝ) : I → ℝ), ?_, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  · simp
  · have hsum : ∑ j, (Pi.single i (1 : ℝ) : I → ℝ) j * v j = v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp
    rw [hsum]
    apply le_antisymm
    · exact Finset.le_inf' Finset.univ_nonempty v fun j _ => hi j (Finset.mem_univ j)
    · exact Finset.inf'_le v (Finset.mem_univ i)

end FiniteEConsumerTransfer

#print axioms FiniteEConsumerTransfer.expectation_sub_le_sqrt_chi2_mul_sqrt_var
#print axioms FiniteEConsumerTransfer.exists_law_expectation_eq_max
#print axioms FiniteEConsumerTransfer.exists_law_expectation_eq_min
