import Mathlib

/- Abstract renormalized chi-square contraction identity and bound
   (50b0 law-class invariance, abstract half; no census numbers).
   Identification with any concrete Collatz kernel is NOT proved here. -/
namespace CollatzConjecture.RenormChi2

open Finset

variable {n : ℕ} {Pa : Fin n → Fin n → ℝ} {nu mu : Fin n → ℝ}

/-- Row sums of the (unnormalized) kernel. -/
def sOf (Pa : Fin n → Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, Pa i j

/-- Mean row sum under `nu`. -/
def aOf (nu : Fin n → ℝ) (Pa : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, nu i * sOf Pa i

/-- Renormalized image law of `nu`. -/
noncomputable def nuNext (nu : Fin n → ℝ) (Pa : Fin n → Fin n → ℝ) (j : Fin n) : ℝ :=
  (∑ i, nu i * Pa i j) / aOf nu Pa

/-- Renormalized image law of `mu`. -/
noncomputable def stepLaw (mu : Fin n → ℝ) (Pa : Fin n → Fin n → ℝ) (j : Fin n) : ℝ :=
  (∑ i, mu i * Pa i j) / (∑ i, mu i * sOf Pa i)

/-- Centered kernel `M i j = Pa i j - s_i * nuNext_j`. -/
noncomputable def mMat (nu : Fin n → ℝ) (Pa : Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  Pa i j - sOf Pa i * nuNext nu Pa j

/-- Chi-square divergence (Lean division convention off support). -/
noncomputable def chi2 (mu nu : Fin n → ℝ) : ℝ := ∑ i, (mu i - nu i) ^ 2 / nu i

/-- Transposed weighted operator applied to `x`. -/
noncomputable def opT (nu : Fin n → ℝ) (Pa : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i, (Real.sqrt (nu i) * mMat nu Pa i j /
    Real.sqrt (nuNext nu Pa j)) * x i

/-- Standard deviation of the row sums under `nu`. -/
noncomputable def sdNu (nu : Fin n → ℝ) (Pa : Fin n → Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i, nu i * (sOf Pa i) ^ 2) - (aOf nu Pa) ^ 2)

theorem renorm_chi2_identity_and_bound
    (hPa : ∀ i j, 0 ≤ Pa i j)
    (hnu : ∀ i, 0 ≤ nu i) (hnu1 : ∑ i, nu i = 1)
    (hmu : ∀ i, 0 ≤ mu i) (hmu1 : ∑ i, mu i = 1)
    (hsupp : ∀ i, nu i = 0 → mu i = 0)
    (ha : 0 < aOf nu Pa)
    {B : ℝ}
    (hB : ∀ x : Fin n → ℝ, (∑ i, Real.sqrt (nu i) * x i) = 0 →
      (∑ i, (x i) ^ 2) ≤ 1 →
      Real.sqrt (∑ j, (opT nu Pa x j) ^ 2) ≤ B)
    (hden : 0 < aOf nu Pa -
      Real.sqrt (chi2 mu nu) * sdNu nu Pa) :
    (∀ j, stepLaw mu Pa j - nuNext nu Pa j =
      (∑ i, (mu i - nu i) * mMat nu Pa i j) /
        (aOf nu Pa + ∑ i, (mu i - nu i) * sOf Pa i)) ∧
    Real.sqrt (chi2 (stepLaw mu Pa) (nuNext nu Pa)) ≤
      Real.sqrt (chi2 mu nu) * B /
        (aOf nu Pa - Real.sqrt (chi2 mu nu) * sdNu nu Pa) := by
  classical
  set a := aOf nu Pa with ha_def
  set r := Real.sqrt (chi2 mu nu) with hr_def
  set sd := sdNu nu Pa with hsd_def
  set D := a + ∑ i, (mu i - nu i) * sOf Pa i with hD_def
  -- The whitened displacement.
  set x : Fin n → ℝ := fun i =>
    if nu i = 0 then 0 else (mu i - nu i) / Real.sqrt (nu i) with hx_def
  have hdelta_sum : ∑ i, (mu i - nu i) = 0 := by
    rw [Finset.sum_sub_distrib, hmu1, hnu1, sub_self]
  have hdelta : ∀ i, mu i - nu i = Real.sqrt (nu i) * x i := by
    intro i
    by_cases h : nu i = 0
    · simp [hx_def, h, hsupp i h]
    · simp only [hx_def, if_neg h]
      rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr
        (lt_of_le_of_ne (hnu i) (Ne.symm h)))]
  have hx2 : ∑ i, (x i) ^ 2 = chi2 mu nu := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : nu i = 0
    · simp [hx_def, h, hsupp i h]
    · have hpos : 0 < nu i := lt_of_le_of_ne (hnu i) (Ne.symm h)
      simp only [hx_def, if_neg h]
      rw [div_pow, Real.sq_sqrt hpos.le]
  have hchi2_nonneg : 0 ≤ chi2 mu nu := by
    rw [← hx2]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = chi2 mu nu := Real.sq_sqrt hchi2_nonneg
  have horth : ∑ i, Real.sqrt (nu i) * x i = 0 := by
    have : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Real.sqrt (nu i) * x i = mu i - nu i :=
      fun i _ => (hdelta i).symm
    rw [Finset.sum_congr rfl this, hdelta_sum]
  -- Denominator control via Cauchy-Schwarz.
  set y : Fin n → ℝ := fun i => Real.sqrt (nu i) * (sOf Pa i - a) with hy_def
  have hy2 : ∑ i, (y i) ^ 2 = sd ^ 2 := by
    have hvar : (∑ i, nu i * (sOf Pa i) ^ 2) - a ^ 2 =
        ∑ i, nu i * (sOf Pa i - a) ^ 2 := by
      have hexp : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          nu i * (sOf Pa i - a) ^ 2 =
            nu i * (sOf Pa i) ^ 2 - 2 * a * (nu i * sOf Pa i) +
              a ^ 2 * nu i := by
        intro i _
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hnu1]
      have hsum_a : (∑ i, nu i * sOf Pa i) = a := rfl
      rw [hsum_a]
      ring
    have hnonneg : 0 ≤ (∑ i, nu i * (sOf Pa i) ^ 2) - a ^ 2 := by
      rw [hvar]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (hnu i) (sq_nonneg _)
    have hsd2 : sd ^ 2 = (∑ i, nu i * (sOf Pa i) ^ 2) - a ^ 2 := by
      have h1 : sd = Real.sqrt ((∑ i, nu i * (sOf Pa i) ^ 2) - a ^ 2) :=
        rfl
      rw [h1, Real.sq_sqrt hnonneg]
    rw [hsd2, hvar]
    apply Finset.sum_congr rfl
    intro i _
    show (y i) ^ 2 = nu i * (sOf Pa i - a) ^ 2
    simp only [hy_def, mul_pow, Real.sq_sqrt (hnu i)]
  have hsd_nonneg : 0 ≤ sd := Real.sqrt_nonneg _
  have hds_eq : ∑ i, (mu i - nu i) * sOf Pa i = ∑ i, x i * y i := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        x i * y i = (mu i - nu i) * sOf Pa i - a * (mu i - nu i) := by
      intro i _
      simp only [hy_def]
      have h := hdelta i
      calc x i * (Real.sqrt (nu i) * (sOf Pa i - a))
          = (Real.sqrt (nu i) * x i) * (sOf Pa i - a) := by ring
        _ = (mu i - nu i) * (sOf Pa i - a) := by rw [← h]
        _ = (mu i - nu i) * sOf Pa i - a * (mu i - nu i) := by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hdelta_sum, mul_zero, sub_zero]
  have hcs : (∑ i, x i * y i) ^ 2 ≤
      (∑ i, (x i) ^ 2) * (∑ i, (y i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hds_abs : |∑ i, (mu i - nu i) * sOf Pa i| ≤ r * sd := by
    have hsq : (∑ i, (mu i - nu i) * sOf Pa i) ^ 2 ≤ (r * sd) ^ 2 := by
      rw [hds_eq]
      refine hcs.trans_eq ?_
      rw [hx2, hy2, ← hr2]
      ring
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (mul_nonneg hr_nonneg hsd_nonneg)] at this
  have hD_ge : a - r * sd ≤ D := by
    have h := neg_abs_le (∑ i, (mu i - nu i) * sOf Pa i)
    simp only [hD_def]
    linarith [hds_abs, h]
  have hD_pos : 0 < D := lt_of_lt_of_le hden hD_ge
  -- Operator bound at the whitened displacement.
  have hop : Real.sqrt (∑ j, (opT nu Pa x j) ^ 2) ≤ r * B := by
    by_cases hr0 : r = 0
    · have hx0 : ∀ i, x i = 0 := by
        have hsum : ∑ i, (x i) ^ 2 = 0 := by
          rw [hx2, ← hr2, hr0]
          norm_num
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => sq_nonneg (x i))).mp hsum
        intro i
        have := this i (Finset.mem_univ i)
        exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp this
      have hop0 : ∑ j, (opT nu Pa x j) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp [opT, hx0]
      rw [hop0, hr0]
      simp
    · have hrpos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have horth' : ∑ i, Real.sqrt (nu i) * (x i / r) = 0 := by
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            Real.sqrt (nu i) * (x i / r) =
              (Real.sqrt (nu i) * x i) / r := fun i _ => by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, horth,
          zero_div]
      have hnorm' : ∑ i, (x i / r) ^ 2 ≤ 1 := by
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            (x i / r) ^ 2 = (x i) ^ 2 / r ^ 2 := fun i _ => by
          rw [div_pow]
        have heq : ∑ i, (x i / r) ^ 2 = 1 := by
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hx2, ← hr2,
            div_self (pow_ne_zero 2 hr0)]
        rw [heq]
      have h := hB (fun i => x i / r) horth' hnorm'
      have hop_scale : ∀ j, opT nu Pa (fun i => x i / r) j =
          opT nu Pa x j / r := by
        intro j
        simp only [opT, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hsum_scale : ∑ j, (opT nu Pa (fun i => x i / r) j) ^ 2 =
          (∑ j, (opT nu Pa x j) ^ 2) / r ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [hop_scale j, div_pow]
      rw [hsum_scale, Real.sqrt_div (Finset.sum_nonneg
        fun j _ => sq_nonneg _), Real.sqrt_sq hrpos.le] at h
      have h' := (div_le_iff₀ hrpos).mp h
      rwa [mul_comm] at h'
  -- Exact identity, componentwise.
  have hmu_s : ∑ i, mu i * sOf Pa i = D := by
    simp only [hD_def, ha_def, aOf]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hnu_pa : ∀ j, ∑ i, nu i * Pa i j = a * nuNext nu Pa j := by
    intro j
    simp only [nuNext, ha_def]
    rw [mul_div_cancel₀ _ (ne_of_gt ha)]
  have hident : ∀ j, stepLaw mu Pa j - nuNext nu Pa j =
      (∑ i, (mu i - nu i) * mMat nu Pa i j) / D := by
    intro j
    have hnum : (∑ i, mu i * Pa i j) - nuNext nu Pa j * D =
        ∑ i, (mu i - nu i) * mMat nu Pa i j := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (mu i - nu i) * mMat nu Pa i j =
            mu i * Pa i j - nu i * Pa i j -
              ((mu i - nu i) * sOf Pa i) * nuNext nu Pa j := by
        intro i _
        simp only [mMat]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hnu_pa j]
      simp only [hD_def]
      ring
    rw [eq_div_iff (ne_of_gt hD_pos)]
    simp only [stepLaw, hmu_s]
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hD_pos)]
    exact hnum
  refine ⟨fun j => by rw [hident j], ?_⟩
  -- Chi-square of the image, termwise.
  have hchi2_step : chi2 (stepLaw mu Pa) (nuNext nu Pa) =
      (∑ j, (opT nu Pa x j) ^ 2) / D ^ 2 := by
    rw [chi2, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : nuNext nu Pa j = 0
    · have hop0 : opT nu Pa x j = 0 := by
        simp [opT, hj]
      simp [hj, hop0]
    · have hop_eq : opT nu Pa x j =
          (∑ i, (mu i - nu i) * mMat nu Pa i j) /
            Real.sqrt (nuNext nu Pa j) := by
        rw [opT, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        have h := hdelta i
        rw [div_mul_eq_mul_div]
        congr 1
        calc Real.sqrt (nu i) * mMat nu Pa i j * x i
            = (Real.sqrt (nu i) * x i) * mMat nu Pa i j := by ring
          _ = (mu i - nu i) * mMat nu Pa i j := by rw [← h]
      have hnn_nonneg : 0 ≤ nuNext nu Pa j := by
        apply div_nonneg _ ha.le
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (hnu i) (hPa i j)
      have hDne : D ≠ 0 := ne_of_gt hD_pos
      rw [hident j, hop_eq, div_pow, div_pow,
        Real.sq_sqrt hnn_nonneg]
      field_simp
  have hsqrt_step : Real.sqrt (chi2 (stepLaw mu Pa) (nuNext nu Pa)) =
      Real.sqrt (∑ j, (opT nu Pa x j) ^ 2) / D := by
    rw [hchi2_step, Real.sqrt_div (Finset.sum_nonneg
      fun j _ => sq_nonneg _), Real.sqrt_sq hD_pos.le]
  rw [hsqrt_step, le_div_iff₀ hden, div_mul_eq_mul_div,
    div_le_iff₀ hD_pos]
  have hrB_nonneg : 0 ≤ r * B :=
    le_trans (Real.sqrt_nonneg _) hop
  exact mul_le_mul hop hD_ge hden.le hrB_nonneg

end CollatzConjecture.RenormChi2
