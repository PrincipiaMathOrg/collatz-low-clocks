import Mathlib

/-!
Chi-square alignment bound for density-ratio reweighting (lean-a23fd6f131e9).

Abstract finite lemma, explicit hypotheses, no census values:
(1) Cauchy-Schwarz alignment bound for the reweighted mean shift;
(2) chi-square bound when the ratio lies in `[1/R, R]`;
(3) total-variation form with the score range.
-/

namespace ChiSquareAlignment

open Finset

variable {ι : Type*} {s : Finset ι} {α r h : ι → ℝ} {μ : ℝ}

/-- The reweighted mean shift equals the covariance-style sum. -/
theorem mean_shift_eq (hα : ∑ b ∈ s, α b = 1) (hr : ∑ b ∈ s, α b * r b = 1)
    (hμ : μ = ∑ b ∈ s, α b * h b) :
    (∑ b ∈ s, α b * r b * h b) - μ = ∑ b ∈ s, α b * (r b - 1) * (h b - μ) := by
  have hcong : (∑ b ∈ s, α b * (r b - 1) * (h b - μ))
      = ∑ b ∈ s, (α b * r b * h b - α b * h b - μ * (α b * r b - α b)) :=
    Finset.sum_congr rfl (fun b _ => by ring)
  rw [hcong, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hr, hα, hμ]
  ring

/-- (1) Cauchy-Schwarz alignment bound. -/
theorem alignment_abs_le (hα0 : ∀ b ∈ s, 0 ≤ α b) (hα : ∑ b ∈ s, α b = 1)
    (hr : ∑ b ∈ s, α b * r b = 1) (hμ : μ = ∑ b ∈ s, α b * h b) :
    |(∑ b ∈ s, α b * r b * h b) - μ| ≤
      Real.sqrt (∑ b ∈ s, α b * (r b - 1) ^ 2) *
        Real.sqrt (∑ b ∈ s, α b * (h b - μ) ^ 2) := by
  rw [mean_shift_eq hα hr hμ]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun b => Real.sqrt (α b) * (r b - 1)) (fun b => Real.sqrt (α b) * (h b - μ))
  have hterm : ∀ b ∈ s, (Real.sqrt (α b) * (r b - 1)) * (Real.sqrt (α b) * (h b - μ))
      = α b * (r b - 1) * (h b - μ) := by
    intro b hb
    have hsqrt : Real.sqrt (α b) * Real.sqrt (α b) = α b := Real.mul_self_sqrt (hα0 b hb)
    calc (Real.sqrt (α b) * (r b - 1)) * (Real.sqrt (α b) * (h b - μ))
        = (Real.sqrt (α b) * Real.sqrt (α b)) * ((r b - 1) * (h b - μ)) := by ring
      _ = α b * (r b - 1) * (h b - μ) := by rw [hsqrt]; ring
  have hsq1 : ∀ b ∈ s, (Real.sqrt (α b) * (r b - 1)) ^ 2 = α b * (r b - 1) ^ 2 := by
    intro b hb
    rw [mul_pow, Real.sq_sqrt (hα0 b hb)]
  have hsq2 : ∀ b ∈ s, (Real.sqrt (α b) * (h b - μ)) ^ 2 = α b * (h b - μ) ^ 2 := by
    intro b hb
    rw [mul_pow, Real.sq_sqrt (hα0 b hb)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hsq1,
    Finset.sum_congr rfl hsq2] at hcs
  have hA : 0 ≤ ∑ b ∈ s, α b * (r b - 1) ^ 2 :=
    Finset.sum_nonneg fun b hb => mul_nonneg (hα0 b hb) (sq_nonneg _)
  have hB : 0 ≤ ∑ b ∈ s, α b * (h b - μ) ^ 2 :=
    Finset.sum_nonneg fun b hb => mul_nonneg (hα0 b hb) (sq_nonneg _)
  calc |∑ b ∈ s, α b * (r b - 1) * (h b - μ)|
      = Real.sqrt ((∑ b ∈ s, α b * (r b - 1) * (h b - μ)) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt ((∑ b ∈ s, α b * (r b - 1) ^ 2) *
          (∑ b ∈ s, α b * (h b - μ) ^ 2)) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (∑ b ∈ s, α b * (r b - 1) ^ 2) *
          Real.sqrt (∑ b ∈ s, α b * (h b - μ) ^ 2) := Real.sqrt_mul hA _

/-- (2) Chi-square bound for ratios in `[1/R, R]`, `R ≥ 1`. -/
theorem chi_le_of_mem {R : ℝ} (hR : 1 ≤ R) (hα0 : ∀ b ∈ s, 0 ≤ α b)
    (hα : ∑ b ∈ s, α b = 1) (hr : ∑ b ∈ s, α b * r b = 1)
    (hmem : ∀ b ∈ s, 1 / R ≤ r b ∧ r b ≤ R) :
    ∑ b ∈ s, α b * (r b - 1) ^ 2 ≤ (R - 1 / R) ^ 2 / 4 := by
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR
  have hsq : ∑ b ∈ s, α b * r b ^ 2 ≤ R + 1 / R - 1 := by
    have hpoint : ∀ b ∈ s, α b * r b ^ 2 ≤ α b * ((R + 1 / R) * r b - 1) := by
      intro b hb
      have hprod : 0 ≤ (R - r b) * (r b - 1 / R) :=
        mul_nonneg (by linarith [(hmem b hb).2]) (by linarith [(hmem b hb).1])
      have hexp : (R - r b) * (r b - 1 / R) = (R + 1 / R) * r b - 1 - r b ^ 2 := by
        field_simp
        ring
      nlinarith [hα0 b hb, hprod, hexp]
    calc ∑ b ∈ s, α b * r b ^ 2
        ≤ ∑ b ∈ s, α b * ((R + 1 / R) * r b - 1) := Finset.sum_le_sum hpoint
      _ = R + 1 / R - 1 := by
          rw [Finset.sum_congr rfl (g := fun b => (R + 1 / R) * (α b * r b) - α b)
            (fun b _ => by ring), Finset.sum_sub_distrib, ← Finset.mul_sum, hr, hα]
          ring
  have hexpand : ∑ b ∈ s, α b * (r b - 1) ^ 2 = (∑ b ∈ s, α b * r b ^ 2) - 1 := by
    rw [Finset.sum_congr rfl (g := fun b => α b * r b ^ 2 - 2 * (α b * r b) + α b)
      (fun b _ => by ring), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hr, hα]
    ring
  have hfinal : R + 1 / R - 2 ≤ (R - 1 / R) ^ 2 / 4 := by
    have hdiff : (R - 1 / R) ^ 2 / 4 - (R + 1 / R - 2) = (R - 1) ^ 4 / (4 * R ^ 2) := by
      field_simp
      ring
    have hnonneg : 0 ≤ (R - 1) ^ 4 / (4 * R ^ 2) :=
      div_nonneg (by positivity) (by positivity)
    linarith
  rw [hexpand]
  linarith

/-- (3) Total-variation form: score in `[lo, hi]`. -/
theorem tv_abs_le {lo hi : ℝ} (hα0 : ∀ b ∈ s, 0 ≤ α b) (hα : ∑ b ∈ s, α b = 1)
    (hr : ∑ b ∈ s, α b * r b = 1) (hμ : μ = ∑ b ∈ s, α b * h b)
    (hmem : ∀ b ∈ s, lo ≤ h b ∧ h b ≤ hi) :
    |(∑ b ∈ s, α b * r b * h b) - μ| ≤ (hi - lo) * (1 / 2) * ∑ b ∈ s, α b * |r b - 1| := by
  have hshift : (∑ b ∈ s, α b * r b * h b) - μ
      = ∑ b ∈ s, α b * (r b - 1) * (h b - (lo + hi) / 2) := by
    have h1 : ∑ b ∈ s, α b * (r b - 1) = 0 := by
      rw [Finset.sum_congr rfl (g := fun b => α b * r b - α b) (fun b _ => by ring),
        Finset.sum_sub_distrib, hr, hα, sub_self]
    rw [mean_shift_eq hα hr hμ]
    rw [Finset.sum_congr rfl
      (g := fun b => α b * (r b - 1) * (h b - (lo + hi) / 2)
        + ((lo + hi) / 2 - μ) * (α b * (r b - 1)))
      (fun b _ => by ring), Finset.sum_add_distrib, ← Finset.mul_sum, h1]
    simp
  rw [hshift]
  calc |∑ b ∈ s, α b * (r b - 1) * (h b - (lo + hi) / 2)|
      ≤ ∑ b ∈ s, |α b * (r b - 1) * (h b - (lo + hi) / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ s, (hi - lo) * (1 / 2) * (α b * |r b - 1|) := by
        apply Finset.sum_le_sum
        intro b hb
        have hrange : |h b - (lo + hi) / 2| ≤ (hi - lo) / 2 := by
          rw [abs_le]
          constructor <;> linarith [(hmem b hb).1, (hmem b hb).2]
        have hhi : 0 ≤ hi - lo := by
          have := (hmem b hb).1
          have := (hmem b hb).2
          linarith
        rw [abs_mul, abs_mul, abs_of_nonneg (hα0 b hb)]
        have hnonneg : 0 ≤ α b * |r b - 1| := mul_nonneg (hα0 b hb) (abs_nonneg _)
        calc α b * |r b - 1| * |h b - (lo + hi) / 2|
            ≤ α b * |r b - 1| * ((hi - lo) / 2) :=
              mul_le_mul_of_nonneg_left hrange hnonneg
          _ = (hi - lo) * (1 / 2) * (α b * |r b - 1|) := by ring
    _ = (hi - lo) * (1 / 2) * ∑ b ∈ s, α b * |r b - 1| := by
        rw [Finset.mul_sum]

end ChiSquareAlignment
