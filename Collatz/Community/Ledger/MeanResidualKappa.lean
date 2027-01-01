import Mathlib

namespace MeanResidualKappa

open Finset Complex

variable {ι : Type*} [Fintype ι]

/-- Abstract finite-sum version: `A` is the mean part, `R` the residual part,
    indexed by frequencies. No ballot asymptotics are assumed. -/
noncomputable def kappa (A R : ι → ℂ) : ℝ := ∑ i, Complex.normSq (A i + R i)
noncomputable def kappaMean (A : ι → ℂ) : ℝ := ∑ i, Complex.normSq (A i)
noncomputable def kappaRes (R : ι → ℂ) : ℝ := ∑ i, Complex.normSq (R i)
noncomputable def kappaCross (A R : ι → ℂ) : ℂ := ∑ i, (starRingEnd ℂ) (A i) * R i

theorem normSq_add_eq (a r : ℂ) :
    Complex.normSq (a + r) =
      Complex.normSq a + Complex.normSq r + 2 * ((starRingEnd ℂ) a * r).re := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Exact decomposition `κ = κ_mean + κ_res + 2 Re κ_cross`. -/
theorem kappa_decomp (A R : ι → ℂ) :
    kappa A R = kappaMean A + kappaRes R + 2 * (kappaCross A R).re := by
  have hre : (kappaCross A R).re =
      ∑ i, ((starRingEnd ℂ) (A i) * R i).re := by
    simp [kappaCross]
  unfold kappa kappaMean kappaRes
  rw [hre, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [normSq_add_eq]

theorem normSq_add_le (a r : ℂ) :
    Complex.normSq (a + r) ≤ 2 * Complex.normSq a + 2 * Complex.normSq r := by
  rw [normSq_add_eq]
  have h : 2 * ((starRingEnd ℂ) a * r).re ≤
      Complex.normSq a + Complex.normSq r := by
    have h1 : ((starRingEnd ℂ) a * r).re ≤ ‖a‖ * ‖r‖ := by
      calc ((starRingEnd ℂ) a * r).re ≤ ‖(starRingEnd ℂ) a * r‖ :=
            Complex.re_le_norm _
        _ = ‖a‖ * ‖r‖ := by simp
    have h2 : 2 * (‖a‖ * ‖r‖) ≤ ‖a‖ ^ 2 + ‖r‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a‖ - ‖r‖)]
    have h3 : Complex.normSq a = ‖a‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
    have h4 : Complex.normSq r = ‖r‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
    linarith
  linarith

/-- Triangle hierarchy bound `κ ≤ 2κ_mean + 2κ_res`. -/
theorem kappa_le (A R : ι → ℂ) :
    kappa A R ≤ 2 * kappaMean A + 2 * kappaRes R := by
  unfold kappa kappaMean kappaRes
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => normSq_add_le (A i) (R i)

/-- Symmetric hierarchy: the mean part is controlled by total plus residual,
    so (with the residual analogue) smallness of total and one part gives
    smallness of the other. -/
theorem kappaMean_le (A R : ι → ℂ) :
    kappaMean A ≤ 2 * kappa A R + 2 * kappaRes R := by
  have h : kappaMean A = kappa (fun i => A i + R i) (fun i => -R i) := by
    unfold kappa kappaMean
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [h]
  have := kappa_le (fun i => A i + R i) (fun i => -R i)
  simp only [kappaMean, kappaRes, Complex.normSq_neg] at this ⊢
  have hk : kappa A R = ∑ i, Complex.normSq (A i + R i) := rfl
  linarith [this]

theorem kappaRes_le (A R : ι → ℂ) :
    kappaRes R ≤ 2 * kappa A R + 2 * kappaMean A := by
  have h : kappaRes R = kappa (fun i => A i + R i) (fun i => -A i) := by
    unfold kappa kappaRes
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  rw [h]
  have := kappa_le (fun i => A i + R i) (fun i => -A i)
  simp only [kappaMean, kappaRes, Complex.normSq_neg] at this ⊢
  have hk : kappa A R = ∑ i, Complex.normSq (A i + R i) := rfl
  linarith [this]

end MeanResidualKappa
