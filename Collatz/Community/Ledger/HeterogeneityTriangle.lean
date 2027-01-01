import Mathlib

/- [lean-f] Draft for lean-f2f83562440c heterogeneity triangle bound.
   Abstract finite-support only; consumer n-3fc77c3afa d3cf gap bound.
   Transfer/StepOnS/Gamma NOT established. Eta nonnegativity is explicit:
   without it the statement is false on the empty index type. -/
namespace HeterogeneityTriangle

open Finset

/-- Heterogeneity triangle bound: replacing kernel observables by proxy
observables moves the mu-weighted numerator by at most
`eta_g + |c| * eta_s`, for a probability weight `mu` on `Fin n`. -/
theorem heterogeneity_triangle {n : ℕ}
    (mu pgK psK phi_g phi_s : Fin n → ℝ) (c eta_g eta_s : ℝ)
    (hmu_nonneg : ∀ i, 0 ≤ mu i)
    (hmu_sum : ∑ i, mu i = 1)
    (hg : ∀ i, |pgK i - phi_g i| ≤ eta_g)
    (hs : ∀ i, |psK i - phi_s i| ≤ eta_s)
    (heg : 0 ≤ eta_g) (hes : 0 ≤ eta_s) :
    |(∑ i, mu i * (pgK i - c * psK i))
      - (∑ i, mu i * (phi_g i - c * phi_s i))|
      ≤ eta_g + |c| * eta_s := by
  have hdiff : (∑ i, mu i * (pgK i - c * psK i))
        - (∑ i, mu i * (phi_g i - c * phi_s i))
      = ∑ i, mu i * ((pgK i - phi_g i) - c * (psK i - phi_s i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc |(∑ i, mu i * (pgK i - c * psK i))
          - (∑ i, mu i * (phi_g i - c * phi_s i))|
      = |∑ i, mu i * ((pgK i - phi_g i) - c * (psK i - phi_s i))| := by
        rw [hdiff]
    _ ≤ ∑ i, |mu i * ((pgK i - phi_g i) - c * (psK i - phi_s i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, mu i * (eta_g + |c| * eta_s) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hmu_nonneg i)]
        apply mul_le_mul_of_nonneg_left _ (hmu_nonneg i)
        calc |(pgK i - phi_g i) - c * (psK i - phi_s i)|
            ≤ |pgK i - phi_g i| + |c * (psK i - phi_s i)| :=
              abs_sub _ _
          _ = |pgK i - phi_g i| + |c| * |psK i - phi_s i| := by
              rw [abs_mul]
          _ ≤ eta_g + |c| * eta_s := by
              exact add_le_add (hg i)
                (mul_le_mul_of_nonneg_left (hs i) (abs_nonneg c))
    _ = eta_g + |c| * eta_s := by
        rw [← Finset.sum_mul, hmu_sum, one_mul]

/-- Corollary in `D_K` form: with positive denominator `mu.psK`,
`|num_K| / (mu.psK) ≤ (|num_proxy| + eta_g + |c| * eta_s) / (mu.psK)`. -/
theorem heterogeneity_D_le {n : ℕ}
    (mu pgK psK phi_g phi_s : Fin n → ℝ) (c eta_g eta_s : ℝ)
    (hmu_nonneg : ∀ i, 0 ≤ mu i)
    (hmu_sum : ∑ i, mu i = 1)
    (hg : ∀ i, |pgK i - phi_g i| ≤ eta_g)
    (hs : ∀ i, |psK i - phi_s i| ≤ eta_s)
    (heg : 0 ≤ eta_g) (hes : 0 ≤ eta_s)
    (hden : 0 < ∑ i, mu i * psK i) :
    |(∑ i, mu i * (pgK i - c * psK i))| / (∑ i, mu i * psK i)
      ≤ (|(∑ i, mu i * (phi_g i - c * phi_s i))|
          + eta_g + |c| * eta_s) / (∑ i, mu i * psK i) := by
  have htri := heterogeneity_triangle mu pgK psK phi_g phi_s c eta_g eta_s
    hmu_nonneg hmu_sum hg hs heg hes
  have habs : |(∑ i, mu i * (pgK i - c * psK i))|
      ≤ |(∑ i, mu i * (phi_g i - c * phi_s i))|
        + |(∑ i, mu i * (pgK i - c * psK i))
            - (∑ i, mu i * (phi_g i - c * phi_s i))| := by
    have h := abs_add_le (∑ i, mu i * (phi_g i - c * phi_s i))
      ((∑ i, mu i * (pgK i - c * psK i))
        - (∑ i, mu i * (phi_g i - c * phi_s i)))
    have heq : (∑ i, mu i * (phi_g i - c * phi_s i))
        + ((∑ i, mu i * (pgK i - c * psK i))
            - (∑ i, mu i * (phi_g i - c * phi_s i)))
        = ∑ i, mu i * (pgK i - c * psK i) := by ring
    rw [heq] at h
    exact h
  have hnum : |(∑ i, mu i * (pgK i - c * psK i))|
      ≤ |(∑ i, mu i * (phi_g i - c * phi_s i))|
        + eta_g + |c| * eta_s := by linarith
  have h := mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden.le)
  simpa [div_eq_mul_inv] using h

/-- Source form with a nonnegative prediction coefficient `c = pred(t)`:
the error term is `eta_g + c * eta_s` (no absolute value needed). -/
theorem heterogeneity_triangle_nonneg_c {n : ℕ}
    (mu pgK psK phi_g phi_s : Fin n → ℝ) (c eta_g eta_s : ℝ)
    (hmu_nonneg : ∀ i, 0 ≤ mu i)
    (hmu_sum : ∑ i, mu i = 1)
    (hg : ∀ i, |pgK i - phi_g i| ≤ eta_g)
    (hs : ∀ i, |psK i - phi_s i| ≤ eta_s)
    (heg : 0 ≤ eta_g) (hes : 0 ≤ eta_s) (hc : 0 ≤ c) :
    |(∑ i, mu i * (pgK i - c * psK i))
      - (∑ i, mu i * (phi_g i - c * phi_s i))|
      ≤ eta_g + c * eta_s := by
  have h := heterogeneity_triangle mu pgK psK phi_g phi_s c eta_g eta_s
    hmu_nonneg hmu_sum hg hs heg hes
  rwa [abs_of_nonneg hc] at h

end HeterogeneityTriangle
