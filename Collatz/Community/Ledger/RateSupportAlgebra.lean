import Mathlib.Tactic

/- Part `lean-ce2b8f81622f`: abstract rate/support algebra.

No census data.  The operator `Rop`, the support indicator, the contraction
rate and the `D` operator bound are explicit hypotheses; persistence and the
concrete instantiation are NOT established here.  No full-diagonal
convergence is claimed from the rate alone: only the head split `j < J`.
-/

namespace RateSupportAlgebra

open Finset

/-- Support indicator `1_T`. -/
def ind {ι : Type*} [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun i => if i ∈ T then 1 else 0

/-- (1) `R finf = finf` for `finf = c0 • 1_T`, from `R 1_T = 1_T` and
homogeneity of `Rop` (the row-sum/support content is exactly hypothesis
`hR`; linearity is stated, not assumed silently). -/
theorem R_finf {ι : Type*} [DecidableEq ι] (Rop : (ι → ℝ) → (ι → ℝ)) (T : Finset ι) (c0 : ℝ)
    (hsmul : ∀ (c : ℝ) (x : ι → ℝ), Rop (c • x) = c • Rop x)
    (hR : Rop (ind T) = ind T) :
    Rop (c0 • ind T) = c0 • ind T := by
  rw [hsmul, hR]

/-- Entrywise form of (1). -/
theorem R_finf_apply {ι : Type*} [DecidableEq ι] (Rop : (ι → ℝ) → (ι → ℝ)) (T : Finset ι)
    (c0 : ℝ) (hsmul : ∀ (c : ℝ) (x : ι → ℝ), Rop (c • x) = c • Rop x)
    (hR : Rop (ind T) = ind T) (i : ι) :
    Rop (c0 • ind T) i = c0 * ind T i := by
  rw [R_finf Rop T c0 hsmul hR]
  simp [Pi.smul_apply, smul_eq_mul]

/-- (2) Rate transfer through `D`: if `|x_k - finf| ≤ C * rho^k` (the stated
contraction, scalar pairing) and `|g_k - ginf| ≤ Dop * |x_k - finf|` (the
explicit `|D|_op` bound), then `|g_k - ginf| ≤ Dop * C * rho^k`. -/
theorem g_rate (x g : ℕ → ℝ) (finf ginf Dop C rho : ℝ)
    (hDop : 0 ≤ Dop)
    (hx : ∀ k, |x k - finf| ≤ C * rho ^ k)
    (hg : ∀ k, |g k - ginf| ≤ Dop * |x k - finf|) (k : ℕ) :
    |g k - ginf| ≤ Dop * C * rho ^ k := by
  calc |g k - ginf| ≤ Dop * |x k - finf| := hg k
    _ ≤ Dop * (C * rho ^ k) := mul_le_mul_of_nonneg_left (hx k) hDop
    _ = Dop * C * rho ^ k := by ring

/-- (3) Head-split bound, exact form: for `J ≤ m` and `0 ≤ rho ≤ 1`,
`|∑_{j<J} law_j * (g_{m-1-j} - ginf)|`
`≤ (∑_{j<J} |law_j|) * Dop * C * rho^{m-J}`,
given the rate bound `|g_k - ginf| ≤ Dop * C * rho^k` for all `k` and
`Dop * C ≥ 0`.  The tail `j ≥ J` is deliberately not bounded here. -/
theorem head_split (law g : ℕ → ℝ) (ginf Dop C rho : ℝ) (m J : ℕ)
    (hJ : J ≤ m) (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1)
    (hDC : 0 ≤ Dop * C)
    (hg : ∀ k, |g k - ginf| ≤ Dop * C * rho ^ k) :
    |∑ j ∈ range J, law j * (g (m - 1 - j) - ginf)|
      ≤ (∑ j ∈ range J, |law j|) * Dop * C * rho ^ (m - J) := by
  calc |∑ j ∈ range J, law j * (g (m - 1 - j) - ginf)|
      ≤ ∑ j ∈ range J, |law j * (g (m - 1 - j) - ginf)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range J, |law j| * (Dop * C * rho ^ (m - J)) := by
        apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |g (m - 1 - j) - ginf| ≤ Dop * C * rho ^ (m - 1 - j) := hg _
          _ ≤ Dop * C * rho ^ (m - J) := by
              apply mul_le_mul_of_nonneg_left _ hDC
              apply pow_le_pow_of_le_one hr0 hr1
              omega
    _ = (∑ j ∈ range J, |law j|) * Dop * C * rho ^ (m - J) := by
        rw [← Finset.sum_mul]
        ring

/-- (3') Head split composed with the rate transfer (2): the contraction
hypotheses of `g_rate` directly give the head bound with constant
`|D|_op * C`. -/
theorem head_split_of_contraction (law x g : ℕ → ℝ)
    (finf ginf Dop C rho : ℝ) (m J : ℕ)
    (hJ : J ≤ m) (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1)
    (hDop : 0 ≤ Dop) (hC : 0 ≤ C)
    (hx : ∀ k, |x k - finf| ≤ C * rho ^ k)
    (hg : ∀ k, |g k - ginf| ≤ Dop * |x k - finf|) :
    |∑ j ∈ range J, law j * (g (m - 1 - j) - ginf)|
      ≤ (∑ j ∈ range J, |law j|) * Dop * C * rho ^ (m - J) :=
  head_split law g ginf Dop C rho m J hJ hr0 hr1 (mul_nonneg hDop hC)
    (fun k => g_rate x g finf ginf Dop C rho hDop hx hg k)

end RateSupportAlgebra
