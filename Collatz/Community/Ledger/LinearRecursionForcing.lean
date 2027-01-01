import Mathlib

/-!
Linear recursion with a sublinear term and geometric forcing stays
`O(forcing)`: if `A (k+1) ≤ θ * A k + c * (A k) ^ (2/3) + B * r ^ (k+1)`
with `0 ≤ θ < 1 < r`, then `A k ≤ C * r ^ k` for some constant `C`.

This is the closing step of the conditional theorem `(DL) + (CS) ⇒ (RM8)`
in the Principia note `n-9f13712d40` §2, where `A k` is the off-`X0`
average of the eighth-moment ratio.  `(RM8)` feeds `(Shape)`, `(★)`,
`(F_c)` and `theta = 7/8` behind `Row314Ray40ThreeGates.open_steps_iff`.
The upstream links `(DL)`, `(CS)`, `(Shape)`, `(★)`, `(F_c)` and both open
steps `noDivergentOrbit` and `noNontrivialCycle` are not proved here.
-/

namespace LinearRecursionForcing

/-- Young's inequality in the form needed below: for `ε > 0`, `c ≥ 0`
and `x ≥ 0`, `c * x ^ (2/3) ≤ ε * x + 4 * c ^ 3 / (27 * ε ^ 2)`. -/
theorem young_two_thirds {c ε x : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hx : 0 ≤ x) :
    c * x ^ ((2 : ℝ) / 3) ≤ ε * x + 4 * c ^ 3 / (27 * ε ^ 2) := by
  set t : ℝ := x ^ ((1 : ℝ) / 3) with ht
  have ht_nonneg : 0 ≤ t := Real.rpow_nonneg hx _
  have ht_cube : t ^ 3 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have ht_sq : t ^ 2 = x ^ ((2 : ℝ) / 3) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hfact : 0 ≤ ε * (t - 2 * c / (3 * ε)) ^ 2 * (t + c / (3 * ε)) := by
    positivity
  have hexpand : ε * (t - 2 * c / (3 * ε)) ^ 2 * (t + c / (3 * ε))
      = ε * t ^ 3 - c * t ^ 2 + 4 * c ^ 3 / (27 * ε ^ 2) := by
    field_simp
    ring
  rw [← ht_sq, ← ht_cube]
  linarith [hfact, hexpand.le]

/-- Main statement: a nonnegative sequence satisfying
`A (k+1) ≤ θ * A k + c * (A k) ^ (2/3) + B * r ^ (k+1)` with
`0 ≤ θ < 1`, `0 ≤ c`, `0 < B` and `1 < r` is `O(r ^ k)`. -/
theorem exists_bound {A : ℕ → ℝ} {θ c B r : ℝ}
    (hA : ∀ k, 0 ≤ A k) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hc : 0 ≤ c)
    (hB : 0 < B) (hr : 1 < r)
    (hrec : ∀ k, A (k + 1) ≤ θ * A k + c * (A k) ^ ((2 : ℝ) / 3) + B * r ^ (k + 1)) :
    ∃ C, ∀ k, A k ≤ C * r ^ k := by
  -- Choose `ε` so that `θ + ε < r`, then absorb the sublinear term.
  set ε : ℝ := (r - θ) / 2 with hε_def
  have hε : 0 < ε := by
    rw [hε_def]
    linarith
  set K : ℝ := 4 * c ^ 3 / (27 * ε ^ 2) with hK_def
  have hK : 0 ≤ K := by
    rw [hK_def]
    positivity
  -- The one-step bound with the sublinear term absorbed.
  have hstep : ∀ k, A (k + 1) ≤ (θ + ε) * A k + K + B * r ^ (k + 1) := by
    intro k
    have hy := young_two_thirds hc hε (hA k)
    have := hrec k
    linarith
  -- Choose `C` large enough for the induction to close.
  set C : ℝ := A 0 + (K + B * r) / (r - (θ + ε)) + 1 with hC_def
  have hgap : 0 < r - (θ + ε) := by
    rw [hε_def]
    linarith
  have hC0 : A 0 ≤ C := by
    rw [hC_def]
    have : 0 ≤ (K + B * r) / (r - (θ + ε)) := by
      apply div_nonneg _ hgap.le
      positivity
    linarith
  have hCkey : K + B * r ≤ (r - (θ + ε)) * C := by
    rw [hC_def]
    have h1 : (K + B * r) / (r - (θ + ε)) ≤ A 0 + (K + B * r) / (r - (θ + ε)) + 1 := by
      have := hA 0
      linarith
    have h2 := (div_le_iff₀ hgap).mp (le_trans (le_refl _) h1)
    -- `h2 : K + B * r ≤ (A 0 + (K + B * r) / (r - (θ + ε)) + 1) * (r - (θ + ε))`
    linarith [h2]
  refine ⟨C, fun k => ?_⟩
  induction k with
  | zero =>
      simpa using hC0
  | succ k ih =>
      have hrk : (1 : ℝ) ≤ r ^ k := one_le_pow₀ hr.le
      have hC_nonneg : 0 ≤ C := le_trans (hA 0) hC0
      calc A (k + 1) ≤ (θ + ε) * A k + K + B * r ^ (k + 1) := hstep k
        _ ≤ (θ + ε) * (C * r ^ k) + K + B * r ^ (k + 1) := by
            have hθε : 0 ≤ θ + ε := by linarith
            have := mul_le_mul_of_nonneg_left ih hθε
            linarith
        _ ≤ C * r ^ (k + 1) := by
            rw [pow_succ]
            -- It suffices that `K + B * r ^ (k+1) ≤ (r - (θ+ε)) * C * r ^ k`,
            -- which follows from `hCkey` and `r ^ k ≥ 1` after factoring `r ^ k`.
            have hfactor : K + B * (r ^ k * r) ≤ (r - (θ + ε)) * C * r ^ k := by
              have hK' : K ≤ K * r ^ k := by
                nth_rewrite 1 [← mul_one K]
                exact mul_le_mul_of_nonneg_left hrk hK
              have hB' : B * (r ^ k * r) = (B * r) * r ^ k := by ring
              have hmul := mul_le_mul_of_nonneg_right hCkey (by positivity : (0 : ℝ) ≤ r ^ k)
              rw [hB']
              linarith [hK', hmul]
            nlinarith [hfactor, hC_nonneg, hrk, hgap.le,
              mul_nonneg hC_nonneg (sub_nonneg.mpr hrk)]

end LinearRecursionForcing
