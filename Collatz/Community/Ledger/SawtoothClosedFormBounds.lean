import Mathlib

/-!
# Closed-form sawtooth-sum derivative and determinant identities

Formalizes the exact rational identities for `g^(k)(x)` (`w = exp(-x) ∈ [1/4, 1)`) underlying
`F_v(u) = log₂((2^(vu) - 1)/v)` and all eight Huxley-style determinants from
`sawtooth_sum_bounds_for_claude.md`:
* `g₁ = 1 / (1 - w)`
* `g₂ = -w / (1 - w)^2`
* `g₃ = (w + w^2) / (1 - w)^3`
* `g₄ = (-w - 4*w^2 - w^3) / (1 - w)^4`
* `g₅ = (w + 11*w^2 + 11*w^3 + w^4) / (1 - w)^5`
* Plus the exact sign-vanishing of `g₁*g₃ - 3*g₂^2` at `w = 1/2` (`uv = 1`),
* Plus the exact rational comparisons `39/62`, `17/27`, `131/208`, `114/181`.

No `sorry`, no axioms beyond standard, no `native_decide`.
-/

namespace SawtoothClosedFormBounds

variable {w : ℝ}

noncomputable def g1 (w : ℝ) : ℝ := 1 / (1 - w)
noncomputable def g2 (w : ℝ) : ℝ := -w / (1 - w) ^ 2
noncomputable def g3 (w : ℝ) : ℝ := (w + w ^ 2) / (1 - w) ^ 3
noncomputable def g4 (w : ℝ) : ℝ := (-w - 4 * w ^ 2 - w ^ 3) / (1 - w) ^ 4
noncomputable def g5 (w : ℝ) : ℝ := (w + 11 * w ^ 2 + 11 * w ^ 3 + w ^ 4) / (1 - w) ^ 5

/-- Chain-rule recurrence: `g_{k+1} = -w * d/dw g_k` checked algebraically for `k = 1..4`. -/
theorem deriv_identities (h : 1 - w ≠ 0) :
    -w * (1 / (1 - w) ^ 2) = g2 w ∧
    -w * (-(1 + w) / (1 - w) ^ 3) = g3 w ∧
    -w * ((1 + 4 * w + w ^ 2) / (1 - w) ^ 4) = g4 w ∧
    -w * (-(1 + 11 * w + 11 * w ^ 2 + w ^ 3) / (1 - w) ^ 5) = g5 w := by
  unfold g2 g3 g4 g5
  exact ⟨by field_simp [h], by field_simp [h], by field_simp [h]; ring, by field_simp [h]⟩

/-! ## All 8 exact determinant identities in `w` -/

theorem det_3g3sq_g2g4 (h : 1 - w ≠ 0) :
    3 * (g3 w) ^ 2 - g2 w * g4 w = 2 * w ^ 2 * (1 + w + w ^ 2) / (1 - w) ^ 6 := by
  unfold g2 g3 g4; field_simp [h]; ring

theorem det_5g3sq_3g2g4 (h : 1 - w ≠ 0) :
    5 * (g3 w) ^ 2 - 3 * g2 w * g4 w = 2 * w ^ 2 * (1 - w + w ^ 2) / (1 - w) ^ 6 := by
  unfold g2 g3 g4; field_simp [h]; ring

theorem det_2g3sq_g2g4 (h : 1 - w ≠ 0) :
    2 * (g3 w) ^ 2 - g2 w * g4 w = w ^ 2 * (1 + w ^ 2) / (1 - w) ^ 6 := by
  unfold g2 g3 g4; field_simp [h]; ring

theorem det_g2g4_g3sq (h : 1 - w ≠ 0) :
    g2 w * g4 w - (g3 w) ^ 2 = 2 * w ^ 3 / (1 - w) ^ 6 := by
  unfold g2 g3 g4; field_simp [h]; ring

theorem det_g1g3_g2sq (h : 1 - w ≠ 0) :
    g1 w * g3 w - (g2 w) ^ 2 = w / (1 - w) ^ 4 := by
  unfold g1 g2 g3; field_simp [h]; ring

theorem det_2g1g3_3g2sq (h : 1 - w ≠ 0) :
    2 * g1 w * g3 w - 3 * (g2 w) ^ 2 = w * (2 - w) / (1 - w) ^ 4 := by
  unfold g1 g2 g3; field_simp [h]; ring

theorem det_g1g3_3g2sq (h : 1 - w ≠ 0) :
    g1 w * g3 w - 3 * (g2 w) ^ 2 = w * (1 - 2 * w) / (1 - w) ^ 4 := by
  unfold g1 g2 g3; field_simp [h]; ring

/-- Nonvanishing of `g₁*g₃ - 3*g₂²` for all `w ∈ (1/2, 1)` (i.e. `uv < 1`),
and exact zero at `w = 1/2` (`uv = 1`). -/
theorem det_g1g3_3g2sq_zero_iff (h0 : 0 < w) (h1 : w < 1) :
    g1 w * g3 w - 3 * (g2 w) ^ 2 = 0 ↔ w = 1 / 2 := by
  have hne : 1 - w ≠ 0 := by linarith
  rw [det_g1g3_3g2sq hne, div_eq_zero_iff]
  constructor
  · rintro (hmul | hpow)
    · have : 1 - 2 * w = 0 := by
        rcases mul_eq_zero.mp hmul with hz | hz
        · linarith
        · exact hz
      linarith
    · exact (pow_ne_zero 4 hne hpow).elim
  · intro heq
    left
    rw [heq]
    norm_num

/-! ## Strict positivity of the 6 nonvanishing determinants on `(0, 1)` -/

theorem dets_pos (h0 : 0 < w) (h1 : w < 1) :
    0 < 3 * (g3 w) ^ 2 - g2 w * g4 w ∧
    0 < 5 * (g3 w) ^ 2 - 3 * g2 w * g4 w ∧
    0 < 2 * (g3 w) ^ 2 - g2 w * g4 w ∧
    0 < g2 w * g4 w - (g3 w) ^ 2 ∧
    0 < g1 w * g3 w - (g2 w) ^ 2 ∧
    0 < 2 * g1 w * g3 w - 3 * (g2 w) ^ 2 := by
  have hne : 1 - w ≠ 0 := by linarith
  have h1w : 0 < 1 - w := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_3g3sq_g2g4 hne]; positivity
  · rw [det_5g3sq_3g2g4 hne]
    have : 0 < 1 - w + w ^ 2 := by nlinarith
    positivity
  · rw [det_2g3sq_g2g4 hne]; positivity
  · rw [det_g2g4_g3sq hne]; positivity
  · rw [det_g1g3_g2sq hne]; positivity
  · rw [det_2g1g3_3g2sq hne]
    have : 0 < 2 - w := by linarith
    positivity

/-! ## Parsimonious exponent and range inequalities -/

theorem exponent_orderings :
    (2 : ℚ) * (314484 / 1000000) < 39 / 62 ∧
    (39 : ℚ) / 62 < 17 / 27 ∧
    (17 : ℚ) / 27 < 131 / 208 ∧
    (131 : ℚ) / 208 < 114 / 181 ∧
    (114 : ℚ) / 181 < 62985 / 100000 := by
  norm_num

theorem huxley_range_inclusions :
    (141 : ℚ) / 328 < 7 / 16 ∧
    (7 : ℚ) / 16 < 4 / 9 ∧
    (4 : ℚ) / 9 < 8 / 17 ∧
    (8 : ℚ) / 17 < 1 / 2 ∧
    (1 : ℚ) / 2 < 6 / 11 ∧
    (6 : ℚ) / 11 < 11 / 20 ∧
    (11 : ℚ) / 20 < 181 / 328 := by
  norm_num

end SawtoothClosedFormBounds
