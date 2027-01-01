import Mathlib

/-! [lean-i] Clipped hedging weight: companion to HedgingRegretAlgebra
(lean-652ad4ed50ca, landed 052463c2). The unconstrained minimiser w* of
the two-arm hedging variance V need not lie in [0,1]; a constrained
weight w ∈ [0,1] (thinking-f paired readout/pilot) is minimised at the
clamp of w*. Abstract algebra only: no identification of s1, s2, rho
with any Collatz quantity is claimed. -/

namespace Collatz.Community.Ledger.HedgingClippedWeight

noncomputable def V (s1 s2 rho w : ℝ) : ℝ :=
  w ^ 2 * s1 ^ 2 + (1 - w) ^ 2 * s2 ^ 2 + 2 * w * (1 - w) * rho * s1 * s2

noncomputable def Dd (s1 s2 rho : ℝ) : ℝ :=
  s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2

noncomputable def wstar (s1 s2 rho : ℝ) : ℝ :=
  (s2 ^ 2 - rho * s1 * s2) / Dd s1 s2 rho

/-- Exact completion of the square around the unconstrained minimiser. -/
theorem V_sub_V {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) (w u : ℝ) :
    V s1 s2 rho w - V s1 s2 rho u
      = Dd s1 s2 rho * ((w - wstar s1 s2 rho) ^ 2
          - (u - wstar s1 s2 rho) ^ 2) := by
  have hDw : Dd s1 s2 rho * wstar s1 s2 rho = s2 ^ 2 - rho * s1 * s2 := by
    simp only [wstar]
    field_simp
  have hDdef : Dd s1 s2 rho = s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2 := rfl
  simp only [V]
  linear_combination (2 * (w - u)) * hDw + ((u - w) * (w + u)) * hDdef

/-- If `w* ≥ 1`, `V` is minimised on `(-∞, 1]` at `w = 1`. -/
theorem V_one_le {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    (hw : 1 ≤ wstar s1 s2 rho) {w : ℝ} (hw1 : w ≤ 1) :
    V s1 s2 rho 1 ≤ V s1 s2 rho w := by
  have h := V_sub_V hD.ne' w 1
  have hfac : (w - wstar s1 s2 rho) ^ 2 - (1 - wstar s1 s2 rho) ^ 2
      = (w - 1) * (w + 1 - 2 * wstar s1 s2 rho) := by ring
  have hnn : 0 ≤ (w - 1) * (w + 1 - 2 * wstar s1 s2 rho) := by
    apply mul_nonneg_of_nonpos_of_nonpos <;> linarith
  have h2 := mul_nonneg hD.le hnn
  rw [hfac] at h
  linarith

/-- If `w* ≤ 0`, `V` is minimised on `[0, ∞)` at `w = 0`. -/
theorem V_zero_le {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    (hw : wstar s1 s2 rho ≤ 0) {w : ℝ} (hw0 : 0 ≤ w) :
    V s1 s2 rho 0 ≤ V s1 s2 rho w := by
  have h := V_sub_V hD.ne' w 0
  have hfac : (w - wstar s1 s2 rho) ^ 2 - (0 - wstar s1 s2 rho) ^ 2
      = w * (w - 2 * wstar s1 s2 rho) := by ring
  have hnn : 0 ≤ w * (w - 2 * wstar s1 s2 rho) :=
    mul_nonneg hw0 (by linarith)
  have h2 := mul_nonneg hD.le hnn
  rw [hfac] at h
  linarith

/-- Interior case: if `w* ∈ [0,1]` it minimises `V` over all of ℝ. -/
theorem V_wstar_le {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho) (w : ℝ) :
    V s1 s2 rho (wstar s1 s2 rho) ≤ V s1 s2 rho w := by
  have h := V_sub_V hD.ne' w (wstar s1 s2 rho)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at h
  have h2 : 0 ≤ Dd s1 s2 rho * (w - wstar s1 s2 rho) ^ 2 :=
    mul_nonneg hD.le (sq_nonneg _)
  linarith

/-- Constrained optimum: the clamp of `w*` to `[0,1]` minimises `V`
over `[0,1]`. -/
theorem V_clamp_le {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    V s1 s2 rho (min 1 (max 0 (wstar s1 s2 rho))) ≤ V s1 s2 rho w := by
  by_cases h : wstar s1 s2 rho ≤ 0
  · have hmax : max 0 (wstar s1 s2 rho) = 0 := max_eq_left h
    rw [hmax]
    simp only [min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    exact V_zero_le hD h hw0
  · by_cases h1 : 1 ≤ wstar s1 s2 rho
    · have hmax : max 0 (wstar s1 s2 rho) = wstar s1 s2 rho :=
        max_eq_right (lt_of_not_ge h).le
      rw [hmax, min_eq_left h1]
      exact V_one_le hD h1 hw1
    · have hmax : max 0 (wstar s1 s2 rho) = wstar s1 s2 rho :=
        max_eq_right (lt_of_not_ge h).le
      rw [hmax, min_eq_right (lt_of_not_ge h1).le]
      exact V_wstar_le hD w

/-- Endpoint values. -/
theorem V_zero (s1 s2 rho : ℝ) : V s1 s2 rho 0 = s2 ^ 2 := by
  simp [V]

theorem V_one (s1 s2 rho : ℝ) : V s1 s2 rho 1 = s1 ^ 2 := by
  simp [V]

end Collatz.Community.Ledger.HedgingClippedWeight
