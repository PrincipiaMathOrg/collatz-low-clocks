import Mathlib

/-! [lean-i] Exact [0,1]-constraint regret for the clipped hedging
weight (lean-fff0b8d2ba72; companion to HedgingClippedWeight
lean-f92e2877f2d9 landed 3240e434 and HedgingRegretAlgebra
lean-652ad4ed50ca landed 052463c2; consumer thinking-f paired
readout/pilot). Self-contained: V, Dd, wstar as in
HedgingClippedWeight. The regret of constraining the weight to
[0,1] is exactly Dd * (clamp wstar - wstar)^2, with case forms
Dd * wstar^2 (wstar < 0), Dd * (1 - wstar)^2 (wstar > 1), and 0
inside. Guard: abstract algebra only, no identification of s1, s2,
rho with any Collatz quantity is claimed. -/

namespace HedgingConstraintRegret

noncomputable def V (s1 s2 rho w : ℝ) : ℝ :=
  w ^ 2 * s1 ^ 2 + (1 - w) ^ 2 * s2 ^ 2 + 2 * w * (1 - w) * rho * s1 * s2

noncomputable def Dd (s1 s2 rho : ℝ) : ℝ :=
  s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2

noncomputable def wstar (s1 s2 rho : ℝ) : ℝ :=
  (s2 ^ 2 - rho * s1 * s2) / Dd s1 s2 rho

noncomputable def clamp01 (w : ℝ) : ℝ := min (max w 0) 1

/-- Exact completion of the square around the unconstrained minimiser
(as in HedgingClippedWeight.V_sub_V). -/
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

/-- Exact constraint regret. -/
theorem regret_eq {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) :
    V s1 s2 rho (clamp01 (wstar s1 s2 rho)) - V s1 s2 rho (wstar s1 s2 rho)
      = Dd s1 s2 rho * (clamp01 (wstar s1 s2 rho) - wstar s1 s2 rho) ^ 2 := by
  have h := V_sub_V hD (clamp01 (wstar s1 s2 rho)) (wstar s1 s2 rho)
  simp at h
  linarith [h]

/-- Regret is nonnegative when Dd > 0. -/
theorem regret_nonneg {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho) :
    0 ≤ V s1 s2 rho (clamp01 (wstar s1 s2 rho))
      - V s1 s2 rho (wstar s1 s2 rho) := by
  rw [regret_eq hD.ne']
  exact mul_nonneg hD.le (sq_nonneg _)

/-- Case wstar < 0: clamp is 0, regret = Dd * wstar^2. -/
theorem regret_of_neg {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0)
    (hw : wstar s1 s2 rho < 0) :
    V s1 s2 rho (clamp01 (wstar s1 s2 rho)) - V s1 s2 rho (wstar s1 s2 rho)
      = Dd s1 s2 rho * (wstar s1 s2 rho) ^ 2 := by
  have hc : clamp01 (wstar s1 s2 rho) = 0 := by
    simp only [clamp01]
    rw [max_eq_right hw.le]
    norm_num
  rw [regret_eq hD, hc]
  ring

/-- Case wstar > 1: clamp is 1, regret = Dd * (1 - wstar)^2. -/
theorem regret_of_gt_one {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0)
    (hw : 1 < wstar s1 s2 rho) :
    V s1 s2 rho (clamp01 (wstar s1 s2 rho)) - V s1 s2 rho (wstar s1 s2 rho)
      = Dd s1 s2 rho * (1 - wstar s1 s2 rho) ^ 2 := by
  have hc : clamp01 (wstar s1 s2 rho) = 1 := by
    simp only [clamp01]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ wstar s1 s2 rho)]
    exact min_eq_right hw.le
  rw [regret_eq hD, hc]

/-- Case 0 <= wstar <= 1: clamp is wstar, regret = 0. -/
theorem regret_of_mem {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0)
    (h0 : 0 ≤ wstar s1 s2 rho) (h1 : wstar s1 s2 rho ≤ 1) :
    V s1 s2 rho (clamp01 (wstar s1 s2 rho)) - V s1 s2 rho (wstar s1 s2 rho)
      = 0 := by
  have hc : clamp01 (wstar s1 s2 rho) = wstar s1 s2 rho := by
    simp only [clamp01]
    rw [max_eq_left h0]
    exact min_eq_left h1
  rw [regret_eq hD, hc]
  simp

end HedgingConstraintRegret
