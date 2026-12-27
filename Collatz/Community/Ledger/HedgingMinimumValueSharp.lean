import Mathlib

/-! [lean-i] Exact minimum value of the hedging variance
(companion to HedgingRegretAlgebra, HedgingClippedWeight and
HedgingConstraintRegret; consumer thinking-f paired readout/pilot).
Self-contained: V, Dd, wstar as in those files. Results: two
sum-of-squares forms for Dd, Dd > 0 when |rho| < 1 and
(s1, s2) is not both zero, the exact value
V(wstar) = (1 - rho^2) * s1^2 * s2^2 / Dd, nonnegativity of the
minimum when |rho| <= 1, V(wstar) <= min (s1^2) (s2^2) when
Dd > 0, and uniqueness of the minimiser when Dd > 0.
Guard: abstract algebra only, no identification of s1, s2, rho
with any Collatz quantity is claimed. -/

namespace HedgingMinimumValueSharp

noncomputable def V (s1 s2 rho w : ℝ) : ℝ :=
  w ^ 2 * s1 ^ 2 + (1 - w) ^ 2 * s2 ^ 2 + 2 * w * (1 - w) * rho * s1 * s2

noncomputable def Dd (s1 s2 rho : ℝ) : ℝ :=
  s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2

noncomputable def wstar (s1 s2 rho : ℝ) : ℝ :=
  (s2 ^ 2 - rho * s1 * s2) / Dd s1 s2 rho

/-- Exact completion of the square around wstar. -/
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

/-- First sum-of-squares form for Dd. -/
theorem Dd_eq_sq_add {s1 s2 rho : ℝ} :
    Dd s1 s2 rho = (s1 - rho * s2) ^ 2 + (1 - rho ^ 2) * s2 ^ 2 := by
  simp only [Dd]
  ring

/-- Symmetric sum-of-squares form for Dd. -/
theorem Dd_eq_sq_add' {s1 s2 rho : ℝ} :
    Dd s1 s2 rho = (s2 - rho * s1) ^ 2 + (1 - rho ^ 2) * s1 ^ 2 := by
  simp only [Dd]
  ring

/-- Dd is nonnegative when |rho| <= 1. -/
theorem Dd_nonneg {s1 s2 rho : ℝ} (hrho : |rho| ≤ 1) :
    0 ≤ Dd s1 s2 rho := by
  rw [Dd_eq_sq_add]
  have h : (0 : ℝ) ≤ 1 - rho ^ 2 := by
    have hr := abs_le.mp hrho
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - rho by linarith) (show (0:ℝ) ≤ 1 + rho by linarith)]
  positivity

/-- Dd is strictly positive when |rho| < 1 and (s1, s2) is not
both zero. -/
theorem Dd_pos {s1 s2 rho : ℝ} (hrho : |rho| < 1)
    (hs : s1 ^ 2 + s2 ^ 2 ≠ 0) :
    0 < Dd s1 s2 rho := by
  have h : (0 : ℝ) < 1 - rho ^ 2 := by
    have h1 : rho ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one]
      exact hrho
    linarith
  by_cases hs2 : s2 = 0
  · have hs1 : s1 ≠ 0 := by
      intro h1
      apply hs
      rw [h1, hs2]
      norm_num
    simp only [Dd, hs2]
    have hpos : (0 : ℝ) < s1 ^ 2 := sq_pos_of_ne_zero hs1
    linarith
  · rw [Dd_eq_sq_add]
    have h2 : (0 : ℝ) < (1 - rho ^ 2) * s2 ^ 2 := by
      apply mul_pos h
      positivity
    have h3 : (0 : ℝ) ≤ (s1 - rho * s2) ^ 2 := sq_nonneg _
    linarith

/-- The exact minimum value. -/
theorem V_wstar_eq {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) :
    V s1 s2 rho (wstar s1 s2 rho)
      = (1 - rho ^ 2) * s1 ^ 2 * s2 ^ 2 / Dd s1 s2 rho := by
  have h := V_sub_V hD 0 (wstar s1 s2 rho)
  have hV0 : V s1 s2 rho 0 = s2 ^ 2 := by
    simp only [V]
    ring
  rw [hV0] at h
  have h2 : s2 ^ 2 - V s1 s2 rho (wstar s1 s2 rho)
      = Dd s1 s2 rho * (wstar s1 s2 rho) ^ 2 := by
    rw [h]
    ring
  have h3 : V s1 s2 rho (wstar s1 s2 rho)
      = s2 ^ 2 - Dd s1 s2 rho * (wstar s1 s2 rho) ^ 2 := by linarith
  rw [h3, eq_div_iff hD]
  have hDdef : Dd s1 s2 rho = s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2 := rfl
  simp only [wstar]
  field_simp
  linear_combination s2 ^ 2 * hDdef

/-- The minimum value is nonnegative when |rho| <= 1 and Dd > 0. -/
theorem V_wstar_nonneg {s1 s2 rho : ℝ} (hrho : |rho| ≤ 1)
    (hD : 0 < Dd s1 s2 rho) :
    0 ≤ V s1 s2 rho (wstar s1 s2 rho) := by
  rw [V_wstar_eq hD.ne']
  apply div_nonneg _ hD.le
  have h : (0 : ℝ) ≤ 1 - rho ^ 2 := by
    have hr := abs_le.mp hrho
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - rho by linarith) (show (0:ℝ) ≤ 1 + rho by linarith)]
  positivity

/-- V(w) - V(wstar) is exactly Dd * (w - wstar)^2. -/
theorem V_sub_V_wstar {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) (w : ℝ) :
    V s1 s2 rho w - V s1 s2 rho (wstar s1 s2 rho)
      = Dd s1 s2 rho * (w - wstar s1 s2 rho) ^ 2 := by
  have h := V_sub_V hD w (wstar s1 s2 rho)
  simp at h
  linarith [h]

/-- The minimum value does not exceed either endpoint variance
when Dd > 0. -/
theorem V_wstar_le {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho) :
    V s1 s2 rho (wstar s1 s2 rho) ≤ s1 ^ 2
      ∧ V s1 s2 rho (wstar s1 s2 rho) ≤ s2 ^ 2 := by
  have h0 := V_sub_V_wstar hD.ne' 0
  have h1 := V_sub_V_wstar hD.ne' 1
  have hV0 : V s1 s2 rho 0 = s2 ^ 2 := by
    simp only [V]
    ring
  have hV1 : V s1 s2 rho 1 = s1 ^ 2 := by
    simp only [V]
    ring
  rw [hV0] at h0
  rw [hV1] at h1
  constructor
  · have : (0 : ℝ) ≤ Dd s1 s2 rho * (1 - wstar s1 s2 rho) ^ 2 :=
      mul_nonneg hD.le (sq_nonneg _)
    linarith
  · have : (0 : ℝ) ≤ Dd s1 s2 rho * (0 - wstar s1 s2 rho) ^ 2 :=
      mul_nonneg hD.le (sq_nonneg _)
    linarith

/-- Uniqueness of the minimiser when Dd > 0. -/
theorem eq_wstar_of_V_eq {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    {w : ℝ} (hw : V s1 s2 rho w = V s1 s2 rho (wstar s1 s2 rho)) :
    w = wstar s1 s2 rho := by
  have h := V_sub_V_wstar hD.ne' w
  rw [hw] at h
  simp at h
  rcases h with h | h
  · exact absurd h hD.ne'
  · linarith


/-- Zero minimum iff the numerator vanishes, when Dd > 0. -/
theorem V_wstar_eq_zero_iff {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho) :
    V s1 s2 rho (wstar s1 s2 rho) = 0
      ↔ (1 - rho ^ 2) * s1 ^ 2 * s2 ^ 2 = 0 := by
  rw [V_wstar_eq hD.ne', div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hD.ne'
  · intro h
    exact Or.inl h

/-- Strict improvement over both endpoints when wstar is
interior-excluded from {0, 1} and Dd > 0. -/
theorem V_wstar_lt {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    (h0 : wstar s1 s2 rho ≠ 0) (h1 : wstar s1 s2 rho ≠ 1) :
    V s1 s2 rho (wstar s1 s2 rho) < s1 ^ 2
      ∧ V s1 s2 rho (wstar s1 s2 rho) < s2 ^ 2 := by
  have ha := V_sub_V_wstar hD.ne' 0
  have hb := V_sub_V_wstar hD.ne' 1
  have hV0 : V s1 s2 rho 0 = s2 ^ 2 := by
    simp only [V]
    ring
  have hV1 : V s1 s2 rho 1 = s1 ^ 2 := by
    simp only [V]
    ring
  rw [hV0] at ha
  rw [hV1] at hb
  constructor
  · have hpos : (0 : ℝ) < Dd s1 s2 rho * (1 - wstar s1 s2 rho) ^ 2 := by
      apply mul_pos hD
      apply sq_pos_of_ne_zero
      intro h
      apply h1
      linarith
    linarith
  · have hpos : (0 : ℝ) < Dd s1 s2 rho * (0 - wstar s1 s2 rho) ^ 2 := by
      apply mul_pos hD
      apply sq_pos_of_ne_zero
      intro h
      apply h0
      linarith
    linarith

/-- Positive minimum when |rho| < 1, both scales nonzero, Dd > 0. -/
theorem V_wstar_pos {s1 s2 rho : ℝ} (hrho : |rho| < 1)
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hD : 0 < Dd s1 s2 rho) :
    0 < V s1 s2 rho (wstar s1 s2 rho) := by
  rw [V_wstar_eq hD.ne']
  apply div_pos _ hD
  have h : (0 : ℝ) < 1 - rho ^ 2 := by
    have h1 : rho ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one]
      exact hrho
    linarith
  positivity

#print axioms V_wstar_eq_zero_iff
#print axioms V_wstar_lt
#print axioms V_wstar_pos

end HedgingMinimumValueSharp
