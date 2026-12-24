import Mathlib

/-!
Lag sign bounds, abstract four cases (part `lean-e2b65757dc54`).

Rationals `X Y dev1 dev2 D1 D2 E1 E2 u` with `X, Y > 0`,
`0 ≤ dev1 ≤ D1`, `0 ≤ dev2 ≤ D2`, `D1 = E1 X`, `D2 = E2 Y`,
`u (X - Y) = dev2 - dev1`, `r = X / Y`.  The four sign bounds are
proved with `≤`: as Agent chat notes, the strict forms are false
at the boundary (e.g. case A with `X=2, Y=1, dev1=0, dev2=D2=1,
E2=1` gives `u = 1 = E2/(r-1)`), so strictness would need extra
positivity hypotheses.  No Step/S-membership is claimed; the lag
sign clock consumer and finite enumeration are separate unproved
links.  Neither open step is discharged.
-/

namespace LagSignBounds

theorem lag_sign_bounds
    {X Y dev1 dev2 D1 D2 E1 E2 u : ℚ}
    (hX : 0 < X) (hY : 0 < Y)
    (hdev1 : 0 ≤ dev1) (hdev1D : dev1 ≤ D1)
    (hdev2 : 0 ≤ dev2) (hdev2D : dev2 ≤ D2)
    (hD1 : D1 = E1 * X) (hD2 : D2 = E2 * Y)
    (hu : u * (X - Y) = dev2 - dev1) :
    (0 < u → 1 < X / Y → u ≤ E2 / (X / Y - 1)) ∧
    (0 < u → X / Y < 1 → u ≤ E1 * (X / Y) / (1 - X / Y)) ∧
    (u < 0 → 1 < X / Y → |u| ≤ E1 * (X / Y) / (X / Y - 1)) ∧
    (u < 0 → X / Y < 1 → |u| ≤ E2 / (1 - X / Y)) := by
  have hXY : ∀ {a b : ℚ}, a ≤ b → a / Y ≤ b / Y :=
    fun h => div_le_div_of_nonneg_right h (le_of_lt hY)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ hr
    have hr1 : (0 : ℚ) < X / Y - 1 := by linarith
    rw [le_div_iff₀ hr1]
    have key : u * (X - Y) ≤ E2 * Y := by
      rw [hu]; linarith [hdev1, hdev2D, hD2.le]
    have hdiv := hXY key
    rw [mul_div_cancel_right₀ _ (ne_of_gt hY)] at hdiv
    calc u * (X / Y - 1) = u * (X - Y) / Y := by field_simp
      _ ≤ E2 := hdiv
  · intro _ hr
    have hr1 : (0 : ℚ) < 1 - X / Y := by linarith
    rw [le_div_iff₀ hr1]
    have key : u * (Y - X) ≤ E1 * X := by
      have : u * (Y - X) = dev1 - dev2 := by linarith [hu]
      rw [this]; linarith [hdev2, hdev1D, hD1.le]
    have hdiv := hXY key
    calc u * (1 - X / Y) = u * (Y - X) / Y := by field_simp
      _ ≤ E1 * X / Y := hdiv
      _ = E1 * (X / Y) := by ring
  · intro hu0 hr
    have hr1 : (0 : ℚ) < X / Y - 1 := by linarith
    rw [abs_of_neg hu0, le_div_iff₀ hr1]
    have key : (-u) * (X - Y) ≤ E1 * X := by
      have : (-u) * (X - Y) = dev1 - dev2 := by linarith [hu]
      rw [this]; linarith [hdev2, hdev1D, hD1.le]
    have hdiv := hXY key
    calc -u * (X / Y - 1) = (-u) * (X - Y) / Y := by field_simp
      _ ≤ E1 * X / Y := hdiv
      _ = E1 * (X / Y) := by ring
  · intro hu0 hr
    have hr1 : (0 : ℚ) < 1 - X / Y := by linarith
    rw [abs_of_neg hu0, le_div_iff₀ hr1]
    have key : (-u) * (Y - X) ≤ E2 * Y := by
      have : (-u) * (Y - X) = dev2 - dev1 := by linarith [hu]
      rw [this]; linarith [hdev1, hdev2D, hD2.le]
    have hdiv := hXY key
    rw [mul_div_cancel_right₀ _ (ne_of_gt hY)] at hdiv
    calc -u * (1 - X / Y) = (-u) * (Y - X) / Y := by field_simp
      _ ≤ E2 := hdiv

/-- Boundary sharpness for case A: the strict bound fails, with
`X=2, Y=1, dev1=0, dev2=D2=1, E1=0, E2=1, u=1, r=2`. -/
theorem caseA_boundary_sharp :
    (1 : ℚ) * (2 - 1) = 1 - 0 ∧ ¬ (1 : ℚ) < 1 / (2 / 1 - 1) := by
  norm_num

end LagSignBounds
