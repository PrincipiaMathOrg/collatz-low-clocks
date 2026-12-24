import Mathlib

/-!
Abstract explicit-hypothesis packaging for E_peak dc m=97..108.
Finite interval checks and concrete identification are caller
hypotheses, not established.
-/

namespace EPeakDcM97108Packaging

/-- s_cont table for m=97..108. -/
def sCont : List ℕ := [269, 272, 275, 278, 280, 283, 286, 288, 291, 294, 297, 299]

theorem sCont_length : sCont.length = 12 := by decide +kernel

theorem sCont_mono : sCont.Pairwise (· < ·) := by decide +kernel

/-- Each s_cont(m) exceeds m+1 for m in 97..108 (index form). -/
theorem sCont_gt : ∀ i ∈ List.range 12, 97 + i + 1 < sCont[i]! := by
  decide +kernel

/-- Sup packaging: derivative-sign hypotheses plus corner bound give
sup ≤ -eps, with eps97 the stated minimum margin. -/
theorem sup_packaging {U eps corner : ℝ}
    (hcorner : corner ≤ -eps) (hU : U ≤ corner) : U ≤ -eps :=
  le_trans hU hcorner

theorem eps97_pos : (0:ℝ) < 122627 / 100000000 := by norm_num

/-- Corner-flip window s_cont-12 .. s_cont-1 is nonempty, width 12. -/
theorem corner_window (s : ℕ) (hs : 12 ≤ s) :
    s - 12 ≤ s - 1 ∧ (s - 1) - (s - 12) = 11 := by omega

/-- Tail/dy stated worst ratios are below 1 (exact decimal bounds). -/
theorem dy_bounds :
    (99983449 : ℚ) / 100000000 < 1 ∧ (77535176 : ℚ) / 100000000 < 1 ∧
    (25502 : ℚ) / 1000000 < 1 := by norm_num

/-- Derivative-sign regime packaging. -/
theorem regime {m s scont : ℕ} (h1 : m + 1 ≤ s) (h2 : scont ≤ s) :
    m + 1 ≤ s ∧ scont ≤ s := ⟨h1, h2⟩

end EPeakDcM97108Packaging
