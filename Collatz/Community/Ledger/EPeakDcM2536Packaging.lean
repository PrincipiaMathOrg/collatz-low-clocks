import Mathlib

/-!
Abstract packaging for E_peak dc m=25..36. Concrete identification is
a caller hypothesis, not established; finite interval checks enter as
explicit hypotheses. No concrete dc claim.
-/

namespace EPeakDcM2536Packaging

/-- s_cont table for m = 25..36 as an explicit list membership fact. -/
theorem scont_table :
    [74, 77, 80, 82, 85, 88, 91, 93, 96, 99, 101, 104].length = 12 ∧
    (74 : ℕ) < 77 ∧ 77 < 80 ∧ 80 < 82 ∧ 82 < 85 ∧ 85 < 88 ∧
    88 < 91 ∧ 91 < 93 ∧ 93 < 96 ∧ 96 < 99 ∧ 99 < 101 ∧ 101 < 104 := by
  decide

/-- (a) Corner signs from explicit finite-check hypotheses. -/
theorem corner_signs {uBefore uAt eps : ℝ}
    (hbefore : 0 < uBefore) (hat : uAt = -eps) (heps : 0 < eps) :
    0 < uBefore ∧ uAt < 0 := by
  exact ⟨hbefore, by linarith [hat, heps]⟩

/-- (b) Sup packaging: monotonicity/sign-window hypotheses place the
supremum at the stated corners in each s-window. -/
theorem sup_packaging {U : ℝ → ℝ → ℝ} {s sCont : ℕ}
    (hwindow : (sCont - 12 ≤ s ∧ s ≤ sCont - 1) ∨ s = sCont)
    (hbefore : sCont - 12 ≤ s ∧ s ≤ sCont - 1 →
      ∀ G y, U G y ≤ U (1 / 3) (1 / 4))
    (hat : s = sCont → ∀ G y, U G y ≤ U (1 / 3) 0) :
    (∀ G y, U G y ≤ U (1 / 3) (1 / 4)) ∨ (∀ G y, U G y ≤ U (1 / 3) 0) := by
  rcases hwindow with h | h
  · exact Or.inl (hbefore h)
  · exact Or.inr (hat h)

/-- (c) Tail bound shape: `|U_G + C0'| < C0'` with
`C0' = (2/3)^m/8 + 1/(64*3^m)` gives `|U_G| < 2*C0'` and `C0' > 0`. -/
theorem tail_bound {UG : ℝ} {m : ℕ}
    (h : |UG + ((2 / 3 : ℝ) ^ m / 8 + 1 / (64 * 3 ^ m))| <
      (2 / 3 : ℝ) ^ m / 8 + 1 / (64 * 3 ^ m)) :
    0 < (2 / 3 : ℝ) ^ m / 8 + 1 / (64 * 3 ^ m) ∧
    |UG| < 2 * ((2 / 3 : ℝ) ^ m / 8 + 1 / (64 * 3 ^ m)) := by
  have hpos : (0 : ℝ) < (2 / 3 : ℝ) ^ m / 8 + 1 / (64 * 3 ^ m) := by
    positivity
  refine ⟨hpos, ?_⟩
  have h1 : |UG| ≤ |UG + ((2 / 3 : ℝ) ^ m / 8 + 1 / (64 * 3 ^ m))| +
      |(2 / 3 : ℝ) ^ m / 8 + 1 / (64 * 3 ^ m)| := by
    calc |UG| = |(UG + ((2 / 3 : ℝ) ^ m / 8 + 1 / (64 * 3 ^ m))) -
          ((2 / 3 : ℝ) ^ m / 8 + 1 / (64 * 3 ^ m))| := by ring_nf
      _ ≤ _ := abs_sub _ _
  rw [abs_of_pos hpos] at h1
  linarith [h1, h]

/-- m range packaging. -/
theorem m_range {m : ℕ} (hm : 25 ≤ m ∧ m ≤ 36) :
    25 ≤ m ∧ m ≤ 36 ∧ m + 1 ≤ 37 := by
  exact ⟨hm.1, hm.2, by omega⟩

end EPeakDcM2536Packaging
