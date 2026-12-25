import Mathlib

namespace CollatzConjecture.SignedGradeShellObstruction

/-- Signed-grade shell obstruction, abstract core of note
n-a3d0df6175: if every nonpositive-grade full-shell static
converter is the owner `O` or its buyer `B` (complete
classification, explicit hypothesis from the 4508-entry and
276512-entry checks), then no third converter exists. -/
theorem no_third_converter
    (Converter : ℕ → Prop) (O B : ℕ)
    (hclass : ∀ c : ℕ, Converter c → c = O ∨ c = B)
    {c : ℕ} (hc : Converter c) (hO : c ≠ O) :
    c = B := by
  rcases hclass c hc with h | h
  · exact absurd h hO
  · exact h

/-- Neither case is strictly cheaper than a unit owner
(explicit hypothesis): a converter's price is at least the
unit-owner price. -/
theorem converter_not_cheaper
    (Converter : ℕ → Prop) (price : ℕ → ℚ) (unit : ℚ)
    (hprice : ∀ c : ℕ, Converter c → unit ≤ price c)
    {c : ℕ} (hc : Converter c) :
    ¬ price c < unit :=
  fun h => absurd h (not_lt.mpr (hprice c hc))

/-- Grade bound arithmetic from the note: nonpositive grade
`g = H - F + e - d - 3 ≤ 0` with `F ≤ H` gives `e ≤ d + 3`. -/
theorem e_le_d_add_three
    {H F e d : ℕ} (hFH : F ≤ H)
    (hg : (H : ℤ) - F + e - d - 3 ≤ 0) :
    e ≤ d + 3 := by
  omega

/-- Finite classification window: `132..156` inclusive has
25 values, matching `j = e - 131` for `e` in that window. -/
theorem window_card : 156 - 132 + 1 = 25 := by norm_num

/-- Slope-cap exclusion arithmetic: for `d ≤ 4`,
`(2/3)^d / 27 ≥ 16/2187` (checked at the endpoint `d = 4`:
`(2/3)^4/27 = 16/2187`), the bound the note compares against
the slope cap `ρ₀ = 2^225/3^149`. -/
theorem slope_endpoint : (2 : ℚ) ^ 4 / 3 ^ 4 / 27 = 16 / 2187 := by
  norm_num

/-- Integrality window: `e ≤ 156` and the active-row conclusion
`C ≡ 18 [MOD 32]` from `C ≡ 82 [MOD 288]` (288 = 9 * 32 and
82 = 2*32 + 18), pure congruence arithmetic. -/
theorem active_row_mod32 {C : ℕ} (h : C % 288 = 82) :
    C % 32 = 18 := by
  omega

end CollatzConjecture.SignedGradeShellObstruction
