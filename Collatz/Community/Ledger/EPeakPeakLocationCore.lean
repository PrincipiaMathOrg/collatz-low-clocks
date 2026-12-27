import Mathlib.Tactic

-- E_peak i=1,2,3 peak-location abstract algebra core.
-- Concrete ACDE/DEAC/EACD gap-line identification, theta formula
-- instantiation and Gamma/Q(B) remain explicit/unproved.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.EPeakPeakLocationCore

/-- A gap line through `(cm, E)` with slope `a`. -/
noncomputable def line (E a cm c : ℝ) : ℝ := E + a * (c - cm)

theorem line_at (E a cm : ℝ) : line E a cm cm = E := by simp [line]

/-- Two lines with slopes `a1 < 0 < a2` through `(cm, E)`:
    their maximum is at least `E` everywhere, with equality at `cm`. -/
theorem max_line_ge {E a1 a2 cm c : ℝ} (h1 : a1 < 0) (h2 : 0 < a2) :
    E ≤ max (line E a1 cm c) (line E a2 cm c) := by
  by_cases h : c ≤ cm
  · apply le_max_of_le_left
    unfold line
    have hpos : 0 ≤ a1 * (c - cm) := by
      apply mul_nonneg_of_nonpos_of_nonpos (le_of_lt h1)
      linarith
    linarith
  · apply le_max_of_le_right
    unfold line
    have hpos : 0 ≤ a2 * (c - cm) := by
      apply mul_nonneg (le_of_lt h2); linarith
    linarith

theorem max_line_at (E a1 a2 cm : ℝ) :
    max (line E a1 cm cm) (line E a2 cm cm) = E := by simp [line]

/-- Any family of lines through `(cm, E)` whose slopes include a
    negative and a positive one has pointwise supremum at least `E`
    (stated for a finite list containing both). -/
theorem exists_line_ge {E cm c : ℝ} {a1 a2 : ℝ} (h1 : a1 < 0) (h2 : 0 < a2) :
    E ≤ line E a1 cm c ∨ E ≤ line E a2 cm c := by
  by_cases h : c ≤ cm
  · left
    unfold line
    have hpos : 0 ≤ a1 * (c - cm) :=
      mul_nonneg_of_nonpos_of_nonpos (le_of_lt h1) (by linarith)
    linarith
  · right
    unfold line
    have hpos : 0 ≤ a2 * (c - cm) := by
      apply mul_nonneg (le_of_lt h2); linarith
    linarith

/-- Intersection abscissa of lines `y = p + a1 * c` and `y = q + a2 * c`. -/
noncomputable def intersect (p q a1 a2 : ℝ) : ℝ := (p - q) / (a2 - a1)

theorem intersect_eq {p q a1 a2 : ℝ} (h : a1 ≠ a2) :
    p + a1 * intersect p q a1 a2 = q + a2 * intersect p q a1 a2 := by
  unfold intersect
  field_simp
  ring

theorem intersect_pos {p q a1 a2 : ℝ} (h1 : a1 < 0) (h2 : 0 < a2)
    (hpq : q < p) : 0 < intersect p q a1 a2 := by
  unfold intersect
  apply div_pos <;> linarith

/-- Peak index selection: `m = 3` if `t ≥ 1`, else `m = 4`. -/
def peakIndex (t : ℕ) : ℕ := if 1 ≤ t then 3 else 4

theorem peakIndex_of_pos {t : ℕ} (h : 1 ≤ t) : peakIndex t = 3 := by
  simp [peakIndex, h]

theorem peakIndex_zero : peakIndex 0 = 4 := by simp [peakIndex]

theorem peakIndex_mem (t : ℕ) : peakIndex t = 3 ∨ peakIndex t = 4 := by
  unfold peakIndex
  split <;> simp_all

/-- Alpha scaling `alpha = beta * 2^(1 - m + i)` in integer-exponent form:
    for `i ∈ {1,2,3}` and `m ∈ {3,4}`, `2 * alpha` / `4 * alpha`
    relations as exact rational multipliers. -/
theorem alpha_multiplier (beta : ℝ) (i m : ℤ) :
    beta * (2 : ℝ) ^ (1 - m + i) = beta * (2 : ℝ) ^ (1 + i) / (2 : ℝ) ^ m := by
  have h : (1 - m + i : ℤ) = (1 + i) - m := by ring
  rw [h, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem i_mem {i : ℕ} (h : i = 1 ∨ i = 2 ∨ i = 3) : 1 ≤ i ∧ i ≤ 3 := by
  rcases h with rfl | rfl | rfl <;> norm_num

/-- `j = s + 2 - i ≥ 6` when `s ≥ 16` and `i ≤ 3` (integer form). -/
theorem j_ge_six {s i : ℤ} (hs : 16 ≤ s) (hi : i ≤ 3) : 6 ≤ s + 2 - i := by
  linarith

theorem G_mem {G : ℝ} (h1 : 1 / 3 ≤ G) (h2 : G ≤ 1) : 0 < G ∧ G ≤ 1 := by
  constructor <;> linarith

end CollatzConjecture.EPeakPeakLocationCore
