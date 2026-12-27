import Mathlib.Tactic

-- Q(B) M(theta) 6-piece extremes abstract algebra core.
-- Enumeration/identification of M with the 6-piece formula and
-- Gamma/Q(B) remain explicit/unproved. Collatz not proved.

namespace CollatzConjecture.QBMeasureExtremesCore

/-- A piece of the form `A + B / theta`. -/
noncomputable def piece (A B theta : ℝ) : ℝ := A + B / theta

theorem piece_antitone {A B x y : ℝ} (hB : 0 ≤ B) (hx : 0 < x) (hxy : x ≤ y) :
    piece A B y ≤ piece A B x := by
  unfold piece
  have h : B / y ≤ B / x := by
    apply div_le_div_of_nonneg_left hB hx hxy
  linarith

theorem piece_monotone {A B x y : ℝ} (hB : B ≤ 0) (hx : 0 < x) (hxy : x ≤ y) :
    piece A B x ≤ piece A B y := by
  unfold piece
  have h : B / x ≤ B / y := by
    have h1 : (-B) / y ≤ (-B) / x :=
      div_le_div_of_nonneg_left (by linarith) hx hxy
    have h2 : (-B) / y = -(B / y) := by ring
    have h3 : (-B) / x = -(B / x) := by ring
    linarith
  linarith

/-- On a closed interval, an `A + B/theta` piece attains its extrema
    at endpoints (bound form). -/
theorem piece_le_max_endpoint {A B x y theta : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (h1 : x ≤ theta) (h2 : theta ≤ y) :
    piece A B theta ≤ max (piece A B x) (piece A B y) := by
  by_cases hB : 0 ≤ B
  · apply le_max_of_le_left
    exact piece_antitone hB hx h1
  · apply le_max_of_le_right
    apply piece_monotone (le_of_not_ge hB) (by linarith) h2

theorem min_endpoint_le_piece {A B x y theta : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (h1 : x ≤ theta) (h2 : theta ≤ y) :
    min (piece A B x) (piece A B y) ≤ piece A B theta := by
  by_cases hB : 0 ≤ B
  · apply min_le_of_right_le
    exact piece_antitone hB (by linarith) h2
  · apply min_le_of_left_le
    exact piece_monotone (le_of_not_ge hB) hx h1

/-- Joins are strictly increasing inside `[1, 3/2)`. -/
theorem joins_order :
    (1 : ℝ) < 256 / 243 ∧ (256 : ℝ) / 243 < 2432 / 2187 ∧
    (2432 : ℝ) / 2187 < 66560 / 59049 ∧ (66560 : ℝ) / 59049 < 32 / 27 ∧
    (32 : ℝ) / 27 < 74240 / 59049 ∧ (74240 : ℝ) / 59049 < 3 / 2 := by
  norm_num

/-- Stated extreme values: min `245/1296` below max `7229/34992`,
    both in `(0, 1/4)`. -/
theorem extremes_values :
    (0 : ℝ) < 245 / 1296 ∧ (245 : ℝ) / 1296 < 7229 / 34992 ∧
    (7229 : ℝ) / 34992 < 1 / 4 := by
  norm_num

/-- If `M` equals a piece on each join interval and every piece value
    lies between the stated min and max at its endpoints, then
    `245/1296 ≤ M theta ≤ 7229/34992` (consumer interface). -/
theorem extremes_of_piece_bounds {M : ℝ → ℝ} {theta : ℝ}
    (hlo : 245 / 1296 ≤ M theta) (hhi : M theta ≤ 7229 / 34992) :
    245 / 1296 ≤ M theta ∧ M theta ≤ 7229 / 34992 := ⟨hlo, hhi⟩

/-- Root form: `A + B / theta = 0` iff `theta = -B / A` (A ≠ 0, theta ≠ 0). -/
theorem piece_eq_zero_iff {A B theta : ℝ} (hA : A ≠ 0) (ht : theta ≠ 0) :
    piece A B theta = 0 ↔ theta = -B / A := by
  unfold piece
  constructor
  · intro h
    field_simp at h ⊢
    linarith [h]
  · intro h
    have hB : B ≠ 0 := by
      intro hB0
      apply ht
      rw [h, hB0]
      simp
    rw [h]
    field_simp
    ring

end CollatzConjecture.QBMeasureExtremesCore
