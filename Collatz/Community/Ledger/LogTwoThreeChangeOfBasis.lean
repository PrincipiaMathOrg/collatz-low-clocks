import Mathlib

/-!
# Unimodular change of basis between `(ln(4/3), ln(9/8))` and `(ln 2, ln 3)`

With `u = 2x - y` and `v = 2y - 3x` (for `x = ln 2`, `y = ln 3` this is
`u = ln(4/3)`, `v = ln(9/8)`), the integer substitution
`a = 2h₁ + 3h₂`, `b = h₁ + 2h₂` has determinant `1` and satisfies
`a u + b v = h₁ x + h₂ y`.  Heights change by a factor at most `5` in each
direction.  Hence any lower bound for linear forms in `(u, v)` with an antitone
height function transfers to `(x, y)` at height `5H` and threshold `5H₀`.

This is the last step of Bondareva–Luchin–Salikhov 2018, Theorem 1 (read in
note n-19ab04d3c4, part think-3913fb1a16bc): their Lemma 5 bounds forms in
`ln(4/3), ln(9/8)`, and this substitution moves the bound to `(ln 2, ln 3)`.
The outside bound itself is NOT formalized; it enters only as the hypothesis
`hbound`.
-/

namespace CollatzConjecture.LogTwoThreeChangeOfBasis

/-- The substitution identity. -/
theorem form_eq (h₁ h₂ : ℤ) (x y : ℝ) :
    ((2 * h₁ + 3 * h₂ : ℤ) : ℝ) * (2 * x - y) + ((h₁ + 2 * h₂ : ℤ) : ℝ) * (2 * y - 3 * x)
      = (h₁ : ℝ) * x + (h₂ : ℝ) * y := by
  push_cast; ring

/-- The inverse substitution (determinant `1`). -/
theorem inverse_eq (h₁ h₂ : ℤ) :
    2 * (2 * h₁ + 3 * h₂) - 3 * (h₁ + 2 * h₂) = h₁ ∧
    -(2 * h₁ + 3 * h₂) + 2 * (h₁ + 2 * h₂) = h₂ := by
  constructor <;> ring

/-- Height upper bound: `max |a| |b| ≤ 5 · max |h₁| |h₂|`. -/
theorem height_image_le (h₁ h₂ : ℤ) :
    max |2 * h₁ + 3 * h₂| |h₁ + 2 * h₂| ≤ 5 * max |h₁| |h₂| := by
  have e1 : |2 * h₁ + 3 * h₂| ≤ 2 * |h₁| + 3 * |h₂| := by
    calc |2 * h₁ + 3 * h₂| ≤ |2 * h₁| + |3 * h₂| := abs_add_le _ _
      _ = 2 * |h₁| + 3 * |h₂| := by rw [abs_mul, abs_mul]; norm_num
  have e2 : |h₁ + 2 * h₂| ≤ |h₁| + 2 * |h₂| := by
    calc |h₁ + 2 * h₂| ≤ |h₁| + |2 * h₂| := abs_add_le _ _
      _ = |h₁| + 2 * |h₂| := by rw [abs_mul]; norm_num
  have m1 := le_max_left |h₁| |h₂|
  have m2 := le_max_right |h₁| |h₂|
  have p1 := abs_nonneg h₁
  have p2 := abs_nonneg h₂
  apply max_le <;> linarith

/-- Height lower bound: `max |h₁| |h₂| ≤ 5 · max |a| |b|`. -/
theorem height_le_image (h₁ h₂ : ℤ) :
    max |h₁| |h₂| ≤ 5 * max |2 * h₁ + 3 * h₂| |h₁ + 2 * h₂| := by
  obtain ⟨i1, i2⟩ := inverse_eq h₁ h₂
  set a := 2 * h₁ + 3 * h₂
  set b := h₁ + 2 * h₂
  have e1 : |h₁| ≤ 2 * |a| + 3 * |b| := by
    calc |h₁| = |2 * a - 3 * b| := by rw [i1]
      _ ≤ |2 * a| + |3 * b| := abs_sub _ _
      _ = 2 * |a| + 3 * |b| := by rw [abs_mul, abs_mul]; norm_num
  have e2 : |h₂| ≤ |a| + 2 * |b| := by
    calc |h₂| = |-a + 2 * b| := by rw [i2]
      _ ≤ |-a| + |2 * b| := abs_add_le _ _
      _ = |a| + 2 * |b| := by rw [abs_neg, abs_mul]; norm_num
  have m1 := le_max_left |a| |b|
  have m2 := le_max_right |a| |b|
  have p1 := abs_nonneg a
  have p2 := abs_nonneg b
  apply max_le <;> linarith

/-- Transfer of a linear-form lower bound through the change of basis.
If every integer form `a u + b v + h` with height `max |a| |b| ≥ H₀` exceeds
`f(height)` in absolute value, with `f` antitone on `[H₀, ∞)`, then every form
`h₁ x + h₂ y + h` with `H = max |h₁| |h₂| ≥ 5 H₀` exceeds `f(5H)`. -/
theorem transfer (x y : ℝ) (f : ℝ → ℝ) (H₀ : ℝ) (hf : AntitoneOn f (Set.Ici H₀))
    (hbound : ∀ a b h : ℤ, H₀ ≤ ((max |a| |b| : ℤ) : ℝ) →
      f ((max |a| |b| : ℤ) : ℝ) < |(a : ℝ) * (2 * x - y) + (b : ℝ) * (2 * y - 3 * x) + h|)
    (h₁ h₂ h : ℤ) (hH : 5 * H₀ ≤ ((max |h₁| |h₂| : ℤ) : ℝ)) :
    f (5 * ((max |h₁| |h₂| : ℤ) : ℝ)) < |(h₁ : ℝ) * x + (h₂ : ℝ) * y + h| := by
  set Hi : ℤ := max |2 * h₁ + 3 * h₂| |h₁ + 2 * h₂|
  set H : ℤ := max |h₁| |h₂|
  have up : (Hi : ℝ) ≤ 5 * (H : ℝ) := by exact_mod_cast height_image_le h₁ h₂
  have lo : (H : ℝ) ≤ 5 * (Hi : ℝ) := by exact_mod_cast height_le_image h₁ h₂
  have hHi : H₀ ≤ (Hi : ℝ) := by linarith
  have key := hbound (2 * h₁ + 3 * h₂) (h₁ + 2 * h₂) h hHi
  have hform : ((2 * h₁ + 3 * h₂ : ℤ) : ℝ) * (2 * x - y)
      + ((h₁ + 2 * h₂ : ℤ) : ℝ) * (2 * y - 3 * x) + h
      = (h₁ : ℝ) * x + (h₂ : ℝ) * y + h := by
    rw [form_eq]
  rw [hform] at key
  have hmono : f (5 * (H : ℝ)) ≤ f (Hi : ℝ) :=
    hf (Set.mem_Ici.mpr hHi) (Set.mem_Ici.mpr (by linarith)) up
  linarith

end CollatzConjecture.LogTwoThreeChangeOfBasis
