import Mathlib

/-!
Uniform S=12 peak sandwich, abstract core (thinking-k run54b).
`E_peak` sup identification, DEAC intercept fallback, and the
F_r/F_s regime estimates are explicit hypotheses here, not
claimed. Proved unconditionally: q/C/V arithmetic, sandwich
packaging and width, regime factor positivity.
-/

namespace CollatzConjecture.PeakSandwichS12

noncomputable def qOf (a : ℕ) : ℝ := (1 / 2) ^ a
noncomputable def cOf (a : ℕ) : ℝ := 2 * ((3 / 4) ^ a - (1 / 2) ^ a)
noncomputable def vOf (s : ℕ) : ℝ := (3 / 2) ^ s

theorem qOf_pos (a : ℕ) : 0 < qOf a := by
  unfold qOf; positivity

theorem qOf_le_one {a : ℕ} (ha : 1 ≤ a) : qOf a ≤ 1 / 2 := by
  unfold qOf
  calc (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
    _ = 1 / 2 := by norm_num

theorem cOf_pos {a : ℕ} (ha : 1 ≤ a) : 0 < cOf a := by
  unfold cOf
  have h : (1 / 2 : ℝ) ^ a < (3 / 4) ^ a :=
    pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  linarith

theorem vOf_pos (s : ℕ) : 0 < vOf s := by
  unfold vOf; positivity

theorem vOf_ge {s : ℕ} (hs : 12 ≤ s) : (3 / 2 : ℝ) ^ 12 ≤ vOf s := by
  unfold vOf
  exact pow_le_pow_right₀ (by norm_num) hs

/-- Sandwich packaging: the stated two-sided bound on
`C - supE/V` is equivalent to the two-sided bound on `supE/V`. -/
theorem sandwich_iff {a s : ℕ} {supE : ℝ} :
    (3 * (1 - qOf a) / (2 * vOf s) ≤ cOf a - supE / vOf s ∧
      cOf a - supE / vOf s ≤ 5 * (1 - qOf a) / (2 * vOf s)) ↔
    (cOf a - 5 * (1 - qOf a) / (2 * vOf s) ≤ supE / vOf s ∧
      supE / vOf s ≤ cOf a - 3 * (1 - qOf a) / (2 * vOf s)) := by
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Sandwich width is exactly `(1-q)/V`. -/
theorem sandwich_width (a s : ℕ) :
    5 * (1 - qOf a) / (2 * vOf s) - 3 * (1 - qOf a) / (2 * vOf s)
      = (1 - qOf a) / vOf s := by
  have hv : vOf s ≠ 0 := ne_of_gt (vOf_pos s)
  field_simp
  ring

/-- F_s regime factor positivity: if `w < q`, `1 < U*V` and
`U*V*w < 1`, every factor in the stated `|F_s|` lower bound
is positive. -/
theorem fs_factors_pos {U V w q : ℝ} (hq : 0 < q) (hw : w < q)
    (hUV : 1 < U * V) (hUVW : U * V * w < 1) :
    0 < 1 - w / q ∧ 0 < 1 - 1 / (U * V) ∧ 0 < 1 - U * V * w := by
  refine ⟨?_, ?_, by linarith⟩
  · rw [sub_pos, div_lt_one hq]; exact hw
  · rw [sub_pos, div_lt_one (by linarith)]; linarith

/-- Lower-family parameter arithmetic: delta=2, t=2s+2a+6
satisfies t >= -a and delta >= 2 (as integers). -/
theorem lower_family_params (a s : ℕ) :
    (2 : ℤ) ≤ 2 ∧ -(a : ℤ) ≤ 2 * s + 2 * a + 6 := by
  constructor <;> omega

/-- Obstruction packaging: under the explicit sandwich
hypothesis, supE/V cannot reach C (deficit at least
3(1-q)/(2V) > 0 for a>=1). -/
theorem deficit_pos {a s : ℕ} (ha : 1 ≤ a) {supE : ℝ}
    (hlo : 3 * (1 - qOf a) / (2 * vOf s) ≤ cOf a - supE / vOf s) :
    supE / vOf s < cOf a := by
  have hq := qOf_le_one ha
  have hv := vOf_pos s
  have hpos : 0 < 3 * (1 - qOf a) / (2 * vOf s) := div_pos (by linarith) (by positivity)
  linarith

end CollatzConjecture.PeakSandwichS12
