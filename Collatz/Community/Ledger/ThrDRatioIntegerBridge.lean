import Mathlib

/-! [lean-c] Stage 105 for lean-18a4a177c455: integer identification
bridge for the hcase ratio. The real ratio (3/2)^k / 2^(s+delta)
equals 3^k / 2^(k+s+delta), and its range/case-split conditions
2 < ratio <= 3, ratio <= 8/3, 8/3 < ratio are exactly the integer
inequalities below, checkable paper-side with no reals or logs.
This does not discharge hcase; extremality/Gamma NOT established. -/

namespace CollatzConjecture.ThrDRatioIntegerBridge

theorem ratio_eq (s delta k : ℕ) :
    ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) = 3 ^ k / 2 ^ (k + s + delta) := by
  rw [div_pow, div_div, ← pow_add, add_assoc]

theorem ratio_range_iff (s delta k : ℕ) :
    (2 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ∧
      ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 3) ↔
    (2 ^ (k + s + delta + 1) < 3 ^ k ∧
      3 ^ k ≤ 3 * 2 ^ (k + s + delta)) := by
  have hpos : (0 : ℝ) < 2 ^ (k + s + delta) := by positivity
  rw [ratio_eq, lt_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h1' : ((2 ^ (k + s + delta + 1) : ℕ) : ℝ) < ((3 ^ k : ℕ) : ℝ) := by
        push_cast
        rw [pow_succ']
        exact h1
      exact_mod_cast h1'
    · have h2' : ((3 ^ k : ℕ) : ℝ) ≤ ((3 * 2 ^ (k + s + delta) : ℕ) : ℝ) := by
        push_cast
        exact h2
      exact_mod_cast h2'
  · rintro ⟨h1, h2⟩
    constructor
    · have h1' : ((2 ^ (k + s + delta + 1) : ℕ) : ℝ) < ((3 ^ k : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h1'
      rw [pow_succ'] at h1'
      exact h1'
    · have h2' : ((3 ^ k : ℕ) : ℝ) ≤ ((3 * 2 ^ (k + s + delta) : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast at h2'
      exact h2'

theorem ratio_le_eight_thirds_iff (s delta k : ℕ) :
    ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ≤ 8 / 3 ↔
    3 ^ (k + 1) ≤ 2 ^ (k + s + delta + 3) := by
  have hpos : (0 : ℝ) < 2 ^ (k + s + delta) := by positivity
  rw [ratio_eq, div_le_iff₀ hpos]
  constructor
  · intro h
    have h' : ((3 ^ (k + 1) : ℕ) : ℝ) ≤
        ((2 ^ (k + s + delta + 3) : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ', pow_add]
      have h3 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)
      norm_num at h3 ⊢
      linarith
    exact_mod_cast h'
  · intro h
    have h' : ((3 ^ (k + 1) : ℕ) : ℝ) ≤
        ((2 ^ (k + s + delta + 3) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [pow_succ', pow_add] at h'
    norm_num at h' ⊢
    linarith

theorem eight_thirds_lt_ratio_iff (s delta k : ℕ) :
    8 / 3 < ((3 / 2 : ℝ) ^ k / 2 ^ (s + delta)) ↔
    2 ^ (k + s + delta + 3) < 3 ^ (k + 1) := by
  have hpos : (0 : ℝ) < 2 ^ (k + s + delta) := by positivity
  rw [ratio_eq, lt_div_iff₀ hpos]
  constructor
  · intro h
    have h' : ((2 ^ (k + s + delta + 3) : ℕ) : ℝ) <
        ((3 ^ (k + 1) : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ' (3 : ℝ) k, pow_add]
      have h3 := mul_lt_mul_of_pos_left h (by norm_num : (0 : ℝ) < 3)
      norm_num
      linarith
    exact_mod_cast h'
  · intro h
    have h' : ((2 ^ (k + s + delta + 3) : ℕ) : ℝ) <
        ((3 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [pow_succ' (3 : ℝ) k, pow_add] at h'
    norm_num at h'
    linarith

end CollatzConjecture.ThrDRatioIntegerBridge
