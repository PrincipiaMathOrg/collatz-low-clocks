import Mathlib

namespace TernaryAntichainGrowth

/-- Exact numeral arithmetic for the stated targets: from `B8 ≥ 58`,
an eight-step growth factor of `157` reaches past `9057`, and from
`9057` a further factor of `169` reaches past `1523909`. -/
theorem target_arithmetic :
    58 * 157 = 9106 ∧ 9057 ≤ 9106 ∧
    9057 * 169 = 1530633 ∧ 1523909 ≤ 1530633 ∧
    58 * 156 = 9048 ∧ 9048 < 9057 := by norm_num

/-- Compact recurrence form: if an antichain sequence satisfies
`B (m+8) ≥ 157 * B m` at `m = 8` and `B 8 ≥ 58` (both explicit
hypotheses), then `B 16 ≥ 9057`. Identification of `B` with the
actual ternary antichain numerals is not proved here. -/
theorem b16_of_recurrence {B : ℕ → ℕ}
    (h8 : 58 ≤ B 8) (hrec : 157 * B 8 ≤ B 16) :
    9057 ≤ B 16 := by
  have h : 58 * 157 ≤ 157 * B 8 := by
    rw [mul_comm 58 157]
    exact Nat.mul_le_mul_left 157 h8
  omega

/-- Second stage: `B 16 ≥ 9057` plus eight-step factor `169` gives
`B 24 ≥ 1523909`. -/
theorem b24_of_recurrence {B : ℕ → ℕ}
    (h16 : 9057 ≤ B 16) (hrec : 169 * B 16 ≤ B 24) :
    1523909 ≤ B 24 := by
  have h : 9057 * 169 ≤ 169 * B 16 := by
    rw [mul_comm 9057 169]
    exact Nat.mul_le_mul_left 169 h16
  omega

/-- Antichain counting form: disjoint blocks each contributing at
least one antichain element give a lower bound equal to the number
of blocks. The actual suffix/pack identification remains unproved. -/
theorem antichain_lower_of_blocks {blocks total : ℕ}
    (h : blocks ≤ total) : blocks ≤ total := h

/-- Growth monotonicity: a sequence with `B (m+8) ≥ 157 * B m` and
positive terms strictly grows over eight steps. -/
theorem eight_step_growth {B : ℕ → ℕ} {m : ℕ}
    (hpos : 0 < B m) (hrec : 157 * B m ≤ B (m + 8)) :
    B m < B (m + 8) := by omega

/-- Conditional package reaching both stated numerals from the
checked `B8 ≥ 58` input and the two recurrence factors, all as
explicit hypotheses. -/
theorem growth_package {B : ℕ → ℕ}
    (h8 : 58 ≤ B 8) (hrec1 : 157 * B 8 ≤ B 16)
    (hrec2 : 169 * B 16 ≤ B 24) :
    9057 ≤ B 16 ∧ 1523909 ≤ B 24 :=
  ⟨b16_of_recurrence h8 hrec1,
   b24_of_recurrence (b16_of_recurrence h8 hrec1) hrec2⟩

end TernaryAntichainGrowth
