import Mathlib

/-!
# Halving count versus residue mod 8

For odd `x`, odd `y` with `3x + 1 = 2^e y`:
`e = 2 ↔ x % 8 = 1` and `3 ≤ e ↔ x % 8 = 5` (and `e = 1 ↔ x % 4 = 3`,
`CycleExtremeResidues.count_one_iff`).
-/

namespace CollatzConjecture.CountResidueEight

theorem count_two_iff {x y e : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : 3 * x + 1 = 2 ^ e * y) : e = 2 ↔ x % 8 = 1 := by
  constructor
  · intro he
    rw [he] at h
    have : (3 * x + 1) % 8 = 4 := by rw [h]; omega
    omega
  · intro h8
    rcases Nat.lt_or_ge e 3 with hlt | hge
    · interval_cases e
      · simp at h; omega
      · rw [pow_one] at h; omega
      · rfl
    · exfalso
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      have : 8 ∣ 3 * x + 1 := ⟨2 ^ k * y, by rw [h, pow_add]; ring⟩
      omega

theorem count_ge_three_iff {x y e : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : 3 * x + 1 = 2 ^ e * y) : 3 ≤ e ↔ x % 8 = 5 := by
  constructor
  · intro hge
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have : 8 ∣ 3 * x + 1 := ⟨2 ^ k * y, by rw [h, pow_add]; ring⟩
    omega
  · intro h8
    by_contra hlt
    push Not at hlt
    interval_cases e
    · simp at h; omega
    · rw [pow_one] at h; omega
    · have : (3 * x + 1) % 8 = 4 := by rw [h]; omega
      omega

end CollatzConjecture.CountResidueEight
