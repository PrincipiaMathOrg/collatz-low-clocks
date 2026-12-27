import Mathlib.Tactic

namespace CollatzConjecture.MeetingCriterion

/-- Exponent bookkeeping: if `o' = o + K - L` in integers then
    `o' - o = K - L`. -/
theorem exponent_diff {o o' K L : ℤ} (h : o' = o + K - L) :
    o' - o = K - L := by linarith

/-- Meeting equation in difference form: two affine expressions meet
    iff `3^o * A - 3^o' * B = c' - c`. -/
theorem meeting_iff {o o' : ℕ} {A B c c' : ℤ} :
    (3 : ℤ) ^ o * A + c = (3 : ℤ) ^ o' * B + c'
      ↔ (3 : ℤ) ^ o * A - (3 : ℤ) ^ o' * B = c' - c := by
  constructor <;> intro h <;> linarith

/-- Exponential separation (alpha bound core): distinct powers of 3
    differ by at least twice the smaller power. -/
theorem pow3_separation {o o' : ℕ} (h : o < o') :
    2 * 3 ^ o ≤ 3 ^ o' - 3 ^ o := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
  subst hd
  have h1 : 3 ^ (o + d + 1) = 3 ^ o * 3 ^ (d + 1) := by
    rw [show o + d + 1 = o + (d + 1) by ring, pow_add]
  have h2 : 3 ≤ 3 ^ (d + 1) := by
    calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h1]
  have h3 : 2 * 3 ^ o + 3 ^ o ≤ 3 ^ o * 3 ^ (d + 1) := by
    calc 2 * 3 ^ o + 3 ^ o = 3 ^ o * 3 := by ring
    _ ≤ 3 ^ o * 3 ^ (d + 1) := Nat.mul_le_mul_left _ h2
  omega

/-- Consequence: if a meeting has bounded correction difference
    `|c' - c| ≤ C` and unit coefficients, the exponents cannot be
    far apart once `2 * 3^o > C`.  This is the horizon mechanism:
    beyond the deletion horizon `H` with `C < 2 * 3^H`, equal
    exponents are forced. -/
theorem exponent_eq_of_meeting_bounded {o o' : ℕ} {c c' C : ℤ}
    (hmeet : (3 : ℤ) ^ o - (3 : ℤ) ^ o' = c' - c)
    (hC : |c' - c| ≤ C) (hbig : C < 2 * 3 ^ min o o') :
    o = o' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hsep := pow3_separation h
    have hmin : min o o' = o := by omega
    rw [hmin] at hbig
    have habs : |(3 : ℤ) ^ o - (3 : ℤ) ^ o'| = (3 : ℤ) ^ o' - (3 : ℤ) ^ o := by
      rw [abs_of_neg]
      · ring
      · have : (3 : ℤ) ^ o < (3 : ℤ) ^ o' := by
          exact pow_lt_pow_right₀ (by norm_num) h
        linarith
    rw [hmeet] at habs
    have hcast : (2 : ℤ) * 3 ^ o ≤ (3 : ℤ) ^ o' - (3 : ℤ) ^ o := by
      have hle : (3 : ℤ) ^ (o + 1) ≤ (3 : ℤ) ^ o' :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hle
      have hpos : (0 : ℤ) < 3 ^ o := by positivity
      linarith
    linarith [hC, hbig, habs, hcast]
  · have hsep := pow3_separation h
    have hmin : min o o' = o' := by omega
    rw [hmin] at hbig
    have habs : |(3 : ℤ) ^ o - (3 : ℤ) ^ o'| = (3 : ℤ) ^ o - (3 : ℤ) ^ o' := by
      rw [abs_of_pos]
      have : (3 : ℤ) ^ o' < (3 : ℤ) ^ o := by
        exact pow_lt_pow_right₀ (by norm_num) h
      linarith
    rw [hmeet] at habs
    have hcast : (2 : ℤ) * 3 ^ o' ≤ (3 : ℤ) ^ o - (3 : ℤ) ^ o' := by
      have hle : (3 : ℤ) ^ (o' + 1) ≤ (3 : ℤ) ^ o :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hle
      have hpos : (0 : ℤ) < 3 ^ o' := by positivity
      linarith
    linarith [hC, hbig, habs, hcast]

end CollatzConjecture.MeetingCriterion
