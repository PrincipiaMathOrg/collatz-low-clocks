import Collatz.Community.Ledger.TowerClockRatioSeparation

/- Unequal tower clocks, fifth staged slice
   (lean-a70179b0766f, n-134ebe6494).
   Signed-exponent form of the pure-slope ratio separation:
   in the note the meeting ratio is A / F = 3^g * 2^(l - i)
   with g an integer (possibly negative), and if it is not 1
   its distance from 1 is at least 2^(-|l - i| - 1).
   The landed TowerClockRatioSeparation covers natural
   exponents only; here the signed case is reduced to it.
   Deriving the relative-error bound at an actual meeting,
   the survivor-layer parity hypothesis, S identification,
   and the sufficiently-large threshold remain explicit
   unproved inputs; remainder released open. -/

namespace TowerClockSignedRatio

open TowerClockRatioSeparation

/-- The threshold `1 / 2^(b+1)` is at most `1 / 2`. -/
theorem threshold_le_half (b : Nat) :
    (1 : ℚ) / 2 ^ (b + 1) ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  calc (2 : ℚ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (b + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)

/-- A product of a power of 3 and a power of 2, not both
    trivial, is at least 2. -/
theorem two_le_three_pow_mul_two_pow {a b : Nat}
    (h : a ≠ 0 ∨ b ≠ 0) :
    (2 : ℚ) ≤ 3 ^ a * 2 ^ b := by
  have h3 : (1 : ℚ) ≤ 3 ^ a := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℚ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  rcases h with ha | hb
  · have h3' : (3 : ℚ) ≤ 3 ^ a := by
      calc (3 : ℚ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  · have h2' : (2 : ℚ) ≤ 2 ^ b := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith

/-- Signed ratio separation: for integers `g, k` not both
    zero, `|3^g * 2^k - 1| ≥ 1 / 2^(|k| + 1)` in ℚ. -/
theorem signed_ratio_sub_one_ge {g k : Int}
    (h : g ≠ 0 ∨ k ≠ 0) :
    (1 : ℚ) / 2 ^ (k.natAbs + 1) ≤ |(3 : ℚ) ^ g * 2 ^ k - 1| := by
  obtain ⟨a, ha⟩ : ∃ a : Nat, g = a ∨ g = -a :=
    ⟨g.natAbs, by
      rw [← Int.natAbs_eq_iff]⟩
  obtain ⟨b, hb⟩ : ∃ b : Nat, k = b ∨ k = -b :=
    ⟨k.natAbs, by
      rw [← Int.natAbs_eq_iff]⟩
  have hkb : k.natAbs = b := by
    rcases hb with rfl | rfl <;> simp
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    rcases h with hg | hk
    · left
      rcases ha with rfl | rfl
      · exact fun ha0 => hg (by simp [ha0])
      · exact fun ha0 => hg (by simp [ha0])
    · right
      rcases hb with rfl | rfl
      · exact fun hb0 => hk (by simp [hb0])
      · exact fun hb0 => hk (by simp [hb0])
  rw [hkb]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · -- g = a, k = b: ratio at least 2.
    have hr : (3 : ℚ) ^ (a : Int) * 2 ^ (b : Int) = 3 ^ a * 2 ^ b := by
      simp
    rw [hr]
    have hge := two_le_three_pow_mul_two_pow hne
    rw [abs_of_nonneg (by linarith)]
    have := threshold_le_half b
    linarith
  · -- g = a, k = -b: natural ratio 3^a / 2^b.
    have hr : (3 : ℚ) ^ (a : Int) * 2 ^ (-(b : Int)) = 3 ^ a / 2 ^ b := by
      simp [div_eq_mul_inv]
    rw [hr]
    have hsep := ratio_sub_one_ge hne
    have hthr : (1 : ℚ) / 2 ^ (b + 1) ≤ 1 / 2 ^ b := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · -- g = -a, k = b: reciprocal ratio 2^b / 3^a.
    have hr : (3 : ℚ) ^ (-(a : Int)) * 2 ^ (b : Int) = 2 ^ b / 3 ^ a := by
      simp [div_eq_mul_inv, mul_comm]
    rw [hr]
    by_cases hle : (2 : ℚ) ^ b / 3 ^ a ≤ 1 / 2
    · rw [abs_of_nonpos (by linarith)]
      have := threshold_le_half b
      linarith
    · push Not at hle
      have h3a : (0 : ℚ) < 3 ^ a := by positivity
      rw [lt_div_iff₀ h3a] at hle
      have hlt : (3 : ℚ) ^ a < 2 ^ (b + 1) := by
        rw [pow_succ]
        linarith
      have hsep := recip_ratio_sub_one_ge hne
      have hthr : (1 : ℚ) / 2 ^ (b + 1) ≤ 1 / 3 ^ a :=
        le_of_lt (one_div_lt_one_div_of_lt h3a hlt)
      linarith
  · -- g = -a, k = -b: ratio at most 1 / 2.
    have hr : (3 : ℚ) ^ (-(a : Int)) * 2 ^ (-(b : Int))
        = (3 ^ a * 2 ^ b)⁻¹ := by
      simp only [zpow_neg, zpow_natCast, mul_inv_rev]
      exact mul_comm _ _
    rw [hr]
    have hge := two_le_three_pow_mul_two_pow hne
    have hpos : (0 : ℚ) < (3 ^ a * 2 ^ b)⁻¹ := by positivity
    have hle : (3 ^ a * 2 ^ b : ℚ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    rw [abs_of_nonpos (by linarith)]
    have := threshold_le_half b
    linarith

/-- Contrapositive: a signed ratio within `1 / 2^(|k| + 1)`
    of 1 forces both exponents to vanish. -/
theorem eq_zero_of_signed_ratio_close {g k : Int}
    (h : |(3 : ℚ) ^ g * 2 ^ k - 1| < (1 : ℚ) / 2 ^ (k.natAbs + 1)) :
    g = 0 ∧ k = 0 := by
  by_contra hne
  push Not at hne
  have hor : g ≠ 0 ∨ k ≠ 0 := by
    by_cases hg : g = 0
    · right
      exact fun hk => hne hg hk
    · left
      exact hg
  exact absurd (signed_ratio_sub_one_ge hor) (not_le_of_gt h)

/-- The signed ratio equals 1 only at both exponents zero. -/
theorem signed_ratio_eq_one_iff {g k : Int} :
    (3 : ℚ) ^ g * 2 ^ k = 1 ↔ g = 0 ∧ k = 0 := by
  constructor
  · intro heq
    apply eq_zero_of_signed_ratio_close
    rw [heq]
    simp
  · rintro ⟨rfl, rfl⟩
    simp

/-- Meeting form: if `3^g * 2^(l - i)` is within
    `1 / 2^(|l - i| + 1)` of 1, then `g = 0` and `l = i`.
    In the note this is the step forcing synchronized
    clocks and a zero gap in the ranges where the relative
    error beats the separation; the relative-error bound
    itself remains an explicit input. -/
theorem eq_of_signed_ratio_close {g : Int} {i l : Nat}
    (h : |(3 : ℚ) ^ g * 2 ^ ((l : Int) - i) - 1|
      < (1 : ℚ) / 2 ^ (((l : Int) - i).natAbs + 1)) :
    g = 0 ∧ l = i := by
  obtain ⟨hg, hk⟩ := eq_zero_of_signed_ratio_close h
  refine ⟨hg, ?_⟩
  have : (l : Int) = i := by linarith
  exact_mod_cast this

end TowerClockSignedRatio
