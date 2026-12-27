import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Unequal-clock separation (Lemma B of n-226d9c63e6):
   arithmetic core.  Part lean-1af578f4cea4.
   TowerMeetingTie lower/upper slope bounds, the meeting
   T^[i] V = T^[j] U, and shortcutOddCount identification
   are explicit hypotheses; this file proves the parity /
   exponent separation arithmetic and the epsilon bound
   used in the four integer cases. -/

namespace UnequalClockSeparationCore

/-- Powers of three are odd. -/
theorem three_pow_mod_two (a : Nat) : (3 ^ a) % 2 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
      have h : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ]; ring
      omega

/-- Positive powers of two are even. -/
theorem two_pow_mod_two {b : Nat} (hb : 1 ≤ b) : (2 ^ b) % 2 = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
  omega

/-- Positive powers of three are at least three. -/
theorem three_le_three_pow {a : Nat} (ha : 1 ≤ a) : 3 ≤ 3 ^ a := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have h1 : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by norm_num)
  have h : 3 ^ (c + 1) = 3 * 3 ^ c := by rw [pow_succ]; ring
  omega

/-- Exponent separation: 3^a = 2^b forces a = 0 and b = 0.
    This is the exact-arithmetic heart of the four integer
    cases for the slope ratio 3^g * 2^(j-i) near 1. -/
theorem three_pow_eq_two_pow {a b : Nat} (h : 3 ^ a = 2 ^ b) :
    a = 0 ∧ b = 0 := by
  constructor
  · by_contra ha
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
    have hodd := three_pow_mod_two a
    have hge := three_le_three_pow ha1
    by_cases hb : b = 0
    · subst hb; simp at h; omega
    · have heven := two_pow_mod_two (Nat.pos_of_ne_zero hb)
      omega
  · by_contra hb
    have heven := two_pow_mod_two (Nat.pos_of_ne_zero hb)
    have hodd := three_pow_mod_two a
    omega

/-- Donor relation: V + 1 = 3^d * (U + 1) for
    V := 3^d * (U + 1) - 1 with d ≥ 1. -/
theorem donor_succ (U d : Nat) (hd : 1 ≤ d) :
    (3 ^ d * (U + 1) - 1) + 1 = 3 ^ d * (U + 1) := by
  have h3 : 3 ≤ 3 ^ d := three_le_three_pow hd
  have hpos : 1 ≤ 3 ^ d * (U + 1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-- Unequal clocks give a small epsilon denominator:
    i ≠ j implies 2^(|i-j|+1) ≥ 4, so the slope window
    1 + 1/2^(|i-j|+1) is at most 5/4 in denominator terms. -/
theorem eps_denom_ge_four {i j : Nat} (h : i ≠ j) :
    4 ≤ 2 ^ (Nat.dist i j + 1) := by
  have hd : 1 ≤ Nat.dist i j := by
    rcases le_total i j with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]; omega
    · rw [Nat.dist_eq_sub_of_le_right hle]; omega
  obtain ⟨c, hc⟩ : ∃ c, Nat.dist i j + 1 = c + 2 := ⟨Nat.dist i j - 1, by omega⟩
  rw [hc]
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by norm_num)
  have h2 : 2 ^ (c + 2) = 4 * 2 ^ c := by ring
  omega

/-- Four-case interface: once the slope bounds place the
    ratio at exact equality of a power of three and a power
    of two, both exponents vanish.  The slope bounds
    themselves (TowerMeetingTie), the meeting, and the
    odd-count identification are explicit hypotheses. -/
theorem package
    (slopeBounds meeting oddCountId : Prop)
    (hs : slopeBounds) (hm : meeting) (ho : oddCountId)
    {a b : Nat} (h : 3 ^ a = 2 ^ b) :
    slopeBounds ∧ meeting ∧ oddCountId ∧ a = 0 ∧ b = 0 :=
  ⟨hs, hm, ho, (three_pow_eq_two_pow h).1, (three_pow_eq_two_pow h).2⟩

end UnequalClockSeparationCore
