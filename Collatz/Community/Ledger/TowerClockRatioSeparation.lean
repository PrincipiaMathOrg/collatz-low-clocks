import Collatz.Community.Ledger.TowerClockFirstCrossingCore

/- Unequal tower clocks, fourth staged slice
   (lean-a70179b0766f, n-134ebe6494).
   Integer separation for the pure-slope ratio 3^a / 2^b
   used in the note, and the five-tick pullback: a gap
   q_j = h + 2 - t + SV j - SX j with 0/1 increments that
   is nonpositive at some l <= J + 5 is at most 5 at some
   j <= J.  Deriving the nonpositive gap at l from the
   meeting T^[i]V = T^[l]X, the survivor-layer parity
   hypothesis, S identification, and the sufficiently-large
   threshold remain explicit unproved inputs; remainder
   released open. -/

namespace TowerClockRatioSeparation

/-- Powers of 3 and 2 agree only at exponent zero. -/
theorem three_pow_ne_two_pow {a b : Nat} (h : a ≠ 0 ∨ b ≠ 0) :
    3 ^ a ≠ 2 ^ b := by
  intro heq
  rcases h with ha | hb
  · have h3 : 3 ∣ 3 ^ a := dvd_pow_self 3 ha
    rw [heq] at h3
    have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h3
    norm_num at h32
  · have ha0 : a = 0 := by
      by_contra ha
      have h3 : 3 ∣ 3 ^ a := dvd_pow_self 3 ha
      rw [heq] at h3
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h3
      norm_num at h32
    subst ha0
    simp at heq
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [pow_succ] at heq
    have : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by norm_num)
    omega

/-- Integer separation: distinct powers differ by at least 1. -/
theorem one_le_abs_sub {a b : Nat} (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ |(3 ^ a : Int) - (2 ^ b : Int)| := by
  have hne : (3 ^ a : Int) ≠ (2 ^ b : Int) := by
    intro heq
    exact three_pow_ne_two_pow h (by exact_mod_cast heq)
  have hpos : 0 < |(3 ^ a : Int) - (2 ^ b : Int)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  omega

/-- Ratio separation: if (a, b) ≠ (0, 0) then
    |3^a / 2^b - 1| ≥ 1 / 2^b in ℚ. -/
theorem ratio_sub_one_ge {a b : Nat} (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℚ) / 2 ^ b ≤ |(3 ^ a : ℚ) / 2 ^ b - 1| := by
  have hpos : (0 : ℚ) < 2 ^ b := by positivity
  have h1 := one_le_abs_sub h
  have h2 : (1 : ℚ) ≤ |(3 ^ a : ℚ) - (2 ^ b : ℚ)| := by
    have := (by exact_mod_cast h1 : (1 : ℚ) ≤ |((3 ^ a : Int) - (2 ^ b : Int) : ℚ)|)
    simpa using this
  rw [div_sub_one (ne_of_gt hpos), abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right h2 (le_of_lt hpos)

/-- Reciprocal ratio separation:
    |2^b / 3^a - 1| ≥ 1 / 3^a in ℚ. -/
theorem recip_ratio_sub_one_ge {a b : Nat} (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℚ) / 3 ^ a ≤ |(2 ^ b : ℚ) / 3 ^ a - 1| := by
  have hpos : (0 : ℚ) < 3 ^ a := by positivity
  have h1 := one_le_abs_sub h
  have h2 : (1 : ℚ) ≤ |(2 ^ b : ℚ) - (3 ^ a : ℚ)| := by
    have := (by exact_mod_cast h1 : (1 : ℚ) ≤ |((3 ^ a : Int) - (2 ^ b : Int) : ℚ)|)
    rw [abs_sub_comm] at this
    simpa using this
  rw [div_sub_one (ne_of_gt hpos), abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right h2 (le_of_lt hpos)

/-- Contrapositive form used at a meeting: a ratio within
    1 / 2^b of 1 forces both exponents to vanish. -/
theorem eq_zero_of_ratio_close {a b : Nat}
    (h : |(3 ^ a : ℚ) / 2 ^ b - 1| < (1 : ℚ) / 2 ^ b) :
    a = 0 ∧ b = 0 := by
  by_contra hne
  push Not at hne
  have hor : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      exact fun hb => hne ha hb
    · left
      exact ha
  exact absurd (ratio_sub_one_ge hor) (not_le_of_gt h)

/-- Descending a gap with steps at most 1: q m ≤ q n + (n - m)
    for m ≤ n, given q (k+1) ≥ q k - 1 for all k. -/
theorem gap_le_add {q : Nat → Int}
    (hstep : ∀ k, q k - 1 ≤ q (k + 1)) :
    ∀ {m n : Nat}, m ≤ n → q m ≤ q n + ((n : Int) - m) := by
  intro m n hmn
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega)
    have h1 := hstep (m + d)
    have e1 : m + (d + 1) = m + d + 1 := by omega
    rw [e1]
    have hc1 : ((m + d + 1 : Nat) : Int) = (m : Int) + d + 1 := by
      push_cast
      ring
    have hc2 : ((m + d : Nat) : Int) = (m : Int) + d := by
      push_cast
      ring
    omega

/-- Five-tick pullback: a gap with steps at most 1 that is
    nonpositive at some l ≤ J + 5 is at most 5 at some j ≤ J,
    with a first such index. -/
theorem exists_le_five_of_exists_nonpos {q : Nat → Int} {J l : Nat}
    (hstep : ∀ k, q k - 1 ≤ q (k + 1))
    (hl : l ≤ J + 5) (hq : q l ≤ 0) :
    ∃ j ≤ J, q j ≤ 5 ∧ ∀ k < j, 5 < q k := by
  by_cases hle : l ≤ J
  · obtain ⟨j, hjl, hj, hfirst⟩ :=
      TowerClockFirstCrossingCore.first_crossing (g := fun j => q j - 5)
        (J := l) (by omega)
    exact ⟨j, by omega, by omega, fun k hk => by have := hfirst k hk; omega⟩
  · have hJ : q J ≤ 5 := by
      have := gap_le_add hstep (m := J) (n := l) (by omega)
      omega
    obtain ⟨j, hjJ, hj, hfirst⟩ :=
      TowerClockFirstCrossingCore.first_crossing (g := fun j => q j - 5)
        (J := J) (by omega)
    exact ⟨j, hjJ, by omega, fun k hk => by have := hfirst k hk; omega⟩

/-- Gap form: with SV monotone and SX increments at most 1, a nonpositive
    gap h + 2 - t + SV l - SX l at some l ≤ J + 5 gives the
    crossing inequality at some first j ≤ J.  The meeting,
    survivor-layer, S-identification and threshold inputs
    that produce the nonpositive gap remain explicit. -/
theorem crossing_of_nonpos_gap {h t J l : Nat} {SV SX : Nat → Nat}
    (hSV : ∀ k, SV k ≤ SV (k + 1))
    (hSX : ∀ k, SX (k + 1) ≤ SX k + 1)
    (hl : l ≤ J + 5)
    (hq : (h : Int) + 2 - t + SV l ≤ SX l) :
    ∃ j ≤ J, (h : Int) + 2 - t + SV j ≤ 5 + SX j
      ∧ ∀ k < j, 5 + (SX k : Int) < (h : Int) + 2 - t + SV k := by
  set q : Nat → Int := fun j => (h : Int) + 2 - t + SV j - SX j with hqdef
  have hstep : ∀ k, q k - 1 ≤ q (k + 1) := by
    intro k
    have h1 : (SV k : Int) ≤ SV (k + 1) := by exact_mod_cast hSV k
    have h2 : (SX (k + 1) : Int) ≤ SX k + 1 := by exact_mod_cast hSX k
    simp only [hqdef]
    omega
  obtain ⟨j, hjJ, hj, hfirst⟩ :=
    exists_le_five_of_exists_nonpos hstep hl (by simp only [hqdef]; omega)
  refine ⟨j, hjJ, by simp only [hqdef] at hj; omega, fun k hk => ?_⟩
  have := hfirst k hk
  simp only [hqdef] at this
  omega

end TowerClockRatioSeparation
