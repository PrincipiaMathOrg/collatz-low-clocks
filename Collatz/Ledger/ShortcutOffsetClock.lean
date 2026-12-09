import Collatz.Ledger.ShiftedRunAffine

/-! # The clock of a shifted shortcut correction -/

namespace CollatzConjecture

open Function

/-- The correction is odd on a positive-length shortcut block starting at an even state. -/
private theorem shortcutShiftedCorrection_odd_of_even (s x : ℕ) (hx : Even x) :
    Odd (shortcutShiftedCorrection (s + 1) x) := by
  rw [shortcutShiftedCorrection, ite_eq_left hx, shortcutSlope_eq_three_pow]
  exact (show Even (2 * shortcutShiftedCorrection s (shortcutStep x)) from
    ⟨shortcutShiftedCorrection s (shortcutStep x), by ring⟩).add_odd
      (show Odd (3 : ℕ) by decide).pow

/-- The first even input fixes the exact power of two in the shifted correction. -/
theorem shortcutShiftedCorrection_first_even {p s x : ℕ}
    (hp : AllOddShortcutPrefix p x) (he : Even (shortcutStep^[p] x)) :
    ∃ a : ℕ, Odd a ∧ shortcutShiftedCorrection (p + (s + 1)) x = 2 ^ p * a := by
  have hzero : shortcutShiftedCorrection p x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    obtain ⟨j, hj, hje⟩ := (shortcutShiftedCorrection_pos_iff p x).mp hpos
    exact hp j hj hje
  refine ⟨_, shortcutShiftedCorrection_odd_of_even s _ he, ?_⟩
  rw [shortcutShiftedCorrection_add, hzero, mul_zero, zero_add]

private theorem odd_mul_two_pow_right_inj {a b k l : ℕ} (ha : Odd a) (hb : Odd b)
    (h : a * 2 ^ k = b * 2 ^ l) : k = l := by
  have not_lt {A B K L : ℕ} (hA : Odd A) (hEq : A * 2 ^ K = B * 2 ^ L) :
      ¬ K < L := by
    intro hlt
    obtain ⟨d, hd⟩ : ∃ d, L = K + (d + 1) := ⟨L - (K + 1), by omega⟩
    rw [hd, pow_add, pow_succ] at hEq
    have heq : A * 2 ^ K = (2 * (B * 2 ^ d)) * 2 ^ K := by
      rw [hEq]
      ring
    have he : Even A := by
      rw [Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ K) heq]
      exact ⟨B * 2 ^ d, by ring⟩
    exact (Nat.not_even_iff_odd.mpr hA) he
  exact le_antisymm (le_of_not_gt (not_lt hb h.symm)) (le_of_not_gt (not_lt ha h))

/-- Equal normalized shifted corrections with an even input have equal
    remaining clocks from their respective first even input. The equality is
    written with integer cross multiplication. -/
theorem shortcutShiftedCorrection_equal_offset_post_even_clock {p q s t x y : ℕ}
    (hp : AllOddShortcutPrefix p x) (hx : Even (shortcutStep^[p] x))
    (hq : AllOddShortcutPrefix q y) (hy : Even (shortcutStep^[q] y))
    (hoffset : shortcutShiftedCorrection (p + (s + 1)) x * 2 ^ (q + (t + 1)) =
      shortcutShiftedCorrection (q + (t + 1)) y * 2 ^ (p + (s + 1))) :
    s = t := by
  obtain ⟨a, ha, hA⟩ := shortcutShiftedCorrection_first_even (s := s) hp hx
  obtain ⟨b, hb, hB⟩ := shortcutShiftedCorrection_first_even (s := t) hq hy
  rw [hA, hB, pow_add (2 : ℕ) q (t + 1), pow_add (2 : ℕ) p (s + 1)] at hoffset
  have hc : (a * 2 ^ (t + 1)) * (2 ^ p * 2 ^ q) =
      (b * 2 ^ (s + 1)) * (2 ^ p * 2 ^ q) := by
    calc
      _ = 2 ^ p * a * (2 ^ q * 2 ^ (t + 1)) := by ring
      _ = 2 ^ q * b * (2 ^ p * 2 ^ (s + 1)) := hoffset
      _ = _ := by ring
  have heq := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ p * 2 ^ q) hc
  have hclock := odd_mul_two_pow_right_inj ha hb heq
  omega

/-- A fixed post-first-even clock bounds the terminal height by a fixed multiple
    of the square of the shifted starting height. -/
theorem shortcutIterate_post_even_clock_growth {p l x : ℕ}
    (hp : AllOddShortcutPrefix p x) :
    2 ^ l * (shortcutStep^[p + l] x + 1) ≤ 3 ^ l * (x + 1) ^ 2 := by
  have hdiv : 2 ^ p ∣ x + 1 := by
    have hc : Nat.Coprime ((2 : ℕ) ^ p) ((3 : ℕ) ^ p) :=
      ((by decide : Nat.Coprime 2 3).pow_left p).pow_right p
    apply hc.dvd_of_dvd_mul_left
    rw [← shortcutIterate_add_one_of_allOdd hp]
    exact dvd_mul_right _ _
  have hd : 2 ^ p ≤ x + 1 := Nat.le_of_dvd (by omega) hdiv
  have h3 : (3 : ℕ) ^ p ≤ 2 ^ p * 2 ^ p := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hprefix : shortcutStep^[p] x + 1 ≤ (x + 1) ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ p)
    rw [shortcutIterate_add_one_of_allOdd hp]
    calc
      _ ≤ (2 ^ p * 2 ^ p) * (x + 1) := Nat.mul_le_mul_right _ h3
      _ ≤ (2 ^ p * (x + 1)) * (x + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
      _ = _ := by ring
  rw [Nat.add_comm p l, iterate_add_apply]
  let z := shortcutStep^[p] x
  calc
    2 ^ l * (shortcutStep^[l] z + 1) ≤ shortcutSlope l z * z + 3 ^ l :=
      (shortcutIterate_add_one_bounds l z).2
    _ ≤ 3 ^ l * z + 3 ^ l := Nat.add_le_add_right
      (Nat.mul_le_mul_right z (shortcutSlope_le_three_pow l z)) _
    _ = 3 ^ l * (z + 1) := by ring
    _ ≤ 3 ^ l * (x + 1) ^ 2 := Nat.mul_le_mul_left _ hprefix

/-- At a common hit with equal normalized offsets, the shifted starts have
    the same divisors coprime to two and three. -/
theorem shortcutShiftedCorrection_equal_offset_common_hit_dvd {s t x y d : ℕ}
    (hhit : shortcutStep^[s] x = shortcutStep^[t] y)
    (hoffset : shortcutShiftedCorrection s x * 2 ^ t =
      shortcutShiftedCorrection t y * 2 ^ s)
    (h2 : Nat.Coprime d 2) (h3 : Nat.Coprime d 3) :
    d ∣ x + 1 ↔ d ∣ y + 1 := by
  have hs := shortcutShifted_affine s x
  have ht := shortcutShifted_affine t y
  rw [hhit, shortcutSlope_eq_three_pow] at hs
  rw [shortcutSlope_eq_three_pow] at ht
  let A := 2 ^ t * 3 ^ shortcutOddCount s x
  let B := 2 ^ s * 3 ^ shortcutOddCount t y
  have hmul : A * (x + 1) = B * (y + 1) := by
    have hsum : A * (x + 1) + shortcutShiftedCorrection s x * 2 ^ t =
        B * (y + 1) + shortcutShiftedCorrection t y * 2 ^ s := by
      dsimp only [A, B]
      calc
        _ = (3 ^ shortcutOddCount s x * (x + 1) + shortcutShiftedCorrection s x) *
            2 ^ t := by ring
        _ = (3 ^ shortcutOddCount t y * (y + 1) + shortcutShiftedCorrection t y) *
            2 ^ s := by rw [← hs, ← ht]; ring
        _ = _ := by ring
    rw [hoffset] at hsum
    exact Nat.add_right_cancel hsum
  have hA : Nat.Coprime d A := (h2.pow_right t).mul_right
    (h3.pow_right (shortcutOddCount s x))
  have hB : Nat.Coprime d B := (h2.pow_right s).mul_right
    (h3.pow_right (shortcutOddCount t y))
  constructor
  · intro h
    apply hB.dvd_of_dvd_mul_left
    rw [← hmul]
    exact h.trans (dvd_mul_left _ _)
  · intro h
    apply hA.dvd_of_dvd_mul_left
    rw [hmul]
    exact h.trans (dvd_mul_left _ _)

#print axioms shortcutShiftedCorrection_first_even
#print axioms shortcutShiftedCorrection_equal_offset_post_even_clock
#print axioms shortcutIterate_post_even_clock_growth
#print axioms shortcutShiftedCorrection_equal_offset_common_hit_dvd

end CollatzConjecture
