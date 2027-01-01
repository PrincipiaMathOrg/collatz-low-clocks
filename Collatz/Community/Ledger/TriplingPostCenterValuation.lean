import Collatz.Community.Ledger.TriplingPostCenterMismatch

/-!
# Post-center mismatch holds: the 2-adic valuation of `3^d - 1` and the excursion bound

Continues `TriplingPostCenterMismatch` (findings n-421b5da6fb, items 1 and 3); `v₂` is Mathlib's
`multiplicity 2` on `ℕ`.

* `val_odd`, `val_even`: `v₂(3^d-1)` is `1` for odd `d` and `2 + v₂(d)` for even `d > 0`.
* `hold_le`: for `d > 0` the holding count is at most `2^n (2 + v₂(3^d-1))`.
* `sum_hold_le`: `∑_{1≤d≤R} (2 + v₂(3^d-1)) ≤ 5R`.
* `excursion_le`: the holding total of one positive excursion is at most `10 i R`.
-/
namespace CollatzConjecture.TriplingPostCenterValuation

open Finset CollatzConjecture.TriplingPostCenterMismatch

theorem mult_eq {a t : ℕ} (ha : a ≠ 0) (h1 : 2 ^ t ∣ a) (h2 : ¬ 2 ^ (t + 1) ∣ a) :
    multiplicity 2 a = t := by
  have a1 : t ≤ multiplicity 2 a := (multiplicity_dvd_iff_le ha).mp h1
  have a2 : ¬ t + 1 ≤ multiplicity 2 a := fun h => h2 ((multiplicity_dvd_iff_le ha).mpr h)
  omega

theorem mult_one : multiplicity 2 1 = 0 :=
  mult_eq one_ne_zero (by norm_num) (by norm_num)

theorem val_odd {d : ℕ} (hd : Odd d) : multiplicity 2 (3 ^ d - 1) = 1 := by
  have h3 : 3 ^ d % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hd
    rw [pow_succ, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  generalize 3 ^ d = P at h3 ⊢
  have hne : P - 1 ≠ 0 := by omega
  have e1 : 2 ^ 1 ∣ P - 1 := by
    rw [pow_one]; omega
  have e2 : ¬ 2 ^ (1 + 1) ∣ P - 1 := by
    rw [show 2 ^ (1 + 1) = 4 by norm_num]; omega
  exact mult_eq hne e1 e2

theorem val_even {d : ℕ} (hd : Even d) (h0 : d ≠ 0) :
    multiplicity 2 (3 ^ d - 1) = 2 + multiplicity 2 d := by
  have h := Nat.multiplicity_pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by norm_num)
    (by norm_num) h0 hd
  have h4 : multiplicity 2 (3 + 1) = 2 := mult_eq (by norm_num) (by norm_num) (by norm_num)
  have h2 : multiplicity 2 (3 - 1) = 1 := mult_eq (by norm_num) (by norm_num) (by norm_num)
  rw [one_pow, h4, h2] at h
  omega

theorem val_le (d : ℕ) (hpos : 0 < d) :
    multiplicity 2 (3 ^ d - 1) ≤ 1 + 2 * multiplicity 2 d := by
  rcases Nat.even_or_odd d with he | ho
  · rw [val_even he hpos.ne']
    have : 1 ≤ multiplicity 2 d :=
      (multiplicity_dvd_iff_le hpos.ne').mp (show 2 ^ 1 ∣ d by rw [pow_one]; exact he.two_dvd)
    omega
  · rw [val_odd ho]; omega

theorem sum_val_factorial (R : ℕ) :
    ∑ j ∈ range R, multiplicity 2 (j + 1) = multiplicity 2 R.factorial := by
  induction R with
  | zero => rw [range_zero, sum_empty, Nat.factorial_zero, mult_one]
  | succ R ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      Nat.multiplicity_mul (by omega : R + 1 ≠ 0) (Nat.factorial_ne_zero R), add_comm]

theorem mult_factorial_le (R : ℕ) : multiplicity 2 R.factorial ≤ R := by
  first
    | (have := Nat.Prime.sub_one_mul_multiplicity_factorial Nat.prime_two R; omega)
    | (have := Nat.Prime.sub_one_mul_multiplicity_factorial Nat.prime_two (n := R); omega)
    | (have := Nat.Prime.sub_one_mul_multiplicity_factorial (p := 2) (n := R) Nat.prime_two; omega)

theorem sum_val_le (R : ℕ) : ∑ j ∈ range R, multiplicity 2 (j + 1) ≤ R := by
  rw [sum_val_factorial]; exact mult_factorial_le R

/-- `∑_{1 ≤ d ≤ R} (2 + v₂(3^d-1)) ≤ 5R`. -/
theorem sum_hold_le (R : ℕ) :
    ∑ j ∈ range R, (2 + multiplicity 2 (3 ^ (j + 1) - 1)) ≤ 5 * R := by
  calc ∑ j ∈ range R, (2 + multiplicity 2 (3 ^ (j + 1) - 1))
      ≤ ∑ j ∈ range R, (3 + 2 * multiplicity 2 (j + 1)) :=
        sum_le_sum fun j _ => by have := val_le (j + 1) (by omega); omega
    _ = 3 * R + 2 * ∑ j ∈ range R, multiplicity 2 (j + 1) := by
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_sum, mul_comm]
    _ ≤ 5 * R := by have := sum_val_le R; omega

/-- Mismatch holding time: for `d > 0`, uniformly in the offset `z`, the expected number of bits
among the first `n` read before `d` changes is at most `2 + v₂(3^d-1)`. -/
theorem hold_le (d : ℕ) (hd : 0 < d) (n : ℕ) (z : ℤ) :
    hold d n z ≤ 2 ^ n * (2 + multiplicity 2 (3 ^ d - 1)) := by
  have h1 : 1 < 3 ^ d := Nat.one_lt_pow hd.ne' (by norm_num)
  have hne : 3 ^ d - 1 ≠ 0 := by omega
  have hN : ((3 ^ d - 1 : ℕ) : ℤ) = 3 ^ d - 1 := by
    rw [Nat.cast_sub h1.le]; simp
  have d1 : 2 ^ multiplicity 2 (3 ^ d - 1) ∣ 3 ^ d - 1 :=
    (multiplicity_dvd_iff_le hne).mpr le_rfl
  have d2 : ¬ 2 ^ (multiplicity 2 (3 ^ d - 1) + 1) ∣ 3 ^ d - 1 := fun h => by
    have := (multiplicity_dvd_iff_le hne).mp h
    omega
  have hc1 : (2 : ℤ) ^ multiplicity 2 (3 ^ d - 1) ∣ (3 ^ d - 1 : ℤ) := by
    rw [← hN]; exact_mod_cast d1
  have hc2 : ¬ (2 : ℤ) ^ (multiplicity 2 (3 ^ d - 1) + 1) ∣ (3 ^ d - 1 : ℤ) := by
    rw [← hN]
    intro hdv
    exact d2 (by exact_mod_cast hdv)
  have := hold_le_of_dvd d hd _ hc1 hc2 n z
  rw [add_comm 2]
  exact_mod_cast this

/-- One positive excursion: the visits to each exponent `1 ≤ d ≤ R`, weighted by the holding bound
`2 + v₂(3^d-1)`, total at most `10 i R` (scaled by `2^n`). -/
theorem excursion_le (R n i : ℕ) (hi : i ≤ R) :
    ∑ j ∈ range R, visits R (j + 1) n i * (2 + multiplicity 2 (3 ^ (j + 1) - 1))
      ≤ 2 ^ n * (10 * i * R) := by
  calc ∑ j ∈ range R, visits R (j + 1) n i * (2 + multiplicity 2 (3 ^ (j + 1) - 1))
      ≤ ∑ j ∈ range R, 2 ^ n * (2 * i) * (2 + multiplicity 2 (3 ^ (j + 1) - 1)) :=
        sum_le_sum fun j hj => Nat.mul_le_mul_right _
          (visits_le_two_mul R (j + 1) (by have := mem_range.mp hj; omega) n i hi)
    _ = 2 ^ n * (2 * i) * ∑ j ∈ range R, (2 + multiplicity 2 (3 ^ (j + 1) - 1)) := by
        rw [mul_sum]
    _ ≤ 2 ^ n * (2 * i) * (5 * R) := Nat.mul_le_mul_left _ (sum_hold_le R)
    _ = 2 ^ n * (10 * i * R) := by ring

#print axioms val_odd
#print axioms val_even
#print axioms hold_le
#print axioms sum_hold_le
#print axioms excursion_le
end CollatzConjecture.TriplingPostCenterValuation
