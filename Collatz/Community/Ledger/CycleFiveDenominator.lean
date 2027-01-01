import Collatz.Ledger.CycleFormula

/-! The exact period-four test for the signed cycle denominator, including nonpositive D. -/

namespace CollatzConjecture.CycleFive

theorem pow_two_eq_one (n : ℕ) : (2 : ZMod 5) ^ n = 1 ↔ n % 4 = 0 := by
  have h : (2 : ZMod 5) ^ n = 2 ^ (n % 4) := by
    calc
      _ = (2 : ZMod 5) ^ (n % 4 + 4 * (n / 4)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow, mul_one]
  rw [h]
  have hr := Nat.mod_lt n (by decide : 0 < 4)
  generalize n % 4 = r at *
  interval_cases r <;> decide

theorem five_dvd_denominator_iff (w : List ℕ) :
    (5 : ℤ) ∣ cycleDenominator w ↔ (w.sum + w.length) % 4 = 0 := by
  have hu : (3 : ZMod 5) ^ w.length * 2 ^ w.length = 1 := by
    rw [← mul_pow, show (3 : ZMod 5) * 2 = 1 by decide, one_pow]
  change (↑(5 : ℕ) : ℤ) ∣ cycleDenominator w ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← pow_two_eq_one, pow_add]
  simp only [cycleDenominator, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, sub_eq_zero]
  constructor
  · intro h
    rw [h, hu]
  · intro h
    calc
      (2 : ZMod 5) ^ w.sum = 2 ^ w.sum * (3 ^ w.length * 2 ^ w.length) := by rw [hu, mul_one]
      _ = 3 ^ w.length * (2 ^ w.sum * 2 ^ w.length) := by ring
      _ = 3 ^ w.length := by rw [h, mul_one]

#print axioms pow_two_eq_one
#print axioms five_dvd_denominator_iff

end CollatzConjecture.CycleFive
