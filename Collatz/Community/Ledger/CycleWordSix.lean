import Collatz.Ledger.CycleRealization

/-!
# Integral cycle words of length six

A positive word `[a,b,c,d,e,f]` with positive cycle denominator and integral root has root `1`
(the range `6 < ∑ < 12` and `3^6 < 2^∑` leave `∑ ∈ {10, 11}`; each word is checked).
Companion of `CycleWordFive.cycleRoot_five_den_one`.
-/

namespace CollatzConjecture.CycleWordSix

set_option maxHeartbeats 40000000 in
theorem cycleRoot_six_den_one (a b c d e f : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd' : 0 < d) (he : 0 < e) (hf : 0 < f) (hd : 0 < cycleDenominator [a, b, c, d, e, f])
    (hi : (cycleRoot [a, b, c, d, e, f]).den = 1) : cycleRoot [a, b, c, d, e, f] = 1 := by
  by_contra hroot
  have hsize := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot).2
  have hpow : (3 : ℕ) ^ 6 < 2 ^ (a + b + c + d + e + f) := by
    have hpow' : (3 : ℤ) ^ 6 < 2 ^ (a + b + c + d + e + f) := by
      simpa [cycleDenominator, Nat.add_assoc] using (sub_pos.mp hd)
    exact_mod_cast hpow'
  have hs : a + b + c + d + e + f < 12 := by simpa [Nat.add_assoc] using hsize
  have hl : 9 < a + b + c + d + e + f := by
    by_contra! hn
    have hh : (2 : ℕ) ^ (a + b + c + d + e + f) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hn
    norm_num at hpow hh
    omega
  have hdvd := (cycleRoot_den_eq_one_iff_dvd [a, b, c, d, e, f] hd).mp hi
  have ha' : a ≤ 6 := by omega
  have hb' : b ≤ 7 - a := by omega
  have hc' : c ≤ 8 - a - b := by omega
  have hd'' : d ≤ 9 - a - b - c := by omega
  have he' : e ≤ 10 - a - b - c - d := by omega
  have hf' : f ≤ 11 - a - b - c - d - e := by omega
  clear hpow hsize
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    interval_cases e <;> interval_cases f <;>
    first | omega | norm_num [cycleDenominatorNat, wordNumerator] at hdvd

end CollatzConjecture.CycleWordSix
