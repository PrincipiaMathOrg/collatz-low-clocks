import Collatz.Ledger.CycleRealization

/-!
# Integral cycle words of length seven

A positive word of length seven with positive cycle denominator and integral root has root `1`
(the range `7 < ∑ < 14` and `3^7 < 2^∑` leave `∑ ∈ {12, 13}`; each word is checked).
-/

namespace CollatzConjecture.CycleWordSeven

set_option maxHeartbeats 100000000 in
theorem cycleRoot_seven_den_one (a b c d e f g : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd' : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hd : 0 < cycleDenominator [a, b, c, d, e, f, g])
    (hi : (cycleRoot [a, b, c, d, e, f, g]).den = 1) : cycleRoot [a, b, c, d, e, f, g] = 1 := by
  by_contra hroot
  have hsize := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot).2
  have hpow : (3 : ℕ) ^ 7 < 2 ^ (a + b + c + d + e + f + g) := by
    have hpow' : (3 : ℤ) ^ 7 < 2 ^ (a + b + c + d + e + f + g) := by
      simpa [cycleDenominator, Nat.add_assoc] using (sub_pos.mp hd)
    exact_mod_cast hpow'
  have hs : a + b + c + d + e + f + g < 14 := by simpa [Nat.add_assoc] using hsize
  have hl : 11 < a + b + c + d + e + f + g := by
    by_contra! hn
    have hh : (2 : ℕ) ^ (a + b + c + d + e + f + g) ≤ 2 ^ 11 :=
      Nat.pow_le_pow_right (by decide) hn
    norm_num at hpow hh
    omega
  have hdvd := (cycleRoot_den_eq_one_iff_dvd [a, b, c, d, e, f, g] hd).mp hi
  have ha' : a ≤ 7 := by omega
  have hb' : b ≤ 8 - a := by omega
  have hc' : c ≤ 9 - a - b := by omega
  have hd'' : d ≤ 10 - a - b - c := by omega
  have he' : e ≤ 11 - a - b - c - d := by omega
  have hf' : f ≤ 12 - a - b - c - d - e := by omega
  have hg' : g ≤ 13 - a - b - c - d - e - f := by omega
  clear hpow hsize
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    interval_cases e <;> interval_cases f <;> interval_cases g <;>
    first | omega | norm_num [cycleDenominatorNat, wordNumerator] at hdvd

end CollatzConjecture.CycleWordSeven
