import Collatz.Ledger.CycleRealization

/-!
# Integral cycle words of length eight

A positive word of length eight with positive cycle denominator and integral root has root `1`
(the range `8 < ∑ < 16` and `3^8 < 2^∑` leave `∑ ∈ {13, 14, 15}`; each word is checked).
-/

namespace CollatzConjecture.CycleWordEight

set_option maxHeartbeats 400000000 in
theorem cycleRoot_eight_den_one (a b c d e f g h : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd' : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh0 : 0 < h)
    (hd : 0 < cycleDenominator [a, b, c, d, e, f, g, h])
    (hi : (cycleRoot [a, b, c, d, e, f, g, h]).den = 1) :
    cycleRoot [a, b, c, d, e, f, g, h] = 1 := by
  by_contra hroot
  have hsize := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot).2
  have hpow : (3 : ℕ) ^ 8 < 2 ^ (a + b + c + d + e + f + g + h) := by
    have hpow' : (3 : ℤ) ^ 8 < 2 ^ (a + b + c + d + e + f + g + h) := by
      simpa [cycleDenominator, Nat.add_assoc] using (sub_pos.mp hd)
    exact_mod_cast hpow'
  have hs : a + b + c + d + e + f + g + h < 16 := by simpa [Nat.add_assoc] using hsize
  have hl : 12 < a + b + c + d + e + f + g + h := by
    by_contra! hn
    have hh : (2 : ℕ) ^ (a + b + c + d + e + f + g + h) ≤ 2 ^ 12 :=
      Nat.pow_le_pow_right (by decide) hn
    norm_num at hpow hh
    omega
  have hdvd := (cycleRoot_den_eq_one_iff_dvd [a, b, c, d, e, f, g, h] hd).mp hi
  have ha' : a ≤ 8 := by omega
  have hb' : b ≤ 9 - a := by omega
  have hc' : c ≤ 10 - a - b := by omega
  have hd'' : d ≤ 11 - a - b - c := by omega
  have he' : e ≤ 12 - a - b - c - d := by omega
  have hf' : f ≤ 13 - a - b - c - d - e := by omega
  have hg' : g ≤ 14 - a - b - c - d - e - f := by omega
  have hh' : h ≤ 15 - a - b - c - d - e - f - g := by omega
  have hhl : 13 - a - b - c - d - e - f - g ≤ h := by omega
  clear hpow hsize
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    interval_cases e <;> interval_cases f <;> interval_cases g <;> interval_cases h <;>
    first | omega | norm_num [cycleDenominatorNat, wordNumerator] at hdvd

end CollatzConjecture.CycleWordEight
