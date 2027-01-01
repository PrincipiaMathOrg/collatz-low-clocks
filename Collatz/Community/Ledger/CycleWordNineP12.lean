import Collatz.Ledger.CycleRealization

/-!
# Integral cycle words of length nine starting `1, 1, c` with `c ≥ 2`

A positive word `[1,1,c,d,e,f,g,h,i]` with `2 ≤ c` with positive cycle denominator and integral root has root
`1` (`9 < ∑ < 18`, `3^9 < 2^∑` leave `∑ ∈ {15,16,17}`; each word is checked). One piece of the
length-nine case, which by `CycleWordRotation` may assume the first exponent is `1`.
-/

namespace CollatzConjecture.CycleWordNineP12

set_option maxHeartbeats 800000000 in
theorem cycleRoot_nine_p12 (a b c d e f g h i : ℕ) (ha : a = 1) (hb : b = 1) (hc : 2 ≤ c)
    (hd' : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh0 : 0 < h) (hi0 : 0 < i)
    (hd : 0 < cycleDenominator [a, b, c, d, e, f, g, h, i])
    (hi : (cycleRoot [a, b, c, d, e, f, g, h, i]).den = 1) :
    cycleRoot [a, b, c, d, e, f, g, h, i] = 1 := by
  by_contra hroot
  have hsize := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot).2
  have hpow : (3 : ℕ) ^ 9 < 2 ^ (a + b + c + d + e + f + g + h + i) := by
    have hpow' : (3 : ℤ) ^ 9 < 2 ^ (a + b + c + d + e + f + g + h + i) := by
      simpa [cycleDenominator, Nat.add_assoc] using (sub_pos.mp hd)
    exact_mod_cast hpow'
  have hs : a + b + c + d + e + f + g + h + i < 18 := by simpa [Nat.add_assoc] using hsize
  have hl : 14 < a + b + c + d + e + f + g + h + i := by
    by_contra! hn
    have hh : (2 : ℕ) ^ (a + b + c + d + e + f + g + h + i) ≤ 2 ^ 14 :=
      Nat.pow_le_pow_right (by decide) hn
    norm_num at hpow hh
    omega
  have hdvd := (cycleRoot_den_eq_one_iff_dvd [a, b, c, d, e, f, g, h, i] hd).mp hi
  subst ha hb
  have hc' : c ≤ 9 := by omega
  have hd'' : d ≤ 10 - c := by omega
  have he' : e ≤ 11 - c - d := by omega
  have hf' : f ≤ 12 - c - d - e := by omega
  have hg' : g ≤ 13 - c - d - e - f := by omega
  have hh' : h ≤ 14 - c - d - e - f - g := by omega
  have hi' : i ≤ 15 - c - d - e - f - g - h := by omega
  have hil : 13 - c - d - e - f - g - h ≤ i := by omega
  clear hpow hsize hroot hi hd
  interval_cases c <;> interval_cases d <;> interval_cases e <;> interval_cases f <;> interval_cases g <;>
    interval_cases h <;> interval_cases i <;>
    first | norm_num [cycleDenominatorNat, wordNumerator] at hdvd

end CollatzConjecture.CycleWordNineP12
