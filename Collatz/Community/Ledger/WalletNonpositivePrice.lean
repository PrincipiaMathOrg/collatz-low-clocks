import Mathlib

namespace CollatzConjecture.WalletNonpositivePrice

def cap : ℚ := 2^225/3^149

private theorem compare_powers (e z : ℕ) :
    (2:ℚ)^(e+z) / 3^e = 2^z / (3/2:ℚ)^e := by
  rw [pow_add,div_pow]
  field_simp
  <;> ring

theorem at_most_67 {d e f z b : ℕ} (split : d=f+z) (phase : f+2=e+b)
    (den : e≤131) (price : (2:ℚ)^d/3^e≤cap) : z≤67 := by
  have clocks : e+z ≤ d+2 := by omega
  have both : 2^z / (3/2:ℚ)^e ≤ 4*cap := by
    rw [←compare_powers]
    calc
      (2:ℚ)^(e+z)/3^e ≤ (2:ℚ)^(d+2) / 3^e := div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) clocks) (by positivity)
      _ = 4*((2:ℚ)^d/3^e) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left price (by norm_num)
  by_contra! large
  have large' : 68≤z := large
  have num : (2:ℚ)^68 ≤ 2^z := pow_le_pow_right₀ (by norm_num) large'
  have bound := (div_le_iff₀ (show 0<(3/2:ℚ)^e by positivity)).mp both
  have inc : (3/2:ℚ)^e ≤ (3/2:ℚ)^131 := pow_le_pow_right₀ (by norm_num) den
  have contradiction := num.trans (bound.trans (mul_le_mul_of_nonneg_left inc (by norm_num [cap] : 0≤4*cap)))
  norm_num [cap] at contradiction

theorem size {a d e f z b : ℕ} (split : d=f+z) (phase : f+2=e+b) (den : e≤131)
    (price : (2:ℚ)^d/3^e ≤ cap)
    (drift : (3:ℚ)^f * 4^z * (9*a) ≤ 2^f * 9^z * (6*3^b)) : a≤7 := by
  have zp := at_most_67 split phase den price
  have eq : (3:ℚ)^f*9=3^b*3^e := by
    calc
      (3:ℚ)^f*9=(3:ℚ)^(f+2) := by rw [pow_add] <;> norm_num
      _=(3:ℚ)^(e+b) := by rw [phase]
      _=(3:ℚ)^b*3^e := by rw [pow_add] <;> ring
  have cash : (a:ℚ) ≤ 6*(2^d/3^e)*(9/8:ℚ)^z := by
    have adjust : 6*((2:ℚ)^d/3^e)*(9/8:ℚ)^z =
        (2^f*9^z*6)/(3^e*4^z) := by
      rw [split,pow_add,div_pow,show (8:ℚ)^z=4^z*2^z by rw [←mul_pow];norm_num]
      field_simp
      <;> ring
    rw [adjust]
    apply (le_div_iff₀ (show 0<(3:ℚ)^e*4^z by positivity)).mpr
    have scaled : (a:ℚ)*(3^e*4^z)*3^b ≤ (2^f*9^z*6)*3^b := by
      calc
        (a:ℚ)*(3^e*4^z)*3^b=((3:ℚ)^b*3^e)*4^z*a := by ring
        _=(3:ℚ)^f*4^z*(9*a) := by rw [←eq];ring
        _≤(2:ℚ)^f*9^z*(6*3^b) := drift
        _=_ := by ring
    exact le_of_mul_le_mul_right scaled (by positivity : 0<(3:ℚ)^b)
  have ratio : (9/8:ℚ)^z ≤ (9/8)^67 := pow_le_pow_right₀ (by norm_num) zp
  have upper : (a:ℚ)≤6*cap*(9/8)^67 :=
    cash.trans (mul_le_mul (mul_le_mul_of_nonneg_left price (by norm_num)) ratio (by positivity) (by norm_num [cap]))
  by_contra! ha
  have bad : (8:ℚ)≤a := by exact_mod_cast ha
  exact (show ¬(8:ℚ)≤6*cap*(9/8)^67 by norm_num [cap]) (bad.trans upper)
#print axioms at_most_67
#print axioms size
end CollatzConjecture.WalletNonpositivePrice
