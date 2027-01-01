import Mathlib
namespace CollatzConjecture.WalletZerothTailRates
theorem price {e d : ℕ} (h:2^d≤3^e) : 17*d≤27*e :=by
  have a:(2:ℕ)^(d*17)≤3^(e*17):=by simpa only [pow_mul] using Nat.pow_le_pow_left h 17
  have b:(3:ℕ)^(e*17)≤2^(27*e):=by
    rw [Nat.mul_comm e 17,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^17≤2^27) e
  have mixed:=a.trans b
  have le:d*17≤27*e:=by
    by_contra! bad
    have lt:=Nat.pow_lt_pow_right (by decide : 1<2) bad
    omega
  omega

theorem discount : (8/15:ℚ)^17*(8/3:ℚ)^10 < (19/20:ℚ)^17 := by norm_num

theorem cutoff4000 : (1520:ℚ)*3^156*(19/20:ℚ)^4000 < 1/10^11 :=by
  decide +kernel
#print axioms price
#print axioms discount
#print axioms cutoff4000
end CollatzConjecture.WalletZerothTailRates
