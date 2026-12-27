import Mathlib

/-!
# m-zero stopped tail needs high valuation

For naturals `h d s q v` with `19 ≤ h`, `3^(h+2+d) < 2^s` and the
Stopped inequality `2^(h+6+s+2*q) ≤ 3^(h+4+d) * 2^v`, conclude
`2*q+22 ≤ v`. Here `v` is `v2(w-1)`; this isolates the only branch
where the full source word might be Stopped. It feeds the
noDivergentOrbit chain through StepOnS; it does not prove StepOnS,
and neither open step is discharged. No real logarithms are used.
-/

namespace CollatzConjecture.StoppedTailValuation

theorem high_valuation {h d s q v : ℕ} (hh : 19 ≤ h)
    (hlt : 3 ^ (h + 2 + d) < 2 ^ s)
    (hstop : 2 ^ (h + 6 + s + 2 * q) ≤ 3 ^ (h + 4 + d) * 2 ^ v) :
    2 * q + 22 ≤ v := by
  by_contra hcon
  have hv : v ≤ 2 * q + 21 := by omega
  have h1 : 3 ^ (h + 4 + d) < 2 ^ (s + 4) := by
    have e : 3 ^ (h + 4 + d) = 9 * 3 ^ (h + 2 + d) := by
      rw [show h + 4 + d = (h + 2 + d) + 2 by omega, pow_add]
      ring
    have e2 : (2 : ℕ) ^ (s + 4) = 16 * 2 ^ s := by
      rw [pow_add]
      ring
    rw [e, e2]
    exact lt_of_lt_of_le
      (mul_lt_mul_of_pos_left hlt (show 0 < 9 by norm_num))
      (Nat.mul_le_mul_right (2 ^ s) (show 9 ≤ 16 by norm_num))
  have h2 : (2 : ℕ) ^ v ≤ 2 ^ (2 * q + 21) :=
    Nat.pow_le_pow_right (by norm_num) hv
  have h3 : 3 ^ (h + 4 + d) * 2 ^ v < 2 ^ (s + 4) * 2 ^ (2 * q + 21) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ h2)
      (mul_lt_mul_of_pos_right h1 (pow_pos (by norm_num) _))
  have h4 : (2 : ℕ) ^ (s + 4) * 2 ^ (2 * q + 21) ≤ 2 ^ (h + 6 + s + 2 * q) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact absurd hstop (not_le_of_gt (lt_of_lt_of_le h3 h4))

end CollatzConjecture.StoppedTailValuation
