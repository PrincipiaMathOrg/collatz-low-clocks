import Mathlib

/-!
# The residual prime power is below `m + 1`

Rossi n-5f80078fa9 §3: `d = ord_p 2` divides the excess `D > 0` at the end of the first run,
`D < t` (`RunExcessLt.excess_lt`), `2^t ≤ m + 1`, and `p^c ∣ 2^d - 1`. Then
`p^c < 2^d < m + 1` (and `2^d ≤ 2^D`).
-/

namespace CollatzConjecture.ResidualPrimePowerBound

theorem chain {p c d D t m : ℕ} (hd0 : 0 < d) (hd : d ∣ D) (hD : 0 < D) (hDt : D < t)
    (hm : 2 ^ t ≤ m + 1) (hpc : p ^ c ∣ 2 ^ d - 1) :
    p ^ c < 2 ^ d ∧ 2 ^ d < m + 1 := by
  have hdD : d ≤ D := Nat.le_of_dvd hD hd
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd0
  constructor
  · have : p ^ c ≤ 2 ^ d - 1 := Nat.le_of_dvd (by omega) hpc
    omega
  · calc 2 ^ d < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
      _ ≤ m + 1 := hm

end CollatzConjecture.ResidualPrimePowerBound
