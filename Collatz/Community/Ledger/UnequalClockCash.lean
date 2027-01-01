import Mathlib
import Collatz.Community.Ledger.UnequalClockRigidity
import Collatz.Community.Ledger.UnequalClockUpperArm

/-!
# Cash on the upper arm of the halving family (n-4ee0ace044 §1)

With `K = 196609`, `v = 2^h w`, `B = (16v-2)/27` and `18 K 3^h ≤ 2^(h+r)`, the endpoint of the
upper arm `T^[h+4+r] (9B-1) = X/2^r` satisfies `2 K (X/2^r) < v` (`cash_half`), and
`v < 2B` when `v ≡ 17 (mod 27)` (`half_lt_B`); hence `K · T^[h+4+r] (9B-1) < B`
(`upper_cash`). Note `9B - 1 = (16v-5)/3`.
-/

namespace CollatzConjecture.UnequalClockCash

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockUpperArm

theorem cash_half {h w r : ℕ} (hw : 0 < w) (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r)) :
    2 * (196609 * ((3 ^ (h + 2) * w - 1) / 2 ^ r)) < 2 ^ h * w := by
  have h1 : 2 ^ r * ((3 ^ (h + 2) * w - 1) / 2 ^ r) ≤ 3 ^ (h + 2) * w - 1 := Nat.mul_div_le _ _
  have h9 : 3 ^ (h + 2) = 9 * 3 ^ h := by rw [pow_add]; ring
  have hp : 1 ≤ 3 ^ h * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 18 * 196609 * (3 ^ h * w) ≤ 2 ^ r * (2 ^ h * w) := by
    calc 18 * 196609 * (3 ^ h * w) = 18 * 196609 * 3 ^ h * w := by ring
      _ ≤ 2 ^ (h + r) * w := Nat.mul_le_mul_right _ hr
      _ = 2 ^ r * (2 ^ h * w) := by rw [pow_add]; ring
  have h3 : 2 ^ r * (2 * (196609 * ((3 ^ (h + 2) * w - 1) / 2 ^ r))) < 2 ^ r * (2 ^ h * w) := by
    generalize (3 ^ (h + 2) * w - 1) / 2 ^ r = Q at h1 ⊢
    rw [h9, mul_assoc] at h1
    have e : 2 ^ r * (2 * (196609 * Q)) = 393218 * (2 ^ r * Q) := by ring
    rw [e]
    omega
  exact Nat.lt_of_mul_lt_mul_left h3

theorem half_lt_B {v : ℕ} (hv : v % 27 = 17) : v < 2 * ((16 * v - 2) / 27) := by
  omega

/-- **The upper endpoint is paid**: `K · T^[h+4+r] ((16v-5)/3) < B = (16v-2)/27`. -/
theorem upper_cash {h w r : ℕ} (hw : 0 < w) (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r))
    (h27 : 2 ^ h * w % 27 = 17) (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) :
    196609 * T^[h + 4 + r] ((16 * (2 ^ h * w) - 5) / 3) < (16 * (2 ^ h * w) - 2) / 27 := by
  have hv : 2 ^ h * w % 3 = 2 := by omega
  rw [upper_arm hw hv hd]
  have := cash_half hw hr
  have := half_lt_B h27
  omega

end CollatzConjecture.UnequalClockCash
