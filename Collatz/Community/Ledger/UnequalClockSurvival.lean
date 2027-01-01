import Mathlib
import Collatz.Community.Ledger.UnequalClockRigidity
import Collatz.Community.Ledger.UnequalClockLowerTrace

/-!
# Survival of `N₂` through the halving clock (n-4ee0ace044 §2)

With `X = 3^(h+2) w - 1`, `2^r ∣ X`, `r < h`, the trajectory from `Z = (X-80)/81` (reached
from `N₂ = 2^(h-2) w - 1` after `h-2` odd steps, `UnequalClockLowerTrace.from_N2`) never falls
below `N₂ + 1 = 2^(h-2) w` at any clock `11 ≤ i ≤ r`: `survive_even` (`i = 11 + 2k`) and
`survive_odd` (`i = 12 + 2k`). The inequalities behind them are
`2^(h+9+2k) + 3^k ≤ 3^(h+2+k)` for `2k+12 ≤ h` and
`2^(h+10+2k) + 3^(k+1) ≤ 3^(h+3+k)` for `2k+13 ≤ h`.
-/

namespace CollatzConjecture.UnequalClockSurvival

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockLowerTrace

theorem key_even {h k : ℕ} (hk : 2 * k + 12 ≤ h) : 2 ^ (h + 9 + 2 * k) + 3 ^ k ≤ 3 ^ (h + 2 + k) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : 2 ^ (2 * k + 12 + e + 9 + 2 * k) = 2097152 * ((2 ^ 4) ^ k * 2 ^ e) := by
    rw [← pow_mul, ← pow_add, show (2097152 : ℕ) = 2 ^ 21 by norm_num, ← pow_add]
    congr 1; ring
  have e2 : 3 ^ (2 * k + 12 + e + 2 + k) = 4782969 * ((3 ^ 3) ^ k * 3 ^ e) := by
    rw [← pow_mul, ← pow_add, show (4782969 : ℕ) = 3 ^ 14 by norm_num, ← pow_add]
    congr 1; ring
  have p1 : (2 ^ 4) ^ k ≤ (3 ^ 3) ^ k := Nat.pow_le_pow_left (by norm_num) k
  have p2 : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) e
  have p3 : 3 ^ k ≤ (3 ^ 3) ^ k := Nat.pow_le_pow_left (by norm_num) k
  have p4 : 0 < 3 ^ e := by positivity
  have m1 : (2 ^ 4) ^ k * 2 ^ e ≤ (3 ^ 3) ^ k * 3 ^ e := Nat.mul_le_mul p1 p2
  have m2 : 3 ^ k ≤ (3 ^ 3) ^ k * 3 ^ e := p3.trans (Nat.le_mul_of_pos_right _ p4)
  rw [e1, e2]
  omega

theorem key_odd {h k : ℕ} (hk : 2 * k + 13 ≤ h) :
    2 ^ (h + 10 + 2 * k) + 3 ^ (k + 1) ≤ 3 ^ (h + 3 + k) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : 2 ^ (2 * k + 13 + e + 10 + 2 * k) = 8388608 * ((2 ^ 4) ^ k * 2 ^ e) := by
    rw [← pow_mul, ← pow_add, show (8388608 : ℕ) = 2 ^ 23 by norm_num, ← pow_add]
    congr 1; ring
  have e2 : 3 ^ (2 * k + 13 + e + 3 + k) = 43046721 * ((3 ^ 3) ^ k * 3 ^ e) := by
    rw [← pow_mul, ← pow_add, show (43046721 : ℕ) = 3 ^ 16 by norm_num, ← pow_add]
    congr 1; ring
  have e3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
  have p1 : (2 ^ 4) ^ k ≤ (3 ^ 3) ^ k := Nat.pow_le_pow_left (by norm_num) k
  have p2 : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) e
  have p3 : 3 ^ k ≤ (3 ^ 3) ^ k := Nat.pow_le_pow_left (by norm_num) k
  have p4 : 0 < 3 ^ e := by positivity
  have m1 : (2 ^ 4) ^ k * 2 ^ e ≤ (3 ^ 3) ^ k * 3 ^ e := Nat.mul_le_mul p1 p2
  have m2 : 3 ^ k ≤ (3 ^ 3) ^ k * 3 ^ e := p3.trans (Nat.le_mul_of_pos_right _ p4)
  rw [e1, e2, e3]
  omega

/-- **Survival at even offsets** `i = 11 + 2k ≤ r`. -/
theorem survive_even {h w r k : ℕ} (hw : 0 < w) (hrh : r < h)
    (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) (hk : 11 + 2 * k ≤ r) :
    2 ^ (h - 2) * w ≤ T^[11 + 2 * k] ((3 ^ (h + 2) * w - 1 - 80) / 81) := by
  rw [trace_even hd (X_mod hw (by omega)) hk]
  have hm : 2 ^ (11 + 2 * k) ∣ 3 ^ (h + 2) * w - 1 := (pow_dvd_pow 2 hk).trans hd
  obtain ⟨Y, hY⟩ := hm
  rw [hY, Nat.mul_div_cancel_left _ (by positivity)]
  have hp : 1 ≤ 3 ^ (h + 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX1 : 2 ^ (11 + 2 * k) * Y + 1 = 3 ^ (h + 2) * w := by omega
  have key := key_even (h := h) (k := k) (by omega)
  have f1 : 2 ^ (h + 9 + 2 * k) * w + 3 ^ k * w ≤ 3 ^ (h + 2 + k) * w := by
    rw [← add_mul]; exact Nat.mul_le_mul_right w key
  have f2 : 3 ^ (h + 2 + k) * w = 3 ^ k * (2 ^ (11 + 2 * k) * Y) + 3 ^ k := by
    rw [pow_add 3 (h + 2) k, mul_comm (3 ^ (h + 2)) (3 ^ k), mul_assoc, ← hX1]; ring
  have f3 : 3 ^ k ≤ 3 ^ k * w := Nat.le_mul_of_pos_right _ hw
  have f4 : 2 ^ (11 + 2 * k) * (2 ^ (h - 2) * w) = 2 ^ (h + 9 + 2 * k) * w := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  have f5 : 2 ^ (11 + 2 * k) * (3 ^ k * Y + 1) = 3 ^ k * (2 ^ (11 + 2 * k) * Y) + 2 ^ (11 + 2 * k) := by
    ring
  have hmul : 2 ^ (11 + 2 * k) * (2 ^ (h - 2) * w) ≤ 2 ^ (11 + 2 * k) * (3 ^ k * Y + 1) := by
    rw [f4, f5]
    generalize 3 ^ k * (2 ^ (11 + 2 * k) * Y) = P at f2 ⊢
    generalize 3 ^ k * w = Q at f1 f3
    generalize 3 ^ (h + 2 + k) * w = R at f1 f2
    generalize 2 ^ (h + 9 + 2 * k) * w = S at f1 ⊢
    generalize 2 ^ (11 + 2 * k) = U at ⊢
    generalize 3 ^ k = A at f2 f3
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- **Survival at odd offsets** `i = 12 + 2k ≤ r`. -/
theorem survive_odd {h w r k : ℕ} (hw : 0 < w) (hrh : r < h)
    (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) (hk : 12 + 2 * k ≤ r) :
    2 ^ (h - 2) * w ≤ T^[12 + 2 * k] ((3 ^ (h + 2) * w - 1 - 80) / 81) := by
  rw [trace_odd hd (X_mod hw (by omega)) hk]
  have hm : 2 ^ (12 + 2 * k) ∣ 3 ^ (h + 2) * w - 1 := (pow_dvd_pow 2 hk).trans hd
  obtain ⟨Y, hY⟩ := hm
  rw [hY, Nat.mul_div_cancel_left _ (by positivity)]
  have hp : 1 ≤ 3 ^ (h + 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX1 : 2 ^ (12 + 2 * k) * Y + 1 = 3 ^ (h + 2) * w := by omega
  have key := key_odd (h := h) (k := k) (by omega)
  have f1 : 2 ^ (h + 10 + 2 * k) * w + 3 ^ (k + 1) * w ≤ 3 ^ (h + 3 + k) * w := by
    rw [← add_mul]; exact Nat.mul_le_mul_right w key
  have f2 : 3 ^ (h + 3 + k) * w = 3 ^ (k + 1) * (2 ^ (12 + 2 * k) * Y) + 3 ^ (k + 1) := by
    rw [show h + 3 + k = (h + 2) + (k + 1) by ring, pow_add 3 (h + 2) (k + 1),
      mul_comm (3 ^ (h + 2)) (3 ^ (k + 1)), mul_assoc, ← hX1]; ring
  have f3 : 3 ^ (k + 1) ≤ 3 ^ (k + 1) * w := Nat.le_mul_of_pos_right _ hw
  have f4 : 2 ^ (12 + 2 * k) * (2 ^ (h - 2) * w) = 2 ^ (h + 10 + 2 * k) * w := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  have f5 : 2 ^ (12 + 2 * k) * (3 ^ (k + 1) * Y + 2) =
      3 ^ (k + 1) * (2 ^ (12 + 2 * k) * Y) + 2 * 2 ^ (12 + 2 * k) := by
    ring
  have hmul : 2 ^ (12 + 2 * k) * (2 ^ (h - 2) * w) ≤ 2 ^ (12 + 2 * k) * (3 ^ (k + 1) * Y + 2) := by
    rw [f4, f5]
    generalize 3 ^ (k + 1) * (2 ^ (12 + 2 * k) * Y) = P at f2 ⊢
    generalize 3 ^ (k + 1) * w = Q at f1 f3
    generalize 3 ^ (h + 3 + k) * w = R at f1 f2
    generalize 2 ^ (h + 10 + 2 * k) * w = S at f1 ⊢
    generalize 2 ^ (12 + 2 * k) = U at ⊢
    generalize 3 ^ (k + 1) = A at f2 f3
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

end CollatzConjecture.UnequalClockSurvival
