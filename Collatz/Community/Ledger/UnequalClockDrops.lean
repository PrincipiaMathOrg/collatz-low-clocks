import Mathlib
import Collatz.Community.Ledger.UnequalClockUpperArm
import Collatz.Community.Ledger.UnequalClockCash
import Collatz.Community.Ledger.UnequalClockBothPaid

/-!
# The reduced starts `N₀ = 4B-1` and `N₁ = 2v-1` drop (n-4ee0ace044 §2)

With `v = 2^h w = 17 + 243k`, `B = 10 + 144k`, `X = 3^(h+2) w - 1`, `2^r ∣ X`, `r ≥ 2`:
* `T² (4B-1) = 9B-1`, so `T^(h+6+r) (4B-1) = X / 2^r`;
* `T^(h+1) (2v-1) = Y = 3^(h+1) w - 1`, `T² Y = X/4`, so `T^(h+1+r) (2v-1) = X / 2^r`;
* under the clock `18·196609·3^h ≤ 2^(h+r)` both values are below their starts
  (`196609 · X/2^r < v/2`). Stated for the core `shortcutStep`.
-/

namespace CollatzConjecture.UnequalClockDrops

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockUpperArm

theorem two_steps (k : ℕ) : T^[2] (39 + 576 * k) = 89 + 1296 * k := by
  show T (T (39 + 576 * k)) = 89 + 1296 * k
  have t1 : T (39 + 576 * k) = 59 + 864 * k := by
    unfold T; rw [if_neg (by omega)]; omega
  rw [t1]; unfold T; rw [if_neg (by omega)]; omega

theorem N0_path {h w r k : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) :
    T^[h + 6 + r] (39 + 576 * k) = (3 ^ (h + 2) * w - 1) / 2 ^ r := by
  have h3 : 2 ^ h * w % 3 = 2 := by omega
  have := upper_arm hw h3 hd
  have e1 : (16 * (2 ^ h * w) - 5) / 3 = 89 + 1296 * k := by omega
  rw [e1] at this
  rw [show h + 6 + r = (h + 4 + r) + 2 by omega, Function.iterate_add_apply, two_steps, this]

theorem N1_path {h w r : ℕ} (hw : 0 < w) (hr2 : 2 ≤ r) (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) :
    T^[h + 1 + r] (2 ^ (h + 1) * w - 1) = (3 ^ (h + 2) * w - 1) / 2 ^ r := by
  obtain ⟨q, hq⟩ := hd
  have hX : (3 ^ (h + 2) * w - 1) / 2 ^ r = q := by
    rw [hq]; exact Nat.mul_div_cancel_left q (by positivity)
  rw [hX, show h + 1 + r = (r - 2) + (2 + (h + 1)) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, odd_chain (h + 1) w hw]
  have hP : 1 ≤ 3 ^ (h + 1) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e3 : 3 ^ (h + 2) * w = 3 * (3 ^ (h + 1) * w) := by rw [pow_succ]; ring
  have e4 : 2 ^ r = 4 * 2 ^ (r - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  rw [e3, e4, mul_assoc] at hq
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ (r - 2) * q = Q := ⟨_, rfl⟩
  rw [hQ] at hq
  generalize 3 ^ (h + 1) * w = P at hq hP ⊢
  have t1 : T (P - 1) = (P - 1) / 2 := by unfold T; rw [if_pos (by omega)]
  have t2 : T ((P - 1) / 2) = Q := by unfold T; rw [if_neg (by omega)]; omega
  show T^[r - 2] (T (T (P - 1))) = q
  rw [t1, t2, ← hQ, halve]

theorem r_ge_two {h r : ℕ} (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r)) : 2 ≤ r := by
  by_contra hlt
  have h1 : 2 ^ (h + r) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by norm_num) h
  have h0 : 0 < 2 ^ h := by positivity
  rw [pow_succ] at h1
  omega

/-- **Both reduced starts drop**, in core `shortcutStep`. -/
theorem drops {h w r k : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r)) (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) :
    shortcutStep^[h + 6 + r] (39 + 576 * k) < 39 + 576 * k ∧
    shortcutStep^[h + 1 + r] (33 + 486 * k) < 33 + 486 * k := by
  have hc := UnequalClockCash.cash_half hw hr
  rw [hv] at hc
  have e5 : 2 ^ (h + 1) * w = 2 * (2 ^ h * w) := by ring
  have e2 : 33 + 486 * k = 2 ^ (h + 1) * w - 1 := by omega
  rw [← UnequalClockBothPaid.T_eq, N0_path hw hv hd, e2, N1_path hw (r_ge_two hr) hd, ← e2]
  constructor <;> omega

end CollatzConjecture.UnequalClockDrops
