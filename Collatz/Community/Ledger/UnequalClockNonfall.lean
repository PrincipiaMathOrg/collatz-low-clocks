import Mathlib
import Collatz.Community.Ledger.UnequalClockRigidity
import Collatz.Community.Ledger.UnequalClockLowerTrace
import Collatz.Community.Ledger.UnequalClockSurvival

/-!
# Nonfall of `N₂` through the whole halving clock (n-4ee0ace044 §2)

With `X = 3^(h+2) w - 1`, `2^r ∣ X`, `r < h`, `h ≥ 30`, every iterate `T^[i] Z`, `i ≤ r`, of
`Z = (X-80)/81 = 3^(h-2) w - 1` is at least `2^(h-2) w = N₂ + 1`, so the start
`N₂ = 2^(h-2) w - 1` does not fall within `h - 2 + r` steps
(`from_N2` gives `T^[h-2] N₂ = Z`). Clocks `i ≤ 10` use `x ≤ 2^i T^i x` and
`2^(h+8) + 1 ≤ 3^(h-2)`; clocks `11 ≤ i ≤ r` are `UnequalClockSurvival`.
-/

namespace CollatzConjecture.UnequalClockNonfall

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockLowerTrace
  CollatzConjecture.UnequalClockSurvival

theorem le_two_pow_mul (i x : ℕ) : x ≤ 2 ^ i * T^[i] x := by
  rw [affine]
  have : 1 ≤ 3 ^ oc x i := Nat.one_le_pow _ _ (by norm_num)
  nlinarith [Nat.zero_le (jay x i)]

theorem key_head {h : ℕ} (hh : 30 ≤ h) : 2 ^ (h + 8) + 1 ≤ 3 ^ (h - 2) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hh
  have e1 : 2 ^ (30 + e + 8) = 274877906944 * 2 ^ e := by
    rw [show 30 + e + 8 = 38 + e by ring, pow_add]; norm_num
  have e2 : 3 ^ (30 + e - 2) = 22876792454961 * 3 ^ e := by
    rw [show 30 + e - 2 = 28 + e by omega, pow_add]; norm_num
  have p : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) e
  have p1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  rw [e1, e2]
  omega

theorem survive_head {h w i : ℕ} (hh : 30 ≤ h) (hw : 0 < w) (hi : i ≤ 10) :
    2 ^ (h - 2) * w ≤ T^[i] (3 ^ (h - 2) * w - 1) := by
  have h1 := le_two_pow_mul i (3 ^ (h - 2) * w - 1)
  have key := key_head hh
  have h2 : 2 ^ i * (2 ^ (h - 2) * w) ≤ 2 ^ (h + 8) * w := by
    rw [← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : 2 ^ (h + 8) * w + w ≤ 3 ^ (h - 2) * w := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ key
  have h4 : 2 ^ i * (2 ^ (h - 2) * w) ≤ 2 ^ i * T^[i] (3 ^ (h - 2) * w - 1) := by omega
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)

/-- **Nonfall through the clock.** For every `i ≤ r`, `2^(h-2) w ≤ T^[i] Z`. -/
theorem nonfall {h w r i : ℕ} (hh : 30 ≤ h) (hw : 0 < w) (hrh : r < h)
    (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) (hi : i ≤ r) :
    2 ^ (h - 2) * w ≤ T^[i] ((3 ^ (h + 2) * w - 1 - 80) / 81) := by
  rcases Nat.lt_or_ge i 11 with hi11 | hi11
  · have hZ : (3 ^ (h + 2) * w - 1 - 80) / 81 = 3 ^ (h - 2) * w - 1 := by
      have e : 3 ^ (h + 2) = 81 * 3 ^ (h - 2) := by
        rw [show h + 2 = 4 + (h - 2) by omega, pow_add]; norm_num
      have hp : 1 ≤ 3 ^ (h - 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [e, mul_assoc]; omega
    rw [hZ]; exact survive_head hh hw (by omega)
  · obtain ⟨k, hk | hk⟩ : ∃ k, i = 11 + 2 * k ∨ i = 12 + 2 * k := ⟨(i - 11) / 2, by omega⟩
    · subst hk; exact survive_even hw hrh hd hi
    · subst hk; exact survive_odd hw hrh hd hi

/-- **From `N₂`.** The start `N₂ = 2^(h-2) w - 1` reaches `Z` after `h-2` steps and its
iterates at clocks `h - 2 + i`, `i ≤ r`, stay `≥ N₂ + 1`. -/
theorem nonfall_N2 {h w r i : ℕ} (hh : 30 ≤ h) (hw : 0 < w) (hrh : r < h)
    (hd : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) (hi : i ≤ r) :
    2 ^ (h - 2) * w ≤ T^[i + (h - 2)] (2 ^ (h - 2) * w - 1) := by
  rw [Function.iterate_add_apply, from_N2 hw (by omega)]
  exact nonfall hh hw hrh hd hi

end CollatzConjecture.UnequalClockNonfall
