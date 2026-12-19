import Mathlib
import Collatz.Community.Ledger.PairedTwoCalls

/-!
# Two paired calls: the cofactor paid by its odd part (S46)

Companion of `PairedTwoCalls` (Lean form of n-2fd6cde767, part m-b97980ece826). The note remarks
that `P H` "is supplied whenever the odd part of `H` is below `m`". This module proves that remark
and the size condition behind it.

* `pow_two_mul_first`: `0 < h < m` and `P y` for `0 < y < m` give `P (2^a h)`.
* `two_calls_odd_part`: with `w + 1 = 9 * 3^k * (2^a * h)`, `R ≡ 1 (mod 3)` and `0 < h < m`,
  the two calls pay `6 w + 1`.
* `two_calls_scale`: `w ≤ 144 m` and `17 ≤ 3^k * 2^a` force `h < m`, so the two calls pay
  `6 w + 1` with no further hypothesis. This covers
  - `two_calls_k_two`: every odd `w ≤ 144 m` with `k ≥ 2`, that is `3^4 ∣ w + 1`;
  - `two_calls_k_one`: `k = 1` and `8 ∣ H`, that is `3^3 ∥ w + 1`, `8 ∣ (w + 1)`.

`PairedTwoCalls.two_calls_first` is the remaining boundary case `3^k 2^a = 16`
(`k = 0`, `16 ∣ H`), where `m ≡ 15 (mod 24)` excludes equality. Hypotheses are those of
`PairedTwoCalls.two_calls` throughout (`P` shortcut-invariant, strict two-premise rule `Early`
below `w`, `P w`).
-/

namespace CollatzConjecture.PairedTwoCallsScale

open PairedTwoCalls

/-- `P (2^a h)` from the earlier interval when `0 < h < m`. -/
theorem pow_two_mul_first {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {m h : ℕ}
    (first : ∀ y, 0 < y → y < m → P y) (a : ℕ) (hh : 0 < h) (hm : h < m) : P (2 ^ a * h) :=
  (invariantLabel_of_iterate_eq inv (shortcutIterate_two_pow_mul a h)).mpr (first h hh hm)

/-- **Odd part below `m`.** -/
theorem two_calls_odd_part {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m w k a h : ℕ} (early : Early P w) (first : ∀ y, 0 < y → y < m → P y)
    (hh : 0 < h) (hm : h < m) (hw : w + 1 = 9 * 3 ^ k * (2 ^ a * h))
    (hR : (2 ^ (k + 3) * (2 ^ a * h) - 1) % 3 = 1) (pw : P w) : P (6 * w + 1) :=
  two_calls inv early (Nat.mul_pos (Nat.pow_pos (by norm_num)) hh) hw hR pw
    (pow_two_mul_first inv first a hh hm)

/-- The size bound: `w ≤ 144 m` and `17 ≤ 3^k 2^a` put the odd cofactor below `m`. -/
theorem odd_part_lt {m w k a h : ℕ} (hh : 0 < h) (hwm : w ≤ 144 * m)
    (hw : w + 1 = 9 * 3 ^ k * (2 ^ a * h)) (hs : 17 ≤ 3 ^ k * 2 ^ a) : h < m := by
  have e : 9 * 3 ^ k * (2 ^ a * h) = 9 * (3 ^ k * 2 ^ a) * h := by ring
  rw [e] at hw
  have h1 : 9 * 17 * h ≤ 9 * (3 ^ k * 2 ^ a) * h :=
    Nat.mul_le_mul_right h (Nat.mul_le_mul_left 9 hs)
  omega

/-- **Scale.** `w ≤ 144 m` and `17 ≤ 3^k 2^a` suffice. -/
theorem two_calls_scale {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m w k a h : ℕ} (early : Early P w) (first : ∀ y, 0 < y → y < m → P y)
    (hh : 0 < h) (hwm : w ≤ 144 * m) (hs : 17 ≤ 3 ^ k * 2 ^ a)
    (hw : w + 1 = 9 * 3 ^ k * (2 ^ a * h))
    (hR : (2 ^ (k + 3) * (2 ^ a * h) - 1) % 3 = 1) (pw : P w) : P (6 * w + 1) :=
  two_calls_odd_part inv early first hh (odd_part_lt hh hwm hw hs) hw hR pw

/-- **Ternary order at least two.** Every odd `w ≤ 144 m` with `w + 1 = 9 * 3^k * H`, `k ≥ 2` and
`R ≡ 1 (mod 3)`. -/
theorem two_calls_k_two {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m w k H : ℕ} (early : Early P w) (first : ∀ y, 0 < y → y < m → P y)
    (hodd : w % 2 = 1) (hk : 2 ≤ k) (hH : 0 < H) (hwm : w ≤ 144 * m)
    (hw : w + 1 = 9 * 3 ^ k * H) (hR : (2 ^ (k + 3) * H - 1) % 3 = 1) (pw : P w) :
    P (6 * w + 1) := by
  have h9 : 9 ≤ 3 ^ k := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hev : H % 2 = 0 := by
    rcases Nat.even_or_odd H with ⟨t, ht⟩ | ⟨t, ht⟩
    · omega
    · exfalso
      have o9 : Odd (9 : ℕ) := ⟨4, rfl⟩
      have o3 : Odd (3 : ℕ) := ⟨1, rfl⟩
      have oH : Odd H := ⟨t, ht⟩
      have ho : Odd (9 * 3 ^ k * H) := Odd.mul (Odd.mul o9 (Odd.pow o3)) oH
      rw [← hw] at ho
      obtain ⟨u, hu⟩ := ho
      omega
  obtain ⟨h, rfl⟩ : ∃ h, H = 2 * h := ⟨H / 2, by omega⟩
  have hw' : w + 1 = 9 * 3 ^ k * (2 ^ 1 * h) := by rw [pow_one]; exact hw
  have hR' : (2 ^ (k + 3) * (2 ^ 1 * h) - 1) % 3 = 1 := by rw [pow_one]; exact hR
  exact two_calls_scale inv early first (by omega) hwm (by rw [pow_one]; omega) hw' hR' pw

/-- **Ternary order one, `8 ∣ H`.** -/
theorem two_calls_k_one {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m w h : ℕ} (early : Early P w) (first : ∀ y, 0 < y → y < m → P y)
    (hh : 0 < h) (hwm : w ≤ 144 * m) (hw : w + 1 = 9 * 3 ^ 1 * (2 ^ 3 * h))
    (hR : (2 ^ (1 + 3) * (2 ^ 3 * h) - 1) % 3 = 1) (pw : P w) : P (6 * w + 1) :=
  two_calls_scale inv early first hh hwm (by norm_num) hw hR pw

#print axioms pow_two_mul_first
#print axioms two_calls_odd_part
#print axioms odd_part_lt
#print axioms two_calls_scale
#print axioms two_calls_k_two
#print axioms two_calls_k_one

end CollatzConjecture.PairedTwoCallsScale
