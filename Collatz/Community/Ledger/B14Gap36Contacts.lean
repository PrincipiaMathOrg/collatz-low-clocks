import Collatz.Ledger.MixedResiduesMore

/-!
Guarded B14 4683 gap-36 pair (n-d428bcd73c):
`B = 52537633141452562 + 739537035580145664 u`, `C = 486459566124562 + 6847565144260608 u`,
arm pairs at clocks 51 (for `B`) and 49 (for `C`):
* `u ≡ 7222 (mod 131072)`: straight, `T^[51] B = T^[49] C` and `T^[51] (9B-1) = T^[49] (9C-1)`;
* `u ≡ 32402 (mod 131072)`: crossed, `T^[51] B = T^[49] (9C-1)` and `T^[51] (9B-1) = T^[49] C`.

On `u = r + 131072 k` the slopes in `k` are `2^51 · 3^16` (B) and `2^49 · 3^13` (C), so
`shortcutIterate_add_pow` moves each arm by a pure power of 3; the gains match
(straight: `3^42`, `3^39`; crossed: `3^40`, `3^41`), and the `k = 0` contacts are
kernel checks.  Any shortcut-invariant predicate therefore agrees across each pair.
-/

namespace CollatzConjecture.B14Gap36Contacts

open CollatzConjecture

theorem nine_sub (A X : ℕ) (hA : 1 ≤ A) (c : ℕ) :
    9 * (A + 2 ^ c * X) - 1 = (9 * A - 1) + 2 ^ c * (9 * X) := by
  rw [show 2 ^ c * (9 * X) = 9 * (2 ^ c * X) by ring]
  generalize 2 ^ c * X = Y
  omega

def B1 : ℕ := 5340989008592953437970
def C1 : ℕ := 49453601931416235538
def B2 : ℕ := 23962531564501021257490
def C2 : ℕ := 221875292263898344978

theorem B1_eq (k : ℕ) :
    52537633141452562 + 739537035580145664 * (7222 + 131072 * k) = B1 + 2 ^ 51 * (3 ^ 16 * k) := by
  unfold B1; ring
theorem C1_eq (k : ℕ) :
    486459566124562 + 6847565144260608 * (7222 + 131072 * k) = C1 + 2 ^ 49 * (3 ^ 13 * k) := by
  unfold C1; ring
theorem B2_eq (k : ℕ) :
    52537633141452562 + 739537035580145664 * (32402 + 131072 * k) = B2 + 2 ^ 51 * (3 ^ 16 * k) := by
  unfold B2; ring
theorem C2_eq (k : ℕ) :
    486459566124562 + 6847565144260608 * (32402 + 131072 * k) = C2 + 2 ^ 49 * (3 ^ 13 * k) := by
  unfold C2; ring

theorem s1 : shortcutStep^[51] B1 = shortcutStep^[49] C1 := by decide +kernel
theorem s2 : shortcutStep^[51] (9 * B1 - 1) = shortcutStep^[49] (9 * C1 - 1) := by decide +kernel
theorem x1 : shortcutStep^[51] B2 = shortcutStep^[49] (9 * C2 - 1) := by decide +kernel
theorem x2 : shortcutStep^[51] (9 * B2 - 1) = shortcutStep^[49] C2 := by decide +kernel

theorem sl_B1 : shortcutSlope 51 B1 = 3 ^ 26 := by decide +kernel
theorem sl_9B1 : shortcutSlope 51 (9 * B1 - 1) = 3 ^ 21 := by decide +kernel
theorem sl_C1 : shortcutSlope 49 C1 = 3 ^ 29 := by decide +kernel
theorem sl_9C1 : shortcutSlope 49 (9 * C1 - 1) = 3 ^ 24 := by decide +kernel
theorem sl_B2 : shortcutSlope 51 B2 = 3 ^ 24 := by decide +kernel
theorem sl_9B2 : shortcutSlope 51 (9 * B2 - 1) = 3 ^ 23 := by decide +kernel
theorem sl_C2 : shortcutSlope 49 C2 = 3 ^ 28 := by decide +kernel
theorem sl_9C2 : shortcutSlope 49 (9 * C2 - 1) = 3 ^ 25 := by decide +kernel

/-- Straight pair, `u = 7222 + 131072 k`. -/
theorem straight (k : ℕ) :
    shortcutStep^[51] (52537633141452562 + 739537035580145664 * (7222 + 131072 * k)) =
        shortcutStep^[49] (486459566124562 + 6847565144260608 * (7222 + 131072 * k)) ∧
      shortcutStep^[51] (9 * (52537633141452562 + 739537035580145664 * (7222 + 131072 * k)) - 1) =
        shortcutStep^[49] (9 * (486459566124562 + 6847565144260608 * (7222 + 131072 * k)) - 1) := by
  rw [B1_eq, C1_eq]
  constructor
  · rw [shortcutIterate_add_pow, shortcutIterate_add_pow, s1, sl_B1, sl_C1]; ring
  · rw [nine_sub _ _ (by unfold B1; norm_num), nine_sub _ _ (by unfold C1; norm_num),
      shortcutIterate_add_pow, shortcutIterate_add_pow, s2, sl_9B1, sl_9C1]; ring

/-- Crossed pair, `u = 32402 + 131072 k`. -/
theorem crossed (k : ℕ) :
    shortcutStep^[51] (52537633141452562 + 739537035580145664 * (32402 + 131072 * k)) =
        shortcutStep^[49] (9 * (486459566124562 + 6847565144260608 * (32402 + 131072 * k)) - 1) ∧
      shortcutStep^[51] (9 * (52537633141452562 + 739537035580145664 * (32402 + 131072 * k)) - 1) =
        shortcutStep^[49] (486459566124562 + 6847565144260608 * (32402 + 131072 * k)) := by
  rw [B2_eq, C2_eq]
  constructor
  · rw [nine_sub _ _ (by unfold C2; norm_num), shortcutIterate_add_pow,
      shortcutIterate_add_pow, x1, sl_B2, sl_9C2]; ring
  · rw [nine_sub _ _ (by unfold B2; norm_num), shortcutIterate_add_pow,
      shortcutIterate_add_pow, x2, sl_9B2, sl_C2]; ring

end CollatzConjecture.B14Gap36Contacts
