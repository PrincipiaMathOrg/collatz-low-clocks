import Mathlib
import Collatz.Community.Ledger.TowerPairStep
import Collatz.Community.Ledger.TowerPairClass

/-!
# An explicit Step family at every height h ≥ 230 (n-375b7a9257, δ = 21, word of length 50)

`absorbed_class_sibling`: absorption of the pair chain from `(δ, 3^δ - 1)` is a property of
`3^a w - 1 mod 2^b`, certified by one evaluation. `step21`: for every `h ≥ 230` and every
`w` with `2^h w = 17 + 243k` and `3^(h-19) w ≡ 491007206725627 (mod 2^50)` (the class of
n-375b7a9257), the parent `B = 10 + 144k` has both endpoints paid (`196609·T^150 B ≤ B`,
`9B - 1` meets `U = 2^(h-19) w - 1` with `196609·U ≤ B`) and the agreement step
`P B ↔ P (9B - 1)` for every shortcut-invariant `P` agreeing with `P 1` below `B`.
-/

namespace CollatzConjecture.TowerPairStep21

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.TowerPairChain

theorem absorbed_class_sibling {b r h w a δ : ℕ} (hw : 0 < w) (hE : a + δ = h + 2)
    (hr : (3 ^ a * w - 1) % 2 ^ b = r)
    (cert : (run b (r, 3 ^ δ * r + (3 ^ δ - 1), δ, (3 : ℤ) ^ δ - 1)).2.2 = (0, 0)) :
    (run b (3 ^ a * w - 1, 3 ^ (h + 2) * w - 1, δ, (3 : ℤ) ^ δ - 1)).2.2 = (0, 0) := by
  have hP : 1 ≤ 3 ^ a * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQ : 1 ≤ 3 ^ (h + 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h3 : 1 ≤ 3 ^ δ := Nat.one_le_pow _ _ (by norm_num)
  have e3 : 3 ^ (h + 2) * w = 3 ^ δ * (3 ^ a * w) := by rw [← hE, pow_add]; ring
  have hy : 3 ^ a * w - 1 = r + 2 ^ b * ((3 ^ a * w - 1) / 2 ^ b) := by
    rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hz : ((3 ^ (h + 2) * w - 1 : ℕ) : ℤ) =
      3 ^ δ * ((r + 2 ^ b * ((3 ^ a * w - 1) / 2 ^ b) : ℕ) : ℤ) + ((3 : ℤ) ^ δ - 1) := by
    rw [← hy, Nat.cast_sub hQ, Nat.cast_sub hP, e3]; push_cast; ring
  have key := TowerPairClass.run_mod b r (3 ^ δ * r + (3 ^ δ - 1)) _
    ((3 ^ a * w - 1) / 2 ^ b) δ ((3 : ℤ) ^ δ - 1)
    (by rw [Nat.cast_add, Nat.cast_sub h3]; push_cast; ring) hz
  rw [← hy] at key
  rw [key, cert]

theorem cert21 : (run 50 (491007206725626, 3 ^ 21 * 491007206725626 + (3 ^ 21 - 1), 21,
    (3 : ℤ) ^ 21 - 1)).2.2 = (0, 0) := by decide +kernel

theorem step21 {h w k : ℕ} (hh : 230 ≤ h) (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : (3 ^ (h - 19) * w - 1) % 2 ^ 50 = 491007206725626) :
    196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k ∧
    196609 * (2 ^ (h - 19) * w - 1) ≤ 10 + 144 * k ∧
    shortcutStep^[2 + (h + 2) + 50] (9 * (10 + 144 * k) - 1) =
      shortcutStep^[(h - 19) + 50] (2 ^ (h - 19) * w - 1) ∧
    ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
      (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) :=
  TowerPairStep.step_sibling hh hw hv (by omega) (le_refl 21) (by omega)
    (absorbed_class_sibling (δ := 21) hw (by omega) hr cert21)

end CollatzConjecture.TowerPairStep21
