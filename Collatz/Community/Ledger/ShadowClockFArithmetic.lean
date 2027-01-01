import Collatz.Ledger.MixedResiduesMore

/-!
# Shadow-clock `F` arithmetic (n-1a1e7c8307)

With `K = 196609` and `odd j p` the number of odd values among `T^0 p, …, T^(j−1) p`
(`T = shortcutStep`), `F p` is the least `i` with `K·3^(odd i p) < 2^i`. This file proves:

1. `F 9780657630 = 628`, `F 670617279 = 517`, `F 63728127 = 559`, `F 8400511 = 417`,
   each as "the inequality holds at `F` and fails at every `i < F`", together with the odd
   counts `385, 315, 341, 252` at `F` (kernel `decide`).
2. Odd additivity: `odd (τ + j) x = odd τ x + odd j (T^τ x)`.
3. Unfolding: if `odd τ c = o + 3` and `p = T^τ c`, then the clock test at `c` and time `τ + j`
   is exactly `K·3^(o + 3 + odd j p) < 2^(τ + j)`.

Template attainability and the bound `G ≤ 550` are not addressed.
-/

namespace CollatzConjecture.ShadowClockFArithmetic

open Function

/-- Odd values among the first `j` shortcut iterates. -/
def odd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, x => x % 2 + odd j (shortcutStep x)

/-- The clock test at time `i`. -/
def Clock (p i : ℕ) : Prop := 196609 * 3 ^ odd i p < 2 ^ i

instance (p i : ℕ) : Decidable (Clock p i) := by unfold Clock; infer_instance

theorem odd_add (τ : ℕ) : ∀ j x, odd (τ + j) x = odd τ x + odd j (shortcutStep^[τ] x) := by
  induction τ with
  | zero => intro j x; simp [odd]
  | succ τ ih =>
      intro j x
      rw [show τ + 1 + j = (τ + j) + 1 by omega, odd.eq_2, odd.eq_2, ih, iterate_succ_apply]
      omega

theorem clock_unfold {c τ o j : ℕ} (h : odd τ c = o + 3) :
    Clock c (τ + j) ↔ 196609 * 3 ^ (o + 3 + odd j (shortcutStep^[τ] c)) < 2 ^ (τ + j) := by
  rw [Clock, odd_add, h]

set_option maxRecDepth 100000 in
theorem F_9780657630 : Clock 9780657630 628 ∧ (∀ i < 628, ¬ Clock 9780657630 i) ∧
    odd 628 9780657630 = 385 := by decide +kernel

set_option maxRecDepth 100000 in
theorem F_670617279 : Clock 670617279 517 ∧ (∀ i < 517, ¬ Clock 670617279 i) ∧
    odd 517 670617279 = 315 := by decide +kernel

set_option maxRecDepth 100000 in
theorem F_63728127 : Clock 63728127 559 ∧ (∀ i < 559, ¬ Clock 63728127 i) ∧
    odd 559 63728127 = 341 := by decide +kernel

set_option maxRecDepth 100000 in
theorem F_8400511 : Clock 8400511 417 ∧ (∀ i < 417, ¬ Clock 8400511 i) ∧
    odd 417 8400511 = 252 := by decide +kernel

end CollatzConjecture.ShadowClockFArithmetic
