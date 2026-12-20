import Mathlib
import Collatz.Community.Ledger.OneHalvingSector

/-!
# The one-halving sector closes at heights `h ≤ 3`

Setting of `PowerPairedEcho.residual`: `m + 5 = 2^(3h) u`, `N = 3^(2h) u`, here with
`N ≡ 3 mod 4`. `OneHalvingSector.residual` shows that a first failure leaves `N - 4`
unlabelled. The odd number `x = (2N - 9)/3 = 2 * 3^(2h-1) u - 3` has `T x = N - 4`, and
`x < m` exactly when `h ≤ 3`. So no first failure has `1 ≤ h ≤ 3` and `u ≡ 3 mod 4`.

For `h ≥ 4` the predecessor `x` lies above `m`. Then `x` is a multiple of three, so it has no
odd predecessor, and every other odd predecessor `(2^(a+1) (N - 4) - 1)/3` of the `N - 4` line
has `a ≥ 2` and exceeds `N`. Note n-91b2812b46.
-/

namespace CollatzConjecture.OneHalvingLowHeights

open Function

theorem pred_step {u : ℕ} (hu : 0 < u) (c : ℕ) (hc : 2 ≤ c) :
    shortcutStep (2 * c * u - 3) = 3 * c * u - 4 := by
  have : 2 ≤ c * u := le_trans hc (Nat.le_mul_of_pos_right c hu)
  rw [shortcutStep_of_mod_two_eq_one (by
    rw [show 2 * c * u = 2 * (c * u) by ring]; omega)]
  rw [show 2 * c * u = 2 * (c * u) by ring, show 3 * c * u = 3 * (c * u) by ring]
  omega

/-- **Low heights.** At heights `1 ≤ h ≤ 3` a first failure never has `N ≡ 3 mod 4`. -/
theorem low_heights {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u : ℕ} (hh : 1 ≤ h) (h3 : h ≤ 3) (hu : 0 < u) (g : m + 5 = 2 ^ (3 * h) * u)
    (c : (3 ^ (2 * h) * u) % 4 = 3) (early : ∀ y, 0 < y → y < m → P y) : P m := by
  by_contra missing
  obtain ⟨-, -, -, -, -, -, -, -, nN⟩ := OneHalvingSector.residual f hh hu g c missing early
  apply nN
  interval_cases h
  · have e := pred_step hu 3 (by norm_num)
    norm_num at g c ⊢
    rw [show 3 * 3 * u - 4 = 9 * u - 4 by ring] at e
    rw [← e, ← f]
    exact early _ (by omega) (by omega)
  · have e := pred_step hu 27 (by norm_num)
    norm_num at g c ⊢
    rw [show 3 * 27 * u - 4 = 81 * u - 4 by ring] at e
    rw [← e, ← f]
    exact early _ (by omega) (by omega)
  · have e := pred_step hu 243 (by norm_num)
    norm_num at g c ⊢
    rw [show 3 * 243 * u - 4 = 729 * u - 4 by ring] at e
    rw [← e, ← f]
    exact early _ (by omega) (by omega)

#print axioms pred_step
#print axioms low_heights

end CollatzConjecture.OneHalvingLowHeights
