import Mathlib
import Collatz.Community.Ledger.CycleOffsetEquation

/-! # Upper growth bound and the cycle size bound

`2^k T^k(n) < shortcutSlope k n · (n + 2^k)`, so the offset of `T^k` is below
`shortcutSlope k n · 2^k`.  With the cycle equation this bounds every cycle point of period
`k` with `e` odd steps: `(2^k - 3^e) n < 3^e 2^k`. -/

namespace CollatzConjecture.CycleSizeBound


open CollatzConjecture DyadicLiftTowerCore AffineSyncSlope ParityVectorBijection
  CycleOffsetEquation

theorem pow_mul_iterate_lt : ∀ k n : ℕ,
    2 ^ k * shortcutStep^[k] n < shortcutSlope k n * (n + 2 ^ k)
  | 0, n => by simp [shortcutSlope]
  | k + 1, n => by
    have ih := pow_mul_iterate_lt k (shortcutStep n)
    rw [shortcutSlope, Function.iterate_succ_apply]
    have key : 2 * shortcutStep n + 2 ^ (k + 1) ≤
        (if Even n then 1 else 3) * (n + 2 ^ (k + 1)) := by
      have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      generalize 2 ^ (k + 1) = P at hp ⊢
      rcases Nat.even_or_odd n with h | h
      · have h2 := Nat.even_iff.mp h
        rw [if_pos h, step_even h2]; omega
      · have h2 := Nat.odd_iff.mp h
        rw [if_neg (Nat.not_even_iff_odd.mpr h), step_odd h2]; omega
    generalize hc : (if Even n then 1 else 3) = c at key ⊢
    generalize shortcutSlope k (shortcutStep n) = S at *
    generalize shortcutStep n = Y at *
    generalize shortcutStep^[k] Y = X at *
    have e1 : 2 ^ (k + 1) * X = 2 * (2 ^ k * X) := by ring
    have e2 : S * (2 * Y + 2 ^ (k + 1)) = 2 * (S * (Y + 2 ^ k)) := by ring
    have h3 : S * (2 * Y + 2 ^ (k + 1)) ≤ S * (c * (n + 2 ^ (k + 1))) := Nat.mul_le_mul_left S key
    rw [e2] at h3
    have e3 : c * S * (n + 2 ^ (k + 1)) = S * (c * (n + 2 ^ (k + 1))) := by ring
    rw [e1, e3]
    generalize S * (Y + 2 ^ k) = A at *
    generalize S * (c * (n + 2 ^ (k + 1))) = B at *
    generalize 2 ^ k * X = D at *
    omega

/-- The offset of `T^k` is below `shortcutSlope k n · 2^k`. -/
theorem offset_lt (k n : ℕ) : offset k n < shortcutSlope k n * 2 ^ k := by
  have h := pow_mul_iterate_lt k n
  have hle := slope_mul_le_pow k n
  unfold offset
  rw [mul_add] at h
  generalize shortcutSlope k n * n = A at *
  generalize 2 ^ k * shortcutStep^[k] n = B at *
  generalize shortcutSlope k n * 2 ^ k = C at *
  omega

/-- **Cycle size bound.** A cycle point `n` of period `k` satisfies
`(2^k - shortcutSlope k n) · n < shortcutSlope k n · 2^k`. -/
theorem cycle_size_bound {k n : ℕ} (h : shortcutStep^[k] n = n) :
    (2 ^ k - shortcutSlope k n) * n < shortcutSlope k n * 2 ^ k := by
  have e := cycle_eq h
  have hs : shortcutSlope k (n % 2 ^ k) = shortcutSlope k n :=
    slope_congr (Nat.mod_mod n (2 ^ k))
  rw [hs] at e
  rw [e, ← hs]
  exact offset_lt k _

end CollatzConjecture.CycleSizeBound
