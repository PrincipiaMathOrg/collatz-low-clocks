import Mathlib
import Collatz.Community.Ledger.UnequalClockCylinderInS

/-!
# Every ternary cylinder contains infinitely many paid `S`-parents

For every `s`, `k₀`, the set of `k ≡ k₀ (mod 3^s)` with `S (10 + 144k)` whose both endpoints
are paid (`196609·T^150 B ≤ B` and some `196609·T^j (9B-1) < B`) is infinite
(`UnequalClockCylinderInS.every_cylinder` at heights `h → ∞`).
-/

namespace CollatzConjecture.UnequalClockSInfinite

open TriplingMersenneSupport TriplingPositivePoleOriginalRequest

theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem cylinder_infinite (s k0 : ℕ) :
    Set.Infinite {k : ℕ | k % 3 ^ s = k0 % 3 ^ s ∧ S (10 + 144 * k) ∧
      196609 * shortcutStep^[150] (10 + 144 * k) ≤ 10 + 144 * k ∧
      ∃ j, 196609 * shortcutStep^[j] (89 + 1296 * k) < 10 + 144 * k} := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro N
  obtain ⟨k, w, hk, hw, hv, hS, p1, p2, -⟩ :=
    UnequalClockCylinderInS.every_cylinder s k0 (16 * s + 480 + N + 8) (by omega)
  refine ⟨k, ⟨hk, hS, p1, _, p2⟩, ?_⟩
  have h1 : 2 ^ (16 * s + 480 + N + 8) ≤ 2 ^ (16 * s + 480 + N + 8) * w :=
    Nat.le_mul_of_pos_right _ hw
  have h2 : 2 ^ (N + 8) ≤ 2 ^ (16 * s + 480 + N + 8) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 := lt_two_pow' N
  have h4 : 2 ^ (N + 8) = 256 * 2 ^ N := by rw [pow_add, mul_comm]; norm_num
  omega

end CollatzConjecture.UnequalClockSInfinite
