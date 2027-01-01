import Collatz.Ledger.BasinDensityBridge

/-!
# The `k = 2` Return as an adjacent pair (n-9155b9705f §2)

For `x = 12t + 1`, two forced shortcut steps give `T²(3x) = 81t + 8` and
`T²(9x) = 81t + 7`, so `ReachesOne (3x) ↔ ReachesOne (81t+8)` and
`ReachesOne (9x) ↔ ReachesOne (81t+7)`.

`return_two_conditions_iff`: the two conditions of `PowerRayTernary.Return ReachesOne s x 2`
that involve powers of three, `(R(3²x) ↔ R x)` and `¬(R(3¹x) ↔ R x)`, are equivalent to
`(R(81t+7) ↔ R x) ∧ ¬(R(81t+8) ↔ R x)`. The other conditions of `Return` are
`x % 12 = 1`, `2 ≤ 2` and `3 ≤ s`. This file imports only `BasinDensityBridge`, because
the import closure of `PowerRayTernary` does not finish building on the runner within its
time limit.
-/

namespace CollatzConjecture.ReturnTwoAdjacentPair

theorem step_iff (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut, reachesOne_iff_shortcut]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [Function.iterate_zero, id] at hi
      subst hi
      refine ⟨1, ?_⟩
      first
        | decide
        | norm_num [shortcutStep]
        | simp [shortcutStep]
    | succ j =>
      exact ⟨j, by rwa [Function.iterate_succ_apply] at hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, by rwa [Function.iterate_succ_apply]⟩

theorem T_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg]
  rw [Nat.even_iff]
  omega

theorem T_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (Nat.even_iff.mpr h)]

theorem reachesOne_three (t : ℕ) :
    ReachesOne (3 * (12 * t + 1)) ↔ ReachesOne (81 * t + 8) := by
  have a := step_iff (3 * (12 * t + 1))
  rw [T_odd (3 * (12 * t + 1)) (by omega),
    show (3 * (3 * (12 * t + 1)) + 1) / 2 = 54 * t + 5 by omega] at a
  have b := step_iff (54 * t + 5)
  rw [T_odd (54 * t + 5) (by omega), show (3 * (54 * t + 5) + 1) / 2 = 81 * t + 8 by omega] at b
  exact a.trans b

theorem reachesOne_nine (t : ℕ) :
    ReachesOne (9 * (12 * t + 1)) ↔ ReachesOne (81 * t + 7) := by
  have a := step_iff (9 * (12 * t + 1))
  rw [T_odd (9 * (12 * t + 1)) (by omega),
    show (3 * (9 * (12 * t + 1)) + 1) / 2 = 162 * t + 14 by omega] at a
  have b := step_iff (162 * t + 14)
  rw [T_even (162 * t + 14) (by omega), show (162 * t + 14) / 2 = 81 * t + 7 by omega] at b
  exact a.trans b

theorem return_two_conditions_iff (t : ℕ) :
    ((ReachesOne (3 ^ 2 * (12 * t + 1)) ↔ ReachesOne (12 * t + 1)) ∧
        ∀ i, 1 ≤ i → i < 2 → ¬ (ReachesOne (3 ^ i * (12 * t + 1)) ↔ ReachesOne (12 * t + 1))) ↔
      ((ReachesOne (81 * t + 7) ↔ ReachesOne (12 * t + 1)) ∧
        ¬ (ReachesOne (81 * t + 8) ↔ ReachesOne (12 * t + 1))) := by
  have h9 : ReachesOne (3 ^ 2 * (12 * t + 1)) ↔ ReachesOne (81 * t + 7) := by
    rw [show 3 ^ 2 * (12 * t + 1) = 9 * (12 * t + 1) by ring]
    exact reachesOne_nine t
  have h3 : ReachesOne (3 ^ 1 * (12 * t + 1)) ↔ ReachesOne (81 * t + 8) := by
    rw [pow_one]
    exact reachesOne_three t
  constructor
  · rintro ⟨hk, hall⟩
    exact ⟨h9.symm.trans hk, fun h => hall 1 le_rfl (by norm_num) (h3.trans h)⟩
  · rintro ⟨hk, hn⟩
    refine ⟨h9.trans hk, fun i hi hi2 h => ?_⟩
    obtain rfl : i = 1 := by omega
    exact hn (h3.symm.trans h)

end CollatzConjecture.ReturnTwoAdjacentPair
