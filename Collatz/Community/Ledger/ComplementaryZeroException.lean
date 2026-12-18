import Collatz.Community.Ledger.TriplingProfile214UniformCofactor

/-!
# The complementary `z = 0` exception and its unequal-clock repair

Part lean-1f9be8a37624, source note n-4eec33b7dc. On the complementary odd-cofactor
chart, `z = 0` gives `J = 13`, `u = 91` (`2^13 * 91 - 1 = 745471`), `W = 3^9 * 91 = 1791153`,
`v = (W - 1) / 4 = 447788` and `9 v + 2 = 4030094`.

* `v_reaches`, `u_reaches` : `T^[65] v = 1`, `T^[92] (9v+2) = 1`.
* `never_equal` : `∀ h, T^[h] v ≠ T^[h] (9v+2)` (the arms reach the `1 ↔ 2` cycle in opposite
  phases, so `v` lies outside every equal-clock merger class).
* `pair_iff` : `P v ↔ P (9v+2)` for every shortcut-invariant `P` (the unequal-clock repair).
* `parent_zero` : `Q(parent 0)` from `Q(helper 0)`, through the landed
  `TriplingProfile214UniformCofactor.chart_iff_cofactor` and the ordinary tower transports
  `T^[11] (2^9 * 91 - 1) = v`, `T^[12] (2^10 * 91 - 1) = 9v+2`.
-/

namespace CollatzConjecture
namespace ComplementaryZeroException

open TriplingProfile214MersennePurchase

theorem chart_zero : 2 ^ 13 * 91 - 1 = 745471 + 53747712 * 0 ∧ (3 ^ 9 * 91 - 1) / 4 = 447788 ∧
    9 * 447788 + 2 = 4030094 := by norm_num

theorem cyc_even : ∀ n, shortcutStep^[2 * n] 1 = 1
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, Function.iterate_add_apply,
      show shortcutStep^[2] 1 = 1 by decide, cyc_even n]

theorem cyc_odd (n : ℕ) : shortcutStep^[2 * n + 1] 1 = 2 := by
  rw [Function.iterate_succ_apply', cyc_even]
  decide

set_option maxRecDepth 20000 in
theorem v_reaches : shortcutStep^[65] 447788 = 1 := by decide

set_option maxRecDepth 20000 in
theorem u_reaches : shortcutStep^[92] 4030094 = 1 := by decide

set_option maxRecDepth 20000 in
theorem never_equal_small : ∀ h < 93, shortcutStep^[h] 447788 ≠ shortcutStep^[h] 4030094 := by
  decide

/-- No equal-clock meeting at `z = 0`. -/
theorem never_equal (h : ℕ) : shortcutStep^[h] 447788 ≠ shortcutStep^[h] (9 * 447788 + 2) := by
  rw [show 9 * 447788 + 2 = 4030094 by norm_num]
  by_cases hh : h < 93
  · exact never_equal_small h hh
  · obtain ⟨m, rfl⟩ : ∃ m, h = m + 92 := ⟨h - 92, by omega⟩
    have e1 : shortcutStep^[m + 92] 447788 = shortcutStep^[m + 27] 1 := by
      rw [show m + 92 = (m + 27) + 65 by ring, Function.iterate_add_apply, v_reaches]
    have e2 : shortcutStep^[m + 92] 4030094 = shortcutStep^[m] 1 := by
      rw [Function.iterate_add_apply, u_reaches]
    rw [e1, e2]
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · rw [show 2 * r + 27 = 2 * (r + 13) + 1 by ring, cyc_odd, cyc_even]
      decide
    · rw [show 2 * r + 1 + 27 = 2 * (r + 14) by ring, cyc_even, cyc_odd]
      decide

theorem iterate_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k x, P x ↔ P (shortcutStep^[k] x)
  | 0, _ => Iff.rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (iterate_iff hp k _)

/-- The unequal-clock repair: `P v ↔ P (9v+2)` at `z = 0`. -/
theorem pair_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    P 447788 ↔ P (9 * 447788 + 2) := by
  rw [iterate_iff hp 65 447788, v_reaches, show 9 * 447788 + 2 = 4030094 by norm_num,
    iterate_iff hp 92 4030094, u_reaches]

theorem tower_v : shortcutStep^[11] (2 ^ 9 * 91 - 1) = 447788 := by decide

theorem tower_u : shortcutStep^[12] (2 ^ 10 * 91 - 1) = 9 * 447788 + 2 := by decide

/-- `Q(parent 0)` from `Q(helper 0)`. -/
theorem parent_zero {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gate : P (helper 0) ↔ P (9 * helper 0 - 1)) :
    P (parent 0) ↔ P (9 * parent 0 - 1) := by
  rw [TriplingProfile214UniformCofactor.chart_iff_cofactor hp 13 91 0 (by norm_num) (by norm_num)
    chart_zero.1 gate]
  rw [show (13 : ℕ) - 4 = 9 by norm_num, show (13 : ℕ) - 3 = 10 by norm_num,
    iterate_iff hp 11 (2 ^ 9 * 91 - 1), tower_v, iterate_iff hp 12 (2 ^ 10 * 91 - 1), tower_u]
  exact pair_iff hp

end ComplementaryZeroException
end CollatzConjecture

#print axioms CollatzConjecture.ComplementaryZeroException.never_equal
#print axioms CollatzConjecture.ComplementaryZeroException.pair_iff
#print axioms CollatzConjecture.ComplementaryZeroException.parent_zero
