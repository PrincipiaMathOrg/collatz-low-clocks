import Mathlib
import Collatz.Community.Ledger.DeepSliceWitnessCore

/-!
# One-gate path at B = 438802616890 (n-266366593e data replay)

Kernel replay of the finite example posted by @kelvinleung (general chat, 10 Dec,
native scratch 9595fee4): at the (2;1,4) parent `B = 438802616890` and the smaller
(2;1,4) gate parent `c = 312389753626`,
`T^10 (9B - 1) = 9c - 1` and `T^11 c = T^21 B`.
Hence for every shortcut-invariant `P`, the comparison at `c` gives the comparison at `B`
(an original one-gate path with cap 21). Membership of `B` in `S ∩ Residual4` is the
scratch result quoted there and is not re-proved here. Data, not a family theorem.
-/

namespace CollatzConjecture.ResidualOneGateExample

open DeepSliceWitnessCore

theorem B_row : 438802616890 % 144 = 10 := by norm_num
theorem c_row : 312389753626 % 144 = 10 := by norm_num
theorem c_lt_B : 312389753626 < 438802616890 := by norm_num

theorem upper_meet :
    shortcutStep^[10] (9 * 438802616890 - 1) = 9 * 312389753626 - 1 := by
  rw [shortcutStep_eq_T]; decide +kernel

theorem lower_meet :
    shortcutStep^[11] 312389753626 = shortcutStep^[21] 438802616890 := by
  rw [shortcutStep_eq_T]; decide +kernel

theorem iter_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, n => Iff.rfl
  | k + 1, n => by
    rw [Function.iterate_succ_apply]
    exact (hp n).trans (iter_iff hp k (shortcutStep n))

/-- The comparison at the gate parent `c` yields the comparison at `B`. -/
theorem q_of_gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hc : P 312389753626 ↔ P (9 * 312389753626 - 1)) :
    P 438802616890 ↔ P (9 * 438802616890 - 1) := by
  have h1 : P 438802616890 ↔ P 312389753626 := by
    rw [iter_iff hp 21 438802616890, iter_iff hp 11 312389753626, lower_meet]
  have h2 : P (9 * 438802616890 - 1) ↔ P (9 * 312389753626 - 1) := by
    rw [iter_iff hp 10 (9 * 438802616890 - 1), upper_meet]
  exact h1.trans (hc.trans h2.symm)

end CollatzConjecture.ResidualOneGateExample
