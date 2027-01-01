import Mathlib

namespace MergerBridge

/-- Abstract conditional merger bridge: if `P` is invariant under `T`,
and the `T`-orbits of `B` and `9*B - 1` both reach a common `y`,
then `P B ↔ P (9*B - 1)`. The hypothesis `y < B` records the
Below-`B` merger setting; it is not needed for the equivalence. -/
theorem bridge_of_common_reach {P : ℕ → Prop} {T : ℕ → ℕ} {B y i j : ℕ}
    (hP : ∀ n : ℕ, P n ↔ P (T n))
    (hi : T^[i] B = y) (hj : T^[j] (9 * B - 1) = y) (hy : y < B) :
    P B ↔ P (9 * B - 1) := by
  have hiter : ∀ (k n : ℕ), P n ↔ P (T^[k] n) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [Function.iterate_succ_apply]
      exact (hP n).trans (ih (T n))
  have e1 : P B ↔ P y := by rw [← hi]; exact hiter i B
  have e2 : P (9 * B - 1) ↔ P y := by rw [← hj]; exact hiter j (9 * B - 1)
  exact e1.trans e2.symm

end MergerBridge
