import Mathlib
import Collatz.Community.Ledger.CollatzCyclePeriodTwoPow26
import Collatz.Community.Ledger.CounterexampleDichotomyMillion

/-! # Shape of a Collatz counterexample, at `2^26`

From `DescentTwoPow26` and `CollatzCyclePeriodTwoPow26`:
* `period_gt`: if a non-convergent orbit becomes periodic, `collatzStep^[a + p] n = collatzStep^[a] n`
  with `p > 0`, then `p > 38608`;
* `dichotomy`: a counterexample `n > 0` either has an unbounded orbit, or falls into a cycle of
  period above `38608` whose points all exceed `2^26`. -/

namespace CollatzConjecture.CounterexampleShapeTwoPow26


open CollatzConjecture

theorem period_gt {n a p : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (hp : 0 < p)
    (hc : collatzStep^[a + p] n = collatzStep^[a] n) : 38608 < p := by
  by_contra hle
  have hx : collatzStep^[p] (collatzStep^[a] n) = collatzStep^[a] n := by
    rw [← Function.iterate_add_apply, add_comm, hc]
  have h := CollatzCyclePeriodTwoPow26.periodic_point _ p
    (CollatzCycleAboveMillion.iterate_pos hn a) hp (by omega) hx
  have := CollatzCyclePeriodTwoPow26.collatz_gt hn hbad a
  omega

theorem dichotomy {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    (∀ B, ∃ i, B < collatzStep^[i] n) ∨
      ∃ a p, 38608 < p ∧ collatzStep^[a + p] n = collatzStep^[a] n ∧
        ∀ i, 67108864 < collatzStep^[i] (collatzStep^[a] n) := by
  rcases CounterexampleDichotomyMillion.dichotomy hn hbad with h | ⟨a, p, hp, hc, -⟩
  · exact Or.inl h
  · refine Or.inr ⟨a, p, period_gt hn hbad (by omega) hc, hc, fun i => ?_⟩
    rw [← Function.iterate_add_apply]
    exact CollatzCyclePeriodTwoPow26.collatz_gt hn hbad _

end CollatzConjecture.CounterexampleShapeTwoPow26
