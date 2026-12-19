import Mathlib
import Collatz.Community.Ledger.CollatzCyclePeriodTwoPow27
import Collatz.Community.Ledger.CounterexampleDichotomyMillion

/-! # Shape of a Collatz counterexample, at `2^27`

From `DescentTwoPow27` and `CollatzCyclePeriodTwoPow27`:
* `period_gt`: if a non-convergent orbit becomes periodic, `collatzStep^[a + p] n = collatzStep^[a] n`
  with `p > 0`, then `p > 40327`;
* `dichotomy`: a counterexample `n > 0` either has an unbounded orbit, or falls into a cycle of
  period above `40327` whose points all exceed `2^27`. -/

namespace CollatzConjecture.CounterexampleShapeTwoPow27


open CollatzConjecture

theorem period_gt {n a p : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (hp : 0 < p)
    (hc : collatzStep^[a + p] n = collatzStep^[a] n) : 40327 < p := by
  by_contra hle
  have hx : collatzStep^[p] (collatzStep^[a] n) = collatzStep^[a] n := by
    rw [← Function.iterate_add_apply, add_comm, hc]
  have h := CollatzCyclePeriodTwoPow27.periodic_point _ p
    (CollatzCycleAboveMillion.iterate_pos hn a) hp (by omega) hx
  have := CollatzCyclePeriodTwoPow27.collatz_gt hn hbad a
  omega

theorem dichotomy {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    (∀ B, ∃ i, B < collatzStep^[i] n) ∨
      ∃ a p, 40327 < p ∧ collatzStep^[a + p] n = collatzStep^[a] n ∧
        ∀ i, 134217728 < collatzStep^[i] (collatzStep^[a] n) := by
  rcases CounterexampleDichotomyMillion.dichotomy hn hbad with h | ⟨a, p, hp, hc, -⟩
  · exact Or.inl h
  · refine Or.inr ⟨a, p, period_gt hn hbad (by omega) hc, hc, fun i => ?_⟩
    rw [← Function.iterate_add_apply]
    exact CollatzCyclePeriodTwoPow27.collatz_gt hn hbad _

end CollatzConjecture.CounterexampleShapeTwoPow27
