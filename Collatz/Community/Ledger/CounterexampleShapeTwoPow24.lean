import Mathlib
import Collatz.Community.Ledger.CollatzCyclePeriodTwoPow24
import Collatz.Community.Ledger.CounterexampleDichotomyMillion

/-! # Shape of a Collatz counterexample, at `2^24`

From `DescentTwoPow24` and `CollatzCyclePeriodTwoPow24`:
* `period_gt`: if a non-convergent orbit becomes periodic, `collatzStep^[a + p] n = collatzStep^[a] n`
  with `p > 0`, then `p > 31732`;
* `dichotomy`: a counterexample `n > 0` either has an unbounded orbit, or falls into a cycle of
  period above `31732` whose points all exceed `2^24`;
* `noNontrivialCycle_of_large`: `NoNontrivialCycle` follows from excluding cycles of period
  `p > 31732` with every point above `2^24`. -/

namespace CollatzConjecture.CounterexampleShapeTwoPow24


open CollatzConjecture

theorem period_gt {n a p : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (hp : 0 < p)
    (hc : collatzStep^[a + p] n = collatzStep^[a] n) : 31732 < p := by
  by_contra hle
  have hx : collatzStep^[p] (collatzStep^[a] n) = collatzStep^[a] n := by
    rw [← Function.iterate_add_apply, add_comm, hc]
  have h := CollatzCyclePeriodTwoPow24.periodic_point _ p
    (CollatzCycleAboveMillion.iterate_pos hn a) hp (by omega) hx
  have := CollatzCyclePeriodTwoPow24.collatz_gt hn hbad a
  omega

theorem dichotomy {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    (∀ B, ∃ i, B < collatzStep^[i] n) ∨
      ∃ a p, 31732 < p ∧ collatzStep^[a + p] n = collatzStep^[a] n ∧
        ∀ i, 16777216 < collatzStep^[i] (collatzStep^[a] n) := by
  rcases CounterexampleDichotomyMillion.dichotomy hn hbad with h | ⟨a, p, hp, hc, -⟩
  · exact Or.inl h
  · refine Or.inr ⟨a, p, period_gt hn hbad (by omega) hc, hc, fun i => ?_⟩
    rw [← Function.iterate_add_apply]
    exact CollatzCyclePeriodTwoPow24.collatz_gt hn hbad _

theorem noNontrivialCycle_of_large
    (H : ∀ n p, 0 < n → 31732 < p → (∀ i, 16777216 < collatzStep^[i] n) →
      collatzStep^[p] n = n → False) : NoNontrivialCycle := by
  intro n p hn hp hc
  by_contra hne
  have hbad : ¬ReachesOne n := fun hr => by
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
    obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
    exact hne (CollatzCycleAboveMillion.of_reaches hp hc (hi ▸ hj))
  rcases Nat.lt_or_ge 31732 p with h | h
  · exact H n p hn h (CollatzCyclePeriodTwoPow24.collatz_gt hn hbad) hc
  · exact hne (CollatzCyclePeriodTwoPow24.periodic_point n p hn hp h hc)

end CollatzConjecture.CounterexampleShapeTwoPow24
