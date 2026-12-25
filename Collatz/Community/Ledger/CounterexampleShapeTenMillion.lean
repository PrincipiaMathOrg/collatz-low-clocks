import Mathlib
import Collatz.Community.Ledger.CollatzCyclePeriod
import Collatz.Community.Ledger.CounterexampleDichotomyMillion

/-! # Shape of a Collatz counterexample, sharpened

From `DescentTenMillion` and `CollatzCyclePeriod`:
* `period_gt`: if a non-convergent orbit becomes periodic, `collatzStep^[a + p] n = collatzStep^[a] n`
  with `p > 0`, then `p > 28294`;
* `dichotomy`: a counterexample `n > 0` either has an unbounded orbit, or falls into a cycle of
  period above `28294` whose points all exceed `10^7`;
* `noNontrivialCycle_of_large`: `NoNontrivialCycle` follows from excluding cycles of period
  `p > 28294` with every point above `10^7`. -/

namespace CollatzConjecture.CounterexampleShapeTenMillion


open CollatzConjecture

theorem period_gt {n a p : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (hp : 0 < p)
    (hc : collatzStep^[a + p] n = collatzStep^[a] n) : 28294 < p := by
  by_contra hle
  have hx : collatzStep^[p] (collatzStep^[a] n) = collatzStep^[a] n := by
    rw [← Function.iterate_add_apply, add_comm, hc]
  have h := CollatzCyclePeriod.periodic_point _ p
    (CollatzCycleAboveMillion.iterate_pos hn a) hp (by omega) hx
  have := OpenStepsAboveTenMillion.collatz_gt hn hbad a
  omega

theorem dichotomy {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    (∀ B, ∃ i, B < collatzStep^[i] n) ∨
      ∃ a p, 28294 < p ∧ collatzStep^[a + p] n = collatzStep^[a] n ∧
        ∀ i, 10000000 < collatzStep^[i] (collatzStep^[a] n) := by
  rcases CounterexampleDichotomyMillion.dichotomy hn hbad with h | ⟨a, p, hp, hc, -⟩
  · exact Or.inl h
  · refine Or.inr ⟨a, p, period_gt hn hbad (by omega) hc, hc, fun i => ?_⟩
    rw [← Function.iterate_add_apply]
    exact OpenStepsAboveTenMillion.collatz_gt hn hbad _

theorem noNontrivialCycle_of_large
    (H : ∀ n p, 0 < n → 28294 < p → (∀ i, 10000000 < collatzStep^[i] n) →
      collatzStep^[p] n = n → False) : NoNontrivialCycle := by
  intro n p hn hp hc
  by_contra hne
  have hbad : ¬ReachesOne n := fun hr => by
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
    obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
    exact hne (CollatzCycleAboveMillion.of_reaches hp hc (hi ▸ hj))
  rcases Nat.lt_or_ge 28294 p with h | h
  · exact H n p hn h (OpenStepsAboveTenMillion.collatz_gt hn hbad) hc
  · exact hne (CollatzCyclePeriod.periodic_point n p hn hp h hc)

end CollatzConjecture.CounterexampleShapeTenMillion
