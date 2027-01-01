import Mathlib
import Collatz.Community.Ledger.NonConvergentAboveMillion

/-! # Shape of a Collatz counterexample

Let `n > 0` fail to reach `1`. Then its whole `collatzStep` orbit lies above `10^6`
(`NonConvergentAboveMillion.collatz_gt`), and if the orbit is eventually periodic,
`collatzStep^[a + p] n = collatzStep^[a] n` with `p > 0`, then `p > 4700` (`period_gt`).
So `shape`: a counterexample either has an orbit with no repeated value (so it is unbounded), or
it falls into a cycle of period above `4700` lying above `10^6`. -/

namespace CollatzConjecture.CounterexampleShapeMillion


open CollatzConjecture

theorem period_gt {n a p : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (hp : 0 < p)
    (hc : collatzStep^[a + p] n = collatzStep^[a] n) : 4700 < p := by
  by_contra hle
  have hx : collatzStep^[p] (collatzStep^[a] n) = collatzStep^[a] n := by
    rw [← Function.iterate_add_apply, add_comm, hc]
  have h := CycleShortPeriodMillion.periodic_point _ p
    (CollatzCycleAboveMillion.iterate_pos hn a) hp (by omega) hx
  have := NonConvergentAboveMillion.collatz_gt hn hbad a
  omega

theorem shape {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    (∀ i, 1000000 < collatzStep^[i] n) ∧
      ((Function.Injective fun i => collatzStep^[i] n) ∨
        ∃ a p, 4700 < p ∧ collatzStep^[a + p] n = collatzStep^[a] n) := by
  refine ⟨NonConvergentAboveMillion.collatz_gt hn hbad, ?_⟩
  by_cases hinj : Function.Injective fun i => collatzStep^[i] n
  · exact Or.inl hinj
  right
  simp only [Function.Injective, not_forall] at hinj
  obtain ⟨i, j, hij, hne⟩ := hinj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have e : collatzStep^[i + (j - i)] n = collatzStep^[i] n := by
      rw [Nat.add_sub_cancel' h.le]; exact hij.symm
    exact ⟨i, j - i, period_gt hn hbad (by omega) e, e⟩
  · have e : collatzStep^[j + (i - j)] n = collatzStep^[j] n := by
      rw [Nat.add_sub_cancel' h.le]; exact hij
    exact ⟨j, i - j, period_gt hn hbad (by omega) e, e⟩

end CollatzConjecture.CounterexampleShapeMillion
