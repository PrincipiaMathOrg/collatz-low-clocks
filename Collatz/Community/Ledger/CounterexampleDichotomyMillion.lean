import Mathlib
import Collatz.Community.Ledger.CounterexampleShapeMillion

/-! # Divergence or a long high cycle

A counterexample `n > 0` (not reaching `1`) either has an unbounded `collatzStep` orbit, or falls
into a cycle of period above `4700` whose points all exceed `10^6` (`dichotomy`). -/

namespace CollatzConjecture.CounterexampleDichotomyMillion


open CollatzConjecture

/-- An injective sequence of naturals is unbounded. -/
theorem unbounded_of_injective {f : ℕ → ℕ} (hf : Function.Injective f) (B : ℕ) :
    ∃ i, B < f i := by
  by_contra h
  push_neg at h
  exact Set.infinite_range_of_injective hf
    ((Set.finite_Iic B).subset (by rintro _ ⟨i, rfl⟩; exact h i))

theorem dichotomy {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    (∀ B, ∃ i, B < collatzStep^[i] n) ∨
      ∃ a p, 4700 < p ∧ collatzStep^[a + p] n = collatzStep^[a] n ∧
        ∀ i, 1000000 < collatzStep^[i] (collatzStep^[a] n) := by
  obtain ⟨hgt, hinj | ⟨a, p, hp, hc⟩⟩ := CounterexampleShapeMillion.shape hn hbad
  · exact Or.inl (unbounded_of_injective hinj)
  · refine Or.inr ⟨a, p, hp, hc, fun i => ?_⟩
    rw [← Function.iterate_add_apply]
    exact hgt _

end CollatzConjecture.CounterexampleDichotomyMillion
