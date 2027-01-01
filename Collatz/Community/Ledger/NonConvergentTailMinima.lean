import Mathlib
import Collatz.Community.Ledger.OrbitMinimumResidueTree

/-! # Tail minima of a non-convergent orbit

Every tail of a shortcut orbit attains its minimum (`tail_min`). For a non-convergent `n`
(`¬ReachesOne n`) this gives, beyond every index `N`, an orbit point above `10^6` that is never
undercut later and whose residue mod `2^19` is one of the `14990` survivors (`tail_min_mem`). So
the orbit visits survivor classes at tail-minimum points infinitely often. -/

namespace CollatzConjecture.NonConvergentTailMinima


open CollatzConjecture

theorem tail_min (f : ℕ → ℕ) (n N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ j, f^[i] n ≤ f^[j] (f^[i] n) := by
  obtain ⟨x, ⟨i, rfl⟩, hx⟩ := WellFounded.has_min wellFounded_lt
    (Set.range fun j => f^[N + j] n) ⟨_, 0, rfl⟩
  refine ⟨N + i, by omega, fun j => ?_⟩
  rw [← Function.iterate_add_apply, show j + (N + i) = N + (i + j) by ring]
  exact not_lt.1 (hx _ ⟨i + j, rfl⟩)

theorem tail_min_mem {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ 1000000 < shortcutStep^[i] n ∧
      (∀ j, shortcutStep^[i] n ≤ shortcutStep^[j] (shortcutStep^[i] n)) ∧
      shortcutStep^[i] n % 2 ^ 19 ∈ OrbitMinimumResidueTree.survivors 19 := by
  obtain ⟨i, hi, hmin⟩ := tail_min shortcutStep n N
  have hgt := NonConvergentAboveMillion.shortcut_gt hn hbad i
  exact ⟨i, hi, hgt, hmin, OrbitMinimumResidueTree.mem_survivors (by norm_num; omega)
    (fun j _ _ => hmin j) 19 le_rfl⟩

end CollatzConjecture.NonConvergentTailMinima
