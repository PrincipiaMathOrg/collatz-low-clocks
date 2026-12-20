import Mathlib
import Collatz.Community.Ledger.OrbitMinimumResidueTree
import Collatz.Community.Ledger.CycleNontrivialBounds
import Collatz.Community.Ledger.CycleShortPeriod

/-! # The minimum of a nontrivial cycle mod `2^19`

A positive shortcut cycle `T^k n = n` that avoids `1` has all points above `10^6`
(`points_gt_million`, from `FiniteConvergenceMillion.reachesOne_le_million`), and its minimum
point lies in `OrbitMinimumResidueTree.survivors 19` mod `2^19` (`min_mem`): one of `14990`
of the `524288` classes. -/

namespace CollatzConjecture.CycleMinimumResidueTree


open CollatzConjecture

theorem points_gt_million {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) (i : ℕ) : 1000000 < shortcutStep^[i] n := by
  by_contra hle
  have hr := FiniteConvergenceMillion.reachesOne_le_million _
    (CycleOddFraction.iterate_pos hn i) (by omega)
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
  obtain ⟨a, ha, ha1⟩ := CycleNontrivialBounds.one_on_cycle hk hc hj
  exact h1 a ha ha1

theorem min_mem {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    ∃ i < k, 1000000 < shortcutStep^[i] n ∧
      (∀ j, shortcutStep^[i] n ≤ shortcutStep^[j] (shortcutStep^[i] n)) ∧
      shortcutStep^[i] n % 2 ^ 19 ∈ OrbitMinimumResidueTree.survivors 19 := by
  obtain ⟨i, hi, -, hmin⟩ := CycleShortPeriod.exists_min_point hk hc
  have hgt := points_gt_million hk hn hc h1 i
  exact ⟨i, hi, hgt, hmin, OrbitMinimumResidueTree.mem_survivors (by norm_num; omega)
    (fun j _ _ => hmin j) 19 le_rfl⟩

end CollatzConjecture.CycleMinimumResidueTree
