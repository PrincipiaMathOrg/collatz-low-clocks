import Mathlib
import Collatz.Community.Ledger.BjDefinitions
import Collatz.Community.Ledger.BjTail
import Collatz.Community.Ledger.BjDropout
import Collatz.Community.Ledger.BjUniqueEntrance

namespace BjFixedZero

open BjDefinitions Classical

/-- If every root `1 < m ≤ R` drops below itself at some time `t ≥ 1`,
then the fixed-root contribution `fixedB j R` is eventually zero. -/
theorem fixedB_eventually_zero {R : ℕ}
    (hdrop : ∀ m : ℕ, 1 < m → m ≤ R →
      ∃ t : ℕ, 1 ≤ t ∧ shortcut^[t] m < m) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → BjTail.fixedB j R = 0 := by
  have hex : ∀ m : ℕ,
      ∃ t : ℕ, (1 < m → m ≤ R → 1 ≤ t ∧ shortcut^[t] m < m) := by
    intro m
    by_cases h1 : 1 < m
    · by_cases hR : m ≤ R
      · obtain ⟨t, ht1, htd⟩ := hdrop m h1 hR
        exact ⟨t, fun _ _ => ⟨ht1, htd⟩⟩
      · exact ⟨0, fun _ h => absurd h hR⟩
    · exact ⟨0, fun h _ => absurd h h1⟩
  choose t ht using hex
  refine ⟨(Finset.range (R + 1)).sup t, fun j hj => ?_⟩
  unfold BjTail.fixedB
  apply Finset.sum_eq_zero
  intro x hx
  exfalso
  obtain ⟨hxp, hxR⟩ := Finset.mem_filter.mp hx
  have hm1 : 1 < x.1 := (BjUniqueEntrance.mem_pairs hxp).1
  have hmR : x.1 ≤ R := by omega
  have hmem : x.1 ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
  obtain ⟨ht1, htd⟩ := ht x.1 hm1 hmR
  have htle : t x.1 ≤ j :=
    le_trans (Finset.le_sup (f := t) hmem) hj
  exact BjDropout.not_mem_pairs_of_drop ht1 (by omega) htd hxp

end BjFixedZero
