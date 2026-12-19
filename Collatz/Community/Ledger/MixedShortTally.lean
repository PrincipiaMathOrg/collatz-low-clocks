import Collatz.Community.Ledger.MixedVisitRefinement
namespace CollatzConjecture.MixedShortTally
open Function Finset MixedVisitTally
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem count45 : ((List.range 17).map (ways 61)).sum = 113542862076222 := by decide
theorem count44 : ways 61 17 = 161606750769429 := by decide

noncomputable def rich := (range 17).biUnion (cells 61)
noncomputable def thin := cells 61 17

theorem lower_rich : 113542862076222 ≤ rich.card := by
  have hd : (↑(range 17) : Set ℕ).PairwiseDisjoint (cells 61) := by
    intro e he d hd hne
    apply disjoint_left.mpr
    intro b h1 h2
    have h3 := (MixedVisitTally.mem.mp h1).2.1
    have h4 := (MixedVisitTally.mem.mp h2).2.1
    omega
  unfold rich
  rw [card_biUnion hd]
  have ha : ∑ e ∈ range 17, ways 61 e = 113542862076222 := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range,count45]
  rw [← ha]
  exact sum_le_sum (fun e _ => lower 61 e)

theorem lower_thin : 161606750769429 ≤ thin.card :=
  count44 ▸ lower 61 17

#print axioms lower_rich
#print axioms lower_thin
end CollatzConjecture.MixedShortTally
