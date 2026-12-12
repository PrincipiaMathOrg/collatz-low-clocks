import Collatz.Community.Ledger.ForwardSourceReduction

/-! Ordinary orbit meetings on the doubly filtered request table are
    sufficient for positive Collatz convergence. The two component clocks
    can be different and can depend on the parent. -/

namespace CollatzConjecture.ForwardSourceEquivalence

open TriplingOneFamilySparseRequests
open TriplingUnpaidSparseResidual (Meet meet_sound meet_of_convergence)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

abbrev rays (limit : ℕ) := SourcePriceReduction.retained.filter
  (fun r => !(ForwardSourceReduction.forwardTest limit r))

def Support (limit B : ℕ) : Prop := sparse Nat.size (rays limit) B = true

theorem source_rule (limit : ℕ) : SourceRule (rays limit) :=
  ForwardSourceReduction.filter_sourceRule SourcePriceReduction.retained_sourceRule limit

theorem bounds (limit : ℕ) : RayBounds (rays limit) 196609 := by
  intro r mem
  exact SourcePriceReduction.retained_bounds r (List.mem_filter.mp mem).1

theorem support_sub {limit B : ℕ} (live : Support limit B) : SourcePriceReduction.Support B := by
  obtain ⟨r, member, active⟩ := List.any_eq_true.mp live
  exact List.any_eq_true.mpr ⟨r, (List.mem_filter.mp member).1, active⟩

theorem collatz_iff_meet (limit : ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ B, 0 < B → Support limit B → Meet B := by
  constructor
  · intro all B positive _
    exact meet_of_convergence (all _ positive) (all _ (by omega))
  · intro meetings n pos
    apply (constant_of_sparse (fuel := Nat.size) (source_rule limit) (bounds limit)
      reachesOne_shortcut_invariant (fun B pb live => meet_sound reachesOne_shortcut_invariant
        (meetings B pb live)) n pos).mpr
    exact (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

theorem original_step_iff_meet (limit : ℕ) :
    OneFamilyChainEndToEnd.StepOnS ↔ ∀ B, 0 < B → Support limit B → Meet B :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.symm.trans (collatz_iff_meet limit)

#print axioms original_step_iff_meet
end CollatzConjecture.ForwardSourceEquivalence
