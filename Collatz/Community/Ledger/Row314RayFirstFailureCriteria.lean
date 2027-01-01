import Collatz.Community.Ledger.Row314Ray29FiniteCut
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.Row314RayFirstFailureCriteria

abbrev Goals : Prop := Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
  OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4

/-- The conjunction uses each criterion's own original rank and predicate quantifiers. -/
theorem goals_iff : Goals ↔ ∀ n, 0<n → ReachesOne n := by
  constructor
  · exact fun h => TriplingFullHorizonResidual.r4_iff_collatz.mpr h.2
  · intro all
    refine ⟨?_, TriplingFullHorizonResidual.r4_iff_collatz.mp all⟩
    intro h _ _ _ _ _
    change ReachesOne (82+288*h) ↔ ReachesOne (9*(82+288*h)-1)
    exact ⟨fun _ => all _ (by omega), fun _ => all _ (by omega)⟩

theorem ray29 : Goals ↔ ∀ t, ReachesOne (Row314Ray29Ordinary.ray29 t) :=
  goals_iff.trans (Row314Ray29Ordinary.ray29_iff _ OneFamilyChainEndToEnd.reachesOne_shortcut_invariant).symm

theorem sparse39 : Goals ↔ ∀ t, ReachesOne (Row314Ray29Ordinary.sparse39 t) :=
  goals_iff.trans (Row314Ray29Ordinary.sparse39_iff _ OneFamilyChainEndToEnd.reachesOne_shortcut_invariant).symm

/-- The interval verification and a bound on the FIRST failed ordinary buyer are separate inputs. -/
theorem finite_test
    (verified : ∀ n, 0<n → n<2^71 → ReachesOne n)
    (cut : ∀ t, (∀ i<t, ReachesOne (Row314Ray29Ordinary.ray29 i)) →
      ¬ ReachesOne (Row314Ray29Ordinary.ray29 t) → t<108593741014) : Goals :=
  goals_iff.mpr (Row314Ray29FiniteCut.sufficient OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    verified cut)

#print axioms goals_iff
#print axioms ray29
#print axioms sparse39
#print axioms finite_test
end CollatzConjecture.Row314RayFirstFailureCriteria
