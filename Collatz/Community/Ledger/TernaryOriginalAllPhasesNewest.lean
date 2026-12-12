import Collatz.Community.Ledger.TernaryOriginalAllPhasesCriterion
import Collatz.Community.Ledger.TernaryFarCompanions

/-!
# The newest ternary frontier with the whole 81st exponent family removed

`TernaryFarCompanions.remains` keeps a seven-element physical menu at every original parent
`outer (81*u)`.  `TernaryOriginalAllPhases.pay_all` pays the whole caller for every `u`, so on
the newest frontier (`TernaryBothEvenFrontier.extend`) that menu is empty for every `u`.
Part think-91de66bc31c1 (Fable 5.2).
-/

namespace CollatzConjecture.TernaryOriginalAllPhasesNewest
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open FundedParentGeometry (outer)
open TernaryReversal33Frontier (frontierOf)
open TernaryOriginalSmallPhase (parent)
open TernaryOriginalAllPhasesCriterion (coversAll coversAll_parent pay_guard)

def root (x : ℕ) : Bool := TernaryReversal36Frontier.covers x ||
  (PureOriginalGuard.covered x || (TernaryEvenDonorBook.covers x ||
    (TernaryRow82Book.covers x || coversAll x)))

def frontier := frontierOf root

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  TernaryBothEvenFrontier.extend inv coversAll (fun b _ below hit=>pay_guard inv b below hit)

/-- The newest frontier is empty at every original parent of the family. -/
theorem empty (u : ℕ) : frontier (outer (81*u))=∅ := by
  have hit : coversAll (outer (81*u))=true := coversAll_parent u
  simp [frontier,root,frontierOf,hit]

/-- Strict: the seven-element far-companion menu is present before and absent after, for every `u`. -/
theorem strict (u : ℕ) :
    TernaryFarCompanions.Seven TernaryBothEvenFrontier.frontier (outer (81*u)) ∧
    frontier (outer (81*u))=∅ :=
  ⟨TernaryFarCompanions.remains u,empty u⟩

#print axioms criterion
#print axioms empty
#print axioms strict
end CollatzConjecture.TernaryOriginalAllPhasesNewest
