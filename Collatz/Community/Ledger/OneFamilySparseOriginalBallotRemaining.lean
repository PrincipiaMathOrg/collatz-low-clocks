import Collatz.Community.Ledger.OneFamilySparsePrimitiveBallot
import Collatz.Community.Ledger.HeightOneTwoPortBallot
import Collatz.Community.Ledger.OneFamilySparseBallotPorts
namespace CollatzConjecture.OneFamilySparseOriginalBallotRemaining
open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

theorem original {P : ℕ → Prop} {b : ℕ} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (pos : 0 < b) (below : TriplingAgreementBelowWith V P b)
    (easy : ¬ HeightOneTwoPortBallot.Residual 196609 b) : Q P b :=
  HeightOneTwoPortBallot.original inv pos (fun _ px fit => price inv below px fit) easy

theorem step_iff : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧
      HeightOneTwoPortBallot.Residual 196609 b) := by
  constructor
  · intro all P inv b pos mem hr below
    exact all P inv b pos mem hr.1 below
  intro all P inv b pos mem hr below
  by_cases hard : HeightOneTwoPortBallot.Residual 196609 b
  · exact all P inv b pos mem ⟨hr,hard⟩ below
  · exact original inv pos below hard

#print axioms original
#print axioms step_iff
end CollatzConjecture.OneFamilySparseOriginalBallotRemaining
