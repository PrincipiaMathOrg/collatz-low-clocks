import Collatz.Community.Ledger.HeightOneJointChargedDescent
import Collatz.Community.Ledger.HeightOneAffineOriginalComparison

namespace CollatzConjecture.HeightOneJointChargedOriginal
open HeightOneJointChargedDescent (Agreement Terminal terminal_iff)
open HeightOneAffineOriginalComparison (head)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- Each original price and guard stays at its own caller throughout the descent. -/
def Three (P : ℕ → Prop) : Prop :=
  ∀ h : ℕ, Row314CommonRank.Guard h → Callback h →
    ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h →
    Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (Row314CommonRank.parent h) →
    ∀ y, Terminal (head (1+4*h)) y → Agreement P y

def Sparse : Prop :=
  ∀ P : ℕ → Prop, (∀ x,P x ↔ P (shortcutStep x)) →
    ∀ b : ℕ, 0<b → TriplingMersenneSupport.S b → TriplingFullHorizonResidual.Residual4 b →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b →
    ∀ y, Terminal (head (2*(b/144))) y → Agreement P y

theorem three_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔ Three P := by
  rw [HeightOneAffineOriginalComparison.three_iff inv]
  exact ⟨fun f h g c np nc pay => (terminal_iff inv _).mp (f h g c np nc pay),
    fun f h g c np nc pay => (terminal_iff inv _).mpr (f h g c np nc pay)⟩

theorem sparse_iff : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔ Sparse := by
  rw [HeightOneAffineOriginalComparison.sparse_iff]
  exact ⟨fun f P inv b pos live res pay => (terminal_iff inv _).mp (f P inv b pos live res pay),
    fun f P inv b pos live res pay => (terminal_iff inv _).mpr (f P inv b pos live res pay)⟩

theorem both_iff :
    (Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4) ↔ (Three ReachesOne ∧ Sparse) :=
  and_congr (three_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant) sparse_iff

#print axioms three_iff
#print axioms sparse_iff
#print axioms both_iff
end CollatzConjecture.HeightOneJointChargedOriginal
