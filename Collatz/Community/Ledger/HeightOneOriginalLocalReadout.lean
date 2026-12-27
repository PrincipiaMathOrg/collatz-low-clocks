import Collatz.Community.Ledger.HeightOneOrdinaryBuyerMeeting
import Collatz.Community.Ledger.ThreeRowDenseMergers

namespace CollatzConjecture.HeightOneOriginalLocalReadout
open HeightOneOrdinaryBuyerMeeting
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- A counterexample would have to propagate to both original labels on
an entire dyadic progression of physical degrees. The odd stride is free. -/
def FailureRay (P : ℕ → Prop) : Prop :=
  ∃ a d A : ℕ, Odd A ∧ 0 < a ∧ ¬3 ∣ a ∧
    ∀ k : ℕ, ¬(P (2^d*A*k+a) ↔ P (9*(2^d*A*k+a)-1))

theorem no_failure_ray {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ¬FailureRay P := by
  rintro ⟨a,d,A,odd,pos,unit,gap⟩
  obtain ⟨e,r,t,hit⟩ := ThreeRowDenseMergers.dense d A a odd pos unit
  exact gap (2^e*0+r) (original_labels inv ⟨t,t,hit 0⟩)

/-- The obstruction is tested at a caller with the actual callback, guard,
unbought conditions and original Below hypothesis. -/
def ThreePropagation (P : ℕ → Prop) : Prop :=
  ∀ h, Row314CommonRank.Guard h → Callback h →
    ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h →
    ¬Row314BatchSeedCriterion.Covered h →
    Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (Row314CommonRank.parent h) →
    ¬ThreeLowPairRank.Q P (Row314CommonRank.parent h) → FailureRay P

theorem three_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔ ThreePropagation P := by
  constructor
  · intro all h guard callback unpaid uncovered below bad
    exact False.elim (bad (all h guard callback unpaid uncovered below))
  · intro lift h guard callback unpaid uncovered below
    by_contra bad
    exact no_failure_ray inv (lift h guard callback unpaid uncovered below bad)

def SparsePropagation (R : ℕ → Prop) : Prop :=
  ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
  ∀ b, 0 < b → TriplingMersenneSupport.S b → R b →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b →
    ¬(P b ↔ P (9*b-1)) → FailureRay P

theorem sparse_iff (R : ℕ → Prop) :
    OneFamilyResidual.StepOn R ↔ SparsePropagation R := by
  constructor
  · intro all P inv b pos live ok below bad
    exact False.elim (bad (all P inv b pos live ok below))
  · intro lift P inv b pos live ok below
    by_contra bad
    exact no_failure_ray inv (lift P inv b pos live ok below bad)

theorem original_pair :
    (Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
      OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4) ↔
    (ThreePropagation ReachesOne ∧ SparsePropagation TriplingFullHorizonResidual.Residual4) :=
  and_congr (three_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant) (sparse_iff _)

#print axioms no_failure_ray
#print axioms three_iff
#print axioms sparse_iff
#print axioms original_pair
end CollatzConjecture.HeightOneOriginalLocalReadout
