import Collatz.Community.Ledger.HeightOnePermanentBallot
import Collatz.Community.Ledger.Row314OriginalBallotRemaining
import Collatz.Community.Ledger.OneFamilySparseOriginalBallotRemaining

namespace CollatzConjecture.HeightOnePermanentOriginalBuyers
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Active Valid Inv)
open Row314CommonRank (Below Guard parent)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers
set_option exponentiation.threshold 4096

theorem three_original {P : ℕ → Prop} {b : ℕ} (inv : Inv P) (valid : Valid b)
    (below : Below old P b) (esc : ¬ HeightOnePermanentBallot.surviving (2^2131) b) :
    ThreeLowPairRank.Q P b := by
  classical
  by_contra bad
  obtain ⟨_,alt⟩ := Row314CriticalOriginal.two_original
    (show Active old b from ⟨valid,P,inv,below,bad⟩)
  have enough : b ≤ old b := by
    rcases alt with e | e
    · exact e.ge
    · rw [e]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right b Row314CriticalOriginal.lp
  exact bad (HeightOnePermanentBallot.original inv (by decide : 0 < (2:ℕ)^2131) valid.1
    (fun x px fit => Row314DyadicAnchor.small inv below px (fit.trans enough)) esc)

theorem three_iff {P : ℕ → Prop} (inv : Inv P) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      ∀ h, Guard h → Callback h → ¬Row314PaidCrossed.PaidCrossed old h →
        ¬Row314BatchSeedCriterion.Covered h →
        HeightOnePermanentBallot.surviving (2^2131) (parent h) →
        Below old P (parent h) → ThreeLowPairRank.Q P (parent h) := by
  constructor
  · intro all h g cb unpaid uncovered _ below
    exact all h g cb unpaid uncovered below
  intro all h g cb unpaid uncovered below
  by_cases hard : HeightOnePermanentBallot.surviving (2^2131) (parent h)
  · exact all h g cb unpaid uncovered hard below
  · exact three_original inv (by constructor <;> simp only [parent] <;> omega) below hard

theorem sparse_original {P : ℕ → Prop} {b : ℕ} (inv : Inv P) (pos : 0 < b)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b)
    (esc : ¬ HeightOnePermanentBallot.surviving 196609 b) : TriplingOneFamilySparseRequests.Q P b :=
  HeightOnePermanentBallot.original inv (by decide : 0 < (196609:ℕ)) pos
    (fun _ px fit => price inv below px fit) esc

theorem sparse_iff : OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔
    OneFamilyResidual.StepOn (fun b => TriplingFullHorizonResidual.Residual4 b ∧
      HeightOnePermanentBallot.surviving 196609 b) := by
  constructor
  · intro all P inv b pos mem hr below
    exact all P inv b pos mem hr.1 below
  intro all P inv b pos mem hr below
  by_cases hard : HeightOnePermanentBallot.surviving 196609 b
  · exact all P inv b pos mem ⟨hr,hard⟩ below
  · exact sparse_original inv pos below hard

#print axioms three_original
#print axioms three_iff
#print axioms sparse_original
#print axioms sparse_iff
end CollatzConjecture.HeightOnePermanentOriginalBuyers
