import Collatz.Community.Ledger.Row314JointBottom
import Collatz.Community.Ledger.Row314JointCompSix
import Collatz.Community.Ledger.Row314JointCompFive
import Collatz.Community.Ledger.Row314JointOwnOne
import Collatz.Community.Ledger.Row314JointCheapCuts
import Collatz.Community.Ledger.Row314JointInteriorPaid

namespace CollatzConjecture.Row314JointFootprints
open ThreeLowPairRank (Q)
open Row314OwnOneFullGradeTable (grade)
open Row314JointPrice (parent weight Keep)
open Row314FootRank (Foot)
open Row314CommonRank (Paid)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000

/-- Every extra comp-five comparison bought by one of the three own-one books. -/
def Support (b : ℕ) : Prop :=
  Row314JointOwnOne.Donors b ∨ Row314JointCheap.ExtraCheap b ∨ Row314JointInterior.Donors b

def Checked (h : ℕ) : Prop :=
  Row314CheapOne.Cheap h ∨ Row314CheapOneSplice.Splice h ∨ Row314JointInterior.Interior h

/-- The exact residual at the joint rank. Only own-one parents in their
donor footprint, or nonspecial companion-five parents in theirs, can
remain. Named and additional affordable paths are excluded at this rank. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h%2=0 ∧ Foot (parent h)) ∨ (h%8=7 ∧ Keep Support (parent h))) →
    h%32768≠20871 → ¬Row314CompSixCuts.Six h →
    ¬Paid (weight Support grade L) h → ¬Checked h →
    TriplingAgreementBelowWith (weight Support grade L) P (parent h) → Q P (parent h)

private theorem settleSix {L : ℕ} :
    Row314JointBottom.SettledSix Support grade L ReachesOne :=
  fun _ six live below => Row314JointPrice.compSix_paid invariant six live below

theorem row_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} :
    Row314JointBottom.Row314 Support grade L P ↔ Remaining L P := by
  apply Row314JointBottom.reduce inv
  · intro h own outside live below
    exact Row314JointOwnOne.paid (fun _ hit => Or.inl hit) inv own outside live below
  · intro h five _ outside live below
    exact Row314JointPrice.compFive_off_keep inv five outside live below
  · intro h paid live below
    rcases paid with cheap|splice|interior
    · exact Row314JointCheap.cheap_paid inv (fun _ hit => Or.inr (Or.inl hit)) cheap live below
    · exact Row314JointCheap.splice_paid inv (fun _ hit => Or.inr (Or.inl hit)) splice live below
    · exact Row314JointInterior.paid (fun _ hit => Or.inr (Or.inr hit)) inv interior live below

theorem collatz_iff_remaining {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  (Row314JointBottom.collatz_iff_row big settleSix).trans (row_iff_remaining invariant)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314JointBottom.open_steps_iff_row big settleSix).trans (row_iff_remaining invariant)

#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314JointFootprints
