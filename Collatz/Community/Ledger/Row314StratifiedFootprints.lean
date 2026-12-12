import Collatz.Community.Ledger.Row314StratifiedBottom
import Collatz.Community.Ledger.Row314StratifiedCompSix
import Collatz.Community.Ledger.Row314StratifiedOwnOne
import Collatz.Community.Ledger.Row314StratifiedCheapCuts
import Collatz.Community.Ledger.Row314StratifiedInterior
import Collatz.Community.Ledger.Row314StratDirectPlus

namespace CollatzConjecture.Row314StratifiedFootprints
open ThreeLowPairRank (Q)
open Row314OwnOneFullGradeTable (grade)
open Row314StratifiedPrice (parent weight Keep)
open Row314FootRank (Foot)
open Row314CommonRank (Paid)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000

/-- The lowest fee protects helpers bought by floor-priced own-one sources. -/
def LowDonors (b : ℕ) : Prop := Row314JointCheap.ExtraCheap b ∨ Row314JointInterior.Donors b

abbrev GradedDonors := Row314JointOwnOne.Donors

def Checked (h : ℕ) : Prop :=
  Row314CheapOne.Cheap h ∨ Row314CheapOneSplice.Splice h ∨ Row314JointInterior.Interior h ∨
    ∃ v, h=7+8*v ∧ Row314StratDirectPlus.Cells LowDonors GradedDonors grade v

/-- The exact residual at the joint rank. Only own-one parents in their
donor footprint, or nonspecial companion-five parents in theirs, can
remain. Named and additional affordable paths are excluded at this rank. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h%2=0 ∧ Foot (parent h)) ∨ (h%8=7 ∧ Keep LowDonors GradedDonors (parent h))) →
    h%32768≠20871 → ¬Row314CompSixCuts.Six h →
    ¬Paid (weight LowDonors GradedDonors grade L) h → ¬Checked h →
    TriplingAgreementBelowWith (weight LowDonors GradedDonors grade L) P (parent h) → Q P (parent h)

private theorem settleSix {L : ℕ} :
    Row314StratifiedBottom.SettledSix LowDonors GradedDonors grade L ReachesOne :=
  fun _ six live below => Row314StratifiedPrice.compSix_paid invariant six live below

theorem row_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} :
    Row314StratifiedBottom.Row314 LowDonors GradedDonors grade L P ↔ Remaining L P := by
  apply Row314StratifiedBottom.reduce inv
  · intro h own outside live below
    exact Row314StratifiedOwnOne.paid (fun _ hit => hit) inv own outside live below
  · intro h five _ outside live below
    exact Row314StratifiedPrice.compFive_off_keep inv five outside live below
  · intro h paid live below
    rcases paid with cheap|splice|interior|⟨v,rfl,cell⟩
    · exact Row314StratifiedCheap.cheap_paid inv (fun _ hit => Or.inl hit) cheap live below
    · exact Row314StratifiedCheap.splice_paid inv (fun _ hit => Or.inl hit) splice live below
    · exact Row314StratifiedInterior.paid (fun _ hit => Or.inr hit) inv interior live below
    · have eq : parent (7+8*v)=2098+2304*v := by unfold parent Row314JointPrice.parent; omega
      rw [eq] at live below ⊢
      exact Row314StratDirectPlus.covered inv (fun _ hit => Or.inl hit) cell live below

theorem collatz_iff_remaining {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  (Row314StratifiedBottom.collatz_iff_row big settleSix).trans (row_iff_remaining invariant)

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314StratifiedBottom.open_steps_iff_row big settleSix).trans (row_iff_remaining invariant)

#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314StratifiedFootprints
