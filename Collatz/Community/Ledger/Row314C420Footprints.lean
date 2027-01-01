import Collatz.Community.Ledger.Row314GradedCriterion
import Collatz.Community.Ledger.Row314C420Scope
import Collatz.Community.Ledger.Row314C420OwnOne

namespace CollatzConjecture.Row314C420Footprints
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors GradedDonors)
open Row314RebookedFootprints (Shield)
open Row314TariffBottom (parent)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048

abbrev Donors := Row314C420OwnOne.Donors
abbrev Remaining := Row314GradedCriterion.Remaining Donors

theorem old_checked {h : ℕ} (hit : Row314LocalizedFootprints.Checked h) :
    Row314GradedCriterion.Checked Donors h :=
  Row314GradedCriterion.checked_mono (X:=GradedDonors) (Y:=Donors) (fun _ s => s.1) hit

theorem support_at_420 {v : ℕ} (cls : v%864=420) :
    Row314StratifiedPrice.Keep LowDonors Donors (2098+2304*v) ↔
    Row314FootRank.Foot (2098+2304*v) ∨ LowDonors (2098+2304*v) := by
  constructor
  · rintro ((foot|low|grade)|⟨t,eq,_⟩|⟨t,eq,_⟩)
    · exact Or.inl foot
    · exact Or.inr low
    · have bad := grade.2
      change (2098+2304*v)%1990656≠969778 at bad
      omega
    · unfold Row314JointPrice.parent at eq; omega
    · unfold Row314JointPrice.parent at eq; omega
  · rintro (foot|low)
    · exact Row314JointPrice.keep_of_foot foot
    · exact Row314JointPrice.keep_of_extra (Or.inl low)

theorem freed_420 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L v : ℕ}
    (cls : v%864=420) (notSix : ¬Row314FootRank.Foot (2098+2304*v)) (notLow : ¬LowDonors (2098+2304*v))
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (Row314GradedCriterion.weight Donors L) P (2098+2304*v)) :
    Q P (2098+2304*v) := by
  have e : 82+288*(7+8*v)=2098+2304*v := by omega
  have out : ¬Row314StratifiedPrice.Keep LowDonors Donors (2098+2304*v) :=
    fun held => ((support_at_420 cls).mp held).elim notSix notLow
  rw [← e] at out live below ⊢
  exact Row314FlexiblePrice.compFive_off_keep inv (by omega) out live below

theorem previous_paid_at_raised {L h : ℕ} (raised : Row314GradedCriterion.weight GradedDonors L (parent h) <
    Row314GradedCriterion.weight Donors L (parent h)) (old : Row314CommonRank.Paid (Row314GradedCriterion.weight GradedDonors L) h) :
    Row314CommonRank.Paid (Row314GradedCriterion.weight Donors L) h :=
  Row314GradedTransport.paid_at_raised grade L (fun _ (hit : Donors _) => hit.1) raised old

theorem previous_paid_below_first_change {L h : ℕ} (small : Row314GradedCriterion.weight GradedDonors L (parent h) ≤
    Row314StratifiedPrice.gradeCharge*969778) (old : Row314CommonRank.Paid (Row314GradedCriterion.weight GradedDonors L) h) :
    Row314CommonRank.Paid (Row314GradedCriterion.weight Donors L) h :=
  Row314C420Scope.paid_below_first_change grade L small old

private theorem own {L : ℕ} : Row314GradedCriterion.OwnOne Donors L ReachesOne :=
  fun _ family off live below => Row314C420OwnOne.paid (fun _ x => x) invariant family off live below

theorem collatz_iff_remaining {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  Row314GradedCriterion.collatz_iff_remaining big own

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  Row314GradedCriterion.open_steps_iff_remaining big own

#print axioms freed_420
#print axioms previous_paid_at_raised
#print axioms previous_paid_below_first_change
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314C420Footprints
