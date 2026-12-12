import Collatz.Community.Ledger.Row314StableFootprints
import Collatz.Community.Ledger.Row314DeepStableOwnOne

namespace CollatzConjecture.Row314DeepStableFootprints
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TariffBottom (parent)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048

abbrev Donors := Row314DeepStableOwnOne.Donors
abbrev Previous := Row314StableOwnOne.Donors
abbrev Remaining := Row314GradedCriterion.Remaining Donors

theorem previous_named {h : ℕ} (hit : Row314GradedCriterion.Checked Previous h) :
    Row314GradedCriterion.Checked Donors h :=
  Row314GradedCriterion.checked_mono (fun _ s => Row314DeepStableOwnOne.donor_subset_stable s) hit

theorem explicit_subset {h : ℕ} (hit : Row314StableFootprints.Explicit Donors h) :
    Row314StableFootprints.Explicit Previous h := by
  obtain ⟨either,special,six,openCases⟩ := hit
  refine ⟨?_,special,six,fun old => openCases (previous_named old)⟩
  rcases either with one|⟨five,held⟩
  · exact Or.inl one
  · exact Or.inr ⟨five,Row314GradedTransport.keep_mono (fun _ s => Row314DeepStableOwnOne.donor_subset_stable s) held⟩

theorem freed_420 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L v : ℕ}
    (cls : v%864=420) (notSix : ¬Row314FootRank.Foot (2098+2304*v)) (notLow : ¬LowDonors (2098+2304*v))
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (Row314GradedCriterion.weight Donors L) P (2098+2304*v)) :
    Q P (2098+2304*v) := by
  have outside : ¬Row314StratifiedPrice.Keep LowDonors Donors (2098+2304*v) := by
    intro hit
    have old := Row314GradedTransport.keep_mono (fun _ s => Row314DeepStableOwnOne.donor_subset_c420 s) hit
    exact ((Row314C420Footprints.support_at_420 cls).mp old).elim notSix notLow
  have eq : 82+288*(7+8*v)=2098+2304*v := by omega
  rw [← eq] at outside live below ⊢
  exact Row314FlexiblePrice.compFive_off_keep inv (by omega) outside live below

theorem previous_paid_at_raised {L h : ℕ} (raised : Row314GradedCriterion.weight Previous L (parent h) <
    Row314GradedCriterion.weight Donors L (parent h)) (old : Row314CommonRank.Paid (Row314GradedCriterion.weight Previous L) h) :
    Row314CommonRank.Paid (Row314GradedCriterion.weight Donors L) h :=
  Row314GradedTransport.paid_at_raised grade L (fun _ s => Row314DeepStableOwnOne.donor_subset_stable s) raised old

theorem previous_paid_below_first_change {L h : ℕ} (small : Row314GradedCriterion.weight Previous L (parent h) ≤
    Row314StratifiedPrice.gradeCharge*2098) (old : Row314CommonRank.Paid (Row314GradedCriterion.weight Previous L) h) :
    Row314CommonRank.Paid (Row314GradedCriterion.weight Donors L) h :=
  Row314GradedPaid.paid_before_first grade L (fun _ s => Row314DeepStableOwnOne.donor_subset_stable s) small old

private theorem own {L : ℕ} : Row314GradedCriterion.OwnOne Donors L ReachesOne :=
  fun _ family off live below => Row314DeepStableOwnOne.paid (fun _ x => x) invariant family off live below

theorem collatz_iff_remaining {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  Row314GradedCriterion.collatz_iff_remaining big own

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  Row314GradedCriterion.open_steps_iff_remaining big own

#print axioms explicit_subset
#print axioms previous_paid_at_raised
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314DeepStableFootprints
