import Collatz.Community.Ledger.Row314C420Footprints
import Collatz.Community.Ledger.Row314GradedPaid
import Collatz.Community.Ledger.Row314StableOwnOne
import Collatz.Community.Ledger.Row314StableOwnOneC420

namespace CollatzConjecture.Row314StableFootprints
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314RebookedFootprints (Shield)
open Row314TariffBottom (parent)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 2048

abbrev Donors := Row314StableOwnOne.Donors
abbrev Previous := Row314C420OwnOne.Donors
abbrev Remaining := Row314GradedCriterion.Remaining Donors

/-- The computable periodic parts of the frontier before removing the additional
existential rank-specific Paid predicate. The predicates also record the exact
named certificate exclusions, including their finite initial cases. -/
def Explicit (X : ℕ → Prop) (h : ℕ) : Prop :=
  Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors X) h ∧
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Row314GradedCriterion.Checked X h

theorem previous_named {h : ℕ} (hit : Row314GradedCriterion.Checked Previous h) :
    Row314GradedCriterion.Checked Donors h :=
  Row314GradedCriterion.checked_mono (fun _ s => Row314StableOwnOne.donor_subset_c420 s) hit

theorem explicit_subset {h : ℕ} (hit : Explicit Donors h) : Explicit Previous h := by
  obtain ⟨either,notSpecial,notSix,notNew⟩ := hit
  refine ⟨?_,notSpecial,notSix,fun h => notNew (previous_named h)⟩
  rcases either with one|⟨five,h⟩
  · exact Or.inl one
  · exact Or.inr ⟨five,Row314GradedTransport.keep_mono (fun _ s => Row314StableOwnOne.donor_subset_c420 s) h⟩

/-- The two legacy-helper images have odd companion-five cofactor. -/
theorem support_at_even {v : ℕ} (even : v%2=0) : Row314StratifiedPrice.Keep LowDonors Donors (2098+2304*v) ↔
    Row314FootRank.Foot (2098+2304*v) ∨ LowDonors (2098+2304*v) ∨ Donors (2098+2304*v) := by
  constructor
  · rintro (base|⟨t,eq,_⟩|⟨t,eq,_⟩)
    · exact base
    · unfold Row314JointPrice.parent at eq; omega
    · unfold Row314JointPrice.parent at eq; omega
  · exact Or.inl

theorem freed_420 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L v : ℕ}
    (cls : v%864=420) (notSix : ¬Row314FootRank.Foot (2098+2304*v)) (notLow : ¬LowDonors (2098+2304*v))
    (live : Live (2098+2304*v)) (below : TriplingAgreementBelowWith (Row314GradedCriterion.weight Donors L) P (2098+2304*v)) :
    Q P (2098+2304*v) := by
  have outside : ¬Row314StratifiedPrice.Keep LowDonors Donors (2098+2304*v) := by
    intro hit
    have old := Row314GradedTransport.keep_mono (fun _ s => Row314StableOwnOne.donor_subset_c420 s) hit
    exact ((Row314C420Footprints.support_at_420 cls).mp old).elim notSix notLow
  have eq : 82+288*(7+8*v)=2098+2304*v := by omega
  rw [← eq] at outside live below ⊢
  exact Row314FlexiblePrice.compFive_off_keep inv (by omega) outside live below

theorem previous_paid_at_raised {L h : ℕ} (raised : Row314GradedCriterion.weight Previous L (parent h) <
    Row314GradedCriterion.weight Donors L (parent h)) (old : Row314CommonRank.Paid (Row314GradedCriterion.weight Previous L) h) :
    Row314CommonRank.Paid (Row314GradedCriterion.weight Donors L) h :=
  Row314GradedTransport.paid_at_raised grade L (fun _ s => Row314StableOwnOne.donor_subset_c420 s) raised old

theorem previous_paid_below_first_change {L h : ℕ} (small : Row314GradedCriterion.weight Previous L (parent h) ≤
    Row314StratifiedPrice.gradeCharge*2098) (old : Row314CommonRank.Paid (Row314GradedCriterion.weight Previous L) h) :
    Row314CommonRank.Paid (Row314GradedCriterion.weight Donors L) h :=
  Row314GradedPaid.paid_before_first grade L (fun _ s => Row314StableOwnOne.donor_subset_c420 s) small old

private theorem own {L : ℕ} : Row314GradedCriterion.OwnOne Donors L ReachesOne :=
  fun _ family off live below => Row314StableOwnOne.paid (fun _ x => x) invariant family off live below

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
end CollatzConjecture.Row314StableFootprints
