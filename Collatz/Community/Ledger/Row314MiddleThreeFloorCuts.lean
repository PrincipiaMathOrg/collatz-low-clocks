import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.Row314AssignedThreeFloor
import Collatz.Community.Ledger.Row314ShorterAssignedThreeFloor

/-! Three-Floor paths at the common rank, using the direct helper progressions
from Row314DirectSupport and the two affine paths constructed by @kelvinleung. -/

namespace CollatzConjecture.Row314MiddleThreeFloorCuts

open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates (value)
open Row314MiddleFootprints (weight)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

theorem direct_key {E : ℕ → Prop} {b : ℕ} (L : ℕ) (live : Live b) (donor : Row314DirectSupport.Donors b) :
    Row314MiddleRaise.weight E L b = b := by
  have phase : b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b := by
    cases donor <;> unfold Row314OwnThreeFourFive.Raised <;> omega
  have low : LowDonors b := Or.inr (Or.inr (Or.inl donor))
  change ThreeRow314Price.weight L _ _ b=b
  rw [ThreeRow314Price.at_open314 live (by omega : b%288=82),
    Row314MiddleRaise.at_floor (Or.inl low),Row314MiddleRaise.old,
    Row314TwoFamilyPrice.off_six grade (by omega : b%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : b%576≠82),
    Row314StratifiedPrice.of_A grade phase.1 phase.2 low, Nat.one_mul]

theorem caller_lower {E : ℕ → Prop} {b : ℕ} (L : ℕ) (live : Live b) (row : b%288=82) : b ≤ Row314MiddleRaise.weight E L b := by
  change b ≤ ThreeRow314Price.weight L _ _ b
  rw [ThreeRow314Price.at_open314 live row]
  exact Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive _ _)

open Row314AssignedThreeFloor (caller first second third index) in
theorem long_paid {E : ℕ → Prop} {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Row314TariffBottom.Goal (Row314MiddleRaise.weight E L) P (index z) := by
  intro below
  change TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (82+288*index z) at below
  change ThreeLowPairRank.Q P (82+288*index z)
  rw [← Row314AssignedThreeFloor.caller_index] at below ⊢
  obtain ⟨bl,cl,dl,el⟩ := Row314AssignedThreeFloor.forms_live z
  apply Row314AssignedThreeFloor.three_helpers inv z
    (caller_lower L bl (mod_val caller z _ _ (by decide) (by decide +kernel))) _ _ _ below
  · apply (direct_key L cl _).le
    rw [Row314AssignedThreeFloor.first_gate]
    exact .gate6 _
  · apply (direct_key L dl _).le
    rw [Row314AssignedThreeFloor.second_gate]
    exact .gate3 _
  · apply (direct_key L el _).le
    rw [Row314AssignedThreeFloor.third_gate]
    exact .gate1 _

open Row314ShorterAssignedThreeFloor (caller first second third index) in
theorem short_paid {E : ℕ → Prop} {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Row314TariffBottom.Goal (Row314MiddleRaise.weight E L) P (index z) := by
  intro below
  change TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (82+288*index z) at below
  change ThreeLowPairRank.Q P (82+288*index z)
  rw [← Row314ShorterAssignedThreeFloor.caller_index] at below ⊢
  obtain ⟨bl,cl,dl,el⟩ := Row314ShorterAssignedThreeFloor.forms_live z
  apply Row314ShorterAssignedThreeFloor.three_helpers inv z
    (caller_lower L bl (mod_val caller z _ _ (by decide) (by decide +kernel))) _ _ _ below
  · apply (direct_key L cl _).le
    rw [Row314ShorterAssignedThreeFloor.first_gate]
    exact .gate5 _
  · apply (direct_key L dl _).le
    rw [Row314ShorterAssignedThreeFloor.second_gate]
    exact .gate3 _
  · apply (direct_key L el _).le
    rw [Row314ShorterAssignedThreeFloor.third_gate]
    exact .gate1 _

def Selected (h : ℕ) : Prop :=
  ∃ z, h=Row314AssignedThreeFloor.index z ∨ h=Row314ShorterAssignedThreeFloor.index z

theorem selected_paid {E : ℕ → Prop} {L h : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Selected h) : Row314TariffBottom.Goal (Row314MiddleRaise.weight E L) P h := by
  obtain ⟨z,rfl|rfl⟩ := hit
  · exact long_paid inv z
  · exact short_paid inv z

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314MiddleFootprints.Explicit h → ¬Row314CommonRank.Paid (weight L) h →
    ¬Selected h → Row314TariffBottom.Goal (weight L) P h

theorem remaining_iff {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314MiddleFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h explicit unpaid _
    exact old h explicit.1 explicit.2.1 explicit.2.2.1 unpaid explicit.2.2.2
  intro next h tight special six unpaid checked
  by_cases hit : Selected h
  · exact selected_paid inv hit
  exact next h ⟨tight,special,six,checked⟩ unpaid hit

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff invariant)

/-- Both paths remain paid on the successor that preserves old receipts at their callers. -/
def BuyerRemaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h →
    ¬Row314CommonRank.Paid (Row314BuyerFootprints.weight L) h →
    ¬Selected h → Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P h

theorem buyer_open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ BuyerRemaining L ReachesOne := by
  rw [Row314BuyerFootprints.open_steps_iff_remaining big]
  constructor
  · intro old h explicit unpaid _
    exact old h explicit.1 explicit.2.1 explicit.2.2.1 unpaid explicit.2.2.2
  intro next h tight special six unpaid checked
  by_cases hit : Selected h
  · exact selected_paid invariant hit
  exact next h ⟨tight,special,six,checked⟩ unpaid hit

#print axioms buyer_open_steps_iff_remaining
#print axioms direct_key
#print axioms long_paid
#print axioms short_paid
#print axioms selected_paid
#print axioms open_steps_iff_remaining

end CollatzConjecture.Row314MiddleThreeFloorCuts
