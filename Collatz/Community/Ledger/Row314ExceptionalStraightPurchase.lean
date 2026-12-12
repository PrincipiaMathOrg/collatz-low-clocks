import Collatz.Community.Ledger.Row314ExceptionalStraightHelperFloor
import Collatz.Community.Ledger.Row314ExceptionalBatchBlock207408273

/-! # The straight helper of the exceptional Batch ray: contacts and conditional purchase
(part lean-04af3144b514)

On the exceptional ray `buyer (u w)` (`Row314ExceptionalBatchFloor`), the straight helper is
`s w = 30928103698566878002 + 31128880624384868352 w`
(`Row314ExceptionalStraightHelperFloor.s`).

* `contacts`: `T^8 (buyer (u w)) = T^30 (s w)` and `T^11 (9 buyer - 1) = T^33 (9 s - 1)` for every `w`.
  These are straight contacts: the helper meets the buyer and its gate meets the buyer's gate.
* `price`: if `Floor LowDonors (s w)`, then `weight (s w) ≤ K * s w`. The fee is 1, from the residues
  `s ≡ 82 (288)`, `370 (576)`, `2098 (2304)`, `4402 (4608)`, `9010 (9216)`, not Raised, and `Keep` via
  `protected_five_iff`.
* `paid`: if `Floor LowDonors (s w)`, then `Below weight P (parent (index (u w))) → Q P (parent (index (u w)))`.
  This holds because `s w < 2^30 · buyer` and the buyer costs `K · 2^30 · buyer`.

With `Row314ExceptionalStraightHelperFloor.floor_of_classes` this pays the five landed `Classes`.
`open_steps_iff` removes them from the Block207408273 frontier. -/

namespace CollatzConjecture.Row314ExceptionalStraightPurchase
open Function
open Row314CommonRank (parent Below Guard Paid)
open Row314BatchPointed (Callback Discounted weight)
open Row314BatchCrossedShield (buyer)
open Row314CrossedFamilyPurchases (index)
open Row314ExceptionalBatchFloor (u caller_shield)
open Row314ExceptionalStraightHelperFloor (s)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor Keep)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee)
open Row314OwnOneFullGradeTable (grade)
open ThreeHeightSixGateCertificates (Form value upper endpoint Safe safe_at)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private affine_contact from Collatz.Community.Ledger.Row314ExceptionalBatchFloor
open private ordinary_price marked_price shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 17000
set_option maxHeartbeats 4500000

/-- The straight helper as an affine form in `w`. -/
def helper : Form := ⟨30928103698566878002,31128880624384868352⟩

private theorem helper_eq (w : ℕ) : s w = value helper w := rfl

private theorem helper_data :
    Safe helper ∧ 2^8 ∣ Row314ExceptionalBatchFloor.sourceForm.slope ∧ 2^30 ∣ helper.slope ∧
    2^11 ∣ (upper Row314ExceptionalBatchFloor.sourceForm).slope ∧ 2^33 ∣ (upper helper).slope ∧
    endpoint Row314ExceptionalBatchFloor.sourceForm 8 = endpoint helper 30 ∧
    endpoint (upper Row314ExceptionalBatchFloor.sourceForm) 11 = endpoint (upper helper) 33 := by
  decide +kernel

theorem contacts (w : ℕ) :
    shortcutStep^[8] (buyer (u w)) = shortcutStep^[30] (s w) ∧
    shortcutStep^[11] (9*buyer (u w)-1) = shortcutStep^[33] (9*s w-1) := by
  obtain ⟨_,a,b,c,d,lo,hi⟩ := helper_data
  rw [← Row314ExceptionalBatchFloor.source_eq, helper_eq,
    ← upper_value _ _ (by decide : 0 < Row314ExceptionalBatchFloor.sourceForm.constant),
    ← upper_value _ _ (by decide : 0 < helper.constant)]
  exact ⟨affine_contact a b lo w, affine_contact c d hi w⟩

/-- Under `Floor LowDonors`, the straight helper pays fee one: `weight (s w) ≤ K · s w`. -/
theorem price {w : ℕ} (low : Floor LowDonors (s w)) :
    weight (s w) ≤ Row314CostedPointed.K * s w := by
  have row : s w%288=82 := by unfold s; omega
  have notOne : s w%576=370 := by unfold s; omega
  have five : s w%2304=2098 := by unfold s; omega
  have notSix : s w%4608=4402 := by unfold s; omega
  have notOwnFive : s w%9216=9010 := by unfold s; omega
  have notSpecial : s w%9437184≠6010930 := by unfold s; omega
  have live : Live (s w) := by
    apply ThreeRow224Price.live_of_cheap _ (Or.inr row)
    rw [helper_eq]
    exact (safe_at helper_data.1 w).1
  have ordinary : ¬Row314OwnThreeFourFive.Raised (s w) := by
    rintro (own3|own4|own5|special) <;> omega
  have keep : Keep LowDonors Donors (s w) :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl low)
  have stock : ThreeRow314Price.weight scale fee (Row314TariffBottom.ceiling Row314FootRank.high)
      (s w)=s w := by
    rw [ThreeRow314Price.at_open314 live row]
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (s w) * s w = s w
    rw [Row314TwoFamilyPrice.off_six grade (by have := notSix; omega : s w%4608≠946),
      Row314FlexiblePrice.at_not_one grade (by have := notOne; omega : s w%576≠82),
      Row314StratifiedPrice.at_floor grade five ordinary keep low,Nat.one_mul]
  by_cases hit : Discounted (s w)
  · rw [marked_price hit]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · rw [ordinary_price hit]
    change Row314CostedPointed.K * ThreeRow314Price.weight scale fee
      (Row314TariffBottom.ceiling Row314FootRank.high) (s w) ≤ _
    rw [stock]

theorem cheaper {w : ℕ} (low : Floor LowDonors (s w)) : weight (s w) < weight (buyer (u w)) := by
  have priceB : weight (buyer (u w)) = Row314CostedPointed.K*(2^30*buyer (u w)) := by
    rw [ordinary_price (Row314WideBatchFrontier.unmarked _),
      shield_stock (by change (1069882424722+5566277615616*u w)%576=82; omega) (caller_shield w)]
  have room : s w < 2^30*buyer (u w) := by
    rw [← Row314ExceptionalBatchFloor.source_eq]
    change 30928103698566878002+31128880624384868352*w <
      2^30*(16126576134864274+16231265527136256*w)
    simp only [Nat.reducePow]
    omega
  rw [priceB]
  exact (price low).trans_lt (Nat.mul_lt_mul_of_pos_left room (Nat.succ_pos _))

/-- The conditional straight purchase of the exceptional callback. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ}
    (low : Floor LowDonors (s w)) (below : Below weight P (parent (index (u w)))) :
    Q P (parent (index (u w))) := by
  rw [Row314CrossedFamilyPurchases.physical] at below ⊢
  have gate : Q P (s w) := below (s w) (by unfold s; omega) (by unfold s; omega) (cheaper low)
  obtain ⟨lo,hi⟩ := contacts w
  have l1 : P (buyer (u w)) ↔ P (s w) := by
    rw [OriginalGate54Contacts.labels inv 8 (buyer (u w)), lo]
    exact (OriginalGate54Contacts.labels inv 30 (s w)).symm
  have l2 : P (9*buyer (u w)-1) ↔ P (9*s w-1) := by
    rw [OriginalGate54Contacts.labels inv 11 (9*buyer (u w)-1), hi]
    exact (OriginalGate54Contacts.labels inv 33 (9*s w-1)).symm
  exact l1.trans (gate.trans l2.symm)

/-! ## The five landed Floor classes leave the exceptional frontier -/

def Covered (h : ℕ) : Prop := ∃ w, Row314ExceptionalStraightHelperFloor.Classes w ∧ h=index (u w)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback h → ¬Paid weight h → ¬Row314BatchSeedCriterion.Covered h →
    ¬Row314WideBatchFrontier.Covered h → ¬Row314ExceptionalBatchFloor.Covered h →
    ¬Row314ExceptionalBatchRefined.Covered h → ¬Row314ExceptionalBatchTernary.Covered h →
    ¬Row314ExceptionalBatchBlock207408273.Covered h → ¬Covered h →
    Below weight P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314ExceptionalBatchBlock207408273.Remaining P ↔ Remaining P := by
  constructor
  · intro prev h guard cb unpaid seed wide first refined ternary block _ below
    exact prev h guard cb unpaid seed wide first refined ternary block below
  · intro rest h guard cb unpaid seed wide first refined ternary block below
    by_cases hit : Covered h
    · obtain ⟨w,cls,rfl⟩ := hit
      exact paid inv (Row314ExceptionalStraightHelperFloor.floor_of_classes cls).1 below
    · exact rest h guard cb unpaid seed wide first refined ternary block hit below

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314ExceptionalBatchBlock207408273.open_steps_iff.trans (remaining_iff invariant)

#print axioms contacts
#print axioms price
#print axioms paid
#print axioms open_steps_iff
end CollatzConjecture.Row314ExceptionalStraightPurchase
