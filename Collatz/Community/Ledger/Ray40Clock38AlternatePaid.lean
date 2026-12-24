import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.Ray40Clock38AlternateLocal
import Collatz.Community.Ledger.Ray40IntervalOriginalCore
import Collatz.Community.Ledger.Row314ResidualBuyerRank

namespace CollatzConjecture.Ray40Clock38AlternatePaid

open Function
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open Row314OwnOneFullGradeTable (grade)
open CollatzConjecture.Ray40Clock38AlternateLocal (index donor)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

noncomputable abbrev old := Row314CrossedFloorBatchCriterion.weight

/-- The ray-40 buyer on the fixed donor's refusal phase. -/
abbrev B (z : ℕ) : ℕ :=
  CollatzConjecture.Ray40IntervalCorePrice.rayBuyer (2809+16384*index z)

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
private noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

/-- The buyer form is the literal alternate-local buyer. -/
theorem buyer_form (z : ℕ) : B z = CollatzConjecture.Ray40Clock38AlternateLocal.buyer z := by
  show 27023769890578+21134460321792*(2809+16384*(5551945554943766+9007199254740992*z)) =
    1922455519882583939775356942446354+3118895845536529913707451148926976*z
  ring

theorem buyer_phase (z : ℕ) : B z%576=82 :=
  CollatzConjecture.Ray40IntervalCorePrice.buyer_phase (2809+16384*index z)

theorem donor_pos (z : ℕ) : 0 < donor z := by unfold donor; omega

theorem donor_unit (z : ℕ) : donor z%9=1 := by
  have h : donor z%288=82 := by
    show (610339777776914046898438228114+990184780655091412432507109376*z)%288=82
    omega
  omega

theorem donor_phase576 (z : ℕ) : donor z%576=82 := by
  show (610339777776914046898438228114+990184780655091412432507109376*z)%576=82
  omega

theorem donor_lt (z : ℕ) : donor z < B z := by
  rw [buyer_form]
  exact (CollatzConjecture.Ray40Clock38AlternateLocal.witness z).2.2.2

/-- The donor is the literal ray-four direct image at the stated parameter. -/
theorem donor_direct (z : ℕ) :
    Row314RepriceLower.DirectImages (donor z) := by
  have hd := (CollatzConjecture.Ray40Clock38AlternateLocal.witness z).2.2.1
  rw [hd]
  exact Row314RepriceLower.DirectImages.ray4 _

theorem donor_shield (z : ℕ) : Shield (donor z) := by
  have hd := (CollatzConjecture.Ray40Clock38AlternateLocal.witness z).2.2.1
  rw [hd]
  exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray4 _)

theorem donor_live (z : ℕ) : ThreeRow224Price.Live (donor z) := by
  have addr : donor z=82+576*(donor z/576) := by
    have := donor_phase576 z; omega
  rw [addr]
  exact Original54HeightOneRank.live _

theorem donor_fee (z : ℕ) : fee (donor z)=2^30 := by
  change Row314TwoFamilyPrice.price _ _ _ _ grade (donor z)=_
  have phase := donor_phase576 z
  have shield := donor_shield z
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_low grade phase shield] <;> rfl

/-- The donor's old wallet is at most the buyer-form fee `K*2^30*d` in both
the marked (`old d = d`) and retained (`old d = K*stock d`, stock at fee
`2^30`) cases. -/
theorem donor_old_le (z : ℕ) : old (donor z) ≤ K*(2^30*donor z) := by
  classical
  have hK : 0 < K := Nat.succ_pos _
  have h288 : donor z%288=82 := by have := donor_phase576 z; omega
  have stock_eq : stock (donor z)=2^30*donor z :=
    (ThreeRow314Price.at_open314 (L:=scale) (price:=fee)
      (multiplier:=Row314TariffBottom.ceiling Row314FootRank.high)
      (donor_live z) h288).trans (congrArg (·*donor z) (donor_fee z))
  by_cases hit : Mark (donor z)
  · have hd : old (donor z) = donor z := Row314CostlyTerminalLift.at_discount hit
    rw [hd]
    have hle1 : 1 ≤ K*2^30 := Nat.mul_pos hK (by decide)
    calc donor z = donor z*1 := (mul_one _).symm
      _ ≤ donor z*(K*2^30) := Nat.mul_le_mul (le_refl _) hle1
      _ = K*(2^30*donor z) := by ring
  · have retained : old (donor z)=K*stock (donor z) :=
      Row314CostlyTerminalLift.at_retained hit
    rw [retained, stock_eq]

theorem buyer_old (z : ℕ) : old (B z)=K*(2^30*B z) :=
  CollatzConjecture.Ray40IntervalCorePrice.buyer_fee (2809+16384*index z)

/-- Strict old-wallet decrease from the fixed donor to its buyer. -/
theorem price_lt (z : ℕ) : old (donor z) < old (B z) := by
  have hK : 0 < K := Nat.succ_pos _
  rw [buyer_old]
  refine lt_of_le_of_lt (donor_old_le z) ?_
  calc K*(2^30*donor z) = (K*2^30)*donor z := by ring
    _ < (K*2^30)*B z :=
        mul_lt_mul_of_pos_left (donor_lt z) (Nat.mul_pos hK (by decide))
    _ = K*(2^30*B z) := by ring

theorem parent_eq (z : ℕ) :
    Row314CommonRank.parent ((B z-82)/288) = B z := by
  have h288 : B z%288=82 := by have := buyer_phase z; omega
  show 82+288*((B z-82)/288) = B z
  omega

/-- The exact `PaidCrossed old` transfer at every caller with parent `B z`. -/
theorem paidCrossed_alt (z : ℕ) :
    Row314PaidCrossed.PaidCrossed old ((B z-82)/288) := by
  have contacts := CollatzConjecture.Ray40Clock38AlternateLocal.actual_contacts z
  have meets1 : Row314SmallerTransfers.Meets (B z) (donor z) := by
    refine ⟨56, 0, ?_⟩
    rw [buyer_form]
    exact contacts.1
  have meets2 : Row314SmallerTransfers.Meets (9*B z-1) (9*donor z-1) := by
    refine ⟨97, 41, ?_⟩
    rw [buyer_form]
    exact contacts.2.1.trans contacts.2.2.symm
  have meets1' : Row314SmallerTransfers.Meets
      (Row314CommonRank.parent ((B z-82)/288)) (donor z) := by
    rw [parent_eq]; exact meets1
  have meets2' : Row314SmallerTransfers.Meets
      (9*Row314CommonRank.parent ((B z-82)/288)-1) (9*donor z-1) := by
    rw [parent_eq]; exact meets2
  refine Or.inl (Or.inr (Or.inr (Or.inl ⟨donor z, donor_pos z, donor_unit z, ?_,
    meets1', meets2'⟩)))
  rw [parent_eq]
  exact price_lt z

/-- `¬Source` on every caller whose parent is `B z`, from the crossed field. -/
theorem not_source_alt (z : ℕ) :
    ¬Row314ResidualBuyerRank.Source ((B z-82)/288) :=
  fun src => src.crossed (paidCrossed_alt z)

theorem not_source_of_parent (z : ℕ) {h : ℕ}
    (hp : Row314CommonRank.parent h = B z) :
    ¬Row314ResidualBuyerRank.Source h := by
  have hh : h = (B z-82)/288 := by
    have hp' : 82+288*h = B z := hp
    have h288 : B z%288=82 := by have := buyer_phase z; omega
    omega
  rw [hh]
  exact not_source_alt z

#print axioms donor_direct
#print axioms donor_old_le
#print axioms price_lt
#print axioms paidCrossed_alt
#print axioms not_source_alt
end CollatzConjecture.Ray40Clock38AlternatePaid
