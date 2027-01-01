import Collatz.Community.Ledger.Row314InitialArmTransfer
import Collatz.Community.Ledger.Ray40HelperPrice
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314StockForest
import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314BatchShieldCrossed
import Collatz.Community.Ledger.Original54HeightOneRank
import Mathlib.Tactic

namespace CollatzConjecture.LongExcursionFloorPrice

open Row314BatchRetainedShield (stock)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314PrepaidFrontier (old)
open ThreeHeightSixGateCertificates (Gate Form value)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

private abbrev donor (z : ℕ) := 7892904754+14693280768*z
private abbrev buyer (z : ℕ) := 82+576*z

private theorem foot_lane (z : ℕ) :
    Row314FootRank.Foot (65170+147456*(95159+177147*z)) := by
  let g : Gate := ⟨⟨14031830674,13060694016⟩,13,false⟩
  have member : g ∈ Row314FootRank.b729_54 :=
    List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩
  refine ⟨_,.of729_54,g,member,?_⟩
  change (65170+147456*(95159+177147*z))%13060694016=14031830674%13060694016
  omega

private theorem floor_donor (z : ℕ) :
    Row314StratifiedPrice.Floor LowDonors (donor z) := by
  apply Or.inr; apply Or.inl
  refine ⟨95159+177147*z, ?_, ?_⟩
  · show donor z = 82+288*(127+288*(95159+177147*z))
    unfold donor; omega
  · show Row314FootRank.Foot (82+288*(226+512*(95159+177147*z)))
    have e : 82+288*(226+512*(95159+177147*z)) = 65170+147456*(95159+177147*z) := by ring
    rw [e]; exact foot_lane z

private theorem stock_donor (z : ℕ) : stock (donor z) = donor z := by
  have five : donor z%2304=2098 := by unfold donor; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (donor z) := by
    unfold Row314OwnThreeFourFive.Raised donor; omega
  have floor : Row314StratifiedPrice.Floor LowDonors (donor z) := floor_donor z
  have keep : Keep (donor z) :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inl floor)
  have unit : fee (donor z) = 1 := by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (donor z)=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),
      Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.at_floor grade five nr keep floor
  have eq : donor z=2098+2304*(donor z/2304) := by omega
  have live : ThreeRow224Price.Live (donor z) := by
    rw [eq]; exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight ThreeRow224Closed.scale fee _ (donor z)=donor z
  rw [ThreeRow314Price.at_open314 live (by omega),unit,Nat.one_mul]

theorem old_lane_lt (z : ℕ)
    (hB : ¬ Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
      (buyer z)) :
    old (donor z) < old (buyer z) := by
  classical
  have hk : 0 < Row314CostedPointed.K := Nat.succ_pos _
  have hstockB : 2^30 * buyer z ≤ stock (buyer z) :=
    Row314InitialArmTransfer.stock_ge
      (Row314InitialArmTransfer.live_of_576 (by unfold buyer; omega) (by unfold buyer; omega))
      (by unfold buyer; omega) (by unfold buyer; omega)
  have holdB : old (buyer z) = Row314CostedPointed.K * stock (buyer z) :=
    Row314CostlyTerminalLift.at_retained hB
  have hge : Row314CostedPointed.K*(2^30*buyer z) ≤ old (buyer z) := by
    rw [holdB]
    exact Nat.mul_le_mul_left _ hstockB
  have hlt : donor z < 2^30 * buyer z := by unfold donor buyer; omega
  have holdc : old (donor z) ≤ Row314CostedPointed.K * donor z := by
    by_cases mark : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep
        Extra (donor z)
    · rw [show old (donor z) = donor z from Row314CostlyTerminalLift.at_discount mark]
      exact Nat.le_mul_of_pos_left _ hk
    · rw [show old (donor z) = Row314CostedPointed.K * stock (donor z) from
        Row314CostlyTerminalLift.at_retained mark, stock_donor z]
  calc old (donor z) ≤ Row314CostedPointed.K * donor z := holdc
    _ < Row314CostedPointed.K * (2^30 * buyer z) :=
        Nat.mul_lt_mul_of_pos_left hlt hk
    _ ≤ old (buyer z) := hge

theorem old_long_excursion_lt (w : ℕ)
    (hB : ¬ Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
      (buyer (1+2^42*3^21*w))) :
    old (donor (1+2^42*3^21*w)) < old (buyer (1+2^42*3^21*w)) :=
  old_lane_lt _ hB

end CollatzConjecture.LongExcursionFloorPrice
