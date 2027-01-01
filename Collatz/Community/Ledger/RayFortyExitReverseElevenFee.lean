import Collatz.Community.Ledger.Ray40OddAbsoluteBudget

namespace CollatzConjecture.RayFortyExitReverseElevenFee
open Ray40IntervalGeometry (buyer)
open Ray40OddAbsoluteBudget (c)
open Ray40IntervalCorePrice (old A)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private bottom_left from Collatz.Community.Ledger.TriplingNineStackedThree
open private roof old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
private noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

private theorem stock_109 {d : ℕ} (phase : d%576=109) : stock d=152*A*d := by
  classical
  have unit : d%9=1 := by omega
  have off : ¬TriplingNineStackedThree.Bottom d := by
    rintro (r|r|r) <;> omega
  have cheap : ¬ThreeCompanionSevenRank.Cheap7 d := by
    rintro (⟨r,_⟩ | ⟨r,_,_,_⟩ | ⟨r,_,_,_⟩)
    · exact off (.inl r)
    · exact off (.inr (.inl r))
    · exact off (.inr (.inr r))
  have live : ¬ThreeRow224Price.Live d := by
    rintro ⟨_,r|r⟩ <;> omega
  have tier : TriplingNineStackedThree.tier d=0 := by
    unfold TriplingNineStackedThree.tier
    split_ifs <;> omega
  have charged : ¬TriplingNineStackedThree.Free d := fun free =>
    off (bottom_left d free unit tier)
  change ThreeRow224Price.W
      (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
      (Row314TariffBottom.ceiling Row314FootRank.high * scale^4) d = _
  rw [ThreeRow224Price.W,ite_eq_right live,roof]
  change 2^1119*ThreeLowPairRank.W ThreeRow303Closed.budget d=152*A*d
  rw [ThreeLowPairRank.W,factor_old ThreeRow303Closed.budget d (Or.inl cheap),off_price d off,
    TriplingNineStackedThree.rank,ite_eq_right charged]
  have capValue : cap = 324518553658426726783156020576256 *
      221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 := by
    decide +kernel
  rw [capValue]
  simp only [A,ThreeLowPairRank.step,ThreeLowPairRank.tariff,ThreeRow303Closed.budget,
    TriplingNineStackedThree.weight,pow_two]
  ac_rfl

/-- The eleven-clock reverse helper occupies a fully charged phase. -/
theorem old_109 {d : ℕ} (phase : d%576=109) : old d=K*152*A*d := by
  classical
  have off : ¬Mark d := by
    intro hit
    have row := hit.1.1
    omega
  have priced : old d=K*stock d := Row314CostlyTerminalLift.at_retained off
  rw [priced,stock_109 phase]
  ac_rfl

theorem old_denied {a d : ℕ} (phase : d%576=109) (chart : 9*c a+5=32*d) :
    old (buyer a)<old d := by
  rw [old_buyer,old_109 phase]
  have dp : 0<d := by omega
  have cSmall : c a<4*d := by omega
  have buyerSmall : buyer a<6064*d := calc
    _ < 1516*c a := (Ray40OddAbsoluteBudget.size a).2
    _ < 1516*(4*d) := Nat.mul_lt_mul_of_pos_left cSmall (by decide)
    _ = _ := by ring
  have cap_lt : (2:ℕ)^30 * 6064 < 152*A := by decide +kernel
  calc
    K*(2^30*buyer a) < K*(2^30*(6064*d)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left buyerSmall (by decide)) (Nat.succ_pos _)
    _ = K*((2^30*6064)*d) := by ac_rfl
    _ < K*((152*A)*d) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right cap_lt dp) (Nat.succ_pos _)
    _ = K*152*A*d := by ac_rfl

end CollatzConjecture.RayFortyExitReverseElevenFee
