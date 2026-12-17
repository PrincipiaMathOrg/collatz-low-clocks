import Collatz.Community.Ledger.Ray40ShortReturnCandidate

/-! # Row-303 weight floor `81 d ≤ ThreeRow303Closed.weight d` (part lean-d0c0c939d933)

Every layer multiplier of the common row-303 rank is positive, so the bottom floor
`81 b ≤ ThreeCompanionSevenRank.W b` (`ThreeHeightSixRank.earlier_floor`) and the off-bottom
form `W b = cap · rank b` with `rank b ≥ b` give `81 d ≤ ThreeRow303Closed.weight d` for all `d`
(`weight_floor`). Consequently every non-Live, retained `d` has stock at least `81 d` and literal
original price `old d ≥ K · (81 d)` (`old_floor`). -/

namespace CollatzConjecture.Row303WeightFloor
open TriplingNineStackedThree (Bottom)
open Ray40IntervalCorePrice (old)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open private earlier_floor off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private roof from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

theorem weight_pos (i : ℕ) : 0 < TriplingNineStackedThree.weight i := by
  unfold TriplingNineStackedThree.weight
  split <;> positivity

theorem rank_ge (n : ℕ) : n ≤ TriplingNineStackedThree.rank n := by
  unfold TriplingNineStackedThree.rank
  split
  · exact Nat.le_mul_of_pos_left n (weight_pos _)
  · calc n ≤ 152*n := Nat.le_mul_of_pos_left n (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (weight_pos 5)

theorem factor_pos (D b : ℕ) : 0 < ThreeLowPairRank.factor D b := by
  classical
  have s : 0 < ThreeLowPairRank.step D := Nat.succ_pos _
  unfold ThreeLowPairRank.factor
  split_ifs
  · exact s
  · exact Nat.one_pos
  · exact Nat.mul_pos s s

theorem companion_le_six (b : ℕ) : ThreeCompanionSevenRank.W b ≤ ThreeHeightSixRank.W b := by
  classical
  unfold ThreeHeightSixRank.W
  split
  · exact le_rfl
  · exact Nat.le_mul_of_pos_left _ (by decide)

theorem six_floor (d : ℕ) : 81*d ≤ ThreeHeightSixRank.W d := by
  by_cases hb : Bottom d
  · exact (earlier_floor d hb).trans (companion_le_six d)
  · rw [off_price d hb]
    have c81 : 81 ≤ ThreeCompanionSevenRank.K *
        221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 := by
      decide +kernel
    exact Nat.mul_le_mul c81 (rank_ge d)

/-- The common row-303 rank weight is at least `81 d`, for every `d`. -/
theorem weight_floor (d : ℕ) : 81*d ≤ ThreeRow303Closed.weight d := by
  change 81*d ≤ ThreeLowPairRank.factor ThreeRow303Closed.budget d * ThreeHeightSixRank.W d
  exact (six_floor d).trans (Nat.le_mul_of_pos_left _ (factor_pos _ _))

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
private noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

private theorem stock_eq {d : ℕ} (live : ¬ThreeRow224Price.Live d) :
    stock d = 2^1119*ThreeRow303Closed.weight d := by
  classical
  change ThreeRow224Price.W
    (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
    (Row314TariffBottom.ceiling Row314FootRank.high * scale^4) d = _
  rw [ThreeRow224Price.W,ite_eq_right live,roof]

private theorem lift {k p w d : ℕ} (hp : 0 < p) (h : 81*d ≤ w) : k*(81*d) ≤ k*(p*w) :=
  Nat.mul_le_mul_left k (h.trans (Nat.le_mul_of_pos_left w hp))

/-- A retained (unmarked), non-Live `d` pays at least `K · 81 d` at the literal original price.
The retained form `old d = K · stock d` is `Row314CostlyTerminalLift.at_retained` off the mark. -/
theorem old_floor {d : ℕ} (live : ¬ThreeRow224Price.Live d)
    (retained : old d = K*ThreeRow314Price.weight scale fee
      (Row314TariffBottom.ceiling Row314FootRank.high) d) :
    K*(81*d) ≤ old d := by
  rw [retained]
  change K*(81*d) ≤ K*stock d
  rw [stock_eq live]
  exact lift (by positivity) (weight_floor d)

/-- The retained form holds for every unmarked `d`. -/
private theorem retained_of_off {d : ℕ} (off : ¬Mark d) :
    old d = K*ThreeRow314Price.weight scale fee (Row314TariffBottom.ceiling Row314FootRank.high) d := by
  classical
  exact Row314CostlyTerminalLift.at_retained off

#print axioms weight_floor
#print axioms old_floor
end CollatzConjecture.Row303WeightFloor
