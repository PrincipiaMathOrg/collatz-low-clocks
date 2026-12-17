import Collatz.Community.Ledger.Ray40OddAbsoluteBudget

namespace CollatzConjecture.Ray40OffRowTariff
open Ray40IntervalCorePrice (old A coefficient_pos)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open TriplingNineStackedThree (Bottom Free rank weight tier)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private roof from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 30000

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
private noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

private abbrev B : ℕ :=
  2^1119*ThreeLowPairRank.step ThreeRow303Closed.budget*
    ThreeLowPairRank.step ThreeRow303Closed.budget*cap

private theorem coefficient : A=B*weight 5 := by
  have capValue : cap = 324518553658426726783156020576256 *
      221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 := by
    decide +kernel
  unfold B
  rw [capValue]
  simp only [A,ThreeLowPairRank.step,ThreeLowPairRank.tariff,ThreeRow303Closed.budget,weight,pow_two]
  ac_rfl

private theorem old_off {b : ℕ} (off : ¬Bottom b) : old b=K*B*rank b := by
  classical
  have cheap : ¬ThreeCompanionSevenRank.Cheap7 b := by
    rintro (⟨r,_⟩ | ⟨r,_,_,_⟩ | ⟨r,_,_,_⟩)
    · exact off (.inl r)
    · exact off (.inr (.inl r))
    · exact off (.inr (.inr r))
  have live : ¬ThreeRow224Price.Live b := by
    rintro ⟨_,r|r⟩
    · exact off (.inl r)
    · exact off (.inr (.inr r))
  have unmarked : ¬Mark b := by
    intro hit
    have h := hit.1.1
    exact off (.inr (.inr (by omega)))
  have eq : old b=K*stock b := Row314CostlyTerminalLift.at_retained unmarked
  rw [eq]
  change K*ThreeRow224Price.W
      (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
      (Row314TariffBottom.ceiling Row314FootRank.high * scale^4) b = _
  rw [ThreeRow224Price.W,ite_eq_right live,roof]
  change K*(2^1119*ThreeLowPairRank.W ThreeRow303Closed.budget b)=_
  rw [ThreeLowPairRank.W,factor_old ThreeRow303Closed.budget b (Or.inl cheap),off_price b off]
  unfold B
  ac_rfl

/-- Off the three bottom residues, the additional charged hypothesis gives the exact old fee. -/
theorem charged_formula {b : ℕ} (off : ¬Bottom b) (charged : ¬Free b) :
    old b=K*152*A*b := by
  classical
  rw [old_off off,coefficient,TriplingNineStackedThree.rank,if_neg charged]
  ac_rfl

private theorem off_46 {b : ℕ} (phase : b%576=46) : ¬Bottom b := by
  rintro (h|h|h) <;> omega

/-- The full class 46 mod 576 is off the bottom rows but its free tier is cheaper by 24583. -/
theorem free_tier_four {b : ℕ} (phase : b%576=46) : 24583*old b=K*A*b := by
  classical
  have free : Free b := by
    refine ⟨?_,by omega⟩
    intro p hp
    have checked : TriplingClockTwoNine.marks.all
        (fun p => decide (p.1∣576 ∧ 46%p.1≠p.2))=true := by decide +kernel
    obtain ⟨div,ne⟩ := of_decide_eq_true (List.all_eq_true.mp checked p hp)
    rw [←Nat.mod_mod_of_dvd _ div,phase]
    exact ne
  have grade : tier b=4 := by
    unfold tier
    have h10 : b%144≠10 := by omega
    have h46 : b%144=46 := by omega
    rw [if_neg h10,if_pos h46]
  have scaleWeight : 24583*weight 4=weight 5 := by decide +kernel
  rw [old_off (off_46 phase),coefficient,TriplingNineStackedThree.rank,if_pos free,grade,←scaleWeight]
  ac_rfl

/-- A concrete refusal of the unqualified K*A*b floor away from the bottom rows. -/
theorem off_rows_counterexample : ¬Bottom 46 ∧ ¬ThreeRow224Price.Live 46 ∧ old 46<K*A*46 := by
  have off := off_46 (b:=46) (by decide)
  refine ⟨off,?_,?_⟩
  · rintro ⟨_,r|r⟩
    · exact off (.inl r)
    · exact off (.inr (.inr r))
  · have positive : 0<K*A*46 := Nat.mul_pos coefficient_pos (by decide)
    have strict : K*A*46<24583*(K*A*46) := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by decide : (1:ℕ)<24583) positive
    have exactFee := free_tier_four (b:=46) (by decide)
    have scaled : 24583*old 46 < 24583*(K*A*46) := by
      rw [exactFee]
      exact strict
    exact Nat.lt_of_mul_lt_mul_left scaled

#print axioms charged_formula
#print axioms free_tier_four
#print axioms off_rows_counterexample
end CollatzConjecture.Ray40OffRowTariff
