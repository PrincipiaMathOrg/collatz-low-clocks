import Collatz.Community.Ledger.PureRawInverseComposition
import Collatz.Community.Ledger.PureDyadicBetweenGrades24

namespace CollatzConjecture.PureRawInversePhase
open Function TriplingNineStackedThree
open PureRawInverseComposition PureTernaryGradePhase PurePumpPhaseGeneral
open private callerShape from Collatz.Community.Ledger.PureDyadicBetweenGrades24

set_option maxHeartbeats 11000000
set_option maxRecDepth 16000

private theorem ternaryDiv (i j : ℕ) (le : i≤j) : (3:ℕ)^i ∣ 3^j :=
  ⟨3^(j-i),by rw [←pow_add,Nat.add_sub_of_le le]⟩

private theorem rowPriceOne (x : ℕ) (row : x%576=244) :
    EvenCoverActualParent.W x=81000*x := by
  have split := Nat.mod_add_div x 576
  rw [row] at split
  have price := HeightThreeNormalForm.price (x/576)
  change EvenCoverActualParent.W (244+576*(x/576))=81000*(244+576*(x/576)) at price
  simpa only [split] using price

private theorem rowPriceSix (x : ℕ) (row : x%576=244) :
    ThreeHeightSixRank.W x=4617*x := by
  have split := Nat.mod_add_div x 576
  rw [row] at split
  simpa only [split] using SuccessorExactEvenGate.callerPrice (x/576)

/-- The phases impose the actual normal row, including the dyadic component. -/
theorem rowAlongCoarse (base e offset coarse seed floor : ℕ)
    (baseBound : 6≤base)
    (enough : coarse+2≤e)
    (dyadic : 64 ∣ offset+244*3^e)
    (coarsePhase : Nat.ModEq (9*3^coarse) ((2:ℕ)^(base+66*seed)) offset)
    (bound : ∀ t≥floor, offset+244*3^e≤(2:ℕ)^(base+66*t)) :
    ∃ first < 3^e, ∀ v : ℕ, ∃ C : ℕ,
      let t := first+3^e*(floor+v)
      t%3^coarse=seed%3^coarse ∧ C%576=244 ∧
        (3:ℕ)^e*C+offset=2^(base+66*t) := by
  let den : ℕ := 3^e
  let target := offset+244*den
  have coarseMod : 9*3^coarse=(3:ℕ)^(coarse+2) := by rw [pow_add]; ring
  have multiple : 9*3^coarse ∣ den := by
    rw [coarseMod]
    exact ternaryDiv _ _ enough
  have coarseTarget : Nat.ModEq (9*3^coarse) ((2:ℕ)^(base+66*seed)) target := by
    have hm : Nat.ModEq (9*3^coarse) (244*den) 0 := by
      change (244*den)%(9*3^coarse)=0%(9*3^coarse)
      rw [Nat.mod_eq_zero_of_dvd (multiple.mul_left 244),Nat.zero_mod]
    simpa only [target,Nat.add_zero] using coarsePhase.add hm.symm
  have compatible : target%9=(2:ℕ)^base%9 := by
    have reduce := coarseTarget.of_dvd (dvd_mul_right 9 (3^coarse))
    have step : Nat.ModEq 9 ((2:ℕ)^66) 1 := by decide +kernel
    have first := (step.pow seed).mul_left ((2:ℕ)^base)
    rw [one_pow,Nat.mul_one,←pow_mul,←pow_add] at first
    exact reduce.symm.trans first
  obtain ⟨first,small,phase⟩ := existsProgression base e target compatible
  refine ⟨first,small,fun v => ?_⟩
  let t := first+den*(floor+v)
  have height : floor≤t := by
    have denPos : 1≤den := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3:ℕ)) _)
    have h := Nat.mul_le_mul_right (floor+v) denPos
    unfold t
    omega
  have fit : target≤(2:ℕ)^(base+66*t) := bound t height
  have h3 : Nat.ModEq (9*den) ((2:ℕ)^(base+66*t)) target := phase (floor+v)
  have same : t%3^coarse=seed%3^coarse := by
    have divisor : 9*3^coarse ∣ 9*den :=
      ⟨3^(e-coarse),by unfold den; rw [mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]⟩
    exact preserves base coarse t seed ((h3.of_dvd divisor).trans coarseTarget.symm)
  have pow64 : 64 ∣ (2:ℕ)^(base+66*t) := by
    refine ⟨2^(base+66*t-6),?_⟩
    change (2:ℕ)^(base+66*t)=2^6*2^(base+66*t-6)
    rw [←pow_add,show 6+(base+66*t-6)=base+66*t by omega]
  have h2 : Nat.ModEq 64 ((2:ℕ)^(base+66*t)) target := by
    change ((2:ℕ)^(base+66*t))%64=target%64
    rw [Nat.mod_eq_zero_of_dvd pow64,Nat.mod_eq_zero_of_dvd dyadic]
  have c3 : Nat.Coprime 64 (9*den) := by
    change Nat.Coprime 64 (3^2*3^e)
    rw [←pow_add]
    exact (by decide : Nat.Coprime 64 3).pow_right _
  have both := (Nat.modEq_and_modEq_iff_modEq_mul c3).mp ⟨h2,h3⟩
  have result : Nat.ModEq (576*den) ((2:ℕ)^(base+66*t)) target := by
    simpa only [←Nat.mul_assoc] using both
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' fit).1 result.symm
  let C := 244+576*u
  refine ⟨C,same,by unfold C; omega,?_⟩
  have split := Nat.sub_add_cancel fit
  rw [hu] at split
  calc
    den*C+offset = (576*den)*u+target := by unfold C target; ring
    _ = _ := split

/-- Lift a checked inverse word to two same-rank purchases on its grade progression. -/
theorem purchasesAlong (bs : List Block) (cert : ∀ b ∈ bs, Valid b)
    (coarse seed floor K : ℕ)
    (enough : coarse+2≤weightPower bs)
    (dyadic : 64 ∣ deficit bs+244*scale bs)
    (phase : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+totalClock bs+66*seed)) (deficit bs))
    (bound : ∀ t≥floor, deficit bs+244*scale bs≤2^(812+totalClock bs+66*t))
    (positive : 1 ≤ K) (slope : K * 2 ^ totalClock bs ≤ scale bs)
    (offset : 12*2^totalClock bs<deficit bs) :
    ∃ first < scale bs, ∀ v : ℕ, ∃ C : ℕ,
      let t := first+scale bs*(floor+v)
      let B := 2^(812+66*t)-12
      t%3^coarse=seed%3^coarse ∧ C%576=244 ∧ K*C<B ∧
        Paired (totalClock bs) C B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨first,small,progression⟩ :=
    rowAlongCoarse (812+totalClock bs) (weightPower bs) (deficit bs) coarse seed floor
      (by omega) enough dyadic phase bound
  refine ⟨first,small,fun v => ?_⟩
  obtain ⟨C,grade,row,raw⟩ := progression v
  let t := first+scale bs*(floor+v)
  let B : ℕ := 2^(812+66*t)-12
  change scale bs*C+deficit bs=2^(812+totalClock bs+66*t) at raw
  have normalized : scale bs*C+deficit bs=2^(812+66*t+totalClock bs) := by
    simpa only [show 812+totalClock bs+66*t=812+66*t+totalClock bs by omega] using raw
  have contacts := wordContact bs cert t C normalized
  have large : (12:ℕ)≤2^(812+66*t) :=
    (show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have base : B+12=2^(812+66*t) := Nat.sub_add_cancel large
  let A : ℕ := 2^totalClock bs
  have scaled : A*(K*C)+12*A < A*B+12*A := calc
    _ = (K*A)*C+12*A := by ring
    _ ≤ scale bs*C+12*A := Nat.add_le_add_right (Nat.mul_le_mul_right C slope) _
    _ < scale bs*C+deficit bs := Nat.add_lt_add_left offset _
    _ = _ := by rw [normalized,pow_add,←base]; unfold A; ring
  have size : K*C<B := by
    have less : A*(K*C)<A*B := by omega
    by_contra! lower
    exact (not_le_of_gt less) (Nat.mul_le_mul_left A lower)
  refine ⟨C,grade,row,size,contacts,?_⟩
  intro P inv
  have smaller : C<B := by
    exact (show C≤K*C from by simpa using Nat.mul_le_mul_right C positive).trans_lt size
  have donorPos : 0<C := by omega
  have unit : C%9=1 := by
    have rem := Nat.mod_mod_of_dvd C (by decide : 9∣576)
    rw [row] at rem
    simpa using rem.symm
  have parentRow : B%576=244 := by
    have parent := MixedBundleHeight.row t 0
    rw [callerShape t 0] at parent
    simpa [B] using parent
  constructor
  · intro below
    apply transport inv contacts
    apply below C donorPos unit
    rw [rowPriceOne C row,rowPriceOne B parentRow]
    exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
  · intro below
    apply transport inv contacts
    apply below C donorPos unit
    rw [rowPriceSix C row,rowPriceSix B parentRow]
    exact Nat.mul_lt_mul_of_pos_left smaller (by decide)

#print axioms rowAlongCoarse
#print axioms purchasesAlong
end CollatzConjecture.PureRawInversePhase
