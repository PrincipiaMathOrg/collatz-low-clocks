import Collatz.Community.Ledger.PureRawInversePhase
import Collatz.Community.Ledger.PureEvenRow303Price

namespace CollatzConjecture.PureRawOdd303Relay
open Function TriplingNineStackedThree
open PureRawInverseComposition PureRawInversePhase
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases
open private callerShape from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private rowPriceOne rowPriceSix from Collatz.Community.Ledger.PureRawInversePhase

set_option exponentiation.threshold 20000
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000

/-- The odd row-303 donor block with clock 23 and gain over five. -/
def oddTail : Block := ⟨23,16,1554523,74826725,true⟩

theorem oddTailValid : Valid oddTail := by constructor <;> decide +kernel

private theorem safe {C : ℕ} (residue : C%1024=91) : Zero81RankPurchases.Safe C := by
  constructor
  · intro bad
    have reduced := Nat.mod_mod_of_dvd C (by decide : 1024∣82944)
    rw [bad,residue] at reduced
    norm_num at reduced
  · intro nine
    unfold ThreeHeightFourNineRank.Nine at nine
    have listed (x : ℕ) (mem : x ∈ [1819,11035,57115,66331,93979,158491,167707,176923,241435]) :
        x%1024=795 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have bad := listed _ nine
    have reduced := Nat.mod_mod_of_dvd C (by decide : 1024∣248832)
    rw [bad,residue] at reduced
    omega

private theorem row1024 (bs : List Block) (t C : ℕ)
    (eq : scale (oddTail::bs)*C+deficit (oddTail::bs)=2^(812+66*t+totalClock (oddTail::bs))) :
    C%1024=91 := by
  have power : (1024:ℕ) ∣ 2^(812+66*t+totalClock (oddTail::bs)) :=
    Nat.pow_dvd_pow 2 (show 10≤812+66*t+totalClock (oddTail::bs) by omega)
  have factor : scale (oddTail::bs)*C+deficit (oddTail::bs)=
      scale bs*(oddTail.weight*C+oddTail.intercept)+oddTail.modulus*deficit bs := by
    unfold scale
    rw [weightPower,deficit,pow_add]
    ring
  rw [←eq,factor] at power
  have modTail : (1024:ℕ)∣oddTail.modulus := by decide
  have d := Nat.dvd_sub power (modTail.mul_right (deficit bs))
  rw [Nat.add_sub_cancel] at d
  have cop : Nat.Coprime 1024 (scale bs) :=
    ((by decide : Nat.Coprime 1024 3).pow_right (weightPower bs))
  have unitDiv := cop.dvd_of_dvd_mul_left d
  have modTarget : (1024:ℕ)∣oddTail.weight*91+oddTail.intercept := by decide
  have eqMod : Nat.ModEq 1024 (oddTail.weight*C+oddTail.intercept)
      (oddTail.weight*91+oddTail.intercept) := by
    change (oddTail.weight*C+oddTail.intercept)%1024=(oddTail.weight*91+oddTail.intercept)%1024
    rw [Nat.mod_eq_zero_of_dvd unitDiv,Nat.mod_eq_zero_of_dvd modTarget]
  have result := cancels (by decide : Nat.Coprime 1024 oddTail.weight)
    (Nat.ModEq.add_right_cancel' oddTail.intercept eqMod)
  simpa only [Nat.ModEq,show 91%1024=91 by decide] using result

/-- An odd-to-normal raw relay lifts the given coarse phase and improves the
physical shrink by a factor five. The final wallet is the cheap 303 row. -/
theorem payingProgression (bs : List Block) (cert : ∀ b ∈ bs, Valid b)
    (coarse seed floor K : ℕ) (positive : 1≤K)
    (depth : coarse+2≤weightPower bs)
    (phase : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+totalClock bs+66*seed)) (deficit bs))
    (bound : ∀ t≥floor, deficit (oddTail::bs)+667*scale (oddTail::bs)≤2^(812+totalClock (oddTail::bs)+66*t))
    (budget : K * 2 ^ totalClock bs ≤ scale bs)
    (margin : 12*2^totalClock bs<deficit bs) :
    ∃ first < scale (oddTail::bs), ∀ v : ℕ, ∃ C : ℕ,
      let t := first+scale (oddTail::bs)*(floor+v)
      let B := 2^(812+66*t)-12
      t%3^coarse=seed%3^coarse ∧ C%288=91 ∧ Zero81RankPurchases.Safe C ∧ (5*K)*C<B ∧
        Paired (totalClock (oddTail::bs)) C B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let combined := oddTail::bs
  let offset := deficit combined+423*scale combined
  have scaleEq : scale combined=scale bs*oddTail.weight := by
    unfold scale combined
    rw [weightPower,pow_add]
  have clockEq : (2:ℕ)^totalClock combined=2^totalClock bs*oddTail.modulus := by
    unfold combined
    rw [totalClock,pow_add]
  have deficitEq : deficit combined=oddTail.modulus*deficit bs+oddTail.intercept*scale bs := rfl
  have enough : coarse+2≤weightPower combined := by change _≤weightPower bs+16; omega
  have divisor : 9*3^coarse∣scale bs := by
    rw [show 9*3^coarse=(3:ℕ)^(coarse+2) by rw [pow_add]; ring]
    exact Nat.pow_dvd_pow 3 depth
  have modZero : Nat.ModEq (9*3^coarse) (scale bs*(oddTail.intercept+423*oddTail.weight)) 0 := by
    change (scale bs*(oddTail.intercept+423*oddTail.weight))%(9*3^coarse)=0%(9*3^coarse)
    rw [Nat.mod_eq_zero_of_dvd (divisor.mul_right _),Nat.zero_mod]
  have shifted : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+totalClock combined+66*seed)) offset := by
    unfold offset
    rw [scaleEq,deficitEq,show totalClock combined=totalClock bs+oddTail.clock from rfl]
    rw [show 812+(totalClock bs+oddTail.clock)+66*seed=(812+totalClock bs+66*seed)+oddTail.clock by omega,pow_add]
    have shape : oddTail.modulus*deficit bs+oddTail.intercept*scale bs+423*(scale bs*oddTail.weight)=
        oddTail.modulus*deficit bs+scale bs*(oddTail.intercept+423*oddTail.weight) := by ring
    rw [shape]
    change Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+totalClock bs+66*seed)*oddTail.modulus)
      (oddTail.modulus*deficit bs+scale bs*(oddTail.intercept+423*oddTail.weight))
    rw [mul_comm ((2:ℕ)^(812+totalClock bs+66*seed)) oddTail.modulus]
    simpa only [Nat.add_zero] using (phase.mul_left oddTail.modulus).add modZero.symm
  have dyadic : 64∣offset+244*scale combined := by
    have shape : offset+244*scale combined=
        oddTail.modulus*deficit bs+scale bs*(oddTail.intercept+667*oddTail.weight) := by
      unfold offset
      rw [deficitEq,scaleEq]
      ring
    rw [shape]
    exact dvd_add ((by decide : 64∣oddTail.modulus).mul_right _)
      ((by decide : 64∣oddTail.intercept+667*oddTail.weight).mul_left _)
  have fit (t : ℕ) (h : floor≤t) : offset+244*scale combined≤2^(812+totalClock combined+66*t) := by
    convert bound t h using 1
    unfold offset
    ring
  obtain ⟨first,small,rows⟩ := rowAlongCoarse (812+totalClock combined) (weightPower combined)
    offset coarse seed floor (by omega) enough dyadic shifted fit
  have allValid (b : Block) (mem : b∈combined) : Valid b := by
    rcases List.mem_cons.mp mem with rfl|h
    · exact oddTailValid
    · exact cert _ h
  refine ⟨first,small,fun v => ?_⟩
  obtain ⟨Y,grade,row,iy⟩ := rows v
  let C := Y+423
  let t := first+scale combined*(floor+v)
  let B : ℕ := 2^(812+66*t)-12
  have exact : scale combined*C+deficit combined=2^(812+66*t+totalClock combined) := by
    change scale combined*Y+offset=2^(812+totalClock combined+66*t) at iy
    calc
      _ = scale combined*Y+offset := by unfold C offset; ring
      _ = _ := by rw [iy,show 812+totalClock combined+66*t=812+66*t+totalClock combined by omega]
  have contacts := wordContact combined allValid t C exact
  have bounded : (5*K)*(2:ℕ)^totalClock combined ≤ scale combined := by
    rw [clockEq,scaleEq,show (5*K)*(2^totalClock bs*oddTail.modulus)=(K*2^totalClock bs)*(5*oddTail.modulus) by ring]
    exact Nat.mul_le_mul budget (by decide)
  have off : 12*(2:ℕ)^totalClock combined<deficit combined := by
    rw [clockEq,deficitEq]
    have lt := Nat.mul_lt_mul_of_pos_left margin (by decide : 0<oddTail.modulus)
    calc
      _ = oddTail.modulus*(12*2^totalClock bs) := by ring
      _ < _ := lt
      _ ≤ _ := Nat.le_add_right _ _
  let A : ℕ := 2^totalClock combined
  have large : (12:ℕ)≤2^(812+66*t) :=
    (show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have base : B+12=2^(812+66*t) := Nat.sub_add_cancel large
  have scaled : A*((5*K)*C)+12*A < A*B+12*A := calc
    _ = ((5*K)*A)*C+12*A := by ring
    _ ≤ scale combined*C+12*A := Nat.add_le_add_right (Nat.mul_le_mul_right C bounded) _
    _ < scale combined*C+deficit combined := Nat.add_lt_add_left off _
    _ = _ := by rw [exact,pow_add,←base]; unfold A; ring
  have size : (5*K)*C<B := by
    have less : A*((5*K)*C)<A*B := by omega
    by_contra! lower
    exact (not_le_of_gt less) (Nat.mul_le_mul_left A lower)
  have priceRow : C%288=91 := by unfold C; omega
  have hSafe := safe (row1024 bs t C exact)
  refine ⟨C,grade,priceRow,hSafe,size,contacts,?_⟩
  intro P inv
  have smaller : C<B :=
    (show C≤(5*K)*C from by simpa using Nat.mul_le_mul_right C (by omega : 1≤5*K)).trans_lt size
  have donorPos : 0<C := by unfold C; omega
  have unit : C%9=1 := by
    have rem := Nat.mod_mod_of_dvd C (by decide : 9∣288)
    rw [priceRow] at rem
    simpa using rem.symm
  have parentRow : B%576=244 := by
    have parent := MixedBundleHeight.row t 0
    rw [callerShape t 0] at parent
    simpa [B] using parent
  obtain ⟨priceOne,priceSix⟩ := PureEvenRow303Price.bothFees C priceRow hSafe
  constructor
  · intro below
    apply transport inv contacts
    apply below C donorPos unit
    rw [priceOne,rowPriceOne B parentRow]
    exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
  · intro below
    apply transport inv contacts
    apply below C donorPos unit
    rw [priceSix,rowPriceSix B parentRow]
    exact (Nat.mul_lt_mul_of_pos_left smaller (by decide : 0<(81:ℕ))).trans_le
      (Nat.mul_le_mul_right B (by decide : (81:ℕ)≤4617))

#print axioms oddTailValid
#print axioms payingProgression
end CollatzConjecture.PureRawOdd303Relay
