import Collatz.Community.Ledger.PureFixedOffsetRelay

namespace CollatzConjecture.PureScaledOffsetRelay
open Function TriplingNineStackedThree ScaledSignedPeriodicPump
open private OffsetCheck callerShape row from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private parentExits phaseContact boundedOffset from Collatz.Community.Ledger.PureDyadicShiftedDonor
open private transfer from Collatz.Community.Ledger.PureDyadicRelayVerifier

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

structure Template where
  scalePower : ℕ
  exponent0 : ℕ
  offset : ℕ
  phase : ℕ
  lowerExp : ℕ
  upperExp : ℕ
  upperDeficit : ℕ
  factor : ℕ

def Template.scale (s : Template) : ℕ := 3^s.scalePower
def Template.exponent (s : Template) (t : ℕ) : ℕ :=  s.exponent0+66*t
def Template.donor (s : Template) (t : ℕ) : ℕ :=
  244+576*(2^(s.exponent t)/(576*s.scale)-(s.offset+s.scale*244)/(576*s.scale))
abbrev parent (t : ℕ) := MixedBundleHeight.parent t 0

structure Template.Valid (s : Template) : Prop where
  oddScale : 2*(s.scale/2)+1 = s.scale
  factorPos : 0 < s.factor
  factorSlope : s.factor*2^s.exponent0 ≤ s.scale*2^812
  factorOffset : 12*s.scale < s.factor*s.offset
  rowOffset : s.offset+s.scale*244 ≤ (2:ℕ)^s.exponent0
  rowBase : (2:ℕ)^(s.exponent s.phase)%(576*s.scale)=(s.offset+s.scale*244)%(576*s.scale)
  rowLoop : (((s.offset+s.scale*244)%(576*s.scale))*((2:ℕ)^(66*s.scale)%(576*s.scale)))%
    (576*s.scale)=(s.offset+s.scale*244)%(576*s.scale)
  lowerBound : s.lowerExp ≤ 808
  upperBound : s.upperExp ≤ 517
  upperLarge : 5 ≤ s.upperExp
  upperSmall : s.upperDeficit ≤ 243
  lowerSeed : (step (s.scale:ℤ))^[s.exponent0] (-(s.offset:ℤ))= -(s.scale:ℤ)
  lowerSlope : ScaledSignedPeriodicPump.slope (s.scale:ℤ) s.exponent0 (-(s.offset:ℤ))=
    (3:ℤ)^(s.scalePower+s.lowerExp)
  lowerCycle : (step (s.scale:ℤ))^[66] (-(s.scale:ℤ))= -(s.scale:ℤ)
  lowerCycleSlope : ScaledSignedPeriodicPump.slope (s.scale:ℤ) 66 (-(s.scale:ℤ))=
    (3:ℤ)^66
  upperSeed : (step (s.scale:ℤ))^[s.exponent0] (-((9*s.offset+s.scale:ℕ):ℤ))=
    -((s.scale*s.upperDeficit:ℕ):ℤ)
  upperSlope : 9*ScaledSignedPeriodicPump.slope (s.scale:ℤ) s.exponent0 (-((9*s.offset+s.scale:ℕ):ℤ))=
      (3:ℤ)^(s.scalePower+s.upperExp)
  upperCycle : (step (s.scale:ℤ))^[66] (-((s.scale*s.upperDeficit:ℕ):ℤ))=
    -((s.scale*s.upperDeficit:ℕ):ℤ)
  upperCycleSlope : ScaledSignedPeriodicPump.slope (s.scale:ℤ) 66
    (-((s.scale*s.upperDeficit:ℕ):ℤ))=(3:ℤ)^42

private theorem rowResidue {s : Template} (valid : s.Valid) (j : ℕ) :
    (2:ℕ)^(s.exponent (s.phase+s.scale*j))%(576*s.scale)=(s.offset+s.scale*244)%(576*s.scale) := by
  induction j with
  | zero => simpa using valid.rowBase
  | succ j ih =>
    have exponentEq : s.exponent (s.phase+s.scale*(j+1)) = 
        s.exponent (s.phase+s.scale*j)+66*s.scale := by
      unfold Template.exponent
      ring
    change (2:ℕ)^(s.exponent (s.phase+s.scale*(j+1)))%(576*s.scale)=_
    rw [exponentEq,pow_add,Nat.mul_mod,ih]
    exact valid.rowLoop

private theorem exactDonor {s : Template} (valid : s.Valid) (j : ℕ) :
    s.scale*s.donor (s.phase+s.scale*j)+s.offset=2^(s.exponent (s.phase+s.scale*j)) := by
  let t :=  s.phase+s.scale*j
  let residue :=  s.offset+s.scale*244
  let modulus := 576*s.scale
  let power : ℕ := 2^(s.exponent t)
  have small : residue ≤ power :=
    valid.rowOffset.trans (Nat.pow_le_pow_right (by decide) (by unfold Template.exponent; omega))
  have smallQuotient : residue/modulus ≤ power/modulus := Nat.div_le_div_right small
  have powerDiv := Nat.mod_add_div power modulus
  have residueDiv := Nat.mod_add_div residue modulus
  have rem : power%modulus=residue%modulus := rowResidue valid j
  rw [rem] at powerDiv
  calc
    _ = residue+modulus*(power/modulus-residue/modulus) := by
      unfold Template.donor residue modulus power t
      ring
    _ = (residue%modulus+modulus*(residue/modulus))+modulus*(power/modulus-residue/modulus) := by
      rw [residueDiv]
    _ = residue%modulus+modulus*((power/modulus-residue/modulus)+residue/modulus) := by ring
    _ = _ := by rw [Nat.sub_add_cancel smallQuotient]; exact powerDiv

theorem donorWindow {s : Template} (valid : s.Valid) (j slip : ℕ)
    (shiftBound : slip < s.exponent0) (offsetPos : 0 < s.offset)
    (fromBelow : s.scale*2^(s.exponent0-slip-1)+s.offset ≤ 2^s.exponent0)
    (fromAbove : 2^s.exponent0 ≤ s.scale*2^(s.exponent0-slip)) :
    let t :=  s.phase+s.scale*j
    2^(s.exponent t-slip-1) ≤ s.donor t ∧ s.donor t < 2^(s.exponent t-slip) := by
  let t :=  s.phase+s.scale*j
  have expanded : s.scale*s.donor t+s.offset=2^(s.exponent t) := exactDonor valid j
  have lowerExponent : s.exponent t-slip-1 = s.exponent0-slip-1+66*t := by
    unfold Template.exponent
    omega
  have upperExponent : s.exponent t-slip = s.exponent0-slip+66*t := by
    unfold Template.exponent
    omega
  have offsetGrow : s.offset ≤ s.offset*2^(66*t) := by
    have oneGrowth : 1 ≤ (2:ℕ)^(66*t) := Nat.succ_le_of_lt (Nat.two_pow_pos (66*t))
    calc
      _ = s.offset*1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ oneGrowth
  have lb : s.scale*2^(s.exponent t-slip-1)+s.offset ≤ s.scale*s.donor t+s.offset := by
    calc
      _ ≤ s.scale*2^(s.exponent t-slip-1)+s.offset*2^(66*t) :=
        Nat.add_le_add_left offsetGrow _
      _ = (s.scale*2^(s.exponent0-slip-1)+s.offset)*2^(66*t) := by
        rw [lowerExponent,pow_add]
        ring
      _ ≤ 2^s.exponent0*2^(66*t) := Nat.mul_le_mul_right _ fromBelow
      _ = _ := by rw [expanded,Template.exponent,pow_add]
  have ub : s.scale*s.donor t < s.scale*2^(s.exponent t-slip) := by
    calc
      _ < s.scale*s.donor t+s.offset := by omega
      _ = 2^(s.exponent t) := expanded
      _ ≤ (s.scale*2^(s.exponent0-slip))*2^(66*t) := by
        rw [Template.exponent,pow_add]
        exact Nat.mul_le_mul_right _ fromAbove
      _ = _ := by rw [upperExponent,pow_add,Nat.mul_assoc]
  change (2:ℕ)^(s.exponent t-slip-1) ≤ s.donor t ∧
    s.donor t < (2:ℕ)^(s.exponent t-slip)
  constructor
  · apply le_of_not_gt
    intro reversed
    have positive : 0 < s.scale := by unfold Template.scale; positivity
    exact (not_lt_of_ge lb) (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left reversed positive) _)
  · apply lt_of_not_ge
    intro reversed
    exact (not_le_of_gt ub) (Nat.mul_le_mul_left _ reversed)

private theorem liftedSignedValue (den seed state gain : ℤ) (pre t blockOdds : ℕ)
    (arrives : (step den)^[pre] seed=state)
    (cycle : (step den)^[66] state=state)
    (block : ScaledSignedPeriodicPump.slope den 66 state=(3:ℤ)^blockOdds) :
    (step den)^[pre+66*t] (seed+2^(pre+66*t)*gain)=
      state+ScaledSignedPeriodicPump.slope den pre seed*(3:ℤ)^(blockOdds*t)*gain := by
  have cycle' : (step den)^[66] ((step den)^[pre] seed)=(step den)^[pre] seed := by
    simpa only [arrives] using cycle
  have h := pumpAfterPrefix den seed gain pre 66 0 t cycle'
  have power : (2:ℤ)^pre*((2:ℤ)^66)^t*gain=(2:ℤ)^(pre+66*t)*gain := by
    rw [pow_add,pow_mul]
  simp only [Nat.zero_add] at h
  rw [add_comm (66*t) pre,power,arrives,block,←pow_mul] at h
  calc
    _ = (step den)^[pre] (seed+2^pre*(3:ℤ)^(blockOdds*t)*gain) := h
    _ = _ := by
      rw [show (2:ℤ)^pre*(3:ℤ)^(blockOdds*t)*gain=
        2^pre*((3:ℤ)^(blockOdds*t)*gain) by ring,shift,arrives]
      ring

private theorem unscale {s : Template} (valid : s.Valid) (n x y : ℕ)
    (contact : (step (s.scale:ℤ))^[n] ((s.scale:ℤ)*(x:ℤ))=(s.scale:ℤ)*(y:ℤ)) :
    shortcutStep^[n] x=y := by
  have odd : 2*((s.scale/2:ℕ):ℤ)+1=(s.scale:ℤ) := by exact_mod_cast valid.oddScale
  have iterate := physicalIterate (s.scale/2) n x
  rw [odd,contact] at iterate
  have pos : (s.scale:ℤ)≠0 := by unfold Template.scale; positivity
  exact_mod_cast (mul_left_cancel₀ pos iterate).symm

theorem exits {s : Template} (valid : s.Valid) (j : ℕ) :
    let t :=  s.phase+s.scale*j
    shortcutStep^[s.exponent t] (s.donor t)=3^(s.lowerExp+66*t)-1 ∧
      shortcutStep^[s.exponent t] (9*s.donor t-1)=3^(s.upperExp+42*t)-s.upperDeficit := by
  let t :=  s.phase+s.scale*j
  have exactZ : (s.scale:ℤ)*(s.donor t:ℤ)+(s.offset:ℤ)=(2:ℤ)^s.exponent t := by
    exact_mod_cast exactDonor valid j
  have donorPositive : 1 ≤ s.donor t := by unfold Template.donor; omega
  have upperPositive : 1 ≤ 9*s.donor t := by omega
  have highStart : (s.scale:ℤ)*((9*s.donor t-1:ℕ):ℤ)=
      -((9*s.offset+s.scale:ℕ):ℤ)+(2:ℤ)^s.exponent t*9 := by
    rw [Nat.cast_sub upperPositive]
    push_cast at *
    linear_combination 9*exactZ
  have lowStart : (s.scale:ℤ)*(s.donor t:ℤ)=-(s.offset:ℤ)+(2:ℤ)^s.exponent t*1 := by
    linarith only [exactZ]
  have scaleZ : (s.scale:ℤ)=(3:ℤ)^s.scalePower := by
    simp [Template.scale]
  have lo := liftedSignedValue (s.scale:ℤ) (-(s.offset:ℤ)) (-(s.scale:ℤ)) 1
    s.exponent0 t 66 valid.lowerSeed valid.lowerCycle valid.lowerCycleSlope
  have hi := liftedSignedValue (s.scale:ℤ) (-((9*s.offset+s.scale:ℕ):ℤ))
    (-((s.scale*s.upperDeficit:ℕ):ℤ)) 9
    s.exponent0 t 42 valid.upperSeed valid.upperCycle valid.upperCycleSlope
  have pos3 : 1 ≤ (3:ℕ)^(s.lowerExp+66*t) := Nat.succ_le_of_lt (by positivity)
  have highMagnitude := boundedOffset s.upperDeficit (s.upperExp+42*t) valid.upperSmall
    (by have := valid.upperLarge; omega)
  dsimp only
  constructor
  · apply unscale valid
    rw [lowStart]
    rw [Template.exponent,lo,valid.lowerSlope,Nat.cast_sub pos3]
    push_cast
    rw [scaleZ,pow_add (3:ℤ) s.scalePower s.lowerExp,
      pow_add (3:ℤ) s.lowerExp (66*t)]
    ring
  · apply unscale valid
    rw [highStart,Template.exponent,hi]
    rw [show ScaledSignedPeriodicPump.slope (s.scale:ℤ) s.exponent0 (-((9*s.offset+s.scale:ℕ):ℤ))*
        (3:ℤ)^(42*t)*9 =
        (9*ScaledSignedPeriodicPump.slope (s.scale:ℤ) s.exponent0 (-((9*s.offset+s.scale:ℕ):ℤ)))*
          (3:ℤ)^(42*t) by ring]
    rw [valid.upperSlope,Nat.cast_sub highMagnitude]
    push_cast
    rw [scaleZ,pow_add (3:ℤ) s.scalePower s.upperExp,pow_add (3:ℤ) s.upperExp (42*t)]
    ring

private theorem phaseInRow {s : Template} (base p v : ℕ) (phase : base%s.scale = s.phase) :
    base+s.scale*2^p*v = s.phase+s.scale*(base/s.scale+2^p*v) := by
  have eq := Nat.mod_add_div base s.scale
  rw [phase] at eq
  calc
    _ = (s.phase+s.scale*(base/s.scale))+s.scale*2^p*v := by rw [eq]
    _ = _ := by ring

theorem contacts {s : Template} (valid : s.Valid) (base l u p : ℕ)
    (phase : base%s.scale = s.phase) (hl : l ≤ p+3) (hu : u ≤ p+3)
    (hc : s.upperDeficit ≤ 2^u) (hp : 17 ≤ 2^u)
    (lo : OffsetCheck l (s.lowerExp+66*base) (808-s.lowerExp) 1 1)
    (hi : OffsetCheck u (s.upperExp+42*base) (517-s.upperExp) s.upperDeficit 17)
    (v : ℕ) :
    let t := base+s.scale*2^p*v
    shortcutStep^[l+s.exponent t] (s.donor t)=
      shortcutStep^[l+PureDyadicShiftedDonor.clock t] (parent t) ∧
    shortcutStep^[u+s.exponent t] (9*s.donor t-1)=
      shortcutStep^[u+PureDyadicShiftedDonor.clock t] (9*parent t-1) := by
  let t := base+s.scale*2^p*v
  have inRow : t = s.phase+s.scale*(base/s.scale+2^p*v) := phaseInRow base p v phase
  have de :
      shortcutStep^[s.exponent t] (s.donor t)=3^(s.lowerExp+66*t)-1 ∧
      shortcutStep^[s.exponent t] (9*s.donor t-1)=3^(s.upperExp+42*t)-s.upperDeficit := by
    rw [inRow]
    exact exits valid _
  have split (r n x : ℕ) : shortcutStep^[r+n] x=shortcutStep^[r] (shortcutStep^[n] x) :=
    iterate_add_apply ..
  change shortcutStep^[l+s.exponent t] (s.donor t)=
      shortcutStep^[l+PureDyadicShiftedDonor.clock t] (parent t) ∧
    shortcutStep^[u+s.exponent t] (9*s.donor t-1)=
      shortcutStep^[u+PureDyadicShiftedDonor.clock t] (9*parent t-1)
  rw [split l (s.exponent t),split l (PureDyadicShiftedDonor.clock t),
      split u (s.exponent t),split u (PureDyadicShiftedDonor.clock t),
      de.1,de.2,(parentExits t).1,(parentExits t).2]
  have lowerE : 808+66*base = s.lowerExp+66*base+(808-s.lowerExp) := by
    have := valid.lowerBound
    omega
  have upperE : 517+42*base = s.upperExp+42*base+(517-s.upperExp) := by
    have := valid.upperBound
    omega
  rw [show s.lowerExp+66*t = s.lowerExp+66*base+6*(2^p*((11*s.scale)*v)) by dsimp [t]; ring,
    show 808+66*t=808+66*base+6*(2^p*((11*s.scale)*v)) by dsimp [t]; ring,lowerE,
    show s.upperExp+42*t = s.upperExp+42*base+6*(2^p*((7*s.scale)*v)) by dsimp [t]; ring,
    show 517+42*t=517+42*base+6*(2^p*((7*s.scale)*v)) by dsimp [t]; ring,upperE]
  have one : 1 ≤ (2:ℕ)^l := Nat.succ_le_of_lt (Nat.two_pow_pos l)
  exact ⟨phaseContact l p (11*s.scale) _ _ 1 1 v hl one one
      (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by positivity)) lo,
    phaseContact u p (7*s.scale) _ _ s.upperDeficit 17 v hu hc hp
      (boundedOffset _ _ valid.upperSmall (by have := valid.upperLarge; omega))
      (boundedOffset _ _ (by decide) (by have := valid.upperLarge; omega)) hi⟩

theorem purchases {s : Template} (valid : s.Valid) (base l u p : ℕ)
    (phase : base%s.scale = s.phase) (hl : l ≤ p+3) (hu : u ≤ p+3)
    (hc : s.upperDeficit ≤ 2^u) (hp : 17 ≤ 2^u)
    (lo : OffsetCheck l (s.lowerExp+66*base) (808-s.lowerExp) 1 1)
    (hi : OffsetCheck u (s.upperExp+42*base) (517-s.upperExp) s.upperDeficit 17)
    (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := base+s.scale*2^p*v
    let C :=  s.donor t
    let B := parent t
    s.factor*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let t := base+s.scale*2^p*v
  have inRow : t = s.phase+s.scale*(base/s.scale+2^p*v) := phaseInRow base p v phase
  have expanded : s.scale*s.donor t+s.offset=2^(s.exponent t) := by
    rw [inRow]
    exact exactDonor valid _
  have ref : parent t+12=2^(812+66*t) := by
    unfold parent
    rw [callerShape t 0]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    have powBound : 12 ≤ (2:ℕ)^(812+66*t) :=
      (show 12 ≤ (2:ℕ)^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have tariffInequality : s.scale*(s.factor*s.donor t+12) < s.scale*(parent t+12) := by
    calc
      _ = s.factor*(s.scale*s.donor t)+12*s.scale := by ring
      _ < s.factor*(s.scale*s.donor t)+s.factor*s.offset :=
        Nat.add_lt_add_left valid.factorOffset _
      _ = s.factor*2^s.exponent0*2^(66*t) := by
        rw [←Nat.mul_add,expanded,Template.exponent,pow_add,Nat.mul_assoc]
      _ ≤ s.scale*2^812*2^(66*t) := Nat.mul_le_mul_right _ valid.factorSlope
      _ = _ := by rw [ref,pow_add,Nat.mul_assoc]
  have sizeBefore : s.factor*s.donor t+12 < parent t+12 := by
    by_contra h
    have reverse : parent t+12 ≤ s.factor*s.donor t+12 := by omega
    exact (not_le_of_gt tariffInequality) (Nat.mul_le_mul_left _ reverse)
  have size : s.factor*s.donor t < parent t := by omega
  have less : s.donor t < parent t :=
    (show s.donor t ≤ s.factor*s.donor t by
      calc
        _ = 1*s.donor t := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (show 1 ≤ s.factor from valid.factorPos)).trans_lt size
  have pos : 0 < s.donor t := by unfold Template.donor; omega
  have unit : s.donor t%9=1 := by unfold Template.donor; omega
  have origB : EvenCoverActualParent.W (parent t)=81000*parent t := by
    unfold parent
    rw [row t 0]
    exact HeightThreeNormalForm.price _
  have succB : ThreeHeightSixRank.W (parent t)=4617*parent t := by
    unfold parent
    rw [row t 0]
    exact SuccessorExactEvenGate.callerPrice _
  have both := contacts valid base l u p phase hl hu hc hp lo hi v
  refine ⟨size,?_,?_⟩
  · intro below
    apply transfer inv both.1 both.2
    apply below _ pos unit
    have origC : EvenCoverActualParent.W (s.donor t)=81000*s.donor t :=
      HeightThreeNormalForm.price _
    rw [origC,origB]
    exact Nat.mul_lt_mul_of_pos_left less (by decide)
  · intro below
    apply transfer inv both.1 both.2
    apply below _ pos unit
    have succC : ThreeHeightSixRank.W (s.donor t)=4617*s.donor t :=
      SuccessorExactEvenGate.callerPrice _
    rw [succC,succB]
    exact Nat.mul_lt_mul_of_pos_left less (by decide)

def class35 := Template.mk 4 815 1868 42 805 515 37 10

theorem class35Valid : class35.Valid := by
  constructor <;> decide +kernel

theorem class35Paid (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 61853667+169869312*v
    let C := class35.donor t
    let B := parent t
    10*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases class35Valid 61853667 24 21 21 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) v inv

def class20 := Template.mk 4 816 3340 71 805 515 34 5

theorem class20Valid : class20.Valid := by
  constructor <;> decide +kernel

theorem class20Paid (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 435284+663552*v
    let C := class20.donor t
    let B := parent t
    5*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases class20Valid 435284 9 16 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) v inv

end CollatzConjecture.PureScaledOffsetRelay
