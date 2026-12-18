import Collatz.Community.Ledger.PureDyadicRelayGradeResidue
import Collatz.Community.Ledger.MixedBundleHeight

namespace CollatzConjecture.PureDyadicBetweenGrades24
open Function TriplingNineStackedThree PureDyadicRelayResidue
open private shape from Collatz.Community.Ledger.PureDyadicRelayResidue
open private stride from Collatz.Community.Ledger.PureDyadicAdjacentRelay
open private transfer from Collatz.Community.Ledger.PureDyadicRelayVerifier

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

open PureDyadicRelayPacked in
private def OffsetCheck (r e g c d : ℕ) : Prop :=
  let x := residue r e c
  let y := residue r (e+g) d
  let L := evaluate r x
  let R := evaluate r y
  L.2=R.2*3^g ∧ 2^r*L.1+R.2*(y+d)=2^r*R.1+L.2*(x+c)

private instance (r e g c d : ℕ) : Decidable (OffsetCheck r e g c d) := by
  unfold OffsetCheck
  infer_instance

open PureDyadicRelayPacked in
private theorem certifyOffsets (r e g c d : ℕ)
    (hc : c≤2^r) (hd : d≤2^r) (he : c≤3^e) (hf : d≤3^(e+g))
    (checked : OffsetCheck r e g c d) :
    shortcutStep^[r] (3^e-c)=shortcutStep^[r] (3^(e+g)-d) ∧
      shortcutSlope r (3^e-c)*3^e=shortcutSlope r (3^(e+g)-d)*3^(e+g) := by
  obtain ⟨scale,offset⟩ := checked
  obtain ⟨ls,lv⟩ := shape r e c hc he
  obtain ⟨rs,rv⟩ := shape r (e+g) d hd hf
  have lead : (evaluate r (residue r e c)).2*3^e=
      (evaluate r (residue r (e+g) d)).2*3^(e+g) := by
    rw [scale,pow_add]
    ac_rfl
  refine ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) ?_,?_⟩
  · rw [lead] at lv
    omega
  · rw [←ls,←rs]
    exact lead

private theorem mulSplit (n x c : ℕ) (hn : c≤n) (hx : 1≤x) :
    n*x-c=n-c+n*(x-1) := by
  calc
    n*x-c=n*((x-1)+1)-c := by rw [Nat.sub_add_cancel hx]
    _=n*(x-1)+(n-c) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_assoc hn]
    _=_ := Nat.add_comm ..

private theorem shiftedExit (e c o d : ℕ) (hc : c≤2^60) (hd : d≤3^o)
    (atBase : shortcutStep^[60] (2^60-c)=3^o-d)
    (slope : shortcutSlope 60 (2^60-c)=3^o) :
    shortcutStep^[60] (3^e*2^60-c)=3^(e+o)-d := by
  have positive : 1≤(3:ℕ)^e := Nat.succ_le_of_lt (by positivity)
  rw [Nat.mul_comm (3^e),mulSplit _ _ _ hc positive,shortcutIterate_add_pow,atBase,slope,
    pow_add,Nat.mul_comm (3^e),mulSplit _ _ _ hd positive]

private theorem lowerPrefix (e : ℕ) :
    shortcutStep^[60] (3^e*2^60-1)=3^(e+60)-1 := by
  have exactBase : PureDyadicRelayPacked.evaluate 60 (2^60-1)=(3^60-1,3^60) := by
    decide +kernel
  rw [PureDyadicRelayPacked.evaluate_eq] at exactBase
  exact shiftedExit e 1 60 1 (by decide) (by decide +kernel)
    (congrArg Prod.fst exactBase) (congrArg Prod.snd exactBase)

private theorem upperPrefix (e : ℕ) :
    shortcutStep^[60] (3^e*2^60-17)=3^(e+39)-41 := by
  have exactBase : PureDyadicRelayPacked.evaluate 60 (2^60-17)=(3^39-41,3^39) := by
    decide +kernel
  rw [PureDyadicRelayPacked.evaluate_eq] at exactBase
  exact shiftedExit e 17 39 41 (by decide) (by decide +kernel)
    (congrArg Prod.fst exactBase) (congrArg Prod.snd exactBase)

abbrev donor (s : ℕ) := MixedBundleHeight.parent s 128102389400760775
abbrev parent (s : ℕ) := MixedBundleHeight.parent (s+1) 0
abbrev clock (s : ℕ) := MixedBundleTrajectory.a (MixedBundleHeight.grade s)

private theorem rowExit (s i : ℕ) :
    shortcutStep^[clock s] (MixedBundleHeight.parent s i)=3^(808+66*s)*(1+9*i)-1 ∧
    shortcutStep^[clock s] (9*MixedBundleHeight.parent s i-1)=3^(517+42*s)*(1+9*i)-17 := by
  unfold MixedBundleHeight.parent
  have key := MixedBundleTrajectory.endpoints (MixedBundleHeight.grade s) (1+9*i) (by omega)
  rw [show 11*MixedBundleHeight.grade s+5=808+66*s by
    unfold MixedBundleHeight.grade; ring,
    show 7*MixedBundleHeight.grade s+6=517+42*s by
      unfold MixedBundleHeight.grade; ring] at key
  exact key

private theorem donorExits (s : ℕ) :
    shortcutStep^[60+clock s] (donor s)=3^(868+66*s)-1 ∧
    shortcutStep^[60+clock s] (9*donor s-1)=3^(556+42*s)-41 := by
  simp only [iterate_add_apply,donor,(rowExit _ _).1,(rowExit _ _).2]
  rw [show 1+9*128102389400760775=(2:ℕ)^60 by decide,
    lowerPrefix,upperPrefix,show 808+66*s+60=868+66*s by omega,
    show 517+42*s+39=556+42*s by omega]
  exact ⟨rfl,rfl⟩

private theorem parentExits (s : ℕ) :
    shortcutStep^[clock (s+1)] (parent s)=3^(874+66*s)-1 ∧
    shortcutStep^[clock (s+1)] (9*parent s-1)=3^(559+42*s)-17 := by
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,
    show 808+66*(s+1)=874+66*s by omega,
    show 517+42*(s+1)=559+42*s by omega] using rowExit (s+1) 0

private theorem lift (r e f c d q : ℕ) (hc : c≤3^e) (hd : d≤3^f)
    (contacts : shortcutStep^[r] (3^e-c)=shortcutStep^[r] (3^f-d) ∧
      shortcutSlope r (3^e-c)*3^e=shortcutSlope r (3^f-d)*3^f) :
    shortcutStep^[r] (3^e*(1+2^r*q)-c)=shortcutStep^[r] (3^f*(1+2^r*q)-d) := by
  have expand (n z : ℕ) (h : z≤n) : n*(1+2^r*q)-z=n-z+2^r*(n*q) := by
    calc
      _=n-z+n*((1+2^r*q)-1) := mulSplit n (1+2^r*q) z h (by omega)
      _=n-z+n*(2^r*q) := by simp only [Nat.add_sub_cancel_left]
      _=_ := by ring
  rw [expand _ _ hc,expand _ _ hd,shortcutIterate_add_pow,shortcutIterate_add_pow,
    contacts.1, ←Nat.mul_assoc, ←Nat.mul_assoc, contacts.2]

private theorem leThree (c e : ℕ) (hc : c≤81) (he : 4≤e) : c≤(3:ℕ)^e :=
  hc.trans ((show (81:ℕ)≤3^4 by decide).trans (Nat.pow_le_pow_right (by decide) he))

private theorem liftedContacts (base v : ℕ) (lo : OffsetCheck 24 (868+66*base) 6 1 1)
    (hi : OffsetCheck 24 (556+42*base) 3 41 17) :
    let s := base+2^21*v
    shortcutStep^[24+(60+clock s)] (donor s)=shortcutStep^[24+clock (s+1)] (parent s) ∧
    shortcutStep^[24+(60+clock s)] (9*donor s-1)=
      shortcutStep^[24+clock (s+1)] (9*parent s-1) := by
  obtain ⟨q,hq⟩ := stride 24 21 (11*v) (by decide)
  obtain ⟨r,hr⟩ := stride 24 21 (7*v) (by decide)
  have after24 (n x : ℕ) : shortcutStep^[24+n] x=shortcutStep^[24] (shortcutStep^[n] x) :=
    iterate_add_apply ..
  have lowerBaseline := certifyOffsets 24 (868+66*base) 6 1 1 (by decide) (by decide)
    (leThree _ _ (by decide) (by omega)) (leThree _ _ (by decide) (by omega)) lo
  have upperBaseline := certifyOffsets 24 (556+42*base) 3 41 17 (by decide) (by decide)
    (leThree _ _ (by decide) (by omega)) (leThree _ _ (by decide) (by omega)) hi
  dsimp only
  simp only [after24, (donorExits _).1, (donorExits _).2,
    (parentExits _).1, (parentExits _).2]
  rw [show 868+66*(base+2^21*v)=(868+66*base)+6*(2^21*(11*v)) by ring,
    show 874+66*(base+2^21*v)=(868+66*base+6)+6*(2^21*(11*v)) by ring,
    show 556+42*(base+2^21*v)=(556+42*base)+6*(2^21*(7*v)) by ring,
    show 559+42*(base+2^21*v)=(556+42*base+3)+6*(2^21*(7*v)) by ring,
    pow_add (3:ℕ) (868+66*base) (6*(2^21*(11*v))),
    pow_add (3:ℕ) (868+66*base+6) (6*(2^21*(11*v))),
    pow_add (3:ℕ) (556+42*base) (6*(2^21*(7*v))),
    pow_add (3:ℕ) (556+42*base+3) (6*(2^21*(7*v))),hq,hr]
  exact ⟨lift 24 _ _ 1 1 q (leThree _ _ (by decide) (by omega))
      (leThree _ _ (by decide) (by omega)) lowerBaseline,
    lift 24 _ _ 41 17 r (leThree _ _ (by decide) (by omega))
      (leThree _ _ (by decide) (by omega)) upperBaseline⟩

theorem contacts (v : ℕ) :
    let s := 274381+2^21*v
    shortcutStep^[24+(60+clock s)] (donor s)=shortcutStep^[24+clock (s+1)] (parent s) ∧
    shortcutStep^[24+(60+clock s)] (9*donor s-1)=
      shortcutStep^[24+clock (s+1)] (9*parent s-1) :=
  liftedContacts 274381 v (by decide +kernel) (by decide +kernel)

private theorem callerShape (s i : ℕ) :
    MixedBundleHeight.parent s i=2^(812+66*s)*(1+9*i)-12 := by
  unfold MixedBundleHeight.parent MixedBundleTrajectory.B MixedBundleTrajectory.a
    MixedBundleHeight.grade
  rw [show 11*(73+6*s)+9=812+66*s by ring]

theorem exponentShapes (s : ℕ) :
    donor s=2^(812+66*s+60)-12 ∧ parent s=2^(812+66*(s+1))-12 := by
  simp only [donor,parent,callerShape,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  rw [show 1+9*128102389400760775=(2:ℕ)^60 by decide, pow_add (2:ℕ) (812+66*s) 60]
  exact ⟨rfl,True.intro⟩

theorem size (s : ℕ) : 64*donor s<parent s := by
  have base : (12:ℕ)≤2^(812+66*s+60) :=
    (show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [(exponentShapes s).1,(exponentShapes s).2,
    show 812+66*(s+1)=6+(812+66*s+60) by omega,
    pow_add (2:ℕ) 6 (812+66*s+60),Nat.mul_sub]
  change 64*(2^(812+66*s+60))-64*12 < 64*(2^(812+66*s+60))-12
  omega

private theorem row (s i : ℕ) :
    MixedBundleHeight.parent s i=244+576*(MixedBundleHeight.parent s i/576) := by
  have base := Nat.mod_add_div (MixedBundleHeight.parent s i) 576
  rw [MixedBundleHeight.row] at base
  exact base.symm

private theorem purchasesAt (base v : ℕ) (lo : OffsetCheck 24 (868+66*base) 6 1 1)
    (hi : OffsetCheck 24 (556+42*base) 3 41 17) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let s := base+2^21*v
    let C := donor s
    let B := parent s
    64*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let s := base+2^21*v
  have ends := liftedContacts base v lo hi
  have gap := size s
  have pos : 0<donor s := (show 0<1000 by decide).trans (MixedBundleHeight.positive _ _)
  have unit : donor s%9=1 := by
    unfold donor
    rw [row]
    omega
  have small : donor s<parent s := by omega
  have w1 (j i : ℕ) : EvenCoverActualParent.W (MixedBundleHeight.parent j i)=
      81000*MixedBundleHeight.parent j i := by
    rw [row j i]
    exact HeightThreeNormalForm.price _
  have w6 (j i : ℕ) : ThreeHeightSixRank.W (MixedBundleHeight.parent j i)=
      4617*MixedBundleHeight.parent j i := by
    rw [row j i]
    exact SuccessorExactEvenGate.callerPrice _
  refine ⟨gap,?_,?_⟩
  · intro below
    apply transfer inv ends.1 ends.2
    apply below _ pos unit
    unfold donor parent
    rw [w1,w1]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)
  · intro below
    apply transfer inv ends.1 ends.2
    apply below _ pos unit
    unfold donor parent
    rw [w6,w6]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)

theorem purchases (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let s := 274381+2^21*v
    let C := donor s
    let B := parent s
    64*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchasesAt 274381 v (by decide +kernel) (by decide +kernel) inv

theorem purchasesOtherPhases (base v : ℕ) (h : base=1324800 ∨ base=1732557)
    {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let s := base+2^21*v
    let C := donor s
    let B := parent s
    64*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  rcases h with rfl | rfl
  · exact purchasesAt 1324800 v (by decide +kernel) (by decide +kernel) inv
  · exact purchasesAt 1732557 v (by decide +kernel) (by decide +kernel) inv

#print axioms contacts
#print axioms exponentShapes
#print axioms size
#print axioms purchases
#print axioms purchasesOtherPhases
end CollatzConjecture.PureDyadicBetweenGrades24
