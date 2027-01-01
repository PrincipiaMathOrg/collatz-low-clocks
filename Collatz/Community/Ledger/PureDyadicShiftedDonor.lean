import Collatz.Community.Ledger.PureDyadicBetweenGrades24

namespace CollatzConjecture.PureDyadicShiftedDonor
open Function TriplingNineStackedThree
open private OffsetCheck certifyOffsets mulSplit lift rowExit callerShape row
  from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private stride from Collatz.Community.Ledger.PureDyadicAdjacentRelay
open private transfer from Collatz.Community.Ledger.PureDyadicRelayVerifier

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

abbrev source := MixedBundleHeight.parent
abbrev clock (s : ℕ) := MixedBundleTrajectory.a (MixedBundleHeight.grade s)

structure Shift where
  m : ℕ
  i : ℕ
  odds : ℕ
  offset : ℕ

def Shift.Valid (a : Shift) : Prop :=
  1+9*a.i=2^a.m ∧ 17≤2^a.m ∧ a.offset≤3^a.odds ∧
    PureDyadicRelayPacked.evaluate a.m (2^a.m-1)=(3^a.m-1,3^a.m) ∧
    PureDyadicRelayPacked.evaluate a.m (2^a.m-17)=(3^a.odds-a.offset,3^a.odds)

instance (a : Shift) : Decidable a.Valid := by
  unfold Shift.Valid
  infer_instance

private theorem shiftedExit (m e c o d : ℕ) (hc : c≤2^m) (hd : d≤3^o)
    (atBase : shortcutStep^[m] (2^m-c)=3^o-d)
    (slope : shortcutSlope m (2^m-c)=3^o) :
    shortcutStep^[m] (3^e*2^m-c)=3^(e+o)-d := by
  have positive : 1≤(3:ℕ)^e := Nat.succ_le_of_lt (by positivity)
  rw [Nat.mul_comm (3^e),mulSplit _ _ _ hc positive,shortcutIterate_add_pow,
    atBase,slope,pow_add,Nat.mul_comm (3^e),mulSplit _ _ _ hd positive]

private theorem donorExits (a : Shift) (ha : a.Valid) (s : ℕ) :
    shortcutStep^[a.m+clock s] (source s a.i)=3^(808+66*s+a.m)-1 ∧
    shortcutStep^[a.m+clock s] (9*source s a.i-1)=3^(517+42*s+a.odds)-a.offset := by
  obtain ⟨phase,minimum,offset,l,u⟩ := ha
  rw [PureDyadicRelayPacked.evaluate_eq] at l u
  simp only [iterate_add_apply,(rowExit s a.i).1,(rowExit s a.i).2,phase]
  exact ⟨shiftedExit a.m _ 1 a.m 1 (by omega) (Nat.succ_le_of_lt (by positivity))
      (congrArg Prod.fst l) (congrArg Prod.snd l),
    shiftedExit a.m _ 17 a.odds a.offset minimum offset
      (congrArg Prod.fst u) (congrArg Prod.snd u)⟩

private theorem parentExits (t : ℕ) :
    shortcutStep^[clock t] (source t 0)=3^(808+66*t)-1 ∧
    shortcutStep^[clock t] (9*source t 0-1)=3^(517+42*t)-17 := by
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] using rowExit t 0

private theorem boundedOffset (c e : ℕ) (hc : c≤243) (he : 5≤e) : c≤(3:ℕ)^e :=
  hc.trans ((show (243:ℕ)≤3^5 by decide).trans (Nat.pow_le_pow_right (by decide) he))

private theorem phaseContact (r p j E g c d v : ℕ) (bound : r≤p+3)
    (hc : c≤2^r) (hd : d≤2^r) (he : c≤3^E) (hf : d≤3^(E+g))
    (cert : OffsetCheck r E g c d) :
    shortcutStep^[r] (3^(E+6*(2^p*(j*v)))-c)=
      shortcutStep^[r] (3^(E+g+6*(2^p*(j*v)))-d) := by
  obtain ⟨q,hq⟩ := stride r p (j*v) bound
  rw [pow_add (3:ℕ) E (6*(2^p*(j*v))),pow_add (3:ℕ) (E+g) (6*(2^p*(j*v))),hq]
  exact lift r E (E+g) c d q he hf (certifyOffsets r E g c d hc hd he hf cert)

theorem contacts (a : Shift) (ha : a.Valid) (s t l u p : ℕ)
    (sm : a.m≤66*(t-s)) (so : a.odds≤42*(t-s)) (st : s≤t)
    (hl : l≤p+3) (hu : u≤p+3) (loBound : 1≤2^l)
    (offsetBound : a.offset≤243) (donorBound : a.offset≤2^u) (parentBound : 17≤2^u)
    (lo : OffsetCheck l (808+66*s+a.m) (66*(t-s)-a.m) 1 1)
    (hi : OffsetCheck u (517+42*s+a.odds) (42*(t-s)-a.odds) a.offset 17)
    (v : ℕ) :
    let j := s+2^p*v
    let k := t+2^p*v
    shortcutStep^[l+(a.m+clock j)] (source j a.i)=shortcutStep^[l+clock k] (source k 0) ∧
    shortcutStep^[u+(a.m+clock j)] (9*source j a.i-1)=
      shortcutStep^[u+clock k] (9*source k 0-1) := by
  have shiftClock (r n x : ℕ) : shortcutStep^[r+n] x=shortcutStep^[r] (shortcutStep^[n] x) :=
    iterate_add_apply ..
  dsimp only
  rw [shiftClock l (a.m+clock (s+2^p*v)),shiftClock l (clock (t+2^p*v)),
    shiftClock u (a.m+clock (s+2^p*v)),shiftClock u (clock (t+2^p*v))]
  simp only [(donorExits a ha _).1,(donorExits a ha _).2,(parentExits _).1,(parentExits _).2]
  have lowExp : 808+66*t=808+66*s+a.m+(66*(t-s)-a.m) := by omega
  have upperExp : 517+42*t=517+42*s+a.odds+(42*(t-s)-a.odds) := by omega
  rw [show 808+66*(s+2^p*v)+a.m=(808+66*s+a.m)+6*(2^p*(11*v)) by ring,
    show 808+66*(t+2^p*v)=(808+66*t)+6*(2^p*(11*v)) by ring,
    show 517+42*(s+2^p*v)+a.odds=(517+42*s+a.odds)+6*(2^p*(7*v)) by ring,
    show 517+42*(t+2^p*v)=(517+42*t)+6*(2^p*(7*v)) by ring,lowExp,upperExp]
  exact ⟨phaseContact l p 11 _ _ 1 1 v hl loBound loBound
      (boundedOffset _ _ (by decide) (by omega)) (boundedOffset _ _ (by decide) (by omega)) lo,
    phaseContact u p 7 _ _ a.offset 17 v hu donorBound parentBound
      (boundedOffset _ _ offsetBound (by omega)) (boundedOffset _ _ (by decide) (by omega)) hi⟩

theorem size (a : Shift) (ha : a.Valid) (s t : ℕ) (h : a.m<66*(t-s)) :
    (2:ℕ)^(66*(t-s)-a.m)*source s a.i<source t 0 := by
  let d := 66*(t-s)-a.m
  have exp : 812+66*t=d+(812+66*s+a.m) := by unfold d; omega
  have base : (12:ℕ)≤2^(812+66*s+a.m) :=
    (show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have dpos : 1≤d := by unfold d; omega
  have two : 2≤(2:ℕ)^d :=
    (show (2:ℕ)^1≤2^d from Nat.pow_le_pow_right (by decide) dpos)
  change (2:ℕ)^d*source s a.i<source t 0
  unfold source
  rw [callerShape s a.i,callerShape t 0,ha.1,←pow_add (2:ℕ) (812+66*s) a.m,
    Nat.mul_zero,Nat.add_zero,Nat.mul_one,exp,pow_add (2:ℕ) d (812+66*s+a.m),Nat.mul_sub]
  have enough := Nat.mul_le_mul_left ((2:ℕ)^d) base
  omega

theorem relay (a : Shift) (ha : a.Valid) (s t l u p : ℕ)
    (sm : a.m<66*(t-s)) (so : a.odds≤42*(t-s))
    (hl : l≤p+3) (hu : u≤p+3) (offsetBound : a.offset≤243)
    (donorBound : a.offset≤2^u) (parentBound : 17≤2^u)
    (lo : OffsetCheck l (808+66*s+a.m) (66*(t-s)-a.m) 1 1)
    (hi : OffsetCheck u (517+42*s+a.odds) (42*(t-s)-a.odds) a.offset 17)
    (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (s+2^p*v) a.i
    let B := source (t+2^p*v) 0
    (2:ℕ)^(66*(t-s)-a.m)*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let j := s+2^p*v
  let k := t+2^p*v
  have delta : k-j=t-s := by unfold j k; omega
  have gap := size a ha j k (by rw [delta]; exact sm)
  rw [delta] at gap
  have large : 1≤(2:ℕ)^(66*(t-s)-a.m) := Nat.succ_le_of_lt (by positivity)
  have small := (show source j a.i≤(2:ℕ)^(66*(t-s)-a.m)*source j a.i by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (source j a.i) large).trans_lt gap
  have pos : 0<source j a.i := (show 0<1000 by decide).trans (MixedBundleHeight.positive _ _)
  have unit : source j a.i%9=1 := by
    unfold source
    rw [row j a.i]
    omega
  have endpoints := contacts a ha s t l u p sm.le so (by omega) hl hu
    (Nat.succ_le_of_lt (Nat.two_pow_pos l)) offsetBound donorBound parentBound lo hi v
  have w1 (n i : ℕ) : EvenCoverActualParent.W (source n i)=81000*source n i := by
    unfold source
    rw [row n i]
    exact HeightThreeNormalForm.price _
  have w6 (n i : ℕ) : ThreeHeightSixRank.W (source n i)=4617*source n i := by
    unfold source
    rw [row n i]
    exact SuccessorExactEvenGate.callerPrice _
  refine ⟨gap,?_,?_⟩
  · intro below
    apply transfer inv endpoints.1 endpoints.2
    apply below _ pos unit
    rw [w1,w1]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)
  · intro below
    apply transfer inv endpoints.1 endpoints.2
    apply below _ pos unit
    rw [w6,w6]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)

def shift54 : Shift := ⟨54,2001599834386887,35,34⟩
def shift30 : Shift := ⟨30,119304647,21,136⟩

theorem gap12At14545 (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (14544+2^41*v) shift54.i
    let B := source (14545+2^41*v) 0
    (2:ℕ)^12*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  relay shift54 (by decide +kernel) 14544 14545 44 43 41
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

theorem gap36At939795 (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (939794+2^232*v) shift30.i
    let B := source (939795+2^232*v) 0
    (2:ℕ)^36*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  relay shift30 (by decide +kernel) 939794 939795 235 218 232
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) v inv

theorem gap12At168179921 (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (168179920+2^29*v) shift54.i
    let B := source (168179921+2^29*v) 0
    (2:ℕ)^12*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  relay shift54 (by decide +kernel) 168179920 168179921 31 32 29
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

#print axioms contacts
#print axioms size
#print axioms relay
#print axioms gap12At14545
#print axioms gap36At939795
#print axioms gap12At168179921
end CollatzConjecture.PureDyadicShiftedDonor
