import Collatz.Community.Ledger.PureOffset2316Relay

namespace CollatzConjecture.PureFixedOffsetRelay
open Function TriplingNineStackedThree ScaledSignedPeriodicPump
open private OffsetCheck callerShape row from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private parentExits phaseContact boundedOffset from Collatz.Community.Ledger.PureDyadicShiftedDonor
open private transfer from Collatz.Community.Ledger.PureDyadicRelayVerifier
open private trace endpoint_of_cast from Collatz.Community.Ledger.PureOffset2316Relay

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

structure Template where
  exponent0 : ℕ
  gap : ℕ
  offset : ℕ
  lowerOdds : ℕ
  upperOdds : ℕ
  upperDeficit : ℕ

def Template.exponent (s : Template) (t : ℕ) : ℕ := s.exponent0+66*t
def Template.donor (s : Template) (t : ℕ) : ℕ := 2^(s.exponent t)-s.offset
abbrev parent (t : ℕ) := MixedBundleHeight.parent t 0

structure Template.Valid (s : Template) : Prop where
  exponentGap : s.gap+s.exponent0=812
  priceGap : 12<2^s.gap*s.offset
  finiteOffset : s.offset<2^s.exponent0
  rowBase : (2:ℕ)^s.exponent0%576=(244+s.offset)%576
  rowStable : ((244+s.offset)%576*((2:ℕ)^66%576))%576=(244+s.offset)%576
  lowerExp : s.lowerOdds≤808
  upperExp : s.upperOdds+2≤517
  upperSmall : s.upperDeficit≤243
  lowerInitial : (step 1)^[s.exponent0] (-(s.offset:ℤ)) = -1
  lowerSlope : ScaledSignedPeriodicPump.slope 1 s.exponent0 (-(s.offset:ℤ)) =
    (3:ℤ)^s.lowerOdds
  upperInitial : (step 1)^[s.exponent0] (-((9*s.offset+1:ℕ):ℤ)) =
    -(s.upperDeficit:ℤ)
  upperSlope : ScaledSignedPeriodicPump.slope 1 s.exponent0 (-((9*s.offset+1:ℕ):ℤ)) =
    (3:ℤ)^s.upperOdds
  upperCycle : (step 1)^[66] (-(s.upperDeficit:ℤ)) = -(s.upperDeficit:ℤ)
  upperCycleSlope : ScaledSignedPeriodicPump.slope 1 66 (-(s.upperDeficit:ℤ)) =
    (3:ℤ)^42

private theorem magnitude {s : Template} (valid : s.Valid) (t : ℕ) :
    s.offset<2^(s.exponent t) :=
  valid.finiteOffset.trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold Template.exponent; omega))

theorem exits {s : Template} (valid : s.Valid) (t : ℕ) :
    shortcutStep^[s.exponent t] (s.donor t)=3^(s.lowerOdds+66*t)-1 ∧
      shortcutStep^[s.exponent t] (9*s.donor t-1)=
        3^(s.upperOdds+2+42*t)-s.upperDeficit := by
  obtain ⟨low,high⟩ :=
    PureSignedOffsetShape.fixedOffsetExits (s.exponent t) s.offset (magnitude valid t)
  have lr := trace s.exponent0 66 t (-(s.offset:ℤ)) (-1) valid.lowerInitial (by decide +kernel)
  have ur := trace s.exponent0 66 t (-((9*s.offset+1:ℕ):ℤ)) (-(s.upperDeficit:ℤ))
    valid.upperInitial valid.upperCycle
  have clock : s.exponent t=66*t+s.exponent0 := by unfold Template.exponent; omega
  have lowerCycleSlope : ScaledSignedPeriodicPump.slope 1 66 (-1)=(3:ℤ)^66 := by
    decide +kernel
  rw [valid.lowerSlope,lowerCycleSlope,← pow_mul,← pow_add] at lr
  rw [valid.upperSlope,valid.upperCycleSlope,← pow_mul,← pow_add] at ur
  have ld : (step 1)^[s.exponent t] (-(s.offset:ℤ)) = -1 := by rw [clock]; exact lr.1
  have lp : ScaledSignedPeriodicPump.slope 1 (s.exponent t) (-(s.offset:ℤ)) =
    (3:ℤ)^(s.lowerOdds+66*t) := by rw [clock]; exact lr.2
  have hd : (step 1)^[s.exponent t] (-((9*s.offset+1:ℕ):ℤ)) =
    -(s.upperDeficit:ℤ) := by rw [clock]; exact ur.1
  have hp : ScaledSignedPeriodicPump.slope 1 (s.exponent t) (-((9*s.offset+1:ℕ):ℤ)) =
    (3:ℤ)^(s.upperOdds+42*t) := by rw [clock]; exact ur.2
  have pow9 : (3:ℤ)^(s.upperOdds+2+42*t)=9*3^(s.upperOdds+42*t) := by
    rw [show s.upperOdds+2+42*t=2+(s.upperOdds+42*t) by omega,pow_add]
    norm_num
  change (↑(shortcutStep^[s.exponent t] (s.donor t)):ℤ) =
    (step 1)^[s.exponent t] (-(s.offset:ℤ))+
      ScaledSignedPeriodicPump.slope 1 (s.exponent t) (-(s.offset:ℤ)) at low
  change (↑(shortcutStep^[s.exponent t] (9*s.donor t-1)):ℤ) =
    (step 1)^[s.exponent t] (-((9*s.offset+1:ℕ):ℤ))+
      9*ScaledSignedPeriodicPump.slope 1 (s.exponent t) (-((9*s.offset+1:ℕ):ℤ)) at high
  rw [ld,lp] at low
  rw [hd,hp,←pow9] at high
  have boundZ : (s.upperDeficit:ℤ)≤(3:ℤ)^(s.upperOdds+2+42*t) := by omega
  have upperBound : s.upperDeficit≤(3:ℕ)^(s.upperOdds+2+42*t) := by exact_mod_cast boundZ
  exact ⟨endpoint_of_cast _ _ _ (Nat.succ_le_of_lt (by positivity)) low,
    endpoint_of_cast _ _ _ upperBound high⟩

theorem contacts {s : Template} (valid : s.Valid) (base l u p : ℕ)
    (hl : l≤p+3) (hu : u≤p+3) (major : 5 ≤ s.upperOdds+2)
    (hc : s.upperDeficit≤2^u) (hp : 17≤2^u)
    (lo : OffsetCheck l (s.lowerOdds+66*base) (808-s.lowerOdds) 1 1)
    (hi : OffsetCheck u (s.upperOdds+2+42*base) (517-(s.upperOdds+2)) s.upperDeficit 17)
    (v : ℕ) :
    let t := base+2^p*v
    shortcutStep^[l+s.exponent t] (s.donor t)=
      shortcutStep^[l+PureDyadicShiftedDonor.clock t] (parent t) ∧
    shortcutStep^[u+s.exponent t] (9*s.donor t-1)=
      shortcutStep^[u+PureDyadicShiftedDonor.clock t] (9*parent t-1) := by
  have split (r n x : ℕ) : shortcutStep^[r+n] x=shortcutStep^[r] (shortcutStep^[n] x) :=
    iterate_add_apply ..
  dsimp only
  rw [split l (s.exponent _),split l (PureDyadicShiftedDonor.clock _),
      split u (s.exponent _),split u (PureDyadicShiftedDonor.clock _)]
  rw [(exits valid _).1,(exits valid _).2,(parentExits _).1,(parentExits _).2]
  have lp := valid.lowerExp
  have up := valid.upperExp
  have lowerE : 808+66*base=s.lowerOdds+66*base+(808-s.lowerOdds) := by omega
  have upperE : 517+42*base=s.upperOdds+2+42*base+(517-(s.upperOdds+2)) := by omega
  rw [show s.lowerOdds+66*(base+2^p*v)=s.lowerOdds+66*base+6*(2^p*(11*v)) by ring,
    show 808+66*(base+2^p*v)=808+66*base+6*(2^p*(11*v)) by ring,lowerE,
    show s.upperOdds+2+42*(base+2^p*v)=s.upperOdds+2+42*base+6*(2^p*(7*v)) by ring,
    show 517+42*(base+2^p*v)=517+42*base+6*(2^p*(7*v)) by ring,upperE]
  have one : 1≤(2:ℕ)^l := Nat.succ_le_of_lt (Nat.two_pow_pos l)
  exact ⟨phaseContact l p 11 _ _ 1 1 v hl one one
      (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by positivity)) lo,
    phaseContact u p 7 _ _ s.upperDeficit 17 v hu hc hp
      (boundedOffset _ _ valid.upperSmall (by omega))
      (boundedOffset _ _ (by decide) (by omega)) hi⟩

private theorem donorRow {s : Template} (valid : s.Valid) (t : ℕ) :
    s.donor t=244+576*(s.donor t/576) := by
  have phase (j : ℕ) : (2:ℕ)^(s.exponent j)%576=(244+s.offset)%576 := by
    induction j with
    | zero =>
      simpa [Template.exponent] using valid.rowBase
    | succ j ih =>
      rw [show s.exponent (j+1)=s.exponent j+66 by unfold Template.exponent; omega,
        pow_add,Nat.mul_mod,ih]
      exact valid.rowStable
  have eq : Nat.ModEq 576 (s.donor t+s.offset) (244+s.offset) := by
    change (s.donor t+s.offset)%576=(244+s.offset)%576
    rw [Template.donor,Nat.sub_add_cancel (magnitude valid t).le,phase]
  have mod : s.donor t%576=244 := Nat.ModEq.add_right_cancel' s.offset eq
  have div := Nat.mod_add_div (s.donor t) 576
  rw [mod] at div
  exact div.symm

theorem purchases {s : Template} (valid : s.Valid) (base l u p : ℕ)
    (hl : l≤p+3) (hu : u≤p+3) (major : 5 ≤ s.upperOdds+2)
    (hc : s.upperDeficit≤2^u) (hp : 17≤2^u)
    (lo : OffsetCheck l (s.lowerOdds+66*base) (808-s.lowerOdds) 1 1)
    (hi : OffsetCheck u (s.upperOdds+2+42*base) (517-(s.upperOdds+2)) s.upperDeficit 17)
    (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := base+2^p*v
    let C := s.donor t
    let B := parent t
    2^s.gap*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let t := base+2^p*v
  have priceSize : 2^s.gap*s.donor t<parent t := by
    unfold Template.donor parent
    rw [callerShape t 0]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    have same : 812+66*t=s.gap+s.exponent t := by
      unfold Template.exponent
      have eq := valid.exponentGap
      omega
    rw [same,pow_add (2:ℕ) s.gap (s.exponent t),Nat.mul_sub]
    have strict := valid.priceGap
    have enough := Nat.mul_le_mul_left ((2:ℕ)^s.gap) (magnitude valid t).le
    omega
  have small : s.donor t<parent t :=
    (show s.donor t≤2^s.gap*s.donor t by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (s.donor t)
        (Nat.succ_le_of_lt (Nat.two_pow_pos s.gap))).trans_lt priceSize
  have pos : 0<s.donor t := Nat.sub_pos_of_lt (magnitude valid t)
  have unit : s.donor t%9=1 := by rw [donorRow valid]; omega
  have both := contacts valid base l u p hl hu major hc hp lo hi v
  have origC : EvenCoverActualParent.W (s.donor t)=81000*s.donor t := by
    rw [donorRow valid]
    exact HeightThreeNormalForm.price _
  have origB : EvenCoverActualParent.W (parent t)=81000*parent t := by
    unfold parent
    rw [row t 0]
    exact HeightThreeNormalForm.price _
  have succC : ThreeHeightSixRank.W (s.donor t)=4617*s.donor t := by
    rw [donorRow valid]
    exact SuccessorExactEvenGate.callerPrice _
  have succB : ThreeHeightSixRank.W (parent t)=4617*parent t := by
    unfold parent
    rw [row t 0]
    exact SuccessorExactEvenGate.callerPrice _
  refine ⟨priceSize,?_,?_⟩
  · intro below
    apply transfer inv both.1 both.2
    apply below _ pos unit
    rw [origC,origB]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)
  · intro below
    apply transfer inv both.1 both.2
    apply below _ pos unit
    rw [succC,succB]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)

def offset1228 : Template := ⟨809,3,1228,797,510,68⟩

theorem offset1228Valid : offset1228.Valid := by
  constructor <;> decide +kernel

theorem offset1228At17350412 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 17350412+2^27*v
    let C := offset1228.donor t
    let B := parent t
    8*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases offset1228Valid 17350412 28 30 27
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

def offset3276 : Template := ⟨810,2,3276,796,510,91⟩

theorem offset3276Valid : offset3276.Valid := by
  constructor <;> decide +kernel

theorem offset3276At422508457 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 422508457+2^29*v
    let C := offset3276.donor t
    let B := parent t
    4*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases offset3276Valid 422508457 32 23 29
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

def offset2316Gap12 : Template := ⟨800,12,2316,783,503,34⟩

theorem offset2316Gap12Valid : offset2316Gap12.Valid := by
  constructor <;> decide +kernel

theorem offset2316At252938025507377 (v : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 252938025507377+2^48*v
    let C := offset2316Gap12.donor t
    let B := parent t
    4096*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) :=
  purchases offset2316Gap12Valid 252938025507377 51 48 48
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) v inv

#print axioms exits
#print axioms contacts
#print axioms purchases
#print axioms offset1228At17350412
#print axioms offset3276At422508457
#print axioms offset2316At252938025507377
end CollatzConjecture.PureFixedOffsetRelay
