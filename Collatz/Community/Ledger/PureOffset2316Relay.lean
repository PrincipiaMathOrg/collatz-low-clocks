import Collatz.Community.Ledger.PureSignedOffsetShape
import Collatz.Community.Ledger.PureDyadicShiftedDonor

namespace CollatzConjecture.PureOffset2316Relay
open Function TriplingNineStackedThree ScaledSignedPeriodicPump
open private OffsetCheck callerShape row from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private parentExits phaseContact boundedOffset from Collatz.Community.Ledger.PureDyadicShiftedDonor
open private transfer from Collatz.Community.Ledger.PureDyadicRelayVerifier

set_option exponentiation.threshold 10000
set_option maxRecDepth 160000
set_option maxHeartbeats 16000000

private theorem slopeAppend (n m : ℕ) (x : ℤ) :
    ScaledSignedPeriodicPump.slope 1 (n+m) x = ScaledSignedPeriodicPump.slope 1 m x * ScaledSignedPeriodicPump.slope 1 n ((step 1)^[m] x) := by
  induction m generalizing x with
  | zero => simp [ScaledSignedPeriodicPump.slope]
  | succ m ih =>
    have stepEq := ih (step 1 x)
    change ScaledSignedPeriodicPump.slope 1 (Nat.add n m) (step 1 x) = _ at stepEq
    simp only [Nat.add_succ,ScaledSignedPeriodicPump.slope,iterate_succ_apply]
    rw [stepEq]
    ring

private theorem cyclePowers (c n : ℕ) (x : ℤ) (hc : (step 1)^[c] x=x) :
    (step 1)^[c*n] x=x ∧ ScaledSignedPeriodicPump.slope 1 (c*n) x=(ScaledSignedPeriodicPump.slope 1 c x)^n := by
  induction n with
  | zero => simp [ScaledSignedPeriodicPump.slope]
  | succ n ih =>
    constructor
    · rw [Nat.mul_succ,iterate_add_apply,hc,ih.1]
    · rw [Nat.mul_succ,slopeAppend,hc,ih.2,pow_succ]
      ring

private theorem trace (preClock period n : ℕ) (x y : ℤ)
    (h : (step 1)^[preClock] x=y) (cycle : (step 1)^[period] y=y) :
    (step 1)^[period*n+preClock] x=y ∧
      ScaledSignedPeriodicPump.slope 1 (period*n+preClock) x=ScaledSignedPeriodicPump.slope 1 preClock x*(ScaledSignedPeriodicPump.slope 1 period y)^n := by
  have power := cyclePowers period n y cycle
  constructor
  · rw [iterate_add_apply,h,power.1]
  · rw [slopeAppend,h,power.2]

abbrev exponent (t : ℕ) := 806+66*t
def donor (t : ℕ) : ℕ := 2^(exponent t)-2316
abbrev parent (t : ℕ) := MixedBundleHeight.parent t 0
abbrev center : ℕ := 131525239020

private theorem lowerSigned (t : ℕ) :
    (step 1)^[exponent t] (-2316) = -1 ∧
      ScaledSignedPeriodicPump.slope 1 (exponent t) (-2316) = (3:ℤ)^(789+66*t) := by
  have literal : ScaledSignedPeriodicPump.slope 1 27 (-2316) = (3:ℤ)^10 := by decide +kernel
  have repeatSlope : ScaledSignedPeriodicPump.slope 1 1 (-1) = (3:ℤ)^1 := by decide +kernel
  have result := trace 27 1 (779+66*t) (-2316) (-1)
    (by decide +kernel) (by decide +kernel)
  have clock : exponent t=1*(779+66*t)+27 := by dsimp [exponent]; omega
  rw [clock]
  refine ⟨result.1, ?_⟩
  rw [result.2,literal,repeatSlope,←pow_mul,←pow_add]
  congr 1
  omega

private theorem upperSigned (t : ℕ) :
    (step 1)^[exponent t] (-20845) = -41 ∧
      ScaledSignedPeriodicPump.slope 1 (exponent t) (-20845) = (3:ℤ)^(507+42*t) := by
  have literal : ScaledSignedPeriodicPump.slope 1 58 (-20845) = (3:ℤ)^31 := by decide +kernel
  have repeatSlope : ScaledSignedPeriodicPump.slope 1 11 (-41) = (3:ℤ)^7 := by decide +kernel
  have result := trace 58 11 (68+6*t) (-20845) (-41)
    (by decide +kernel) (by decide +kernel)
  have clock : exponent t=11*(68+6*t)+58 := by dsimp [exponent]; omega
  rw [clock]
  refine ⟨result.1, ?_⟩
  rw [result.2,literal,repeatSlope,←pow_mul,←pow_add]
  congr 1
  omega

private theorem magnitude (t : ℕ) : (2316:ℕ)<2^(exponent t) :=
  (show (2316:ℕ)<2^12 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [exponent]; omega))

private theorem endpoint_of_cast (x e c : ℕ) (hc : c≤3^e)
    (h : (x:ℤ) = -(c:ℤ)+(3:ℤ)^e) : x=3^e-c := by
  have expected : ((3^e-c : ℕ) : ℤ) = -(c:ℤ)+(3:ℤ)^e := by
    push_cast [Nat.cast_sub hc]
    ring
  exact Int.ofNat.inj (h.trans expected.symm)

theorem exits (t : ℕ) :
    shortcutStep^[exponent t] (donor t)=3^(789+66*t)-1 ∧
      shortcutStep^[exponent t] (9*donor t-1)=3^(509+42*t)-41 := by
  obtain ⟨lo,hi⟩ := PureSignedOffsetShape.fixedOffsetExits (exponent t) 2316 (magnitude t)
  obtain ⟨lexit,lslope⟩ := lowerSigned t
  obtain ⟨hexit,hslope⟩ := upperSigned t
  change (↑(shortcutStep^[exponent t] (donor t)):ℤ) =
    (step 1)^[exponent t] (-2316)+ScaledSignedPeriodicPump.slope 1 (exponent t) (-2316) at lo
  change (↑(shortcutStep^[exponent t] (9*donor t-1)):ℤ) =
    (step 1)^[exponent t] (-20845)+9*ScaledSignedPeriodicPump.slope 1 (exponent t) (-20845) at hi
  rw [lexit,lslope] at lo
  rw [hexit,hslope] at hi
  have upperPower : (3:ℤ)^(509+42*t)=9*3^(507+42*t) := by
    rw [show 509+42*t=2+(507+42*t) by omega,pow_add]
    norm_num
  rw [←upperPower] at hi
  exact ⟨endpoint_of_cast _ _ _ (Nat.succ_le_of_lt (by positivity)) lo,
    endpoint_of_cast _ _ _ (boundedOffset _ _ (by decide) (by omega)) hi⟩

theorem contacts (v : ℕ) :
    let t := center+2^37*v
    shortcutStep^[40+exponent t] (donor t)=
      shortcutStep^[40+PureDyadicShiftedDonor.clock t] (parent t) ∧
    shortcutStep^[35+exponent t] (9*donor t-1)=
      shortcutStep^[35+PureDyadicShiftedDonor.clock t] (9*parent t-1) := by
  have lo : OffsetCheck 40 (789+66*center) 19 1 1 := by decide +kernel
  have hi : OffsetCheck 35 (509+42*center) 8 41 17 := by decide +kernel
  dsimp only
  have split (r n x : ℕ) : shortcutStep^[r+n] x=shortcutStep^[r] (shortcutStep^[n] x) :=
    iterate_add_apply ..
  rw [split 40 (exponent _),split 40 (PureDyadicShiftedDonor.clock _),
      split 35 (exponent _),split 35 (PureDyadicShiftedDonor.clock _)]
  rw [(exits _).1,(exits _).2,(parentExits _).1,(parentExits _).2]
  rw [show 789+66*(center+2^37*v)=789+66*center+6*(2^37*(11*v)) by ring,
    show 808+66*(center+2^37*v)=789+66*center+19+6*(2^37*(11*v)) by ring,
    show 509+42*(center+2^37*v)=509+42*center+6*(2^37*(7*v)) by ring,
    show 517+42*(center+2^37*v)=509+42*center+8+6*(2^37*(7*v)) by ring]
  exact ⟨phaseContact 40 37 11 _ 19 1 1 v (by decide) (by decide) (by decide)
      (Nat.succ_le_of_lt (by positivity)) (Nat.succ_le_of_lt (by positivity)) lo,
    phaseContact 35 37 7 _ 8 41 17 v (by decide) (by decide) (by decide)
      (boundedOffset _ _ (by decide) (by omega)) (boundedOffset _ _ (by decide) (by omega)) hi⟩

private theorem donorRow (t : ℕ) : donor t=244+576*(donor t/576) := by
  have phase (s : ℕ) : (2:ℕ)^(exponent s)%576=256 := by
    induction s with
    | zero => decide +kernel
    | succ s ih =>
      rw [show exponent (s+1)=exponent s+66 by dsimp [exponent]; omega,
        pow_add,Nat.mul_mod,ih]
      decide +kernel
  have eq : Nat.ModEq 576 (donor t+2316) (244+2316) := by
    change (donor t+2316)%576=(244+2316)%576
    rw [donor,Nat.sub_add_cancel (magnitude t).le,phase]
  have mod : donor t%576=244 := Nat.ModEq.add_right_cancel' 2316 eq
  have div := Nat.mod_add_div (donor t) 576
  rw [mod] at div
  exact div.symm

theorem purchases (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := center+2^37*v
    let C := donor t
    let B := parent t
    64*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let t := center+2^37*v
  have priceSize : 64*donor t<parent t := by
    unfold donor parent
    rw [callerShape t 0]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    rw [show 812+66*t=6+exponent t by dsimp [exponent]; omega,
      pow_add (2:ℕ) 6 (exponent t),Nat.mul_sub]
    have enough := magnitude t
    change 64*2^(exponent t)-64*2316<64*2^(exponent t)-12
    omega
  have small : donor t<parent t := by omega
  have pos : 0<donor t := Nat.sub_pos_of_lt (magnitude t)
  have unit : donor t%9=1 := by rw [donorRow]; omega
  have both := contacts v
  have origC : EvenCoverActualParent.W (donor t)=81000*donor t := by
    rw [donorRow]
    exact HeightThreeNormalForm.price _
  have origB : EvenCoverActualParent.W (parent t)=81000*parent t := by
    unfold parent
    rw [row t 0]
    exact HeightThreeNormalForm.price _
  have succC : ThreeHeightSixRank.W (donor t)=4617*donor t := by
    rw [donorRow]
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

#print axioms exits
#print axioms contacts
#print axioms purchases
end CollatzConjecture.PureOffset2316Relay
