import Collatz.Community.Ledger.PureDyadicSafeOddScaledTransfer
import Collatz.Community.Ledger.PureDyadicSafeOddFactorPower
import Collatz.Community.Ledger.PureDyadicGapTwelveContact

namespace CollatzConjecture.PureDyadicSafeOddGapTwelve
open Function TriplingNineStackedThree PureDyadicShiftedDonor
open private callerShape from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private modularPower advance from Collatz.Community.Ledger.PureDyadicSafeOddFactorPower

set_option maxHeartbeats 5000000
set_option maxRecDepth 25000

def first : ℕ := 747595357909281428627769407697
def period : ℕ := 14274761013892210159357205151744
private def ternary : ℕ := 4394136896945351653953
private def offset : ℕ := PureRawOddCenteredBlocks.intercept 1245 39

private theorem phase (w : ℕ) :
    Nat.ModEq (9*3^47) ((2:ℕ)^(854+66*(ternary+3^47*w))) (offset+3^47+12*2^54) :=
  advance 854 47 ternary (offset+3^47+12*2^54) w (modularPower _ _ _ (by decide +kernel))

private theorem clockValue (t : ℕ) : clock t=812+66*t := by
  unfold clock MixedBundleTrajectory.a MixedBundleHeight.grade
  omega

theorem atPhase (v : ℕ) :
    let t := first+period*v
    let a := 812+66*t
    let B := source t 0
    ∃ C : ℕ, 0<C ∧ C%288=91 ∧ Zero81RankPurchases.Safe C ∧ (2:ℕ)^32*C<B ∧
      shortcutStep^[a+73] (9*C-1)=shortcutStep^[a+31] B ∧
      shortcutStep^[a+74] C=shortcutStep^[a+32] (9*B-1) ∧
      ∀ {P : ℕ→Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let t := first+period*v
  let a := 812+66*t
  let B := source t 0
  let z := 1392504866997304239548+3^47*v
  let s := 168179920+2^29*z
  let D := source s shift54.i
  have dyadic : 168179921+2^29*z=t := by dsimp [t,first,period,z]; ring
  have adjacent : s+1=t := by dsimp [s]; omega
  have ternaryGrade : ternary+3^47*(28116912+2^29*v)=t := by
    dsimp [ternary,t,first,period]; ring
  have dShape : D=2^(800+66*t)-12 := calc
    D = 2^(812+66*s)*(1+9*shift54.i)-12 := callerShape s shift54.i
    _ = 2^(812+66*s)*2^54-12 := by rw [show 1+9*shift54.i=(2:ℕ)^54 by decide +kernel]
    _ = 2^(800+66*t)-12 := by
      have exponents : (812+66*s)+54=800+66*t := by omega
      rw [←pow_add (2:ℕ) (812+66*s) 54,exponents]
  have enough : (12:ℕ)≤2^(800+66*t) :=
    (show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have dPower : D+12=(2:ℕ)^(800+66*t) := by rw [dShape,Nat.sub_add_cancel enough]
  have affine : (2:ℕ)^(854+66*t)=2^54*D+12*2^54 := calc
    _ = 2^54*(D+12) := by
      rw [dPower,←pow_add (2:ℕ) 54 (800+66*t)]
      rw [show 54+(800+66*t)=854+66*t by omega]
    _ = _ := by ring
  have power := phase (28116912+2^29*v)
  rw [ternaryGrade,affine] at power
  have blockPhase := Nat.ModEq.add_right_cancel' (12*2^54) power
  have lowerD : (2:ℕ)^128-12≤D := by
    rw [dShape]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) _
  have fit : offset+3^47≤(2:ℕ)^54*D :=
    (show offset+3^47≤(2:ℕ)^54*(2^128-12) from by decide +kernel).trans
      (Nat.mul_le_mul_left _ lowerD)
  have parentShape : B=(2:ℕ)^(a)-12 := by
    change MixedBundleHeight.parent t 0=2^(812+66*t)-12
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] using callerShape t 0
  have donorShape : D=(2:ℕ)^(800+66*t)-12 := dShape
  have four_le : 4≤a :=
    (show 4≤812 by decide).trans (Nat.le_add_right 812 (66*t))
  have parentEnough : (12:ℕ)<2^a :=
    (show (12:ℕ)<2^4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) four_le)
  have small : (2:ℕ)^12*D<B := by
    rw [donorShape,parentShape,Nat.mul_sub,←pow_add (2:ℕ) 12 (800+66*t)]
    rw [show 12+(800+66*t)=a by dsimp [a]; omega]
    omega
  have contact := PureDyadicGapTwelveContact.atPhase z
  change shortcutStep^[31+(54+clock s)] D=shortcutStep^[31+clock (168179921+2^29*z)] (source (168179921+2^29*z) 0) ∧
    shortcutStep^[32+(54+clock s)] (9*D-1)=shortcutStep^[32+clock (168179921+2^29*z)] (9*source (168179921+2^29*z) 0-1) at contact
  rw [dyadic,clockValue s,clockValue t] at contact
  rw [show 31+(54+(812+66*s))=a+19 by dsimp [a]; omega,
      show 32+(54+(812+66*s))=a+20 by dsimp [a]; omega,
      show 31+(812+66*t)=a+31 by dsimp [a]; omega,
      show 32+(812+66*t)=a+32 by dsimp [a]; omega] at contact
  obtain ⟨C,pos,row,safe,payment,lower,upper,ranks⟩ :=
    PureDyadicSafeOddScaledTransfer.purchases B D 1245 39 (2^32) (2^12)
      (a+31) (a+32) (a+19) (a+20)
      (MixedBundleHeight.row t 0) (by decide) small contact.1 contact.2
      (Or.inl rfl) (by decide) (by decide +kernel) fit blockPhase
  refine ⟨C,pos,row,safe,payment,?_,?_,ranks⟩
  · change shortcutStep^[a+73] (9*C-1)=shortcutStep^[a+31] B
    rw [show a+73=(a+19)+(15+39) by omega]
    exact lower
  · change shortcutStep^[a+74] C=shortcutStep^[a+32] (9*B-1)
    rw [show a+74=(a+20)+(15+39) by omega]
    exact upper

#print axioms atPhase
end CollatzConjecture.PureDyadicSafeOddGapTwelve
