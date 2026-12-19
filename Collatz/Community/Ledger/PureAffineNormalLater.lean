import Collatz.Community.Ledger.PureAffineNormalCoordinates
import Collatz.Community.Ledger.PureAffineNormalContactPackets

namespace CollatzConjecture.PureAffineNormalLater
open Function TriplingNineStackedThree PureRawInverseComposition
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases
open private rowPriceOne rowPriceSix from Collatz.Community.Ledger.PureRawInversePhase
open private callerShape from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private labelIterate from Collatz.Community.Ledger.PureRawInverseComposition

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

private theorem geometry (C X : ℕ) (div : 32∣X)
    (eq : 10460353203*C+194317513316=2147483648*X) :
    ∃ q : ℕ, C=11121023476+68719476736*q ∧ X=54170300128+334731302496*q := by
  obtain ⟨r,hr⟩ := div
  have d : 68719476736∣2147483648*X :=
    ⟨r, by rw [hr]; ring⟩
  have mismatch : Nat.ModEq 68719476736
      (10460353203*C+194317513316) (10460353203*11121023476+194317513316) := by
    change (10460353203*C+194317513316)%68719476736=
      (10460353203*11121023476+194317513316)%68719476736
    rw [eq,Nat.mod_eq_zero_of_dvd d]
  have phase := cancels (by decide +kernel : Nat.Coprime 68719476736 10460353203)
    (Nat.ModEq.add_right_cancel' 194317513316 mismatch)
  change C%68719476736=11121023476 at phase
  let q := C/68719476736
  have shape : C=11121023476+68719476736*q := by
    have h := Nat.mod_add_div C 68719476736
    rw [phase] at h
    exact h.symm
  refine ⟨q,shape,Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2147483648:ℕ)) ?_⟩
  calc
    2147483648*X = 10460353203*C+194317513316 := eq.symm
    _ = 2147483648*(54170300128+334731302496*q) := by rw [shape]; ring

private theorem quarter (q : ℕ) :
    4*(11121023476+68719476736*q)<54170300128+334731302496*q-12 := by omega

private theorem weakQuarter (C : ℕ) : C≤4*C := by omega

theorem purchases (v : ℕ) : ∃ C : ℕ,
    let t := 1770962586+10460353203*v
    let B := 2^(812+66*t)-12
    C%576=244 ∧ 4*C<B ∧
    shortcutStep^[36] (9*C-1)=shortcutStep^[5] B ∧
    shortcutStep^[35] C=shortcutStep^[4] (9*B-1) ∧
    ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨C,row,h⟩ := PureAffineNormalCoordinates.coordinates v
  let t := 1770962586+10460353203*v
  let X : ℕ := 2^(812+66*t)
  let B := X-12
  change 10460353203*C+194317513316=(2:ℕ)^(812+66*t+31) at h
  have eq : 10460353203*C+194317513316=2147483648*X := by
    rw [h,pow_add]
    unfold X
    exact Nat.mul_comm _ _
  have div : 32∣X := by
    change (2:ℕ)^5∣2^(812+66*t)
    exact Nat.pow_dvd_pow 2 ((show 5≤812 by decide).trans (Nat.le_add_right 812 (66*t)))
  obtain ⟨q,cShape,xShape⟩ := geometry C X div eq
  have lo : shortcutStep^[36] (9*C-1)=shortcutStep^[5] B := by
    rw [cShape,show B=X-12 from rfl,xShape]
    exact (PureAffineNormalContactPackets.contacts q).1
  have hi : shortcutStep^[35] C=shortcutStep^[4] (9*B-1) := by
    rw [cShape,show B=X-12 from rfl,xShape]
    exact (PureAffineNormalContactPackets.contacts q).2
  have size : 4*C<B := by
    rw [cShape,show B=X-12 from rfl,xShape]
    exact quarter q
  have smaller : C<B :=
    (weakQuarter C).trans_lt size
  have cpos : 0<C := by rw [cShape]; positivity
  have unit : C%9=1 := by
    have rem := Nat.mod_mod_of_dvd C (by decide : 9∣576)
    rw [row] at rem
    simpa using rem.symm
  have parentRow : B%576=244 := by
    have parent := MixedBundleHeight.row t 0
    rw [callerShape t 0] at parent
    simpa only [B,X,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using parent
  refine ⟨C,row,size,lo,hi,?_⟩
  intro P inv
  have lowP : P (9*C-1) ↔ P B := by
    rw [labelIterate inv 36 (9*C-1),labelIterate inv 5 B,lo]
  have highP : P C ↔ P (9*B-1) := by
    rw [labelIterate inv 35 C,labelIterate inv 4 (9*B-1),hi]
  constructor
  · intro below
    have price : EvenCoverActualParent.W C < EvenCoverActualParent.W B := by
      rw [rowPriceOne C row,rowPriceOne B parentRow]
      exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
    exact lowP.symm.trans ((below C cpos unit price).symm.trans highP)
  · intro below
    have price : ThreeHeightSixRank.W C < ThreeHeightSixRank.W B := by
      rw [rowPriceSix C row,rowPriceSix B parentRow]
      exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
    exact lowP.symm.trans ((below C cpos unit price).symm.trans highP)

#print axioms purchases
end CollatzConjecture.PureAffineNormalLater
