import Collatz.Community.Ledger.PureRawInverseExplicitPhase
import Collatz.Community.Ledger.PureRawOddCenteredRealize
import Collatz.Community.Ledger.PureDyadicMissingGrade35

namespace CollatzConjecture.PureDyadicSafeOddBridge
open Function TriplingNineStackedThree PureRawInverseComposition PureFixedOffsetRelay
open PureDyadicMissingGrade35 (gapSix gapSixValid)
open private labelIterate from Collatz.Community.Ledger.PureRawInverseComposition
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases
open private rowPriceOne rowPriceSix from Collatz.Community.Ledger.PureRawInversePhase

set_option exponentiation.threshold 10000
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

-- The reflecting coordinate is C−423, so its normal row is 244.
private def coefficients : List Block := [⟨20,19,0,494424741892,false⟩]

private theorem modularPower (n m target : ℕ) (h : Nat.powMod 2 n m=target%m) :
    Nat.ModEq m ((2:ℕ)^n) target := by
  simpa only [Nat.ModEq,Nat.powMod_def] using h

private theorem coordinate (v : ℕ) : ∃ Y : ℕ, Y%576=244 ∧
    1162261467*Y+494437324804=(2:ℕ)^(812+66*(362386150+1162261467*v)+20) := by
  have numeric : Nat.powMod 2 (812+totalClock coefficients+66*362386150) (9*scale coefficients)=
      (deficit coefficients+244*scale coefficients)%(9*scale coefficients) := by decide +kernel
  have h := PureRawInverseExplicitPhase.wordsOnPhase coefficients 362386150
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (modularPower _ _ _ numeric) (by decide +kernel) v
  simpa only [show scale coefficients=1162261467 by decide,
    show deficit coefficients=494437324804 by decide,
    show totalClock coefficients=20 by decide] using h

private theorem affine (Y D : ℕ)
    (h : 1162261467*Y+494437324804=67108864*(D+12)) :
    67108864*D=1162261467*(Y+423)+1995417895 := by omega

private theorem strictShrink (C D : ℕ)
    (h : 67108864*D=1162261467*C+1995417895) : 1108*C<64*D := by omega

private theorem dyadicRow (C D : ℕ)
    (h : 67108864*D=1162261467*C+1995417895) : C%1024=91 := by
  have phase : Nat.ModEq 1024 (1162261467*C+1995417895) (1162261467*91+1995417895) := by
    change (1162261467*C+1995417895)%1024=(1162261467*91+1995417895)%1024
    rw [←h,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 1024∣67108864) D)]
  have row := cancels (by decide : Nat.Coprime 1024 1162261467)
    (Nat.ModEq.add_right_cancel' 1995417895 phase)
  exact row

theorem atClass116 (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := 316293758930908107505780+654295038711035754184704*v
    let B := parent t
    ∃ C : ℕ, 0<C ∧ C%288=91 ∧ Zero81RankPurchases.Safe C ∧ 1108*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let t := 316293758930908107505780+654295038711035754184704*v
  let B := parent t
  let D := gapSix.donor t
  have oddGrade : 362386150+1162261467*(272136492442890+562949953421312*v)=t := by
    dsimp [t]; ring
  have evenGrade : 527221022523508+2^49*(561850581+1162261467*v)=t := by
    dsimp [t]; ring
  obtain ⟨Y,yRow,h⟩ := coordinate (272136492442890+562949953421312*v)
  rw [oddGrade] at h
  let C := Y+423
  have dPower : D+12=(2:ℕ)^(806+66*t) := by
    change (2:ℕ)^(806+66*t)-12+12=2^(806+66*t)
    exact Nat.sub_add_cancel
      ((show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hAffine : 67108864*D=1162261467*C+1995417895 := by
    apply affine
    rw [h,dPower,show 812+66*t+20=(806+66*t)+26 by omega,pow_add]
    exact Nat.mul_comm _ _
  have cpos : 0<C := by unfold C; positivity
  have cSafe : Zero81RankPurchases.Safe C :=
    PureRawOddCenteredRealize.safeOfResidue (Or.inl (dyadicRow C D hAffine))
  have ySmall : Y%288=244 := by
    have z := Nat.mod_mod_of_dvd Y (by decide : 288∣576)
    rw [yRow] at z
    exact z.symm
  have cRow : C%288=91 := by
    unfold C
    rw [Nat.add_mod,ySmall]
  have unit : C%9=1 := by
    have z := Nat.mod_mod_of_dvd C (by decide : 9∣288)
    rw [cRow] at z
    exact z.symm
  have odd := PureRawOddCenteredBlocks.contacts 1245 11 C D (Or.inl rfl) hAffine
  have even := contacts gapSixValid 527221022523508 52 52 49
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (561850581+1162261467*v)
  have smallD := (purchases gapSixValid 527221022523508 52 52 49
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (561850581+1162261467*v) inv).1
  dsimp only at even smallD
  rw [evenGrade] at even smallD
  have size : 1108*C<B := (strictShrink C D hAffine).trans smallD
  have smaller : C<B := (show C≤1108*C from by omega).trans_lt size
  have brow : B%576=244 := MixedBundleHeight.row t 0
  have pd : P D ↔ P B := by
    have h := even.1
    change shortcutStep^[52+gapSix.exponent t] D =
      shortcutStep^[52+PureDyadicShiftedDonor.clock t] B at h
    rw [labelIterate inv (52+gapSix.exponent t) D,
      labelIterate inv (52+PureDyadicShiftedDonor.clock t) B,h]
  have pu : P (9*D-1) ↔ P (9*B-1) := by
    have h := even.2
    change shortcutStep^[52+gapSix.exponent t] (9*D-1) =
      shortcutStep^[52+PureDyadicShiftedDonor.clock t] (9*B-1) at h
    rw [labelIterate inv (52+gapSix.exponent t) (9*D-1),
      labelIterate inv (52+PureDyadicShiftedDonor.clock t) (9*B-1),h]
  have lo : P (9*C-1) ↔ P B :=
    ((labelIterate inv 26 (9*C-1)).trans (by rw [odd.2])).trans pd
  have hi : P C ↔ P (9*B-1) :=
    ((labelIterate inv 26 C).trans (by rw [odd.1])).trans pu
  obtain ⟨w1,w6⟩ := PureEvenRow303Price.bothFees C cRow cSafe
  refine ⟨C,cpos,cRow,cSafe,size,?_,?_⟩
  · intro below
    have fee : EvenCoverActualParent.W C < EvenCoverActualParent.W B := by
      rw [w1,rowPriceOne B brow]
      exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
    exact lo.symm.trans ((below C cpos unit fee).symm.trans hi)
  · intro below
    have fee : ThreeHeightSixRank.W C < ThreeHeightSixRank.W B := by
      rw [w6,rowPriceSix B brow]
      calc
        81*C ≤ 4617*C := Nat.mul_le_mul_right _ (by decide)
        _ < 4617*B := Nat.mul_lt_mul_of_pos_left smaller (by decide)
    exact lo.symm.trans ((below C cpos unit fee).symm.trans hi)

#print axioms atClass116
end CollatzConjecture.PureDyadicSafeOddBridge
