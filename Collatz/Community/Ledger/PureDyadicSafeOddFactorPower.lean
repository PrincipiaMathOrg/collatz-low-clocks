import Collatz.Community.Ledger.PureDyadicSafeOddTransfer
import Collatz.Community.Ledger.PureDyadicMissingGrade35

namespace CollatzConjecture.PureDyadicSafeOddFactorPower
open Function TriplingNineStackedThree PureFixedOffsetRelay
open PureDyadicMissingGrade35 (gapSix gapSixValid)

set_option maxRecDepth 20000
set_option maxHeartbeats 14000000

private def baseGrade : ℕ := 651588795416299236729881349573907126157428
private def period : ℕ := 883855576907719500313273153099222436806656
private def phaseGrade : ℕ := 304794369298964554214250931
private def gain : ℕ := 3^57
private def offset : ℕ := PureRawOddCenteredBlocks.intercept 1245 49

private theorem modularPower (n m target : ℕ) (h : Nat.powMod 2 n m=target%m) :
    Nat.ModEq m ((2:ℕ)^n) target := by
  simpa only [Nat.ModEq,Nat.powMod_def] using h

private theorem advance (base e seed target w : ℕ)
    (h : Nat.ModEq (9*3^e) ((2:ℕ)^(base+66*seed)) target) :
    Nat.ModEq (9*3^e) ((2:ℕ)^(base+66*(seed+3^e*w))) target := by
  have lift := ((PureTernaryGradePhase.stride e).pow w).mul_left ((2:ℕ)^(base+66*seed))
  rw [one_pow,mul_one] at lift
  rw [show base+66*(seed+3^e*w)=(base+66*seed)+(66*3^e)*w by ring,
    pow_add,pow_mul (2:ℕ) (66*3^e) w]
  exact lift.trans h

private theorem powerPhase (w : ℕ) :
    Nat.ModEq (9*gain) ((2:ℕ)^(870+66*(phaseGrade+gain*w))) (offset+gain+12*2^64) := by
  have numeric : Nat.powMod 2 (870+66*phaseGrade) (9*gain)=
      (offset+gain+12*2^64)%(9*gain) := by decide +kernel
  exact advance 870 57 phaseGrade (offset+gain+12*2^64) w (modularPower _ _ _ numeric)

/-- The exponent-57 phase for a Safe odd helper below the parent divided by 2^32. -/
theorem atClass116 (v : ℕ) {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let t := baseGrade+period*v
    let B := parent t
    ∃ C : ℕ, 0<C ∧ C%288=91 ∧ Zero81RankPurchases.Safe C ∧ (2:ℕ)^32*C<B ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let t := baseGrade+period*v
  let B := parent t
  let D := gapSix.donor t
  have oddGrade : phaseGrade+gain*(415013370524619+562949953421312*v)=t := by
    dsimp [phaseGrade,gain,baseGrade,period,t]; ring
  have evenGrade : 527221022523508+2^49*(1157454213214313719379833410+gain*v)=t := by
    dsimp [gain,baseGrade,period,t]; ring
  have dPower : D+12=(2:ℕ)^(806+66*t) := by
    change (2:ℕ)^(806+66*t)-12+12=2^(806+66*t)
    exact Nat.sub_add_cancel
      ((show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have affinePower : (2:ℕ)^(870+66*t)=2^64*D+12*2^64 := calc
    _ = 2^64*(D+12) := by rw [dPower,←pow_add]; congr 1; omega
    _ = _ := by ring
  have power := powerPhase (415013370524619+562949953421312*v)
  rw [oddGrade,affinePower] at power
  have phase := Nat.ModEq.add_right_cancel' (12*2^64) power
  have dBound : (2:ℕ)^128-12≤D := by
    change (2:ℕ)^128-12≤2^(806+66*t)-12
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) _
  have fit : offset+gain≤(2:ℕ)^64*D :=
    (show offset+gain≤(2:ℕ)^64*(2^128-12) from by decide +kernel).trans
      (Nat.mul_le_mul_left _ dBound)
  have even := contacts gapSixValid 527221022523508 52 52 49
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (1157454213214313719379833410+gain*v)
  have smallD := (purchases gapSixValid 527221022523508 52 52 49
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (1157454213214313719379833410+gain*v) inv).1
  dsimp only at even smallD
  rw [evenGrade] at even smallD
  obtain ⟨C,cpos,crow,safe,size,_,_,paid⟩ := PureDyadicSafeOddTransfer.purchases B D 1245 49 (2^32)
    (52+PureDyadicShiftedDonor.clock t) (52+PureDyadicShiftedDonor.clock t)
    (52+gapSix.exponent t) (52+gapSix.exponent t)
    (MixedBundleHeight.row t 0) smallD even.1 even.2 (Or.inl rfl)
    (by decide) (by decide +kernel) fit phase
  exact ⟨C,cpos,crow,safe,size,paid inv⟩

#print axioms atClass116
end CollatzConjecture.PureDyadicSafeOddFactorPower
