import Collatz.Community.Ledger.PureRawIntermediateModes
import Collatz.Community.Ledger.PureRawInverseComposition
import Collatz.Community.Ledger.MixedGradeUpperReceipt

namespace CollatzConjecture.PureRawCrossedAffineBlock
open Function PureRawInverseComposition
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases
open private exists_mul_mod_two_pow from Collatz.Community.Ledger.MixedGradeUpperReceipt

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

/-- The affine physical law produces a reusable inverse block, including the
canonical input residue and both shortcut slopes. -/
theorem realize (m e J : ℕ) (clockBound : 6 ≤ m) (offsetPos : 0 < J)
    (dyadic : 64∣J+244*3^e)
    (contact : ∀ x z, (2:ℕ)^m*z=3^e*x+J →
      shortcutStep^[m] x=9*z-1 ∧ shortcutStep^[m] (9*x-1)=z) :
    ∃ b : Block, b.clock=m ∧ b.weightPower=e ∧ b.intercept=J ∧ b.crossed=true ∧
      b.residue%64=52 ∧ Valid b := by
  let M : ℕ := 2^m
  let G : ℕ := 3^e
  have odd : G%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  obtain ⟨r,small,phase⟩ := exists_mul_mod_two_pow odd m (M-J%M)
  have below : J%M ≤ M := (Nat.mod_lt _ (Nat.two_pow_pos m)).le
  have modZero : (G*r+J)%M=0 := calc
    _ = ((M-J%M)+(J%M))%M := by
      rw [Nat.add_mod,phase]
      conv_rhs => rw [Nat.add_mod]
      rw [Nat.mod_mod]
    _ = 0 := by rw [Nat.sub_add_cancel below,Nat.mod_self]
  have divisor : (64:ℕ)∣M := Nat.pow_dvd_pow 2 clockBound
  have inputPhase : Nat.ModEq 64 (G*r+J) (G*244+J) := by
    change (G*r+J)%64=(G*244+J)%64
    have a : 64∣G*r+J := divisor.trans (Nat.dvd_of_mod_eq_zero modZero)
    have b : 64∣G*244+J := by simpa only [G,Nat.add_comm,Nat.mul_comm] using dyadic
    rw [Nat.mod_eq_zero_of_dvd a,Nat.mod_eq_zero_of_dvd b]
  have cop : Nat.Coprime 64 G := ((by decide : Nat.Coprime 64 3).pow_right e)
  have reduced := cancels cop (Nat.ModEq.add_right_cancel' J inputPhase)
  have residue : r%64=52 := by simpa only [Nat.ModEq] using reduced
  have rPos : 0<r := by omega
  let b : Block := ⟨m,e,r,J,true⟩
  let z := b.base
  have baseEq : M*z=G*r+J := by
    unfold z Block.base
    change M*((G*r+J)/M)=G*r+J
    have h := Nat.mod_add_div (G*r+J) M
    simpa only [modZero,Nat.zero_add] using h
  have zPos : 0<z := by
    by_contra hz
    have zero : z=0 := by omega
    rw [zero,mul_zero] at baseEq
    omega
  have nextEq : M*(z+G)=G*(r+M)+J := by
    calc
      _ = M*z+M*G := by ring
      _ = _ := by rw [baseEq]; ring
  obtain ⟨lo,hi⟩ := contact r z baseEq
  obtain ⟨loNext,hiNext⟩ := contact (r+M) (z+G) nextEq
  have loLift := shortcutIterate_add_pow m r 1
  change shortcutStep^[m] (r+M*1)=_ at loLift
  rw [mul_one,mul_one,lo,loNext] at loLift
  have sl : shortcutSlope m r=9*G := by omega
  have shape : 9*(r+M)-1=(9*r-1)+M*9 := by
    rw [show 9*(r+M)=9*r+M*9 by ring]
    omega
  have hiLift := shortcutIterate_add_pow m (9*r-1) 9
  change shortcutStep^[m] ((9*r-1)+M*9)=_ at hiLift
  rw [←shape,hi,hiNext] at hiLift
  have sh : 9*shortcutSlope m (9*r-1)=G := by omega
  refine ⟨b,rfl,rfl,rfl,rfl,residue,small,rPos,zPos,baseEq,?_,?_,?_,?_⟩
  · exact lo
  · exact hi
  · exact sl
  · exact sh

/-- Each of the five intermediate residue modes is a genuine affine inverse
block for every common odd-run length. -/
theorem modeBlock (i : Fin 5) (k : ℕ) :
    ∃ b : Block, b.clock=PureRawIntermediateModes.clock i k ∧
      b.weightPower=PureRawIntermediateModes.weightPower i k ∧
      b.intercept=PureRawIntermediateModes.intercept i k ∧ b.crossed=true ∧
      b.residue%64=52 ∧ Valid b := by
  have m : 6 ≤ PureRawIntermediateModes.clock i k := by
    unfold PureRawIntermediateModes.clock
    omega
  have j : 0<PureRawIntermediateModes.intercept i k := by
    unfold PureRawIntermediateModes.intercept
    positivity
  exact realize _ _ _ m j (PureRawIntermediateModes.interceptDyadic i k)
    (PureRawIntermediateModes.contacts i k)

#print axioms realize
#print axioms modeBlock

end CollatzConjecture.PureRawCrossedAffineBlock
