import Collatz.Community.Ledger.OriginalSharpTowerHigherCut

/-! # The other cofactor phase at the second post-crest clock

When w = 1 modulo four the original crest is the smaller of the two
possible predecessors of the fork. The larger adjacent crest also has
the growing incoming-clock bound. It follows that the original arm
still has this bound at the second step after the odd run.
-/
namespace CollatzConjecture.OriginalSharpTowerOtherPhase

open Function
open OriginalSinglePairReduction (upper)
open OriginalSharpTowerCompanion (height)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerObservationBlock (Placed)
open OriginalSharpTowerFirstExit (exitClock)
open OriginalOddTowerObservationBlock (anchor depth head_line)
open OriginalSharpTowerHigherCut (higher)
open OriginalSharpTowerCofactorChoice (Normalized)
open private head crest old from Collatz.Community.Ledger.OriginalSharpTowerFirstExit
open private prev from Collatz.Community.Ledger.OriginalSharpTowerExitFork
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 180000

structure Fork (m B t : ℕ) : Prop where
  parent : T^[height m+8] (upper B)=12*t+2
  other : T^[height m+2] (higher B)=36*t+8
  first : T^[(height m+8)+1] (upper B)=6*t+1
  second : T^[exitClock m] (upper B)=9*t+2
  small : B<12*t+2

theorem fork {m B w : ℕ} (binary : B%128=106) (addr : Normalized m B w) (phase : w%4=1) :
    ∃ t,Fork m B t := by
  let a:=3^(height m+1)*w
  have pos : 0<w := by omega
  have even : height m=2*(laps m+15) := by dsimp only [height];ring
  have unit : 3^(height m) ≡ 1 [MOD 4] := by
    rw [even,pow_mul];simpa only [one_pow] using (by decide : 3^2 ≡ 1 [MOD 4]).pow (laps m+15)
  have four : a%4=3 := by
    have e : 3*(3^(height m)*w) ≡ 3 [MOD 4] := by
      simpa only [one_mul,mul_one] using (unit.mul (show w ≡ 1 [MOD 4] from phase)).mul_left 3
    change (3^(height m+1)*w)%4=3
    rw [pow_succ',Nat.mul_assoc];exact e
  have three : 3∣a := (dvd_pow_self 3 (Nat.succ_ne_zero _)).mul_right w
  let t:=a/12
  have value : a=12*t+3 := by dsimp only [t];omega
  have parentStart:=head binary addr
  change anchor B+1=2^(height m+1)*w at parentStart
  have parent : T^[height m+8] (upper B)=12*t+2 := by
    rw [show height m+8=(height m+1)+7 by omega,iterate_add_apply]
    change T^[height m+1] (anchor B)=_
    rw [show anchor B=2^(height m+1)*w-1 by omega,signedFive_adaptive_odd_run _ w pos]
    change a-1=_;omega
  have otherStart:=(OriginalSharpTowerHigherCut.start binary addr).1
  have other : T^[height m+2] (higher B)=36*t+8 := by
    rw [show higher B=2^(height m+2)*w-1 by omega,signedFive_adaptive_odd_run _ w pos,
      show height m+2=(height m+1)+1 by omega,pow_succ' 3,Nat.mul_assoc]
    change 3*a-1=_;omega
  have small : B<12*t+2 := by
    have size:=head_line binary
    have rat:=Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide : 2≤3) (height m+1))
    change 2^(height m+1)*w≤a at rat
    omega
  refine ⟨t,parent,other,?_,?_,small⟩
  · rw [iterate_succ_apply',parent]
    exact (prev ..).mpr (.inl (by omega))
  · rw [show exitClock m=2+(height m+8) by dsimp only [height,exitClock];omega,iterate_add_apply]
    exact (OriginalSharpTowerExitFork.two_preimages t _).mpr (.inl parent)

private theorem back {t y j : ℕ} (small : y<6*t+1) (hit : T^[j] y=9*t+2) :
    ∃ i,j=2+i ∧ (T^[i] y=12*t+2 ∨ T^[i] y=36*t+8) := by
  have enough : 2≤j := by
    by_contra! early
    interval_cases j
    · rw [iterate_zero_apply] at hit;omega
    · rw [iterate_one] at hit;have start:=(prev ..).mp hit;omega
  obtain ⟨i,clock⟩:=Nat.exists_eq_add_of_le enough
  rw [clock,iterate_add_apply] at hit
  exact ⟨i,clock,(OriginalSharpTowerExitFork.two_preimages t _).mp hit⟩

/-- Every affordable path through and including the second post-crest step
has an excess that grows with the block scale on this phase. -/
theorem through_exit {m B w y j s : ℕ} (p : Placed m B) (addr : Normalized m B w)
    (phase : w%4=1) (yp : 0<y) (fee : 155670*y≤B) (scope : s≤exitClock m)
    (hit : T^[j] y=T^[s] (upper B)) : s+10*m≤j+1 := by
  by_contra! fast
  by_cases early : s≤depth m+7
  · exact old p early yp fee (by omega) hit
  obtain ⟨t,f⟩:=fork p.physical.binary addr phase
  have small : y<6*t+1 := by have a:=f.small;omega
  have rest : s=height m+8 ∨ s=(height m+8)+1 ∨ s=exitClock m := by
    dsimp only [height,laps,exitClock,depth] at scope early ⊢;omega
  rcases rest with rfl|rfl|rfl
  · exact crest p addr yp fee (by dsimp only [height] at fast;omega) hit
  · rw [f.first] at hit
    cases j with
    | zero => rw [iterate_zero_apply] at hit;omega
    | succ j =>
      rw [iterate_succ_apply'] at hit
      have alts:=(prev ..).mp hit
      have low : T^[j] y=12*t+2 := by omega
      exact crest p addr yp fee (by dsimp only [height] at fast;omega) (low.trans f.parent.symm)
  · obtain ⟨i,clock,low|high⟩:=back small (hit.trans f.second)
    · exact crest p addr yp fee (by dsimp only [exitClock] at fast;omega) (low.trans f.parent.symm)
    · have cost:=OriginalSharpTowerHigherCut.cost p addr yp fee (high.trans f.other.symm)
      have allowed:=shortcutOddCount_le i y
      dsimp only [exitClock,height] at fast cost
      omega

#print axioms fork
#print axioms through_exit
end CollatzConjecture.OriginalSharpTowerOtherPhase
