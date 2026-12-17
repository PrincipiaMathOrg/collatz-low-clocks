import Collatz.Community.Ledger.OriginalSharpTowerExitFork

/-! # The adjacent smaller crest is the only new entrance

On the odd cofactor class w = 3 modulo four, reaching the upper parent
at its second post-crest step with bounded excess is equivalent to reaching
the immediately smaller crest. The two intervening steps have exactly two
possible ordinary starting points.
-/
namespace CollatzConjecture.OriginalSharpTowerCompanion

open Function
open OriginalSinglePairReduction (upper)
open OriginalOddTowerObservationBlock (anchor head_line)
open OriginalSharpTowerObservationBlock (Placed)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalSharpTowerFirstExit (exitClock)
open OriginalSharpTowerExitFork (Reach)
open OriginalSharpTowerReference (Pulse mass)
open private head crest from Collatz.Community.Ledger.OriginalSharpTowerFirstExit
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 185000

abbrev height (m : ℕ) := 2*laps m+30
def lower (B : ℕ) := (anchor B+1)/2-1

theorem start {m B w : ℕ} (binary : B%128=106) (address : Normalized m B w) :
    lower B+1=2^(height m)*w ∧ 128*(2*(lower B+1))=729*B+166 ∧ B<lower B := by
  have prep:=head binary address
  have line:=head_line binary
  have split : anchor B+1=2*(2^(height m)*w) := by
    rw [prep,show 2*laps m+31=height m+1 by rfl,pow_succ];ring
  have pos : 0<2^(height m)*w := by omega
  have s : lower B+1=2^(height m)*w := by dsimp only [lower];omega
  exact ⟨s,by rw [s,←split];exact line,by omega⟩

/-- Physical size of every prefix of the shorter odd run. -/
theorem line {m B w i : ℕ} (binary : B%128=106) (address : Normalized m B w) (room : i≤height m) :
    2^(8+i)*(T^[i] (lower B)+1)=3^i*(729*B+166) := by
  obtain ⟨s,raw,_⟩:=start binary address
  have div : 2^i∣lower B+1 := s ▸ (pow_dvd_pow 2 room).mul_right w
  obtain ⟨v,vp,form,top⟩:=OriginalOddTowerContactWindow.tower div
  have f : lower B+1=2^i*v := by rw [form,Nat.sub_add_cancel (Nat.mul_pos (by positivity) vp)]
  rw [top,Nat.sub_add_cancel (Nat.mul_pos (by positivity) vp),←raw,f,pow_add];ring

/-- The lower companion uses one more binary digit in its dyadic numerator. -/
theorem near {B H i X N r : ℕ} (pulse : Pulse H B) (trace : 2^(8+i)*(X+1)=3^i*(729*B+166))
    (depth : N≤H+6+i) (ref : 2^(90+i)*(r+1) ≡ 3^i*mass [MOD 3^N]) : X ≡ r [MOD 3^N] := by
  have pre:=(pulse.mul_left' 729).add_right (1341647*2^69)
  rw [show 729*(2^69*(8192*B+25))+1341647*2^69=2^82*(729*B+166) by ring,
    show 729*3^H=3^(H+6) by rw [pow_add];ring] at pre
  have mul:=pre.mul_left' (3^i)
  have eqn : 2^(90+i)*(X+1)=3^i*(2^82*(729*B+166)) := by
    rw [show 90+i=82+(8+i) by omega,pow_add 2 82,Nat.mul_assoc,trace];ring
  rw [show 3^i*3^(H+6)=3^(H+6+i) by rw [pow_add (3:ℕ) (H+6),Nat.mul_comm],←eqn] at mul
  apply Nat.ModEq.add_right_cancel' 1
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow ..)
    ((mul.of_dvd (pow_dvd_pow 3 depth)).trans ref.symm)

structure Fork (m B t : ℕ) : Prop where
  lower_top : T^[height m] (lower B)=12*t+2
  upper_top : T^[height m+8] (upper B)=36*t+8
  common : T^[exitClock m] (upper B)=9*t+2
  small : B<12*t+2

theorem fork {m B w : ℕ} (binary : B%128=106) (address : Normalized m B w) (phase : w%4=3) :
    ∃ t,Fork m B t := by
  have wp : 0<w := by omega
  let a:=3^(height m)*w
  have four : a%4=3 := by
    have even : height m=2*(laps m+15) := by dsimp only [height];ring
    have unit : 3^(height m) ≡ 1 [MOD 4] := by
      rw [even,pow_mul];simpa only [one_pow] using (by decide : 3^2 ≡ 1 [MOD 4]).pow (laps m+15)
    have res : 3^(height m)*w ≡ 3 [MOD 4] := by
      simpa only [one_mul] using unit.mul (show w ≡ 3 [MOD 4] from phase)
    exact res
  have mult : 3∣a := (dvd_pow_self 3 (show height m≠0 by dsimp only [height];omega)).mul_right w
  let t:=a/12
  have value : a=12*t+3 := by dsimp only [t];omega
  obtain ⟨s,_,base⟩:=start binary address
  have lo : T^[height m] (lower B)=12*t+2 := by
    rw [show lower B=2^(height m)*w-1 by omega,signedFive_adaptive_odd_run _ w wp]
    change a-1=_;omega
  have g:=head binary address
  have high : T^[height m+8] (upper B)=36*t+8 := by
    rw [show height m+8=(height m+1)+7 by omega,iterate_add_apply]
    change T^[height m+1] (anchor B)=_
    have gate : anchor B=2^(height m+1)*w-1 := by
      change anchor B+1=2^(height m+1)*w at g
      omega
    rw [gate,signedFive_adaptive_odd_run _ w wp,pow_succ' 3,Nat.mul_assoc]
    change 3*a-1=_;omega
  have rate:=Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide : 2≤3) (height m))
  change 2^(height m)*w≤a at rate
  refine ⟨t,lo,high,?_,by omega⟩
  rw [show exitClock m=2+(height m+8) by dsimp only [exitClock,height];omega,iterate_add_apply]
  exact (OriginalSharpTowerExitFork.two_preimages t _).mpr (.inr high)

theorem at_exit_iff {m B w F lag : ℕ} (p : Placed m B) (address : Normalized m B w)
    (phase : w%4=3) (fee : 155670≤F) (room : lag+2≤10*m) :
    Reach (B/F) (exitClock m+lag) (T^[exitClock m] (upper B)) ↔
      Reach (B/F) (height m+8+lag) (T^[height m] (lower B)) := by
  obtain ⟨t,f⟩:=fork p.physical.binary address phase
  have cash : B/F*155670≤B := (Nat.mul_le_mul_left (B/F) fee).trans (Nat.div_mul_le_self B F)
  have low:=f.small
  rw [f.common,f.lower_top,show exitClock m+lag=(height m+8+lag)+2 by dsimp only [exitClock,height];omega,
    OriginalSharpTowerExitFork.reach_iff (by omega : B/F<6*t+1)]
  apply or_iff_left_of_imp
  rintro ⟨y,yp,j,time,paid,hit⟩
  have price : 155670*y≤B := by have cost:=Nat.mul_le_mul_right 155670 paid;omega
  have seen:=hit.trans f.upper_top.symm
  have impossible:=crest p address yp price (by dsimp only [height] at time;omega) seen
  exact impossible.elim

#print axioms fork
#print axioms at_exit_iff
end CollatzConjecture.OriginalSharpTowerCompanion
