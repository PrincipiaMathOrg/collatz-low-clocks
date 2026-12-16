import Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
import Collatz.Ledger.ShortcutForkFirstContact

/-! # A two-callback bridge independent of the original binary grade

The lower scalar donor satisfies 3^144 v = 2^27 Y + 1. The second
callback is 2^132·3^12 v − 71. Its upper arm reaches the scalar donor's
upper residual, and its lower arm meets the original terminal's upper
arm precisely on the physical binary class Y ≡ 7 mod 8. Both callback
labels pay the full tariff below Y.
-/
namespace CollatzConjecture.OriginalTwoDonorUniformBridge

open Function
open OriginalSinglePairReduction (upper Invariant)
open OriginalParentReturnWords (Meet)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalPositiveCenterTwoBlock (Return)
open OriginalPositiveCenterTwoDonors (Donors)
open OriginalSignedWallIterationTariff (tariff)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private line positive_upper from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
open private of_meet component from Collatz.Community.Ledger.OriginalSinglePairReduction
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
local notation "T" => shortcutStep
set_option exponentiation.threshold 1024
set_option Elab.async false

def callback (v : ℕ) := 2^132*(3^12*v)-71

private def vBase (r : Fin 8) := 124370625 + 2^27*r.val
private def yBase (r : Fin 8) :=
  470293107087371450076000948946361351527000528724816497034630810789608 + 3^144*r.val

private def Checked (r : Fin 8) : Prop :=
  0<vBase r ∧ vBase r<2^30 ∧ 0<yBase r ∧ yBase r%8=r.val ∧
  3^144*vBase r=2^27*yBase r+1 ∧ 71≤2^132*(3^12*vBase r) ∧
  (r.val=7 → T^[162] (callback (vBase r))=T^[3] (upper (yBase r)) ∧
    shortcutSlope 162 (callback (vBase r))*3^12=shortcutSlope 3 (upper (yBase r))*(9*3^144)) ∧
  (r.val≠7 → T^[3] (upper (yBase r))<T^[162] (callback (vBase r)) ∧
    shortcutSlope 3 (upper (yBase r))*(9*3^144)<shortcutSlope 162 (callback (vBase r))*3^12)

private instance (r : Fin 8) : Decidable (Checked r) := by unfold Checked;infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3600000 in
private theorem checked : ∀ r : Fin 8, Checked r := by decide +kernel

private theorem coordinates {Y v : ℕ} (mass : 3^144*v=2^27*Y+1)
    (r : Fin 8) (phase : Y%8=r.val) :
    ∃ t, v=vBase r+2^30*t ∧ Y=yBase r+(8*3^144)*t := by
  obtain ⟨_,lim,_,residue,start,_,_,_⟩ := checked r
  have localPhase : Y ≡ yBase r [MOD 8] := phase.trans residue.symm
  have both := (localPhase.mul_left' (2^27)).add_right 1
  change 2^27*Y+1 ≡ 2^27*yBase r+1 [MOD 2^30] at both
  rw [←mass,←start] at both
  have vt := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (2^30).Coprime (3^144)) both
  have rem : v%2^30=vBase r := (show v%2^30=vBase r%2^30 from vt).trans (Nat.mod_eq_of_lt lim)
  let t:=v/2^30
  have expand : v=vBase r+2^30*t := (Nat.mod_add_div v (2^30)).symm.trans (congrArg (·+2^30*t) rem)
  refine ⟨t,expand,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^27)
  apply Nat.add_right_cancel (m:=1)
  calc
    2^27*Y+1 = 3^144*v := mass.symm
    _ = (2^27*yBase r+1)+3^144*(2^30*t) := by rw [expand,Nat.mul_add,start]
    _ = 2^27*(yBase r+8*3^144*t)+1 := by ring

private theorem subtract_start {x y k : ℕ} (room : k≤x) : x+y-k=(x-k)+y := by omega

/-- All eight binary classes are checked. The 162-step and 3-step
values agree exactly on the physical residue seven. -/
theorem contact_iff {Y v : ℕ} (mass : 3^144*v=2^27*Y+1) :
    T^[162] (callback v)=T^[3] (upper Y) ↔ Y%8=7 := by
  let r : Fin 8 := ⟨Y%8,Nat.mod_lt _ (by decide)⟩
  obtain ⟨t,vt,yt⟩:=coordinates mass r rfl
  obtain ⟨_,_,yp,_,_,room,yes,no⟩:=checked r
  have hline : callback v=callback (vBase r)+(2^162*3^12)*t := by
    unfold callback
    rw [vt,Nat.mul_add,Nat.mul_add]
    have add : 2^132*(3^12*(2^30*t))=(2^162*3^12)*t := by ring
    rw [add]
    exact subtract_start room
  have uline : upper Y=upper (yBase r)+(8*(9*3^144))*t := by
    rw [yt]
    calc
      upper (yBase r+8*3^144*t)=upper (yBase r)+(9*(8*3^144))*t := positive_upper yp _ _
      _ = _ := by ring
  rw [hline,uline,line (dvd_mul_right ..),line (show 2^3∣8*(9*3^144) from dvd_mul_right ..)]
  rw [Nat.mul_div_cancel_left _ (by positivity),show 8*(9*3^144)/2^3=9*3^144 by decide +kernel]
  change _ ↔ r.val=7
  by_cases eqn : r.val=7
  · have h:=yes eqn
    rw [h.1,h.2]
    exact ⟨fun _=>eqn,fun _=>rfl⟩
  · obtain ⟨small,rate⟩:=no eqn
    have strict:=Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t rate.le)
    exact ⟨fun same=>False.elim (strict.ne' same),fun bad=>False.elim (eqn bad)⟩

private theorem callback_mass {v : ℕ} (vp : 0<v) :
    callback v+71=2^132*(3^12*v) := by
  have floor : 71≤(2^132*3^12)*v :=
    (by decide +kernel : 71≤2^132*3^12).trans (Nat.le_mul_of_pos_right _ vp)
  unfold callback
  exact Nat.sub_add_cancel (by simpa only [Nat.mul_assoc] using floor)

/-- Six halvings and 42 repetitions of the three-step signed cycle
return the upper callback arm to the upper scalar residual. -/
theorem upper_contact {v : ℕ} (vp : 0<v) :
    T^[132] (upper (callback v))=upper (3^96*v-1) := by
  let z:=3^12*v
  have zp : 0<z := by dsimp only [z];positivity
  have wide : 0<2^126*z := by positivity
  have center : callback v+71=64*(2^126*z) := (callback_mass vp).trans (by dsimp only [z];ring)
  have start : upper (callback v)=2^6*upper (2^(3*42)*z-1) := by
    change 9*callback v-1=64*(9*(2^126*z-1)-1)
    omega
  rw [show 132=3*42+6 by decide,iterate_add_apply,start,shortcutFork_halvings,
    OriginalPositiveCenterTwoBlock.upper_route 42 z zp]
  have mass : 3^(2*42)*z=3^96*v := by dsimp only [z];ring
  rw [mass]

private theorem phase_finish {x : ℕ} (lower : 72≤x+71) (div : 9∣x+71) : 0<x ∧ x%9=1 := by omega

private theorem price_finish {x Y : ℕ} (bound : 134217728*(1769481*(x+71))≤134217728*Y+1) :
    1769481*x<Y := by omega

theorem callback_data {Y v : ℕ} (vp : 0<v) (mass : 3^144*v=2^27*Y+1) :
    0<callback v ∧ callback v%9=1 ∧ tariff*callback v<Y := by
  have hm:=callback_mass vp
  have coeff : 2^27*1769481*2^132*3^12≤3^144 := by decide +kernel
  have bound : 2^27*(1769481*(callback v+71))≤2^27*Y+1 := calc
    _ = (2^27*1769481*2^132*3^12)*v := by rw [hm];ring
    _ ≤ 3^144*v := Nat.mul_le_mul_right v coeff
    _ = _ := mass
  have lower : 72≤(2^132*3^12)*v :=
    (by decide +kernel : 72≤2^132*3^12).trans (Nat.le_mul_of_pos_right _ vp)
  have multiple : 9∣2^132*(3^12*v) := by
    exact (show 9∣3^12 by decide +kernel).trans (dvd_mul_of_dvd_right (dvd_mul_right _ v) _)
  have floor : 72≤callback v+71 := hm ▸ (by simpa only [Nat.mul_assoc] using lower)
  have div : 9∣callback v+71 := hm ▸ multiple
  exact ⟨(phase_finish floor div).1,(phase_finish floor div).2,price_finish bound⟩

structure Bridge (Y A D H : ℕ) : Prop where
  lower : Return 48 27 Y A D
  positive : 0<H
  admitted : H%9=1
  price : tariff*H<Y
  to_terminal : T^[162] H=T^[3] (upper Y)
  to_residual : T^[132] (upper H)=upper D

theorem of_return {Y A D : ℕ} (donor : Return 48 27 Y A D) (phase : Y%8=7) :
    ∃ H, Bridge Y A D H := by
  obtain ⟨v,vp,mass,_,hd⟩ := donor.cofactor
  obtain ⟨pos,ad,price⟩:=callback_data vp mass
  exact ⟨callback v,donor,pos,ad,price,(contact_iff mass).mpr phase,hd ▸ upper_contact vp⟩

theorem at_terminal {Y Z r A D : ℕ} (terminal : TerminalRun r Z Y)
    (donor : Return 48 27 Y A D) : ∃ H, Bridge Y A D H :=
  of_return donor (by have p:=terminal.profile;omega)

theorem Bridge.prices {d k w B C Z r Y A D H : ℕ} (h : Bridge Y A D H)
    (chain : ExactChain d k w B C Z) (terminal : TerminalRun r Z Y) : V A<V B ∧ V H<V B := by
  have descend : Y<B := (terminal.run.le.trans chain.run.le).trans_lt chain.first.same_pair.smaller
  exact ⟨(rank_bounds A).2.trans_lt ((h.lower.lower_price.trans descend).trans_le (rank_bounds B).1),
    (rank_bounds H).2.trans_lt ((h.price.trans descend).trans_le (rank_bounds B).1)⟩

/-- Only the two strictly cheaper original pair callbacks enter this comparison. -/
theorem Bridge.close {d k w B C Z r Y A D H : ℕ} (h : Bridge Y A D H)
    (chain : ExactChain d k w B C Z) (terminal : TerminalRun r Z Y)
    {P : ℕ→Prop} (inv : Invariant P) (first : P A ↔ P (upper A))
    (second : P H ↔ P (upper H)) : P B↔P (upper B) := by
  apply ((terminal.original chain).1.agreement inv).mpr
  calc
    P Y ↔ P A := of_meet inv ⟨0,_,(clock h.lower).symm⟩
    _ ↔ P (upper A) := first
    _ ↔ P (upper D) := of_meet inv ⟨3*48,0,h.lower.upper_arm⟩
    _ ↔ P (upper H) := of_meet inv ⟨0,132,h.to_residual.symm⟩
    _ ↔ P H := second.symm
    _ ↔ P (upper Y) := of_meet inv ⟨162,3,h.to_terminal⟩

theorem Bridge.meeting_of {d k w B C Z r Y A D H : ℕ} (h : Bridge Y A D H)
    (chain : ExactChain d k w B C Z) (terminal : TerminalRun r Z Y)
    (a : Meet A (upper A)) (second : Meet H (upper H)) : Meet B (upper B) :=
  (h.close chain terminal (component B) (of_meet (component B) a)
    (of_meet (component B) second)).mp ⟨0,0,rfl⟩

#print axioms contact_iff
#print axioms upper_contact
#print axioms at_terminal
#print axioms Bridge.prices
#print axioms Bridge.meeting_of
end CollatzConjecture.OriginalTwoDonorUniformBridge
