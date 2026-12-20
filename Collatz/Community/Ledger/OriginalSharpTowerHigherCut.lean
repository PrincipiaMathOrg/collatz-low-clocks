import Collatz.Community.Ledger.OriginalSharpTowerHigherAudit
import Collatz.Community.Ledger.OriginalSharpTowerCompanion

/-! # The incoming price of the larger adjacent odd tower

Doubling the displacement from −1 changes the dyadic denominator by
one. The positive reference and finite initial exclusion at that
new denominator give an odd-count bound at every physical height.
-/
namespace CollatzConjecture.OriginalSharpTowerHigherCut

open Function
open OriginalSharpTowerReference (Pulse mass term)
open OriginalSharpTowerHigherAudit (anchor rate)
open OriginalSharpTowerObservationBlock (Placed)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalSharpTowerCompanion (height)
open TriplingPhysicalBitHorizonWords (odds odds_le itinerary)
open private actual_word from Collatz.Community.Ledger.OriginalPositiveCenterClocks
open private head from Collatz.Community.Ledger.OriginalSharpTowerFirstExit
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 190000
set_option exponentiation.threshold 1600

abbrev numerator := term 88 mass

private theorem plus (h : ℕ) : numerator h+2^(88+h)=3^h*mass :=
  OriginalSharpTowerReference.term_plus (by decide +kernel) h

private theorem scaled {B X h : ℕ} (line : 2^(6+h)*(X+1)=3^h*(729*B+166)) :
    2^(88+h)*(X+1)=3^h*(2^82*(729*B+166)) := by
  rw [show 88+h=82+(6+h) by omega,pow_add,Nat.mul_assoc,line]
  ring

theorem address {B X H h : ℕ} (pulse : Pulse H B) (line : 2^(6+h)*(X+1)=3^h*(729*B+166)) :
    2^(88+h)*X ≡ numerator h [MOD 3^(H+6+h)] := by
  have refined:=(pulse.mul_left' 729).add_right (1341647*2^69)
  have affine : 729*(2^69*(8192*B+25))+1341647*2^69=2^82*(729*B+166) := by ring
  rw [affine,show 729*(1048579*3^50)+1341647*2^69=mass by decide +kernel,
    show 729*3^H=3^(H+6) by rw [pow_add];ring] at refined
  have lifted:=refined.mul_left' (3^h)
  rw [show 3^h*3^(H+6)=3^(H+6+h) by rw [pow_add (3:ℕ) (H+6) h,Nat.mul_comm],
    ←scaled line,←plus h,Nat.mul_add,Nat.mul_one] at lifted
  exact Nat.ModEq.add_right_cancel' _ lifted

private theorem cheaper {B X h y : ℕ} (line : 2^(6+h)*(X+1)=3^h*(729*B+166))
    (yp : 0<y) (paid : 155670*y≤B) : numerator h*y<2^(88+h)*X := by
  have room : mass<2^82*729*155670 := by decide +kernel
  have lo : mass*y<2^82*(729*B+166) := calc
    _ < (2^82*729*155670)*y := Nat.mul_lt_mul_of_pos_right room yp
    _ = 2^82*(729*(155670*y)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 729 paid).trans (Nat.le_add_right ..))
  have cost:=Nat.mul_lt_mul_of_pos_left lo (by positivity : 0<3^h)
  rw [←Nat.mul_assoc,←plus,←scaled line,Nat.add_mul,Nat.mul_add,Nat.mul_one] at cost
  have base:=Nat.le_mul_of_pos_right (2^(88+h)) yp
  omega

theorem long {B X y j H h : ℕ} (pulse : Pulse H B)
    (line : 2^(6+h)*(X+1)=3^h*(729*B+166)) (yp : 0<y) (paid : 155670*y≤B)
    (hit : T^[j] y=X) (time : 88+h≤j) : H+6+h<shortcutOddCount j y := by
  by_contra! few
  have cost:=cheaper line yp paid
  have room : numerator h≤2^(88+h)*X := (Nat.le_mul_of_pos_right _ yp).trans cost.le
  have near:=(address pulse line).of_dvd (pow_dvd_pow 3 few)
  obtain ⟨u,gap⟩:=(Nat.modEq_iff_dvd' room).mp near.symm
  have eqn : 2^(88+h)*X=numerator h+3^(shortcutOddCount j y)*u := by omega
  obtain ⟨z,zp,bound⟩:=OriginalDyadicUpperExclusion.cross (OriginalSharpTowerHigherAudit.positive h)
    time eqn hit rfl
  exact cost.not_ge ((Nat.le_mul_of_pos_right _ zp).trans bound)

private theorem anchor_at : 2^264*anchor ≡ numerator 176 [MOD 3^266] := by decide +kernel

theorem early {B X y j H : ℕ} (large : 2^500≤B) (pulse : Pulse H B) (deep : 270≤H)
    (line : 2^(6+176)*(X+1)=3^176*(729*B+166)) (yp : 0<y) (paid : 155670*y≤B)
    (hit : T^[j] y=X) (time : j≤88+176) : False := by
  have depth : 266≤H+6+176 := ((by decide : 266≤270).trans deep).trans
    ((Nat.le_add_right H 6).trans (Nat.le_add_right ..))
  have full:=address pulse line
  have near : X ≡ anchor [MOD 3^266] :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow 266 264)
      ((full.of_dvd (pow_dvd_pow 3 depth)).trans anchor_at.symm)
  have coeff : 2^182*(rate+1)≤3^176*729*155670 := by decide +kernel
  have feeBound : 2^182*((rate+1)*y)≤2^182*(X+1) := calc
    _ = (2^182*(rate+1))*y := by ring
    _ ≤ (3^176*729*155670)*y := Nat.mul_le_mul_right y coeff
    _ = 3^176*(729*(155670*y)) := by ring
    _ ≤ 3^176*(729*B+166) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 729 paid).trans (Nat.le_add_right ..))
    _ = _ := line.symm
  have can:=Nat.le_of_mul_le_mul_left feeBound (by decide : 0<2^182)
  rw [Nat.add_mul,Nat.one_mul] at can
  have bought : rate*y≤X := Nat.le_of_succ_le_succ ((Nat.add_le_add_left yp (rate*y)).trans can)
  have xbound : 2^182*(B+1)≤2^182*(X+1) := by
    rw [←line.symm,Nat.mul_add,Nat.mul_one,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right B (by decide +kernel)) (by decide +kernel)
  have target : anchor≤X := (by decide +kernel : anchor≤2^500).trans
    (large.trans (Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left xbound (by decide : 0<2^182))))
  obtain ⟨w,len,walk⟩:=actual_word j y
  rw [hit] at walk
  obtain ⟨z,_,route,_,size⟩:=OriginalGradeTwoInverseBarrier.pull (N:=264) (by decide) target near
    yp walk ((odds_le w).trans (len ▸ time))
  have budget : (rate*z)*y≤anchor*y := by
    rw [Nat.mul_right_comm];exact (Nat.mul_le_mul_right z bought).trans size
  have cheap:=Nat.le_of_mul_le_mul_right budget yp
  exact OriginalSharpTowerHigherAudit.missing ((Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa only [Nat.mul_comm] using cheap)) (len ▸ time) (itinerary route).1


/-- The other possible tower at the first fork on the w = 1 mod 4 phase. -/
def higher (B : ℕ) := 2*(OriginalOddTowerObservationBlock.anchor B+1)-1

theorem start {m B w : ℕ} (binary : B%128=106) (address : Normalized m B w) :
    higher B+1=2^(height m+2)*w ∧ 64*(higher B+1)=729*B+166 := by
  have h:=head binary address
  have eqn:=OriginalOddTowerObservationBlock.head_line binary
  have val : higher B+1=2*(OriginalOddTowerObservationBlock.anchor B+1) := by unfold higher;omega
  constructor
  · rw [val,h,show height m+2=(2*OriginalSharpTowerPairDescent.laps m+31)+1 by rfl,pow_succ];ring
  · rw [val,←eqn];ring

private theorem high_line {B h : ℕ} (arm : 64*(higher B+1)=729*B+166) (bits : 2^h∣higher B+1) :
    2^(6+h)*(T^[h] (higher B)+1)=3^h*(729*B+166) := by
  obtain ⟨v,vp,form,top⟩:=OriginalOddTowerContactWindow.tower bits
  have f : higher B+1=2^h*v := by rw [form,Nat.sub_add_cancel (Nat.mul_pos (by positivity) vp)]
  rw [top,Nat.sub_add_cancel (Nat.mul_pos (by positivity) vp),←arm,f,pow_add];ring

/-- The larger neighbouring crest cannot receive a bounded-excess paid
path on the sharp physical blocks. -/
theorem cost {m B w j y : ℕ} (p : Placed m B) (address : Normalized m B w)
    (yp : 0<y) (paid : 155670*y≤B) (hit : T^[j] y=T^[height m+2] (higher B)) :
    height m+2+10*m+5<shortcutOddCount j y := by
  obtain ⟨val,arm⟩:=start p.physical.binary address
  have large:=p.scale
  have big : 2^500≤B := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 500≤1000*m)).trans p.floor
  have deep : 270≤OriginalOddTowerObservationBlock.precision m := by
    dsimp only [OriginalOddTowerObservationBlock.precision];omega
  have bits : 2^(height m+2)∣higher B+1 := ⟨w,val⟩
  have small : y<higher B := by omega
  have frame:=OriginalOddTowerContactWindow.propagate (q:=88) (d:=176)
    (cost:=OriginalOddTowerObservationBlock.precision m+6) bits small (by decide)
    (fun h room j time go=>long p.pulse (high_line arm ((pow_dvd_pow 2 room).trans bits)) yp paid go time)
    (fun j time go=>early big p.pulse deep (high_line arm ((pow_dvd_pow 2
      (by dsimp only [height,OriginalSharpTowerPairDescent.laps];omega : 176≤height m+2)).trans bits)) yp paid go time)
    le_rfl hit
  dsimp only [OriginalOddTowerObservationBlock.precision] at frame
  omega

#print axioms cost
end CollatzConjecture.OriginalSharpTowerHigherCut
