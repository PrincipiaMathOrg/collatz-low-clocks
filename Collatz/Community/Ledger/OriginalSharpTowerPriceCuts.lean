import Collatz.Community.Ledger.OriginalSharpTowerReference
import Collatz.Community.Ledger.OriginalSharpTowerShortAudit

/-! # A growing odd-step cost at fee 155670

The moving reference is below this fee by a positive exact coefficient
at every odd height. A compatible long incoming word therefore cannot be
affordable until it has used the available ternary precision. A separate
integer anchor certifies the initial clocks at height 176.
-/
namespace CollatzConjecture.OriginalSharpTowerPriceCuts

open Function
open OriginalSharpTowerReference (Pulse mass numerator)
open OriginalSharpTowerShortAudit (anchor rate)
open TriplingPhysicalBitHorizonWords (odds odds_le itinerary)
open private actual_word from Collatz.Community.Ledger.OriginalPositiveCenterClocks
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1600

private theorem scaled {B X h : ℕ} (line : 2^(7+h)*(X+1)=3^h*(729*B+166)) :
    2^(89+h)*(X+1)=3^h*(2^82*(729*B+166)) := by
  rw [show 89+h=82+(7+h) by omega,pow_add,Nat.mul_assoc,line]
  ring

theorem address {B X H h : ℕ} (pulse : Pulse H B) (line : 2^(7+h)*(X+1)=3^h*(729*B+166)) :
    2^(89+h)*X ≡ numerator h [MOD 3^(H+6+h)] := by
  have refined:=(pulse.mul_left' 729).add_right (1341647*2^69)
  have affine : 729*(2^69*(8192*B+25))+1341647*2^69=2^82*(729*B+166) := by ring
  rw [affine,show 729*(1048579*3^50)+1341647*2^69=mass by decide +kernel,
    show 729*3^H=3^(H+6) by rw [pow_add];ring] at refined
  have lifted:=refined.mul_left' (3^h)
  rw [show 3^h*3^(H+6)=3^(H+6+h) by rw [pow_add (3:ℕ) (H+6) h,Nat.mul_comm],
    ←scaled line,←OriginalSharpTowerReference.plus h,Nat.mul_add,Nat.mul_one] at lifted
  exact Nat.ModEq.add_right_cancel' _ lifted

/-- The strict surplus is 64840917822617736179026397 at denominator
2^82. It stays positive after multiplying by 3^h at every tower height. -/
theorem margin : mass+64840917822617736179026397=2^82*729*155670 := by decide +kernel

private theorem cheaper {B X h y : ℕ} (line : 2^(7+h)*(X+1)=3^h*(729*B+166))
    (yp : 0<y) (paid : 155670*y≤B) : numerator h*y<2^(89+h)*X := by
  have room : mass<2^82*729*155670 := by decide +kernel
  have lo : mass*y<2^82*(729*B+166) := calc
    _ < (2^82*729*155670)*y := Nat.mul_lt_mul_of_pos_right room yp
    _ = 2^82*(729*(155670*y)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 729 paid).trans (Nat.le_add_right ..))
  have cost:=Nat.mul_lt_mul_of_pos_left lo (by positivity : 0<3^h)
  rw [←Nat.mul_assoc,←OriginalSharpTowerReference.plus,←scaled line,Nat.add_mul,Nat.mul_add,Nat.mul_one] at cost
  have base:=Nat.le_mul_of_pos_right (2^(89+h)) yp
  omega

theorem long {B X y j H h : ℕ} (pulse : Pulse H B)
    (line : 2^(7+h)*(X+1)=3^h*(729*B+166)) (yp : 0<y) (paid : 155670*y≤B)
    (hit : T^[j] y=X) (time : 89+h≤j) : H+6+h<shortcutOddCount j y := by
  by_contra! few
  have cost:=cheaper line yp paid
  have room : numerator h≤2^(89+h)*X := (Nat.le_mul_of_pos_right _ yp).trans cost.le
  have near:=(address pulse line).of_dvd (pow_dvd_pow 3 few)
  obtain ⟨u,gap⟩:=(Nat.modEq_iff_dvd' room).mp near.symm
  have eqn : 2^(89+h)*X=numerator h+3^(shortcutOddCount j y)*u := by omega
  obtain ⟨z,zp,bound⟩:=OriginalDyadicUpperExclusion.cross (OriginalSharpTowerReference.positive h)
    time eqn hit rfl
  exact cost.not_ge ((Nat.le_mul_of_pos_right _ zp).trans bound)

private theorem anchor_at : 2^265*anchor ≡ numerator 176 [MOD 3^267] := by decide +kernel

theorem early {B X y j H : ℕ} (large : 2^500≤B) (pulse : Pulse H B) (deep : 270≤H)
    (line : 2^(7+176)*(X+1)=3^176*(729*B+166)) (yp : 0<y) (paid : 155670*y≤B)
    (hit : T^[j] y=X) (time : j≤89+176) : False := by
  have depth : 267≤H+6+176 := ((by decide : 267≤270).trans deep).trans
    ((Nat.le_add_right H 6).trans (Nat.le_add_right ..))
  have full:=address pulse line
  have near : X ≡ anchor [MOD 3^267] :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow 267 265)
      ((full.of_dvd (pow_dvd_pow 3 depth)).trans anchor_at.symm)
  have coeff : 2^183*(rate+1)≤3^176*729*155670 := by decide +kernel
  have feeBound : 2^183*((rate+1)*y)≤2^183*(X+1) := calc
    _ = (2^183*(rate+1))*y := by ring
    _ ≤ (3^176*729*155670)*y := Nat.mul_le_mul_right y coeff
    _ = 3^176*(729*(155670*y)) := by ring
    _ ≤ 3^176*(729*B+166) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 729 paid).trans (Nat.le_add_right ..))
    _ = _ := line.symm
  have can:=Nat.le_of_mul_le_mul_left feeBound (by decide : 0<2^183)
  rw [Nat.add_mul,Nat.one_mul] at can
  have bought : rate*y≤X := Nat.le_of_succ_le_succ ((Nat.add_le_add_left yp (rate*y)).trans can)
  have xbound : 2^183*(B+1)≤2^183*(X+1) := by
    rw [←line.symm,Nat.mul_add,Nat.mul_one,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right B (by decide +kernel)) (by decide +kernel)
  have target : anchor≤X := (by decide +kernel : anchor≤2^500).trans
    (large.trans (Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left xbound (by decide : 0<2^183))))
  obtain ⟨w,len,walk⟩:=actual_word j y
  rw [hit] at walk
  obtain ⟨z,_,route,_,size⟩:=OriginalGradeTwoInverseBarrier.pull (N:=265) (by decide) target near
    yp walk ((odds_le w).trans (len ▸ time))
  have budget : (rate*z)*y≤anchor*y := by
    rw [Nat.mul_right_comm];exact (Nat.mul_le_mul_right z bought).trans size
  have cheap:=Nat.le_of_mul_le_mul_right budget yp
  exact OriginalSharpTowerShortAudit.missing ((Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa only [Nat.mul_comm] using cheap)) (len ▸ time) (itinerary route).1

#print axioms margin
#print axioms long
#print axioms early
end CollatzConjecture.OriginalSharpTowerPriceCuts
