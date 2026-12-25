import Collatz.Community.Ledger.OriginalDyadicOddTailStability
import Collatz.Community.Ledger.OriginalDyadicFiftyPlacement
import Collatz.Community.Ledger.OriginalOddTowerShortAudit

/-! # Uniform price obstructions along the physical upper odd run

The long-word obstruction applies at every height. A finite inverse audit
at one height handles all sufficiently short arrivals there. Both bounds
locate the target by its physical affine equation.
-/
namespace CollatzConjecture.OriginalOddTowerPriceCuts

open Function
open OriginalDyadicOddTailStability (mass numerator)
open OriginalDyadicFiftyPlacement (Pulse)
open OriginalOddTowerShortAudit (anchor price)
open TriplingPhysicalBitHorizonWords (odds odds_le itinerary)
open private actual_word from Collatz.Community.Ledger.OriginalPositiveCenterClocks
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1600

private theorem scaled {B X h : ℕ} (line : 2^(7+h)*(X+1)=3^h*(729*B+166)) :
    2^(73+h)*(X+1)=3^h*(2^66*(729*B+166)) := by
  rw [show 73+h=66+(7+h) by omega,pow_add,Nat.mul_assoc,line]
  ring

theorem address {B X H h : ℕ} (pulse : Pulse H B) (line : 2^(7+h)*(X+1)=3^h*(729*B+166)) :
    2^(73+h)*X ≡ numerator h [MOD 3^(H+6+h)] := by
  have refined:=(pulse.mul_left' 729).add_right (1341647*2^53)
  have affine : 729*(2^53*(8192*B+25))+1341647*2^53=2^66*(729*B+166) := by ring
  rw [affine,show 729*(19*3^50)+1341647*2^53=mass by decide +kernel,
    show 729*3^H=3^(H+6) by rw [pow_add];ring] at refined
  have lifted:=refined.mul_left' (3^h)
  rw [show 3^h*3^(H+6)=3^(H+6+h) by rw [pow_add (3:ℕ) (H+6) h,Nat.mul_comm],
    ←scaled line,←OriginalDyadicOddTailStability.plus h,Nat.mul_add,Nat.mul_one] at lifted
  exact Nat.ModEq.add_right_cancel' _ lifted

private theorem cheaper {B X h y : ℕ} (line : 2^(7+h)*(X+1)=3^h*(729*B+166))
    (yp : 0<y) (paid : 196609*y≤B) : numerator h*y<2^(73+h)*X := by
  have rate : mass<2^66*729*196609 := by decide +kernel
  have lo : mass*y<2^66*(729*B+166) := calc
    _ < (2^66*729*196609)*y := Nat.mul_lt_mul_of_pos_right rate yp
    _ = 2^66*(729*(196609*y)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 729 paid).trans (Nat.le_add_right ..))
  have scaledCost:=Nat.mul_lt_mul_of_pos_left lo (by positivity : 0<3^h)
  rw [←Nat.mul_assoc,←OriginalDyadicOddTailStability.plus,←scaled line,Nat.add_mul,Nat.mul_add,Nat.mul_one] at scaledCost
  have base:=Nat.le_mul_of_pos_right (2^(73+h)) yp
  omega

/-- An affordable long word must spend more odd steps than the full
available precision, including the moving upper height. -/
theorem long {B X y j H h : ℕ} (pulse : Pulse H B)
    (line : 2^(7+h)*(X+1)=3^h*(729*B+166)) (yp : 0<y) (paid : 196609*y≤B)
    (hit : T^[j] y=X) (time : 73+h≤j) : H+6+h<shortcutOddCount j y := by
  by_contra! few
  have cost:=cheaper line yp paid
  have room : numerator h≤2^(73+h)*X := (Nat.le_mul_of_pos_right _ yp).trans cost.le
  have near:=(address pulse line).of_dvd (pow_dvd_pow 3 few)
  obtain ⟨u,gap⟩:=(Nat.modEq_iff_dvd' room).mp near.symm
  have eqn : 2^(73+h)*X=numerator h+3^(shortcutOddCount j y)*u := by omega
  obtain ⟨z,zp,bound⟩:=OriginalDyadicUpperExclusion.cross (OriginalDyadicOddTailStability.positive h)
    time eqn hit rfl
  exact cost.not_ge ((Nat.le_mul_of_pos_right _ zp).trans bound)

/-- The same phase admits no original-price word of length at most 217
at upper height 144, regardless of the word's odd count. -/
theorem early {B X y j H : ℕ} (large : 2^400≤B) (pulse : Pulse H B) (deep : 220≤H)
    (line : 2^(7+144)*(X+1)=3^144*(729*B+166)) (yp : 0<y) (paid : 196609*y≤B)
    (hit : T^[j] y=X) (time : j≤73+144) : False := by
  have full:=address pulse line
  have depth : 219≤H+6+144 := ((by decide : 219≤220).trans deep).trans
    ((Nat.le_add_right H 6).trans (Nat.le_add_right ..))
  have near : X ≡ anchor [MOD 3^219] :=
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow 219 217)
      ((full.of_dvd (pow_dvd_pow 3 depth)).trans OriginalOddTowerShortAudit.address.symm)
  have rank : 2^151*(price+1)≤3^144*729*196609 := by decide +kernel
  have feeBound : 2^151*((price+1)*y)≤2^151*(X+1) := calc
    _ = (2^151*(price+1))*y := by ring
    _ ≤ (3^144*729*196609)*y := Nat.mul_le_mul_right y rank
    _ = 3^144*(729*(196609*y)) := by ring
    _ ≤ 3^144*(729*B+166) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 729 paid).trans (Nat.le_add_right ..))
    _ = _ := line.symm
  have can:=(Nat.le_of_mul_le_mul_left feeBound (by decide : 0<2^151))
  rw [Nat.add_mul,Nat.one_mul] at can
  have bought : price*y≤X := Nat.le_of_succ_le_succ ((Nat.add_le_add_left yp (price*y)).trans can)
  have xbound : 2^151*(B+1)≤2^151*(X+1) := by
    rw [←line.symm,Nat.mul_add,Nat.mul_one,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right B (by decide +kernel)) (by decide +kernel)
  have target : anchor≤X := (by decide +kernel : anchor≤2^400).trans
    (large.trans (Nat.le_of_succ_le_succ (Nat.le_of_mul_le_mul_left xbound (by decide : 0<2^151))))
  obtain ⟨w,len,walk⟩:=actual_word j y
  rw [hit] at walk
  obtain ⟨z,_,route,_,size⟩:=OriginalGradeTwoInverseBarrier.pull (N:=217) (by decide) target near
    yp walk ((odds_le w).trans (len ▸ time))
  have budget : (price*z)*y≤anchor*y := by
    rw [Nat.mul_right_comm];exact (Nat.mul_le_mul_right z bought).trans size
  have cheap:=Nat.le_of_mul_le_mul_right budget yp
  exact OriginalOddTowerShortAudit.missing ((Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa only [Nat.mul_comm] using cheap)) (len ▸ time) (itinerary route).1

#print axioms long
#print axioms early
end CollatzConjecture.OriginalOddTowerPriceCuts
