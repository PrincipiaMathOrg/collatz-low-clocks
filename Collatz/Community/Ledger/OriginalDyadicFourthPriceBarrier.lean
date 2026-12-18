import Collatz.Community.Ledger.OriginalDyadicUpperExclusion

/-! # All-clock price exclusion at the first five upper states

The exact height-50 reference for the fourth upper state is a positive
dyadic rational smaller than fifteen original fees. A fixed finite inverse
tree handles the first 70 steps. Every longer path with sufficiently few
odd steps transfers to a positive integer and violates the price inequality.
-/
namespace CollatzConjecture.OriginalDyadicFourthPriceBarrier

open Function
open OriginalSinglePairReduction (upper)
open OriginalDyadicWordClearance (PositiveTail)
open TriplingPhysicalBitHorizonWords (odds odds_le itinerary)
open private actual_word from Collatz.Community.Ledger.OriginalPositiveCenterClocks
open private excludes excludes_sound from Collatz.Community.Ledger.OriginalSharedTowerPaidWitness
open private clearTail from Collatz.Community.Ledger.OriginalDyadicWordClearance
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

abbrev initialNum : ℕ := 9*19*3^50-8417*2^53
abbrev fourthNum : ℕ := 243*19*3^50+10309*2^53
abbrev anchor : ℕ := 6980938831311850167666954204472334
abbrev fee : ℕ := 196609

theorem positive_initial : PositiveTail 66 initialNum :=
  OriginalDyadicWordClearance.sound (by decide +kernel)
theorem positive_fourth : PositiveTail 70 fourthNum :=
  OriginalDyadicWordClearance.sound (by decide +kernel)

theorem fourth_line {B : ℕ} (phase : B%128=106) : 16*T^[4] (upper B)=243*B+2 := by
  let t:=B/128
  have p : B=106+128*t := by dsimp only [t];omega
  have u : upper B=953+1152*t := by unfold upper;omega
  have hit : T^[4] (953+1152*t)=1610+1944*t :=
    lift_at (u:=72) (by decide) (by decide +kernel) (by decide +kernel) t
  rw [u,hit,p];ring

private theorem address : 2^70*anchor ≡ fourthNum [MOD 3^72] := by decide +kernel
private theorem audit : excludes (anchor/(15*fee)) 70 anchor=true := by decide +kernel

/-- A paid source of the fourth upper state uses more odd steps than the
stated ternary precision. Its coming-in time and peak are unrestricted. -/
theorem fourth {B y j H : ℕ} (large : anchor≤B) (phase : B%128=106) (deep : 72≤H)
    (near : 2^70*T^[4] (upper B) ≡ fourthNum [MOD 3^H])
    (yp : 0<y) (price : fee*y≤B) (hit : T^[j] y=T^[4] (upper B)) : H<shortcutOddCount j y := by
  let X:=T^[4] (upper B)
  have line : 16*X=243*B+2 := fourth_line phase
  have weight : (15*fee)*y≤X := by change 196609*y≤B at price;change 2949135*y≤X;omega
  have small : anchor≤X := large.trans (by omega)
  by_contra! few
  by_cases short : j≤70
  · have close : X ≡ anchor [MOD 3^72] := Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 3 2).pow 72 70) ((near.of_dvd (pow_dvd_pow 3 deep)).trans address.symm)
    obtain ⟨w,len,walk⟩:=actual_word j y
    rw [hit] at walk
    obtain ⟨z,_,route,_,bound⟩:=OriginalGradeTwoInverseBarrier.pull (N:=70)
      (by decide : 0<anchor) small close yp walk ((odds_le w).trans (len ▸ short))
    have mul : ((15*fee)*z)*y ≤ anchor*y := by
      rw [Nat.mul_right_comm];exact (Nat.mul_le_mul_right z weight).trans bound
    have floor:=Nat.le_of_mul_le_mul_right mul yp
    have cheap : z≤anchor/(15*fee) := (Nat.le_div_iff_mul_le (by decide)).mpr
      (by simpa only [Nat.mul_comm] using floor)
    exact excludes_sound audit cheap (len ▸ short) (itinerary route).1
  · have room : fourthNum≤2^70*X :=
      ((by decide +kernel : fourthNum≤anchor).trans small).trans (Nat.le_mul_of_pos_left _ (by decide))
    have congr:=near.of_dvd (pow_dvd_pow 3 few)
    obtain ⟨u,repr⟩:=(Nat.modEq_iff_dvd' room).mp congr.symm
    have eqn : 2^70*X=fourthNum+3^(shortcutOddCount j y)*u := by omega
    obtain ⟨z,zp,limit⟩:=OriginalDyadicUpperExclusion.cross positive_fourth
      (by omega : 70≤j) eqn hit rfl
    have cost : fourthNum*y<2^70*X := calc
      _ < (2^70*(15*fee))*y := Nat.mul_lt_mul_of_pos_right (by decide +kernel) yp
      _ = 2^70*((15*fee)*y) := Nat.mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ weight
    exact cost.not_ge ((Nat.le_mul_of_pos_right _ zp).trans limit)

/-- Entering any one of the first five states also enters the fourth
state after at most four additional steps. -/
theorem first_five {B y j H s : ℕ} (large : anchor≤B) (phase : B%128=106) (deep : 72≤H+4)
    (near : 2^70*T^[4] (upper B) ≡ fourthNum [MOD 3^(H+4)]) (scope : s≤4)
    (yp : 0<y) (price : fee*y≤B) (hit : T^[j] y=T^[s] (upper B)) : H<shortcutOddCount j y := by
  have long : T^[j+(4-s)] y=T^[4] (upper B) := by
    rw [Nat.add_comm j,iterate_add_apply,hit,←iterate_add_apply,Nat.sub_add_cancel scope]
  have bound:=fourth large phase deep near yp price long
  rw [shortcutOddCount_add] at bound
  have addon:=shortcutOddCount_le (4-s) (T^[j] y)
  omega

#print axioms positive_initial
#print axioms positive_fourth
#print axioms first_five
end CollatzConjecture.OriginalDyadicFourthPriceBarrier
