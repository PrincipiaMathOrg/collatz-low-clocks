import Collatz.Community.Ledger.OriginalDyadicWordClearance
import Collatz.Community.Ledger.OriginalSharedTowerPaidWitness
import Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier

/-! # An all-clock exclusion at the dyadic center of the height-51 class

The dyadic upper reference is less than eight paper fees. Every
compatible suffix of length 64 has a positive integral reference
source. Earlier clocks use a single positive integer congruent to the
same reference, with a finite full inverse certificate.
-/
namespace CollatzConjecture.OriginalDyadicUpperExclusion

open Function
open OriginalSinglePairReduction (upper)
open OriginalDyadicWordClearance (PositiveTail numerator)
open TriplingPhysicalBitHorizonWords (odds offset odds_le itinerary)
open private actual_word from Collatz.Community.Ledger.OriginalPositiveCenterClocks
open private excludes excludes_sound from Collatz.Community.Ledger.OriginalSharedTowerPaidWitness
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem cross {q N X H u s x : ℕ} (positive : PositiveTail q N) (room : q ≤ s)
    (target : 2^q*X=N+3^H*u) (hit : T^[s] x=X) (exactOdds : shortcutOddCount s x=H) :
    ∃ z>0,(2^q*X)*z ≤ N*x := by
  obtain ⟨v,w,z,_,ref,_,zp,arrive,odd,shift,b⟩:=OriginalDyadicWordClearance.lift_with_degree positive room target hit exactOdds
  have growth:=shortcutSlope_mul_le_shortcutIterate (s-q) z
  rw [shortcutSlope_eq_three_pow,odd,arrive] at growth
  have scaled : 3^H*z ≤ 2^(s-q)*N := calc
    _ = 3^(odds v)*(3^(H-odds v)*z) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le b]
    _ ≤ 3^(odds v)*(2^(s-q)*w) := Nat.mul_le_mul_left _ growth
    _ = 2^(s-q)*(3^(odds v)*w) := by ring
    _ ≤ 2^(s-q)*N := Nat.mul_le_mul_left _ (ref ▸ Nat.le_add_right ..)
  refine ⟨z,zp,?_⟩
  rw [target,shift,Nat.add_mul,Nat.mul_add]
  apply Nat.add_le_add_left
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (Nat.mul_le_mul_right u scaled)

abbrev center : ℕ := 15953089964847447843045623629574

private theorem address : 2^64*center ≡ numerator [MOD 3^66] := by decide +kernel
private theorem audit : excludes (center/(8*196609)) 64 center=true := by decide +kernel

private theorem early {P y j : ℕ} (large : center ≤ P) (near : 2^64*upper P ≡ numerator [MOD 3^66])
    (yp : 0<y) (paid : 196609*y ≤ P) (clock : j ≤ 64) (hit : T^[j] y=upper P) : False := by
  have parent : 0<P := (by decide : 0<center).trans_le large
  have price : 8*196609*y ≤ upper P := by unfold upper;omega
  have smaller : center ≤ upper P := large.trans (by unfold upper;omega)
  have phase : upper P ≡ center [MOD 3^66] := Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 3 2).pow 66 64) (near.trans address.symm)
  obtain ⟨v,l,path⟩:=actual_word j y
  rw [hit] at path
  obtain ⟨z,zp,route,_,ratio⟩:=OriginalGradeTwoInverseBarrier.pull (N:=64) (by decide : 0<center) smaller phase
    yp path ((odds_le v).trans (l ▸ clock))
  have cap : (8*196609*z)*y ≤ center*y := by
    rw [Nat.mul_right_comm];exact (Nat.mul_le_mul_right z price).trans ratio
  have bound:=Nat.le_of_mul_le_mul_right cap yp
  have cheap : z ≤ center/(8*196609) := (Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa only [Nat.mul_comm] using bound)
  exact excludes_sound audit cheap (l ▸ clock) (itinerary route).1

/-- No affordable path to the literal upper can use only the available
odd letters, regardless of its ordinary clock. -/
theorem more_odds {P H j y : ℕ} (large : center ≤ P) (deep : 66 ≤ H)
    (near : 2^64*upper P ≡ numerator [MOD 3^H])
    (yp : 0<y) (paid : 196609*y ≤ P) (hit : T^[j] y=upper P) : H<shortcutOddCount j y := by
  by_contra! few
  have parent : 0<P := (by decide : 0<center).trans_le large
  by_cases first : j ≤ 64
  · exact early large (near.of_dvd (pow_dvd_pow 3 deep)) yp paid first hit
  have pos : numerator ≤ 2^64*upper P := ((by decide +kernel : numerator ≤ center).trans large).trans
    ((by unfold upper;omega : P ≤ upper P).trans (Nat.le_mul_of_pos_left _ (by decide : 0<2^64)))
  have congr:=near.of_dvd (pow_dvd_pow 3 few)
  obtain ⟨u,bal⟩:=(Nat.modEq_iff_dvd' pos).mp congr.symm
  have line : 2^64*upper P=numerator+3^(shortcutOddCount j y)*u := by omega
  obtain ⟨z,zp,bound⟩:=cross OriginalDyadicWordClearance.positive64 (by omega : 64 ≤ j) line hit rfl
  have tooSmall : numerator*y<2^64*upper P := calc
    _ < ((8*196609)*2^64)*y := Nat.mul_lt_mul_of_pos_right OriginalDyadicWordClearance.scale.2.1 yp
    _ = 2^64*((8*196609)*y) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold upper;omega)
  exact tooSmall.not_ge ((Nat.le_mul_of_pos_right _ zp).trans bound)

#print axioms cross
#print axioms more_odds
end CollatzConjecture.OriginalDyadicUpperExclusion
