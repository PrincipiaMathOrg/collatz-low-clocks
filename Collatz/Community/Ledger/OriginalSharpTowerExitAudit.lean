import Collatz.Community.Ledger.OriginalSharpTowerCompanion
import Collatz.Community.Ledger.OriginalSharpTowerShortAudit

/-! # Two finite clocks for the lower companion at the first upper exit

At the original fee 196609 a fixed 68-letter word buys the companion's
second iterate. At iterate 128 all incoming words of length at most 193
are excluded by transfer to one positive ternary reference.
-/
namespace CollatzConjecture.OriginalSharpTowerExitAudit

open Function
open OriginalSharpTowerCompanion (lower height)
open OriginalSharpTowerObservationBlock (Placed)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalSharpTowerPairDescent (laps)
open OriginalOddTowerObservationBlock (precision)
open OriginalSharpTowerReference (mass)
open TriplingPhysicalBitHorizonWords (odds_le itinerary)
open private ceilings check same from Collatz.Community.Ledger.OriginalSharpTowerShortAudit
open private excludes_sound from Collatz.Community.Ledger.OriginalSharedTowerPaidWitness
open private actual_word from Collatz.Community.Ledger.OriginalPositiveCenterClocks
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 600
set_option maxRecDepth 15000
set_option maxHeartbeats 250000

private abbrev reference : ℕ :=
  315882878473328727068548800593536537598763831248986396964194163610201449488079718768274950104
private abbrev rate : ℕ := 19398677204552731687278161512
private abbrev seed : ℕ := 42805342267645100031
private abbrev target : ℕ := 75901180945482236973583142

set_option maxHeartbeats 3000000 in
private theorem audit : check (reference/rate) (ceilings (reference/rate) 193) reference=true := by
  decide +kernel

private theorem missing {z j : ℕ} (cheap : z≤reference/rate) (time : j≤193) :
    T^[j] z≠reference := excludes_sound ((same ..) ▸ audit) cheap time

private theorem reference_excludes {B X y j : ℕ} (line : 2^136*(X+1)=3^128*(729*B+166))
    (size : reference≤X) (near : X ≡ reference [MOD 3^195])
    (yp : 0<y) (paid : 196609*y≤B) (time : j≤193) (hit : T^[j] y=X) : False := by
  have coefficient : 2^136*(rate+1)≤3^128*729*196609 := by decide +kernel
  have fee : 2^136*((rate+1)*y)≤2^136*(X+1) := calc
    _ = (2^136*(rate+1))*y := by ring
    _ ≤ (3^128*729*196609)*y := Nat.mul_le_mul_right y coefficient
    _ = 3^128*(729*(196609*y)) := by ring
    _ ≤ 3^128*(729*B+166) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 729 paid).trans (Nat.le_add_right ..))
    _ = _ := line.symm
  have cap:=Nat.le_of_mul_le_mul_left fee (by decide : 0<2^136)
  rw [Nat.add_mul,Nat.one_mul] at cap
  have bought : rate*y≤X := Nat.le_of_succ_le_succ ((Nat.add_le_add_left yp (rate*y)).trans cap)
  obtain ⟨w,len,walk⟩:=actual_word j y
  rw [hit] at walk
  obtain ⟨z,_,route,_,bound⟩:=OriginalGradeTwoInverseBarrier.pull (N:=193) (by decide) size near yp walk
    ((odds_le w).trans (len ▸ time))
  have price : (rate*z)*y≤reference*y := by
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right z bought).trans bound
  have cheap:=Nat.le_of_mul_le_mul_right price yp
  exact missing ((Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm] using cheap))
    (len ▸ time) (itinerary route).1

private theorem seed_attains {B X : ℕ} (line : 2^10*(X+1)=9*(729*B+166))
    (size : target≤X) (near : X ≡ target [MOD 3^56]) :
    ∃ y>0, 276745*y≤B ∧ T^[68] y=X := by
  obtain ⟨n,hn⟩:=(Nat.modEq_iff_dvd' size).mp near.symm
  have form : X=target+3^56*n := by clear * - size hn;omega
  refine ⟨seed+2^68*n,Nat.add_pos_left (by decide : 0<seed) _,?_,?_⟩
  · rw [form] at line
    dsimp only [seed,target] at line ⊢
    norm_num1 at line ⊢
    linarith only [line,Nat.zero_le n]
  · rw [shortcutIterate_add_pow,show T^[68] seed=target by decide +kernel,
      show shortcutSlope 68 seed=3^56 by decide +kernel,form]

private theorem reference_address : 2^218*(reference+1) ≡ 3^128*mass [MOD 3^195] := by decide +kernel
private theorem target_address : 2^92*(target+1) ≡ 3^2*mass [MOD 3^56] := by decide +kernel

private theorem large {m B w h : ℕ} (p : Placed m B) (address : Normalized m B w) (room : h≤height m) :
    2^500≤T^[h] (lower B) := by
  obtain ⟨head,_,bigger⟩:=OriginalSharpTowerCompanion.start p.physical.binary address
  have run : 2^h∣lower B+1 := head ▸ (pow_dvd_pow 2 room).mul_right w
  have scale:=p.scale
  exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by clear * - scale;omega : 500≤1000*m)).trans
    (p.floor.trans (bigger.le.trans (le_shortcutIterate_of_allOdd (allOddShortcutPrefix_of_dvd_add_one run))))

/-- No original-fee source reaches the 128th lower-companion iterate by clock 193. -/
theorem excluded {m B w y j : ℕ} (p : Placed m B) (address : Normalized m B w)
    (yp : 0<y) (paid : 196609*y≤B) (time : j≤193) : T^[j] y≠T^[128] (lower B) := by
  have scale:=p.scale
  have room : 128≤height m := by clear * - scale;dsimp only [height,laps];omega
  have line:=OriginalSharpTowerCompanion.line p.physical.binary address room
  have deep : 195≤precision m+6+128 := by clear * - scale;dsimp only [precision];omega
  have near:=OriginalSharpTowerCompanion.near (B:=B) (i:=128) (X:=T^[128] (lower B)) p.pulse line deep reference_address
  exact reference_excludes line ((by decide +kernel : reference≤2^500).trans (large p address room))
    near yp paid time

/-- A single 68-step word buys the second lower-companion iterate at fee 276745. -/
theorem attained_price {m B w : ℕ} (p : Placed m B) (address : Normalized m B w) :
    ∃ y>0, 276745*y≤B ∧ T^[68] y=T^[2] (lower B) := by
  have scale:=p.scale
  have room : 2≤height m := by dsimp only [height];omega
  have line:=OriginalSharpTowerCompanion.line p.physical.binary address room
  have deep : 56≤precision m+6+2 := by clear * - scale;dsimp only [precision];omega
  have near:=OriginalSharpTowerCompanion.near (B:=B) (i:=2) (X:=T^[2] (lower B)) p.pulse line deep target_address
  exact seed_attains line ((by decide +kernel : target≤2^500).trans (large p address room)) near

/-- The same incoming clock at the original fee. -/
theorem attained {m B w : ℕ} (p : Placed m B) (address : Normalized m B w) :
    ∃ y>0, 196609*y≤B ∧ T^[68] y=T^[2] (lower B) := by
  obtain ⟨y,yp,cost,hit⟩:=attained_price p address
  exact ⟨y,yp,(Nat.mul_le_mul_right y (by decide : 196609≤276745)).trans cost,hit⟩

#print axioms attained_price
#print axioms excluded
#print axioms attained
end CollatzConjecture.OriginalSharpTowerExitAudit
