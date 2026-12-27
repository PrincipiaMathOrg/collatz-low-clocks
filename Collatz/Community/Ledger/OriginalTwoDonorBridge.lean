import Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
import Collatz.Ledger.ShortcutForkFirstContact

/-! # A third affordable original callback that joins the two donor groups

At original binary grade 245 the first sparse step followed by one exit
has a cofactor class on which a lower donor with 177 odd steps and nine
halvings admits a second original callback. Its two ordinary arms reach
the lower donor's residual upper arm and the original terminal's upper
arm. Only the two specified original callbacks enter the comparison.
-/
namespace CollatzConjecture.OriginalTwoDonorBridge

open Function
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Invariant)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalPositiveCenterTwoBlock (Return)
open OriginalSignedWallIterationTariff (tariff)
open OneFamilyChainEndToEnd (V)
open private line positive_upper from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
open private of_meet component from Collatz.Community.Ledger.OriginalSinglePairReduction
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
local notation "T" => shortcutStep
set_option exponentiation.threshold 1024

def third (D : ℕ) := 512 * upper D

private abbrev modulus := 2^344 * 3^59
private abbrev seed := 271121820363446820482739687315514790098752541535901358101389081525656312573475943597807444396818503883774953255732973768278931294719
private abbrev start := 407413470466425437154694129645041634169610440058376755310000650665868925636152034462021500603872305693654454783

private theorem aux_mass {Y A D : ℕ} (h : Return 59 9 Y A D) :
    3^59*(D+1)=512*Y+1 := by
  obtain ⟨v,vp,form,_,hd⟩ := h.cofactor
  rw [hd, Nat.sub_add_cancel (by positivity : 0<3^(2*59)*v)]
  change 3^177*v=512*Y+1 at form
  calc
    3^59*(3^(2*59)*v) = 3^177*v := by rw [←Nat.mul_assoc, ←pow_add]
    _ = _ := form

private theorem outer_mass {w B C Z Y : ℕ} (chain : ExactChain 245 0 w B C Z)
    (terminal : TerminalRun 0 Z Y) : 3^43*Y+3614857638803357691259=2^313*w := by
  have first := chain.first.same_pair.equation
  have mass := chain.mass
  have parent : C=Z := by cases chain.run; rfl
  have last : OriginalSignedWallExitIteration.Edge Z Y := by
    have route := terminal.run
    cases route with
    | succ edge tail => cases tail; exact edge
  change 3^24*C+3009986450758=2^38*(B+6) at first
  change 3^19*Y+1355769307=2^30*Z at last
  calc
    3^43*Y+3614857638803357691259 =
      3^24*(3^19*Y+1355769307)+2^30*3009986450758 := by ring
    _ = 2^30*(3^24*C+3009986450758) := by rw [last,←parent];ring
    _ = 2^30*(2^38*(2^245*w)) := by rw [first,mass]
    _ = 2^313*w := by ring

private theorem binary {w B C Z Y : ℕ} (chain : ExactChain 245 0 w B C Z)
    (terminal : TerminalRun 0 Z Y) (near : 2^31∣3^234*w+7) :
    Y ≡ seed [MOD 2^344] := by
  have wph : w ≡ 1903428433 [MOD 2^31] :=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (2^31).Coprime (3^234))
      (Nat.ModEq.add_right_cancel' 7 ((Nat.modEq_zero_iff_dvd.mpr near).trans
        (by decide +kernel : 0 ≡ 3^234*1903428433+7 [MOD 2^31])))
  have big : 2^313*w ≡ 2^313*1903428433 [MOD 2^344] := wph.mul_left' (2^313)
  have baseline : 3^43*seed+3614857638803357691259 ≡ 2^313*1903428433 [MOD 2^344] := by
    decide +kernel
  rw [←outer_mass chain terminal] at big
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (2^344).Coprime (3^43))
    (Nat.ModEq.add_right_cancel' _ (big.trans baseline.symm))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2800000 in
private theorem replay :
    T^[362] start=T^[344] (upper seed) ∧
    shortcutSlope 362 start*81=shortcutSlope 344 (upper seed)*(9*3^59) := by
  decide +kernel

private theorem starts {Y D t : ℕ} (ht : seed+modulus*t=Y) (mass : 3^59*(D+1)=512*Y+1) :
    upper (third D)=start+(2^362*81)*t ∧ upper Y=upper seed+(2^344*(9*3^59))*t := by
  let d := (512*seed+1)/3^59-1
  have initial : 3^59*(d+1)=512*seed+1 := by dsimp only [d];decide +kernel
  have dt : D=d+2^353*t := by
    apply Nat.add_right_cancel (m:=1)
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^59)
    calc
      3^59*(D+1) = 512*Y+1 := mass
      _ = (512*seed+1)+512*modulus*t := by rw [←ht];ring
      _ = 3^59*((d+2^353*t)+1) := by rw [←initial];unfold modulus;ring
  have hd : third D=third d+(512*(9*2^353))*t := by
    unfold third upper
    rw [dt,positive_upper (x:=d) (by dsimp only [d];decide +kernel) (2^353) t]
    ring
  constructor
  · rw [hd]
    calc
      upper (third d+512*(9*2^353)*t) = upper (third d)+(9*(512*(9*2^353)))*t :=
        positive_upper (by dsimp only [d];decide +kernel) _ t
      _ = start+(2^362*81)*t := by
        rw [show upper (third d)=start by dsimp only [d];decide +kernel]
        ring
  · rw [←ht]
    calc
      upper (seed+modulus*t) = upper seed+(9*modulus)*t := positive_upper (by decide +kernel) _ t
      _ = _ := by unfold modulus;ring

/-- On the specified binary cofactor class the third callback has an
actual upper-arm contact at clocks 362 and 344. -/
theorem bridge {w B C Z Y A D : ℕ} (chain : ExactChain 245 0 w B C Z)
    (terminal : TerminalRun 0 Z Y) (near : 2^31∣3^234*w+7)
    (donor : Return 59 9 Y A D) :
    T^[362] (upper (third D))=T^[344] (upper Y) := by
  have dy := binary chain terminal near
  have mass := aux_mass donor
  have ter : Y ≡ seed [MOD 3^59] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (3^59).Coprime 512)
    apply Nat.ModEq.add_right_cancel' 1
    exact (Nat.modEq_zero_iff_dvd.mpr ⟨D+1,mass.symm⟩).trans
      (by decide +kernel : 0 ≡ 512*seed+1 [MOD 3^59])
  have whole : Y ≡ seed [MOD modulus] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : (2^344).Coprime (3^59))).mp ⟨dy,ter⟩
  have residue : Y%modulus=seed := (show Y%modulus=seed%modulus from whole).trans
    (by decide +kernel)
  let t := Y/modulus
  have ht : seed+modulus*t=Y := by
    simpa only [residue] using Nat.mod_add_div Y modulus
  obtain ⟨av,bv⟩ := starts ht mass
  rw [av,bv,line (dvd_mul_right ..),line (dvd_mul_right ..),replay.1]
  rw [Nat.mul_div_cancel_left _ (by positivity),Nat.mul_div_cancel_left _ (by positivity),replay.2]

private theorem drop {a b c : ℕ} (eqn : a+c=b+1) (gain : 1<c) : a<b := by omega

private theorem third_phase {x : ℕ} (ad : x%9=8) : 0<third x ∧ third x%9=1 := by
  unfold third upper
  omega

/-- Both sides of the third callback and its literal full-tariff price. -/
theorem third_data {w B C Z Y A D : ℕ} (chain : ExactChain 245 0 w B C Z)
    (terminal : TerminalRun 0 Z Y) (near : 2^31∣3^234*w+7)
    (donor : Return 59 9 Y A D) :
    0<third D ∧ third D%9=1 ∧ tariff*third D<Y ∧ V (third D)<V B ∧
    T^[9] (third D)=upper D ∧ T^[362] (upper (third D))=T^[344] (upper Y) := by
  have m := aux_mass donor
  have dphase := donor.auxiliary_phase
  have coefficient : 512*(1769481*512*9)≤3^59 := by decide +kernel
  have md : 3^59*D<512*Y := drop (by simpa only [Nat.mul_add,Nat.mul_one] using m)
    (by decide +kernel : 1<3^59)
  have crude : (1769481*512*9)*D<Y := by
    apply Nat.lt_of_mul_lt_mul_left (a:=512)
    exact (show 512*((1769481*512*9)*D)=(512*(1769481*512*9))*D by ring).le.trans_lt
      ((Nat.mul_le_mul_right D coefficient).trans_lt md)
  have price : tariff*third D<Y := by
    exact (Nat.mul_le_mul_left 1769481 (Nat.mul_le_mul_left 512 (Nat.sub_le (9*D) 1))).trans_lt
      (by simpa only [Nat.mul_assoc] using crude)
  have descent : Y<B := (terminal.run.le.trans chain.run.le).trans_lt chain.first.same_pair.smaller
  have rank := (rank_bounds (third D)).2.trans_lt ((price.trans descent).trans_le (rank_bounds B).1)
  exact ⟨(third_phase dphase).1,(third_phase dphase).2,price,rank,shortcutFork_halvings 9 (upper D),
    bridge chain terminal near donor⟩

/-- The two calls at A and at the third positive label suffice, without
calling the induction hypothesis at the terminal or the other donor. -/
theorem close {w B C Z Y A D : ℕ} (chain : ExactChain 245 0 w B C Z)
    (terminal : TerminalRun 0 Z Y) (near : 2^31∣3^234*w+7)
    (donor : Return 59 9 Y A D) {P : ℕ→Prop} (inv : Invariant P)
    (callA : P A ↔ P (upper A)) (callThird : P (third D) ↔ P (upper (third D))) :
    P B ↔ P (upper B) := by
  obtain ⟨_,_,_,_,left,right⟩ := third_data chain terminal near donor
  apply ((terminal.original chain).1.agreement inv).mpr
  calc
    P Y ↔ P A := of_meet inv ⟨0,3*59+9,(clock donor).symm⟩
    _ ↔ P (upper A) := callA
    _ ↔ P (upper D) := of_meet inv ⟨3*59,0,donor.upper_arm⟩
    _ ↔ P (third D) := of_meet inv ⟨0,9,left.symm⟩
    _ ↔ P (upper (third D)) := callThird
    _ ↔ P (upper Y) := of_meet inv ⟨362,344,right⟩

/-- Ordinary meeting at both cheaper original labels suffices for
ordinary meeting at the starting pair. -/
theorem meeting_of {w B C Z Y A D : ℕ} (chain : ExactChain 245 0 w B C Z)
    (terminal : TerminalRun 0 Z Y) (near : 2^31∣3^234*w+7) (donor : Return 59 9 Y A D)
    (a : Meet A (upper A)) (h : Meet (third D) (upper (third D))) : Meet B (upper B) :=
  (close chain terminal near donor (component B) (of_meet (component B) a)
    (of_meet (component B) h)).mp ⟨0,0,rfl⟩

#print axioms bridge
#print axioms third_data
#print axioms close
#print axioms meeting_of
end CollatzConjecture.OriginalTwoDonorBridge
