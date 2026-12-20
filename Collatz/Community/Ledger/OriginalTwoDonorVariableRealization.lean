import Collatz.Community.Ledger.OriginalTwoDonorVariableBridge

/-! # Two cheaper callbacks at every lower donor height from 48 onward -/
namespace CollatzConjecture.OriginalTwoDonorVariableRealization

open Function
open OriginalSinglePairReduction (upper Invariant)
open OriginalParentReturnWords (Meet)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalPositiveCenterTwoBlock (Return)
open OriginalTwoDonorVariableBridge (callback contact upper_contact)
open OriginalSignedWallIterationTariff (tariff)
open OriginalSignedWallFixedGradeDelay (Apart)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open private callback_mass from Collatz.Community.Ledger.OriginalTwoDonorVariableBridge
open private phase_finish from Collatz.Community.Ledger.OriginalTwoDonorUniformBridge
open private clock from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
open private of_meet component from Collatz.Community.Ledger.OriginalSinglePairReduction
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private prefix_replay from Collatz.Community.Ledger.OriginalSignedWallInverseClocks
local notation "T" => shortcutStep
set_option exponentiation.threshold 1024
set_option Elab.async false

private theorem data {h v Y : ℕ} (vp : 0<v) (mass : 3^(144+3*h)*v=2^27*Y+1) :
    0<callback h v ∧ callback h v%9=1 ∧ tariff*callback h v<Y := by
  let u:=3^(3*h)*v
  have up : 0<u := by dsimp only [u];positivity
  have smaller : callback h v≤OriginalTwoDonorUniformBridge.callback u := by
    unfold callback OriginalTwoDonorUniformBridge.callback
    apply Nat.sub_le_sub_right
    calc
      2^(132+3*h)*(3^12*v) = (2^(3*h))*(2^132*(3^12*v)) := by rw [pow_add];ring
      _ ≤ (3^(3*h))*(2^132*(3^12*v)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
      _ = _ := by dsimp only [u];ring
  have paid:=(OriginalTwoDonorUniformBridge.callback_data up (Y:=Y) (by
    dsimp only [u];rw [←Nat.mul_assoc,←pow_add];exact mass)).2.2
  have hm:=callback_mass (h:=h) vp
  have base : 72≤(2:ℕ)^(132+3*h) :=
    (by decide +kernel : 72≤2^132).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have floor : 72≤callback h v+71 := hm ▸ base.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have nine : 9∣callback h v+71 := hm ▸
    (show 9∣3^12 by decide +kernel).trans (dvd_mul_of_dvd_right (dvd_mul_right _ v) _)
  exact ⟨(phase_finish floor nine).1,(phase_finish floor nine).2,(Nat.mul_le_mul_left tariff smaller).trans_lt paid⟩

structure Reduction (k Y A D H : ℕ) : Prop where
  lower : Return k 27 Y A D
  positive : 0<H
  admitted : H%9=1
  price : tariff*H<Y
  to_terminal : T^[3*k+18] H=T^[3] (upper Y)
  to_residual : T^[3*k-12] (upper H)=upper D

theorem of_return {k Y A D : ℕ} (height : 48≤k) (donor : Return k 27 Y A D) (phase : Y%8=7) :
    ∃ H, Reduction k Y A D H := by
  let h:=k-48
  have triple : 3*k=144+3*h := by dsimp only [h];omega
  have double : 2*k=96+2*h := by dsimp only [h];omega
  obtain ⟨v,vp,mass,_,hd⟩:=donor.cofactor
  rw [triple] at mass
  obtain ⟨pos,ad,price⟩:=data vp mass
  exact ⟨callback h v,donor,pos,ad,price,by rw [show 3*k+18=162+3*h by omega];exact contact vp mass phase,
    by rw [show 3*k-12=132+3*h by omega,hd,double];exact upper_contact vp⟩

theorem at_terminal {Z Y A D r k : ℕ} (height : 48≤k) (term : TerminalRun r Z Y)
    (donor : Return k 27 Y A D) : ∃ H, Reduction k Y A D H :=
  of_return height donor (by have h:=term.profile;omega)

theorem Reduction.prices {d k₀ w B C Z r k Y A D H : ℕ} (h : Reduction k Y A D H)
    (chain : ExactChain d k₀ w B C Z) (terminal : TerminalRun r Z Y) : V A<V B ∧ V H<V B := by
  have descend : Y<B := (terminal.run.le.trans chain.run.le).trans_lt chain.first.same_pair.smaller
  exact ⟨(rank_bounds A).2.trans_lt ((h.lower.lower_price.trans descend).trans_le (rank_bounds B).1),
    (rank_bounds H).2.trans_lt ((h.price.trans descend).trans_le (rank_bounds B).1)⟩

theorem Reduction.close {d k₀ w B C Z r k Y A D H : ℕ} (h : Reduction k Y A D H)
    (chain : ExactChain d k₀ w B C Z) (terminal : TerminalRun r Z Y)
    {P : ℕ→Prop} (inv : Invariant P) (first : P A ↔ P (upper A))
    (second : P H ↔ P (upper H)) : P B↔P (upper B) := by
  apply ((terminal.original chain).1.agreement inv).mpr
  calc
    P Y ↔ P A := of_meet inv ⟨0,_,(clock h.lower).symm⟩
    _ ↔ P (upper A) := first
    _ ↔ P (upper D) := of_meet inv ⟨3*k,0,h.lower.upper_arm⟩
    _ ↔ P (upper H) := of_meet inv ⟨0,3*k-12,h.to_residual.symm⟩
    _ ↔ P H := second.symm
    _ ↔ P (upper Y) := of_meet inv ⟨3*k+18,3,h.to_terminal⟩

theorem Reduction.meeting_of {d k₀ w B C Z r k Y A D H : ℕ} (h : Reduction k Y A D H)
    (chain : ExactChain d k₀ w B C Z) (terminal : TerminalRun r Z Y)
    (a : Meet A (upper A)) (second : Meet H (upper H)) : Meet B (upper B) :=
  (h.close chain terminal (component B) (of_meet (component B) a)
    (of_meet (component B) second)).mp ⟨0,0,rfl⟩

theorem cofinal (d k₀ r k N : ℕ) (deep : 244≤d) (height : 48≤k) :
    ∃ a<3^(3*k+2), a ≡ 82 [MOD 243] ∧ ∀ L, ∃ w>L, Odd w ∧ ∃ B C Z Y A D H,
      L<B ∧ L<Y ∧ S B ∧ S C ∧ ExactChain d k₀ w B C Z ∧ TerminalRun r Z Y ∧
      Y ≡ a [MOD 3^(3*k+2)] ∧ Apart B (N+52) ∧ Apart Y N ∧
      Reduction k Y A D H ∧ V A<V B ∧ V H<V B := by
  obtain ⟨a,small,near,use⟩:=OriginalPositiveCenterTwoBlock.address_class
    (m:=27) (n:=3*k) (H:=5) (b:=82) (by omega) (by decide +kernel)
  refine ⟨a,small,near,?_⟩
  intro L
  have lower : a ≡ 1 [MOD 27] := (near.of_dvd (by decide : 27∣3^5)).trans (by decide)
  have grade:=grade_of_class (s:=3) (by decide) (grade_centers (b:=1) (Or.inl rfl)) lower
  obtain ⟨w,wb,odd,B,C,Z,Y,big,chain,delay,term,yp,phase⟩:=
    OriginalSignedWallExitTerminalClass.cofinal_final d k₀ r (3*k+2) a (N+52) L deep (by omega) grade
  obtain ⟨v,vp,mass,ad⟩:=use Y phase
  have donor:=OriginalPositiveCenterTwoBlock.at_cofactor (k:=k) (m:=27) (by omega) vp mass ad
  obtain ⟨H,h⟩:=at_terminal height term donor
  obtain ⟨pA,pH⟩:=h.prices chain term
  exact ⟨w,wb,odd,B,C,Z,Y,_,_,H,big,yp,chain.first.parent_sparse,chain.first.child_sparse,
    chain,term,phase,delay,(prefix_replay chain term).apart delay,h,pA,pH⟩

#print axioms at_terminal
#print axioms Reduction.meeting_of
#print axioms cofinal
end CollatzConjecture.OriginalTwoDonorVariableRealization
