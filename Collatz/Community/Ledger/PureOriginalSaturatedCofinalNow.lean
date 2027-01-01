import Collatz.Community.Ledger.PureOriginalSaturatedOneArmNow
import Collatz.Community.Ledger.PureOriginalDirectSixRowsCofinalNow

namespace CollatzConjecture.PureOriginalSaturatedCofinalNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B parent_fee)
open UniversalIntegerRelay (W)
open OriginalInverseAdaptiveRootNow (g Y endpoint)
open OriginalDirectSixRowsNow (C row)
open PureOriginalSaturatedOneArmNow (one_arm)
open private shift_mod pow_dvd extract_phase select_grade split_three from Collatz.Community.Ledger.PureOriginalDirectSixRowsCofinalNow
set_option maxHeartbeats 4000000

/-- Both physical price bands are part of the conclusion, including for
small d. The common-label payment is conditional on d>=101. -/
def JointBand (sameRow : Bool) (d t I J : ℕ) : Prop :=
    I < a t ∧ J < a t ∧
    ∃ CL CU : ℕ, 0 < CU ∧ CU < CL ∧
      CL%576=row sameRow ∧ CU%576=row sameRow ∧ CL%9=1 ∧ CU%9=1 ∧
      W CL=81000*CL ∧ W CU=81000*CU ∧
      B t < 2*2^(d+1)*CU ∧ 2^(d+1)*CU < B t ∧ B t < 2*2^d*CL ∧ 2^d*CL < B t ∧
      W CU < W CL ∧ W CL < W (B t) ∧
      shortcutStep^[I] CL=B t ∧ shortcutStep^[J] CU=9*B t-1 ∧
      (101 ≤ d → ∀ P : ℕ → Prop, (∀ j,P j ↔ P (shortcutStep j)) →
        TriplingAgreementBelowWith W P (B t) →
        (P (B t) ↔ P 1) ∧ (P (9*B t-1) ↔ P 1))

/-- Two distinct actual W1 donors, both original caller clocks zero.
The linear depth survives the second refinement. -/
theorem both_ternary_band (sameRow : Bool) (d q r : ℕ) :
    ∃ r' H I J : ℕ, r ≤ r' ∧ r' < r+4*3^H ∧ r' ≡ r [MOD 3^q] ∧ q ≤ H ∧
      H ≤ 36*q+14*d+261 ∧
      I ≤ 9*q+2*d+55 ∧ J ≤ 54*q+20*d+390 ∧
      ∀ v : ℕ, JointBand sameRow d (r'+3^H*v) I J := by
  obtain ⟨rL,HL,I,hrL,periodL,rbL,phL,hHL,HLbound,Ibound,lo⟩ :=
    one_arm sameRow false d q r
  obtain ⟨rU,HU,J,hrU,periodU,rbU,phU,hHU,HUbound,Jbound,hi⟩ :=
    one_arm sameRow true (d+1) HL rL
  have hPow3 : (3:ℕ)^HL ≤ 3^HU := Nat.pow_le_pow_right (by decide) hHU
  have rb : rU < r+4*3^HU := by omega
  have ph : rU ≡ r [MOD 3^q] := (phU.of_dvd (pow_dvd hHL)).trans phL
  have bH : HU ≤ 36*q+14*d+261 := by omega
  have bJ : J ≤ 54*q+20*d+390 := by omega
  refine ⟨rU,HU,I,J,le_trans hrL hrU,rb,ph,le_trans hHL hHU,bH,Ibound,bJ,?_⟩
  intro v
  let t := rU+3^HU*v
  have ht : t=rU+3^HU*v := rfl
  have htL : t ≡ rL [MOD 3^HL] := by
    rw [ht]
    exact ((shift_mod rU (3^HU) v).of_dvd (pow_dvd hHU)).trans phU
  have htl : rL ≤ t := by rw [ht];omega
  obtain ⟨vL,hvL⟩ := extract_phase htl htL
  obtain ⟨iLt,zL,pL,resL,unL,feeL,flL,shL,conL,lblL⟩ := lo vL
  obtain ⟨jLt,zU,pU,resU,unU,feeU,flU,shU,conU,lblU⟩ := hi v
  rw [←hvL] at iLt flL shL conL lblL
  rw [←ht] at jLt flU shU conU lblU
  let CL := C sameRow zL
  let CU := C sameRow zU
  have shU' : 2*2^d*CU < B t := by
    dsimp [CU]
    have h := shU
    rw [pow_succ] at h
    simpa only [mul_comm (2:ℕ) (2^d)] using h
  have nest : CU < CL := by
    by_contra! bad
    have h := Nat.mul_le_mul_left (2*2^d) bad
    change 2*2^d*C sameRow zL ≤ 2*2^d*C sameRow zU at h
    dsimp [CU] at shU'
    omega
  have hCL : CL < B t := by
    have hp : 1 ≤ (2:ℕ)^d := by
      have h : 0 < (2:ℕ)^d := by positivity
      exact h
    have h := Nat.mul_le_mul_right CL hp
    rw [one_mul] at h
    exact h.trans_lt shL
  change JointBand sameRow d t I J
  refine ⟨iLt,jLt,CL,CU,pU,nest,resL,resU,unL,unU,feeL,feeU,flU,shU,flL,shL,?_,?_,?_,?_,?_⟩
  · rw [feeU,feeL]
    exact Nat.mul_lt_mul_of_pos_left nest (by decide)
  · rw [feeL]
    change 81000*C sameRow zL < W (B t)
    change 81000*C sameRow zL < EvenCoverActualParent.W (B t)
    rw [parent_fee]
    exact Nat.mul_lt_mul_of_pos_left hCL (by decide)
  · simpa [CL,endpoint] using conL
  · simpa [CU,endpoint] using conU
  · intro hd P inv below
    exact ⟨by simpa [endpoint] using lblL hd P inv below,
      by simpa [endpoint] using lblU (by omega) P inv below⟩

/-- Whole refined cylinder matching any modulus 3^q*N0. We retain the
linear-depth bound and both independent original donor clock bounds. -/
theorem both_residue_band (sameRow : Bool) (d q N0 R : ℕ) (hN : 0 < N0)
    (hc : Nat.Coprime N0 3) :
    ∃ r H I J : ℕ, R ≤ r ∧ r < R+5*(3^H*N0) ∧ q ≤ H ∧
      (r ≡ R [MOD 3^q]) ∧ (r ≡ R [MOD N0]) ∧
      H ≤ 36*q+14*d+261 ∧ I ≤ 9*q+2*d+55 ∧
      J ≤ 54*q+20*d+390 ∧
      ∀ v : ℕ, JointBand sameRow d (r+3^H*N0*v) I J := by
  obtain ⟨r0,H,I,J,hr0,rb,ph,hH,bH,bI,bJ,ready⟩ := both_ternary_band sameRow d q R
  obtain ⟨j,jlt,hj⟩ := select_grade N0 H r0 R hN hc
  have hmul := Nat.mul_lt_mul_of_pos_left jlt (show 0 < (3:ℕ)^H by positivity)
  have hb : r0+3^H*j < R+(N0+4)*3^H := by
    rw [Nat.add_mul,mul_comm N0]
    omega
  have hb' : r0+3^H*j < R+5*(3^H*N0) := by
    have h : N0+4 ≤ 5*N0 := by omega
    have h' := Nat.mul_le_mul_right ((3:ℕ)^H) h
    have e : (5*N0)*3^H=5*(3^H*N0) := by ring
    rw [e] at h'
    omega
  refine ⟨r0+3^H*j,H,I,J,by omega,hb',hH,?_,hj,bH,bI,bJ,?_⟩
  · exact ((shift_mod r0 (3^H) j).of_dvd (pow_dvd hH)).trans ph
  intro v
  have eq : r0+3^H*j+3^H*N0*v=r0+3^H*(j+N0*v) := by ring
  rw [eq]
  exact ready (j+N0*v)

/-- The final period is singly exponential in the input ternary depth,
with explicit exponent linear in q and desired shrink. -/
theorem every_congruence_band (sameRow : Bool) (d N R : ℕ) (hN : 0 < N) :
    ∃ q N0 r M I J : ℕ, 0 < N0 ∧ Nat.Coprime N0 3 ∧ N=3^q*N0 ∧
      R ≤ r ∧ r < R+5*M ∧ 0 < M ∧ N∣M ∧ r ≡ R [MOD N] ∧
      M ≤ 3^(36*q+14*d+261)*N0 ∧
      I ≤ 9*q+2*d+55 ∧ J ≤ 54*q+20*d+390 ∧
      ∀ v : ℕ, JointBand sameRow d (r+M*v) I J := by
  obtain ⟨q,N0,h0,hc,he⟩ := split_three N hN
  obtain ⟨r,H,I,J,hr,rb,hH,ph3,ph0,bH,bI,bJ,ready⟩ :=
    both_residue_band sameRow d q N0 R h0 hc
  have hd : N∣3^H*N0 := by
    rw [he]
    obtain ⟨z,hz⟩ := pow_dvd hH
    exact ⟨z,by rw [hz];ring⟩
  have hcop : Nat.Coprime (3^q) N0 := hc.symm.pow_left _
  have hp : r ≡ R [MOD N] := by
    rw [he]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨ph3,ph0⟩
  have hM := Nat.mul_le_mul_right N0 (Nat.pow_le_pow_right (by decide : 1 ≤ (3:ℕ)) bH)
  exact ⟨q,N0,r,3^H*N0,I,J,h0,hc,he,hr,rb,by positivity,hd,hp,hM,bI,bJ,ready⟩

#print axioms both_ternary_band
#print axioms both_residue_band
#print axioms every_congruence_band
end CollatzConjecture.PureOriginalSaturatedCofinalNow
