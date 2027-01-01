import Collatz.Community.Ledger.PureOriginalNarrowBandNow
import Collatz.Community.Ledger.PureHybridBoundaryLinearNow

namespace CollatzConjecture.PureHybridBoundaryCRTLinearNow
open Function Classical TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)
open EvenCoverActualParent (W cost)
open PreparedExactWalletNow (kappa)
open PureHybridLowerTightBandNow (tightDepth depth_bounds)
open PureHybridBoundaryPhysicalNow (boundaryUpper)
open PureHybridBoundaryLinearNow (select_boundary)
open PureOriginalNarrowBandNow (narrow_arm)
open private select_phase add_multiple_mod from Collatz.Community.Ledger.PureDirectDyadicRefinement
noncomputable section
set_option maxHeartbeats 7000000

private def key (d : ℕ) : ℕ :=
  if d%6=2 then d+2 else if d%6=3 ∨ d%6=5 then d+1 else d

private theorem key_at (t d : ℕ) (hr : tightDepth d≤a t) :
    tightDepth d-kappa (a t-tightDepth d)=key d := by
  have ha : a t=812+66*t := rfl
  have hmod : a t%6=2 := by omega
  let e := a t-tightDepth d
  have hs : e+tightDepth d=a t := by dsimp [e];omega
  change tightDepth d-kappa e=key d
  have hd : d%6=0 ∨ d%6=1 ∨ d%6=2 ∨ d%6=3 ∨ d%6=4 ∨ d%6=5 := by omega
  rcases hd with h|h|h|h|h|h <;>
    simp [tightDepth,key,h] at hs ⊢ <;> unfold kappa <;> split_ifs <;> omega

/-- Every coarse progression, not just a ternary progression, has a
compact whole refinement with sharp full inherited payment and a
deterministically bounded lower parent clock. The selected lower phase
is nonempty; no probabilistic lower mass estimate is claimed here. -/
theorem cofinal_from_narrow (depthLimit clockLimit : ℕ→ℕ→ℕ)
    (direct : ∀ D q r : ℕ,
      ∃ r' H I : ℕ, r≤r' ∧ 3^H≤r' ∧ r'<r+2*3^H ∧
      r'≡r [MOD 3^q] ∧ q≤H ∧ H ≤ depthLimit q D ∧ I ≤ clockLimit q D ∧
      ∀ v : ℕ,
        let t := r'+3^H*v
        I<a t ∧ ∃ z : ℕ,
          0<OriginalDirectSixRowsNow.C true z ∧
          OriginalDirectSixRowsNow.C true z%576=OriginalDirectSixRowsNow.row true ∧
          OriginalDirectSixRowsNow.C true z%9=1 ∧
          W (OriginalDirectSixRowsNow.C true z)=81000*OriginalDirectSixRowsNow.C true z ∧
          33*B t<64*(2^D*OriginalDirectSixRowsNow.C true z) ∧
          32*(2^D*OriginalDirectSixRowsNow.C true z)<17*B t ∧
          shortcutStep^[I] (OriginalDirectSixRowsNow.C true z)=OriginalInverseAdaptiveRootNow.Y true t)
    (d m q N0 r : ℕ) (hd : 2≤d) (hN : 0<N0)
    (hc2 : Nat.Coprime N0 2) (hc3 : Nat.Coprime N0 3) :
    ∃ r' h H I D : ℕ, d+100≤D ∧ D≤d+102 ∧
      r≤r' ∧ r'≡r [MOD 3^q] ∧ r'% (2^m*N0)=r%(2^m*N0) ∧
      q≤h ∧ h ≤ depthLimit q D ∧ I ≤ clockLimit q D ∧
      2*H≤29*m+23*d+519 ∧ 2*(m+3+H)≤31*m+23*d+525 ∧
      r'<r+3^q*(d+84)+3^h*(2^m*N0*2^H+1) ∧
      ∀ v : ℕ,
        let t := r'+3^h*N0*2^(m+H)*v
        let e := a t-tightDepth d
        I<a t ∧ ∃ U j : ℕ,
          0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
          2^d*C e<B t ∧ B t<2^(d+3)*C e ∧
          0<U ∧ W U=81000*U ∧ B t<2^(D+1)*U ∧
          32*(2^D*U)<17*B t ∧ cost*U<W (C e) ∧
          W U<W (C e) ∧ W (C e)<W (B t) ∧ shortcutStep^[I] U=9*B t-1 ∧
          j+d≤a t+(m+3+H) ∧ shortcutStep^[j] (C e)=shortcutStep^[a t+(m+3+H)] (B t) ∧
          (∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
            TriplingAgreementBelowWith W P (B t) → (P (B t)↔P (9*B t-1))) := by
  let D := key d+100
  have hD : d+100≤D ∧ D≤d+102 := by dsimp [D,key];split_ifs <;> omega
  let r0 := r+3^q*(d+84)
  have hr0 : r≤r0 := by dsimp [r0];omega
  have phase0 : r0≡r [MOD 3^q] := add_multiple_mod _ _ _ _ (dvd_refl _)
  obtain ⟨s,h,I,hrs,per,rb,phase,hq,hh,hI,up⟩ := direct D q r0
  let P := (2:ℕ)^m*N0
  have pp : 0<P := by dsimp [P];positivity
  have cp : Nat.Coprime P (3^h) := by
    dsimp [P]
    exact ((((show Nat.Coprime 3 2 by decide).pow_right m).mul_right hc3.symm).symm).pow_right h
  obtain ⟨z,hz,zmod⟩ := select_phase P (3^h) s (r%P) pp cp (Nat.mod_lt _ pp)
  let s1 := s+3^h*z
  let N := 3^h*N0
  have co : Nat.Coprime N 2 := by
    dsimp [N]
    exact (((show Nat.Coprime 2 3 by decide).pow_right h).mul_right hc2.symm).symm
  have headroom : tightDepth d+64≤a s1 := by
    have hn := depth_bounds d
    have hp0 : 0<(3:ℕ)^q := by positivity
    have hp : 1≤(3:ℕ)^q := by omega
    have hm := Nat.mul_le_mul_right (d+84) hp
    simp only [one_mul] at hm
    dsimp [r0] at hrs
    dsimp [s1,a]
    omega
  have every : ∀ i : ℕ, ∃ U : ℕ,
      let t := PurePreparedDensityFiniteNow.grade m s1 N i
      I<a t ∧ 0<U ∧ W U=81000*U ∧ B t<2^(D+1)*U ∧
      32*(2^D*U)<17*B t ∧ shortcutStep^[I] U=9*B t-1 := by
    intro i
    let v := z+P*i
    have ht : PurePreparedDensityFiniteNow.grade m s1 N i=s+3^h*v := by dsimp [PurePreparedDensityFiniteNow.grade,s1,N,P,v];ring
    obtain ⟨clock,w,pos,res,un,fee,lo,hi,hit⟩ := up v
    change 33*B (s+3^h*v)<64*(2^D*OriginalDirectSixRowsNow.C true w) at lo
    have lb : B (s+3^h*v)<2^(D+1)*OriginalDirectSixRowsNow.C true w := by
      rw [pow_succ,show (2:ℕ)^D*2*OriginalDirectSixRowsNow.C true w=
        2*(2^D*OriginalDirectSixRowsNow.C true w) by ring]
      omega
    rw [OriginalInverseAdaptiveRootNow.endpoint] at hit
    simp at hit
    refine ⟨OriginalDirectSixRowsNow.C true w,?_⟩
    rw [ht]
    exact ⟨clock,pos,fee,lb,hi,hit⟩
  choose U hU using every
  have supplied : boundaryUpper d m s1 N U (fun _=>I) := by
    intro i
    let t := PurePreparedDensityFiniteNow.grade m s1 N i
    have hge : a s1≤a t := by dsimp [t,PurePreparedDensityFiniteNow.grade,a];omega
    have hk := key_at t d (by omega)
    obtain ⟨clock,pos,fee,lb,hi,hit⟩ := hU i
    change 0<U i ∧ W (U i)=81000*U i ∧
      B t<2^(tightDepth d-kappa (a t-tightDepth d)+101)*U i ∧
      32*(2^(tightDepth d-kappa (a t-tightDepth d)+100)*U i)<17*B t ∧
      shortcutStep^[I] (U i)=9*B t-1
    rw [hk]
    exact ⟨pos,fee,by simpa [D,Nat.add_assoc] using lb,by simpa [D] using hi,hit⟩
  obtain ⟨H,b,hH,hb,hK,hall⟩ := select_boundary d m s1 N U (fun _=>I)
    hd headroom co supplied
  have binary : 2*H≤29*m+23*d+519 := by omega
  let r' := s1+2^m*N*b
  have rge : r≤r' := by dsimp [r',s1];omega
  have re : r'=s+3^h*(z+P*b) := by dsimp [r',s1,N,P];ring
  have dv : 3^q∣3^h := ⟨3^(h-q),by rw [←pow_add,show q+(h-q)=h by omega]⟩
  have phase' : r'≡r [MOD 3^q] := by
    rw [re]
    exact (show Nat.ModEq (3^q) (s+3^h*(z+P*b)) s from
      add_multiple_mod _ _ _ _ dv).trans (phase.trans phase0)
  have modP : r'%P=r%P := by
    have eq : r'=s1+P*(3^h*b) := by dsimp [r',N,P];ring
    rw [eq,add_multiple_mod _ _ _ _ (dvd_refl _)]
    exact zmod
  have compact : r'<r0+3^h*(P*2^H+1) := by
    have h1 := Nat.mul_le_mul_left P (show b+1≤2^H by omega)
    rw [Nat.mul_add,mul_one] at h1
    have h2 : z+P*b+2≤P*2^H+1 := by omega
    calc
      r' = s+3^h*(z+P*b) := re
      _ < (r0+2*3^h)+3^h*(z+P*b) := Nat.add_lt_add_right rb _
      _ = r0+3^h*(z+P*b+2) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
  refine ⟨r',h,H,I,D,hD.1,hD.2,rge,phase',modP,hq,hh,hI,binary,hK,compact,?_⟩
  intro v
  let i := b+2^H*v
  let t := r'+3^h*N0*2^(m+H)*v
  have ht : PurePreparedDensityFiniteNow.grade m s1 N i=t := by dsimp [PurePreparedDensityFiniteNow.grade,i,t,r',N];rw [pow_add];ring
  have good := hall v
  dsimp only at good
  rw [ht] at good
  obtain ⟨lp,lu,lf,ls,lb,up,uf,ub,us,pay,wo,wB,hit,⟨j,jcap,jhit⟩,label⟩ := good
  have hu := hU i
  dsimp only at hu
  rw [ht] at hu
  exact ⟨hu.1,U i,j,lp,lu,lf,ls,lb,up,uf,hu.2.2.2.1,hu.2.2.2.2.1,
    pay,wo,wB,hit,jcap,jhit,label⟩

/-- Instantiate the generic integration with the checked baseline band compiler. -/
theorem cofinal_linear (d m q N0 r : ℕ) (hd : 2≤d) (hN : 0<N0)
    (hc2 : Nat.Coprime N0 2) (hc3 : Nat.Coprime N0 3) :
    ∃ r' h H I D : ℕ, d+100≤D ∧ D≤d+102 ∧
      r≤r' ∧ r'≡r [MOD 3^q] ∧ r'% (2^m*N0)=r%(2^m*N0) ∧
      q≤h ∧ h≤6*q+2*D+1679 ∧ I≤9*q+2*D+2657 ∧
      2*H≤29*m+23*d+519 ∧ 2*(m+3+H)≤31*m+23*d+525 ∧
      r'<r+3^q*(d+84)+3^h*(2^m*N0*2^H+1) ∧
      ∀ v : ℕ,
        let t := r'+3^h*N0*2^(m+H)*v
        let e := a t-tightDepth d
        I<a t ∧ ∃ U j : ℕ,
          0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
          2^d*C e<B t ∧ B t<2^(d+3)*C e ∧
          0<U ∧ W U=81000*U ∧ B t<2^(D+1)*U ∧
          32*(2^D*U)<17*B t ∧ cost*U<W (C e) ∧
          W U<W (C e) ∧ W (C e)<W (B t) ∧ shortcutStep^[I] U=9*B t-1 ∧
          j+d≤a t+(m+3+H) ∧ shortcutStep^[j] (C e)=shortcutStep^[a t+(m+3+H)] (B t) ∧
          (∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
            TriplingAgreementBelowWith W P (B t) → (P (B t)↔P (9*B t-1))) :=
  cofinal_from_narrow (fun q D => 6*q+2*D+1679) (fun q D => 9*q+2*D+2657)
    (fun D q r => narrow_arm true true D q r) d m q N0 r hd hN hc2 hc3

#print axioms cofinal_from_narrow
#print axioms cofinal_linear
end
end CollatzConjecture.PureHybridBoundaryCRTLinearNow
