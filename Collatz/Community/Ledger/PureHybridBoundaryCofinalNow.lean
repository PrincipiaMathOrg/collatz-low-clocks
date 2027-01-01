import Collatz.Community.Ledger.PureOriginalNarrowBandNow
import Collatz.Community.Ledger.PureHybridBoundaryPhysicalNow

namespace CollatzConjecture.PureHybridBoundaryCofinalNow
open Function Classical TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)
open EvenCoverActualParent (W cost)
open PreparedExactWalletNow (kappa)
open PureHybridLowerTightBandNow (tightDepth depth_bounds)
open PureHybridBoundaryPhysicalNow (boundaryUpper boundary_hybrid_cylinders)
open PureOriginalNarrowBandNow (narrow_arm)
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

def key (d : ℕ) : ℕ :=
  if d%6=2 then d+2 else if d%6=3 ∨ d%6=5 then d+1 else d

def lowH (d : ℕ) : ℕ := 16384*(27+(tightDepth d-4)+16384)
def Q (d : ℕ) : ℕ := 24+(lowH d+157)
def L (d : ℕ) : ℕ := 3+Q d

theorem key_identity (t d : ℕ) (hr : tightDepth d≤a t) :
    tightDepth d-kappa (a t-tightDepth d)=key d := by
  have ha : a t=812+66*t := rfl
  have hmod : a t%6=2 := by omega
  let e := a t-tightDepth d
  have hs : e+tightDepth d=a t := by dsimp [e];omega
  change tightDepth d-kappa e=key d
  have hd : d%6=0 ∨ d%6=1 ∨ d%6=2 ∨ d%6=3 ∨ d%6=4 ∨ d%6=5 := by omega
  rcases hd with h|h|h|h|h|h <;>
    simp [tightDepth,key,h] at hs ⊢ <;> unfold kappa <;> split_ifs <;> omega

theorem linear_clock (d : ℕ) :
    0<lowH d ∧
    16*((27+(tightDepth d-4):ℕ):ℝ)+16*Real.sqrt (lowH d:ℝ)≤(lowH d:ℝ)/512 := by
  let J := 27+(tightDepth d-4)
  let H := lowH d
  have hH : H=16384*(J+16384) := rfl
  have hp : 0<H := by omega
  have h1 : (16384:ℝ)^2≤(H:ℝ) := by
    have hn : 16384*16384≤H := by omega
    exact_mod_cast hn
  have h2 : 16384*(J:ℝ)≤(H:ℝ) := by
    have hn : 16384*J≤H := by omega
    exact_mod_cast hn
  have hh : 0≤Real.sqrt (H:ℝ) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (show 0≤(H:ℝ) by positivity)
  have root : 16384≤Real.sqrt (H:ℝ) := by
    by_contra! bad
    have hmul := mul_pos (sub_pos.mpr bad)
      (show 0<(16384:ℝ)+Real.sqrt (H:ℝ) by linarith)
    nlinarith only [hmul,hsq,h1]
  have hs : 16384*Real.sqrt (H:ℝ)≤(H:ℝ) := by
    have hm := mul_nonneg (sub_nonneg.mpr root) hh
    nlinarith only [hm,hsq]
  exact ⟨hp,by change 16*(J:ℝ)+16*Real.sqrt (H:ℝ)≤(H:ℝ)/512;linarith⟩

/-- Keep the huge specialized clock out of the real arithmetic proof. -/
private theorem card_lt_of_rate (R : Finset ℕ) (Q J H b₀ : ℕ)
    (hm : (3/(64*(2:ℝ)^b₀))*Real.exp (-512*((J:ℝ)^2/(H:ℝ)+1))
        ≤1-(R.card:ℝ)/(2:ℝ)^Q) : R.card<2^Q := by
  have pp : 0<(2:ℝ)^Q := pow_pos (by norm_num) _
  have hp : 0<(3/(64*(2:ℝ)^b₀))*Real.exp (-512*((J:ℝ)^2/(H:ℝ)+1)) :=
    mul_pos (div_pos (by norm_num) (mul_pos (by norm_num) (pow_pos (by norm_num) _))) (Real.exp_pos _)
  have hh : (R.card:ℝ)/(2:ℝ)^Q<1 := by linarith
  have hc := (div_lt_iff₀ pp).mp hh
  rw [one_mul] at hc
  exact_mod_cast hc

/-- A whole ternary refinement followed by a whole dyadic refinement
    of it, with a paid strictly smaller actual upper and lower helper
    on every grade in the resulting tail. -/
theorem cofinal_ternary (d q r : ℕ) (hd : 2≤d) :
    ∃ r' H I : ℕ, r≤r' ∧ r'≡r [MOD 3^q] ∧ q≤H ∧
      H≤6*q+2*(key d+100)+1679 ∧ I≤9*q+2*(key d+100)+2657 ∧
      ∀ v : ℕ,
        let t := r'+(3^H*2^Q d)*v
        let e := a t-tightDepth d
        I<a t ∧ ∃ U j : ℕ,
          0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
          2^d*C e<B t ∧ B t<2^(d+3)*C e ∧
          0<U ∧ W U=81000*U ∧
          B t<2^(key d+101)*U ∧ 32*(2^(key d+100)*U)<17*B t ∧
          cost*U<W (C e) ∧ W U<W (C e) ∧ W (C e)<W (B t) ∧
          shortcutStep^[I] U=9*B t-1 ∧
          j+d≤a t+L d ∧ shortcutStep^[j] (C e)=shortcutStep^[a t+L d] (B t) ∧
          (∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
            TriplingAgreementBelowWith W P (B t) → (P (B t)↔P (9*B t-1))) := by
  let D := key d+100
  let r0 := r+3^q*(d+84)
  have hr0 : r≤r0 := by dsimp [r0];omega
  have hrphase : r0≡r [MOD 3^q] := by
    dsimp [r0,Nat.ModEq]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (show 3^q∣3^q*(d+84) from ⟨_,rfl⟩),Nat.add_zero,Nat.mod_mod]
  obtain ⟨s,H,I,hrs,per,rb,ph,hq,hH,hI,up⟩ := narrow_arm true true D q r0
  have headroom : tightDepth d+64≤a s := by
    have hn := depth_bounds d
    have hp0 : 0<(3:ℕ)^q := by positivity
    have hp : 1≤(3:ℕ)^q := by omega
    have hm := Nat.mul_le_mul_right (d+84) hp
    simp only [one_mul] at hm
    dsimp [r0] at hrs
    unfold a
    omega
  have every : ∀ i : ℕ, ∃ U : ℕ,
      let t  := PurePreparedDensityFiniteNow.grade 0 s (3^H) i
      I<a t ∧ 0<U ∧ W U=81000*U ∧ B t<2^(D+1)*U ∧
      32*(2^D*U)<17*B t ∧ shortcutStep^[I] U=9*B t-1 := by
    intro i
    obtain ⟨clock,z,pos,res,un,fee,lo,hi,hit⟩ := up i
    change I<a (s+3^H*i) at clock
    change 33*B (s+3^H*i)<64*(2^D*OriginalDirectSixRowsNow.C true z) at lo
    have lb : B (s+3^H*i)<2^(D+1)*OriginalDirectSixRowsNow.C true z := by
      rw [pow_succ,show (2:ℕ)^D*2*OriginalDirectSixRowsNow.C true z=
        2*(2^D*OriginalDirectSixRowsNow.C true z) by ring]
      omega
    rw [OriginalInverseAdaptiveRootNow.endpoint] at hit
    simp at hit
    refine ⟨OriginalDirectSixRowsNow.C true z,?_⟩
    simpa [PurePreparedDensityFiniteNow.grade] using And.intro clock (And.intro pos (And.intro fee (And.intro lb (And.intro hi hit))))
  choose U hU using every
  have supplied : boundaryUpper d 0 s (3^H) U (fun _=>I) := by
    intro i
    let t:=PurePreparedDensityFiniteNow.grade 0 s (3^H) i
    have hge : a s≤a t := by dsimp [t,PurePreparedDensityFiniteNow.grade,a];omega
    have hk := key_identity t d (by omega)
    obtain ⟨clock,pos,fee,lb,hi,hit⟩ := hU i
    change 0<U i ∧ W (U i)=81000*U i ∧
      B t<2^(tightDepth d-kappa (a t-tightDepth d)+101)*U i ∧
      32*(2^(tightDepth d-kappa (a t-tightDepth d)+100)*U i)<17*B t ∧
      shortcutStep^[I] (U i)=9*B t-1
    rw [hk]
    exact ⟨pos,fee,by simpa [D,Nat.add_assoc] using lb,by simpa [D] using hi,hit⟩
  have hodd_all : ∀ h : ℕ, (3:ℕ)^h%2=1 := by
    intro h
    induction h with
    | zero => decide
    | succ h ih => rw [pow_succ,Nat.mul_mod,ih]
  have hodd := hodd_all H
  obtain ⟨hp,hc⟩ := linear_clock d
  obtain ⟨R,hR,hmass,hgood⟩ := boundary_hybrid_cylinders d 0 (lowH d) 157 s (3^H)
    U (fun _=>I) hd headroom hodd hp (by decide) (by simpa using hc) supplied
  have cardlt := card_lt_of_rate R _ _ _ _ hmass
  change R.card<2^Q d at cardlt
  have jex : ∃ b : ℕ, b<2^Q d ∧ b∉R := by
    by_contra! bad
    have ss : Finset.range (2^Q d)⊆R := by
      intro b hb
      exact bad b (Finset.mem_range.mp hb)
    have hh := Finset.card_le_card ss
    simp only [Finset.card_range] at hh
    omega
  obtain ⟨b,hb,notR⟩ := jex
  let r' := s+3^H*b
  have ph' : r'≡s [MOD 3^q] := by
    have hdv : 3^q∣3^H := ⟨3^(H-q),by rw [←pow_add,show q+(H-q)=H by omega]⟩
    have hdv' : 3^q∣3^H*b := dvd_mul_of_dvd_left hdv _
    dsimp [r',Nat.ModEq]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdv',Nat.add_zero,Nat.mod_mod]
  refine ⟨r',H,I,by dsimp [r'];omega,ph'.trans (ph.trans hrphase),hq,hH,hI,?_⟩
  intro v
  let i := b+2^Q d*v
  let t := r'+3^H*2^Q d*v
  have ht : PurePreparedDensityFiniteNow.grade 0 s (3^H) i=t := by dsimp [PurePreparedDensityFiniteNow.grade,i,t,r'];ring
  have im : i%2^Q d=b := by
    dsimp [i];rw [Nat.add_mod,Nat.mul_mod];simp [Nat.mod_eq_of_lt hb]
  have good := hgood i (show i%2^Q d∉R by rwa [im])
  dsimp only at good
  rw [ht] at good
  obtain ⟨lp,lu,lf,ls,lb,up,uf,ub,us,pay,wo,wB,hit,⟨j,jcap,jhit⟩,label⟩ := good
  have hk := key_identity t d (by
    have hge : a s≤a t := by dsimp [t,r',a];omega
    omega)
  rw [hk] at ub us
  have clock := (hU i).1
  rw [ht] at clock
  exact ⟨clock,U i,j,lp,lu,lf,ls,lb,up,uf,ub,us,pay,wo,wB,hit,jcap,jhit,label⟩

#print axioms key_identity
#print axioms linear_clock
#print axioms cofinal_ternary
end
end CollatzConjecture.PureHybridBoundaryCofinalNow
