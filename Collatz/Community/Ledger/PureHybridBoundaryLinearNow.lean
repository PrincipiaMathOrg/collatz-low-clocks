import Collatz.Community.Ledger.PurePreparedAllDepthLinear
import Collatz.Community.Ledger.PureHybridBoundaryPhysicalNow

namespace CollatzConjecture.PureHybridBoundaryLinearNow
open Function Classical TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)
open EvenCoverActualParent (W cost)
open PreparedExactWalletNow (kappa exact_quarter)
open PurePreparedLowerAnyClock (any_clock_lower any_clock_label)
open PureHybridLowerTightBandNow (tightDepth depth_bounds tight_room tight_band)
open PureHybridInheritedWalletNow (pay_boundary_band inherited_upper_label)
open PureHybridBoundaryPhysicalNow (boundaryUpper)
open private lower_progression from Collatz.Community.Ledger.PurePreparedAllDepthLinear
open private select_phase from Collatz.Community.Ledger.PureDirectDyadicRefinement
noncomputable section
set_option maxHeartbeats 7000000

/-- A literal equal-clock prepared lower contact suffices at the sharp
inherited boundary, independently of how the contact was selected. -/
theorem buy_boundary (t d K U I : ℕ) (hd : 2≤d)
    (hr : tightDepth d+64≤a t)
    (lo : shortcutStep^[K] (3^(a t-4)-1)=shortcutStep^[K] (3^(a t-tightDepth d)-1))
    (hu : 0<U) (uf : W U=81000*U)
    (upper : 32*(2^(tightDepth d-kappa (a t-tightDepth d)+100)*U)<17*B t)
    (hit : shortcutStep^[I] U=9*B t-1) :
    let e := a t-tightDepth d
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
      2^d*C e<B t ∧ B t<2^(d+3)*C e ∧
      cost*U<W (C e) ∧ W U<W (C e) ∧ W (C e)<W (B t) ∧
      (∃ j : ℕ, j+d≤a t+K ∧
        shortcutStep^[j] (C e)=shortcutStep^[a t+K] (B t)) ∧
      (∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
        TriplingAgreementBelowWith W P (B t) → (P (B t)↔P (9*B t-1))) := by
  let e := a t-tightDepth d
  let k := tightDepth d-kappa e
  have he : 64≤e := by dsimp [e];omega
  obtain ⟨ev,hroom,_⟩ := tight_room t d (show tightDepth d≤a t by omega)
  change e%2=0 at ev
  change e+d+kappa e≤a t at hroom
  have hx : e+e%2=e := by omega
  have hsum : e+tightDepth d=a t := by dsimp [e];omega
  have hk : 2≤k := by dsimp [k];omega
  have hkey : e+kappa e+k=a t := by dsimp [k];omega
  obtain ⟨ls,lb⟩ := tight_band t d hd hr
  change 2^d*C e<B t at ls
  change B t<2^(d+3)*C e at lb
  have h4 : 4*C e<B t := by
    have hp : (4:ℕ)≤2^d := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hd
    exact (Nat.mul_le_mul_right (C e) hp).trans_lt ls
  have hq := (exact_quarter t e he ev).mp h4
  have he' : 64≤e+e%2 := by omega
  have hq' : e+e%2+18+2≤a t := by omega
  change shortcutStep^[K] (3^(a t-4)-1)=shortcutStep^[K] (3^e-1) at lo
  obtain ⟨pos,unit,fee,_,_,phys⟩ := any_clock_lower t e K K 2 (by decide) he' hq' lo
  change 0<C (e+e%2) at pos
  change C (e+e%2)%9=1 at unit
  change W (C (e+e%2))=81000*C (e+e%2) at fee
  change shortcutStep^[((if (e+e%2)%6=0 then 21 else 28)+
      (e+e%2)+K+(if e%2=0 then 0 else 2-K)-
      (if (e+e%2)%6=0 then 8 else 12))] (C (e+e%2))=
    shortcutStep^[a t+K+(if e%2=0 then 0 else 2-K)] (B t) at phys
  rw [hx] at pos unit fee phys
  simp only [ev,if_true,add_zero] at phys
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  have hsave : cl+e+K-pl+d≤a t+K := by
    unfold kappa at hroom
    dsimp [cl,pl]
    split_ifs at hroom ⊢ <;> omega
  change 32*(2^(k+100)*U)<17*B t at upper
  have pay := pay_boundary_band t e k U he ev hk hkey upper
  obtain ⟨ord,cash,label⟩ := inherited_upper_label t e k U I he ev hk hkey hu uf hit pay.le
  have price : cost*U<W (C e) := by rwa [fee]
  refine ⟨pos,unit,fee,ls,lb,price,ord,cash,⟨cl+e+K-pl,hsave,phys⟩,?_⟩
  intro P inv below
  apply label P inv below
  exact any_clock_label inv t e K K 2 (by decide) he' hq' lo below (by rwa [hx])

/-- On an arbitrary odd-stride supplied narrow upper tail, select a
single deterministic lower cylinder with a linear clock, not a tilted
probabilistic budget. Its phase depth and clock are independent of N. -/
theorem select_boundary (d m r N : ℕ) (U I : ℕ→ℕ)
    (hd : 2≤d) (hr : tightDepth d+64≤a r) (hN : Nat.Coprime N 2)
    (upper : boundaryUpper d m r N U I) :
    ∃ H b : ℕ, H≤14*(m+3)+11*(tightDepth d-4)+(m+3+(tightDepth d-4))/2+32 ∧
      b<2^H ∧ 2*(m+3+H)≤31*m+23*d+525 ∧
      ∀ v : ℕ,
        let i := b+2^H*v
        let t := PurePreparedDensityFiniteNow.grade m r N i
        let e := a t-tightDepth d
        0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
        2^d*C e<B t ∧ B t<2^(d+3)*C e ∧
        0<U i ∧ W (U i)=81000*U i ∧
        B t<2^(tightDepth d-kappa e+101)*U i ∧
        32*(2^(tightDepth d-kappa e+100)*U i)<17*B t ∧
        cost*(U i)<W (C e) ∧ W (U i)<W (C e) ∧ W (C e)<W (B t) ∧
        shortcutStep^[I i] (U i)=9*B t-1 ∧
        (∃ j : ℕ, j+d≤a t+(m+3+H) ∧
          shortcutStep^[j] (C e)=shortcutStep^[a t+(m+3+H)] (B t)) ∧
        (∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
          TriplingAgreementBelowWith W P (B t) → (P (B t)↔P (9*B t-1))) := by
  let n := tightDepth d
  have hbnd := depth_bounds d
  have hn : 4≤n := by dsimp [n];omega
  obtain ⟨H,s,hH,hs,hall⟩ := lower_progression m r n hn (by dsimp [n];omega)
  obtain ⟨b,hb,hm⟩ := select_phase (2^H) N 0 s (by positivity) (hN.symm.pow_left H) hs
  have hmod : (N*b)%2^H=s := by simpa using hm
  let c := (N*b)/2^H
  have eq : N*b=s+2^H*c := by
    have hh := Nat.mod_add_div (N*b) (2^H)
    rw [hmod] at hh
    exact hh.symm
  have hc : 2*(m+3+H)≤31*m+23*d+525 := by dsimp [n] at hH;omega
  refine ⟨H,b,hH,hb,hc,?_⟩
  intro v
  let i := b+2^H*v
  let t := PurePreparedDensityFiniteNow.grade m r N i
  let e := a t-n
  have ht : t=r+2^m*s+2^(m+H)*(c+N*v) := by
    dsimp [t,i,PurePreparedDensityFiniteNow.grade]
    rw [pow_add]
    calc
      _ = r+2^m*(N*b)+2^m*2^H*(N*v) := by ring
      _ = _ := by rw [eq];ring
  have lo := hall (c+N*v)
  dsimp only at lo
  rw [←ht] at lo
  have hge : a r≤a t := by dsimp [t,PurePreparedDensityFiniteNow.grade,a];omega
  have hrT : tightDepth d+64≤a t := hr.trans hge
  obtain ⟨up,uf,ub,us,hit⟩ := upper i
  obtain ⟨lp,lu,lf,ls,lb,pay,ord,cash,phys,label⟩ :=
    buy_boundary t d (m+3+H) (U i) (I i) hd hrT lo up uf us hit
  exact ⟨lp,lu,lf,ls,lb,up,uf,ub,us,pay,ord,cash,hit,phys,label⟩

#print axioms buy_boundary
#print axioms select_boundary
end
end CollatzConjecture.PureHybridBoundaryLinearNow
