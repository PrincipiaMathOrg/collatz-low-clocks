import Collatz.Community.Ledger.PureHybridLowerTightBandNow
import Collatz.Community.Ledger.PureHybridInheritedWalletNow
import Collatz.Community.Ledger.HybridLowerTiltRateNow

namespace CollatzConjecture.PureHybridBoundaryPhysicalNow
open Function Classical TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)
open EvenCoverActualParent (W cost)
open PreparedExactWalletNow (kappa)
open PurePreparedDensityFiniteNow (grade)
open PureHybridLowerTightBandNow (tightDepth depth_bounds tight_room paid_tight_cylinders)
open PureHybridInheritedWalletNow (pay_boundary_band inherited_upper_label)
open HybridLowerTiltRateNow (biasFor bias_conditions bias_small rate_bound complete_period_count)
noncomputable section
set_option maxHeartbeats 8000000

/-- The supplied upper certificate is on a whole tail. Its normalized
price lies at the sharp inherited-wallet boundary (one extra dyadic
bit is saved compared with the uniform whole-band guarantee). -/
def boundaryUpper (d m r N : ℕ) (U I : ℕ→ℕ) : Prop :=
  ∀ i : ℕ,
    let t := grade m r N i
    let e := a t-tightDepth d
    let k := tightDepth d-kappa e
    0<U i ∧ W (U i)=81000*U i ∧
      B t<2^(k+101)*U i ∧ 32*(2^(k+100)*U i)<17*B t ∧
      shortcutStep^[I i] (U i)=9*B t-1

/-- Every named good phase buys both physical labels. The upper
receipt is paid at the lower donor's inherited wallet, not merely
at the larger parent wallet. The exact phase probability comes from
the checked tilted lower contact, with no independence assumption. -/
theorem boundary_hybrid_cylinders (d m H b₀ r N : ℕ) (U I : ℕ→ℕ)
    (hd : 2≤d) (hr : tightDepth d+64≤a r) (hN : N%2=1)
    (hH : 0<H) (hB : 157≤b₀)
    (hclock : 16*((9*(m+3)+(tightDepth d-4):ℕ):ℝ)+16*Real.sqrt (H:ℝ)≤(H:ℝ)/512)
    (hupper : boundaryUpper d m r N U I) :
    let Q := 8*(m+3)+(H+b₀)
    let L := m+3+Q
    let J := 9*(m+3)+(tightDepth d-4)
    ∃ R : Finset ℕ, (∀ j∈R, j<2^Q) ∧
      (3/(64*(2:ℝ)^b₀))*Real.exp (-512*((J:ℝ)^2/(H:ℝ)+1))
        ≤1-(R.card:ℝ)/(2:ℝ)^Q ∧
      ∀ i : ℕ, i%2^Q∉R →
        let t := grade m r N i
        let e := a t-tightDepth d
        let k := tightDepth d-kappa e
        0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
        2^d*C e<B t ∧ B t<2^(d+3)*C e ∧
        0<U i ∧ W (U i)=81000*U i ∧
        B t<2^(k+101)*U i ∧ 32*(2^(k+100)*U i)<17*B t ∧
        cost*(U i)<W (C e) ∧ W (U i)<W (C e) ∧ W (C e)<W (B t) ∧
        shortcutStep^[I i] (U i)=9*B t-1 ∧
        (∃ j : ℕ, j+d≤a t+L ∧
          shortcutStep^[j] (C e)=shortcutStep^[a t+L] (B t)) ∧
        (∀ P : ℕ→Prop, (∀ x, P x↔P (shortcutStep x)) →
          TriplingAgreementBelowWith W P (B t) → (P (B t)↔P (9*B t-1))) := by
  let J := 9*(m+3)+(tightDepth d-4)
  let Q := 8*(m+3)+(H+b₀)
  let L := m+3+Q
  let z := biasFor J H
  obtain ⟨hz,hJ,hsize,_⟩ := bias_conditions J H hH
  have hsmall : z≤1/512 := by
    apply bias_small J H hH
    change 16*((J:ℝ)+Real.sqrt (H:ℝ))≤(H:ℝ)/512
    change 16*(J:ℝ)+16*Real.sqrt (H:ℝ)≤(H:ℝ)/512 at hclock
    linarith
  obtain ⟨R,hR,hMass,hgood⟩ :=
    paid_tight_cylinders d m H b₀ r N z hd hr hN hH hB hz hsmall hJ hsize
  refine ⟨R,hR,(rate_bound J H b₀ hH).trans hMass,?_⟩
  intro i hi
  let t := grade m r N i
  let e := a t-tightDepth d
  let k := tightDepth d-kappa e
  have hge : a r≤a t := by dsimp [t,PurePreparedDensityFiniteNow.grade,a];omega
  have hrT : tightDepth d+64≤a t := hr.trans hge
  have he : 64≤e := by dsimp [e];omega
  obtain ⟨ev,hroom,_⟩ := tight_room t d (show tightDepth d≤a t by omega)
  change e%2=0 at ev
  change e+d+kappa e≤a t at hroom
  have hsum : e+tightDepth d=a t := by dsimp [e];omega
  have hk : 2≤k := by dsimp [k];omega
  have hkey : e+kappa e+k=a t := by dsimp [k];omega
  obtain ⟨lp,lu,lf,ls,lb,⟨j,hj,_,lc⟩,ll⟩ := hgood i hi
  obtain ⟨up,uf,ub,us,uc⟩ := hupper i
  change 32*(2^(k+100)*U i)<17*B t at us
  have hpay := pay_boundary_band t e k (U i) he ev hk hkey us
  change W (C e)=81000*C e at lf
  have hprice : cost*(U i)<W (C e) := by rwa [lf]
  obtain ⟨horder,hwallet,hlabel⟩ :=
    inherited_upper_label t e k (U i) (I i) he ev hk hkey up uf uc hpay.le
  refine ⟨lp,lu,lf,ls,lb,up,uf,ub,us,hprice,horder,hwallet,uc,⟨j,hj,lc⟩,?_⟩
  intro P inv below
  exact hlabel P inv below (ll P inv below)

#print axioms boundary_hybrid_cylinders
end
end CollatzConjecture.PureHybridBoundaryPhysicalNow
