import Collatz.Community.Ledger.WeightedCentreWholeFastScheduleNow
import Collatz.Community.Ledger.WeightedCentreFixedPrefixSeedNow
import Collatz.Community.Ledger.PureCompatibleModNineBandsNow

namespace CollatzConjecture.PureFastRawCofinalNow
open Function
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreRawCashCompilerNow (Terminal)
open WeightedCentreWholeFastRawCashNow (Receipt)
open WeightedCentreWholeFastScheduleNow
open WeightedCentreFixedPrefixSeedNow (original_fixed_prefix_seed)
open OriginalDirectSixRowsNow (C row)
open PureIntegerRelayTail (a B parent_fee)
open UniversalIntegerRelay (W)
open TriplingNineStackedThree
set_option maxHeartbeats 8000000

private theorem Bpos (t : ℕ) : 0<B t := by
  have hp : (2:ℕ)^4≤2^a t := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
  norm_num at hp
  unfold B
  omega

private theorem three_dvd_pow (R : ℕ) (h : 0<R) : 3∣(3:ℕ)^R := by
  rw [show R=R-1+1 by omega,pow_succ]
  exact ⟨3^(R-1),by ring⟩

/-- All three immediate children of the SAME original equal seed admit
a whole further raw cylinder of independent exact row-clock contacts.
The choice of terminal menu is independent of the seed and of the child. -/
theorem every_child (s0 : ℕ) (hs : s0<9) (r : Bool)
    (L H dL dU : ℕ) (menu : Terminal r L H) :
    ∃ q J r0 : ℕ, 6≤q ∧ 20≤J ∧ r0%9=s0 ∧
      ∃ P : Phase q J (fun v=>B (r0+3^q*v)) (fun v=>9*B (r0+3^q*v)-1),
        (∀ v,P.y v=P.x v+3) ∧
        ∀ child : ℕ, child<3 →
          ∃ R j IL IU : ℕ, 0<R ∧ j<3^R ∧
            (∀ v : ℕ, P.x (j+3^R*v)%3=child) ∧
            ∀ v : ℕ, Receipt r (B (r0+3^q*(j+3^R*v))) IL IU dL dU := by
  obtain ⟨p,k,r0,hp,hp',hk,hk',hr,P,hDiff,hmod⟩ := original_fixed_prefix_seed s0 hs
  obtain ⟨K,rfl⟩ : ∃ K : ℕ, k=K+3 := ⟨k-3,by omega⟩
  let q := p-2
  let f := fun v : ℕ=>B (r0+3^q*v)
  let g := fun v : ℕ=>9*B (r0+3^q*v)-1
  have hf : ∀ i,0<f i := fun i=>Bpos _
  have hg : ∀ i,g i=9*f i-1 := fun _=>rfl
  have hfour : ∀ v,4∣P.x v := by
    intro v
    apply Nat.dvd_of_mod_eq_zero
    have h := congrArg (fun n : ℕ=>n%4) (hmod v)
    rw [Nat.mod_mod_of_dvd _ (by decide : 4∣(1024:ℕ))] at h
    exact h.trans (by decide)
  have h32 : ∀ v,P.x v%32=24 := by
    intro v
    have h := congrArg (fun n : ℕ=>n%32) (hmod v)
    rw [Nat.mod_mod_of_dvd _ (by decide : 32∣(1024:ℕ))] at h
    exact h.trans (by decide)
  refine ⟨q,K+5,r0,by dsimp [q];omega,by omega,hr,P,hDiff,?_⟩
  intro child hc
  rcases (by omega : child=0 ∨ child=1 ∨ child=2) with h0|h1|h2
  · subst child
    obtain ⟨n,u,j,hn,hu,hj,hraw,hreceipt⟩ :=
      choose_third (J:=K) P hDiff h32 hf hg r L H dL dU menu
    let R := max 1 (max (n-2) (2*u-1))
    have hR : 0<R := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
    refine ⟨R,j,K+6+n+H,K+6+3*u+H,hR,hj,?_,hreceipt⟩
    intro v
    have hm := Nat.mod_eq_zero_of_dvd ((three_dvd_pow R hR).trans (hraw v))
    dsimp only [R]
    omega
  · subst child
    obtain ⟨n,u,j,hn,hu,hj,hraw,hreceipt⟩ :=
      choose_live_one (J:=K+5) P hDiff hf hg r L H dL dU menu
    let R := max (2*n) u
    have hR : 0<R := lt_of_lt_of_le (by omega : 0<2*n) (le_max_left _ _)
    refine ⟨R,j,K+5+1+3*n+H,K+5+1+u+H,hR,hj,?_,hreceipt⟩
    intro v
    have hm := Nat.mod_eq_zero_of_dvd ((three_dvd_pow R hR).trans (hraw v))
    dsimp only [R]
    omega
  · subst child
    obtain ⟨n,u,j,hn,hu,hj,hraw,hreceipt⟩ :=
      choose_live_two (J:=K+3) P hDiff hfour hf hg r L H dL dU menu
    let R := max n u
    have hR : 0<R := lt_of_lt_of_le (by omega : 0<n) (le_max_left _ _)
    refine ⟨R,j,K+3+n+H,K+3+2+u+H,hR,hj,?_,hreceipt⟩
    intro v
    have hm := Nat.mod_eq_zero_of_dvd ((three_dvd_pow R hR).trans (hraw v))
    dsimp only [R]
    omega

/-- Convert an arbitrary whole raw receipt to a late actual grade
progression and purchase both labels under matching Below. Adaptive
donor clocks may vary pointwise, but their two uniform caps do not. -/
theorem late_paid (r : Bool) (s0 r0 q R j IL IU dL dU : ℕ)
    (hq : 2≤q) (hs : r0%9=s0) (hL : 101≤dL) (hU : 101≤dU)
    (hit : ∀ v : ℕ, Receipt r (B (r0+3^q*(j+3^R*v))) IL IU dL dU) :
    ∃ base : ℕ, base%9=s0 ∧ base=r0+3^q*j+3^(q+R)*(IL+IU+1) ∧
      ∀ v : ℕ, let t := base+3^(q+R)*v
      ∃ cL cU i k : ℕ,
        0<cL ∧ 0<cU ∧ cL%576=row r ∧ cU%576=row r ∧
        W cL=81000*cL ∧ W cU=81000*cU ∧
        cU<cL ∧ W cU<W cL ∧ W cL<W (B t) ∧
        2^dL*cL<B t ∧ 2^dU*cU<B t ∧ i≤IL ∧ k≤IU ∧ i<a t ∧ k<a t ∧
        shortcutStep^[i] cL=B t ∧ shortcutStep^[k] cU=9*B t-1 ∧
        ∀ P : ℕ→Prop, (∀ z,P z ↔ P (shortcutStep z)) →
          TriplingAgreementBelowWith W P (B t) →
          (P (B t) ↔ P 1) ∧ (P (9*B t-1) ↔ P 1) := by
  let M := q+R
  let base := r0+3^q*j+3^M*(IL+IU+1)
  have powM : (3:ℕ)^M=3^q*3^R := by dsimp [M];rw [pow_add]
  have powq : (3:ℕ)^q=9*3^(q-2) := calc
    _ = 3^(2+(q-2)) := congrArg (fun h : ℕ=>3^h) (by omega)
    _ = _ := by rw [pow_add];rfl
  have hbase : base%9=s0 := by
    have e : base=r0+9*(3^(q-2)*j+3^(q-2)*3^R*(IL+IU+1)) := by
      dsimp only [base]
      rw [powM,powq]
      ring
    rw [e]
    omega
  refine ⟨base,hbase,rfl,?_⟩
  intro v
  dsimp only
  let t := base+3^M*v
  let i := IL+IU+1+v
  have ht : t=r0+3^q*(j+3^R*i) := by
    dsimp only [t,base,i]
    rw [powM]
    ring
  obtain ⟨zL,zU,kL,kU,bL,bU,pl,pu,order,sl,su,cl,cu⟩ := hit i
  obtain ⟨lp,lr,_,lf⟩ := pl
  obtain ⟨up,ur,_,uf⟩ := pu
  rw [←ht] at sl su cl cu
  have hMpos : 1≤(3:ℕ)^M := Nat.succ_le_of_lt (by positivity)
  have htlarge : IL+IU+1≤t := by
    have h := Nat.mul_le_mul_right (IL+IU+1) hMpos
    rw [one_mul] at h
    dsimp only [t,base]
    omega
  have hkL : kL<a t := by unfold a;omega
  have hkU : kU<a t := by unfold a;omega
  have wn : W (C r zU)<W (C r zL) := by rw [uf,lf];omega
  have hp2 : 1≤(2:ℕ)^dL := Nat.succ_le_of_lt (by positivity)
  have hsize : C r zL<B t := by
    have h := Nat.mul_le_mul_right (C r zL) hp2
    rw [one_mul] at h
    omega
  have wp : W (C r zL)<W (B t) := by
    rw [lf]
    change 81000*C r zL<EvenCoverActualParent.W (B t)
    rw [parent_fee]
    omega
  refine ⟨C r zL,C r zU,kL,kU,lp,up,lr,ur,lf,uf,order,wn,wp,sl,su,bL,bU,hkL,hkU,cl,cu,?_⟩
  intro P inv below
  exact ⟨PureCompatibleModNineBandsNow.paid_label P t _ dL kL _ inv below hL lp sl cl,
    PureCompatibleModNineBandsNow.paid_label P t _ dU kU _ inv below hU up su cu⟩

/-- All three immediate children of one original equal seed admit
late whole refinements on which both independent paid exact W1 donors
exist. The base equality records the actual embedding of each late
progression in its selected raw valuation child, rather than merely
preserving the original mod-nine residue. -/
theorem every_child_paid (s0 : ℕ) (hs : s0<9) (r : Bool)
    (L H dL dU : ℕ) (menu : Terminal r L H) (hl : 101≤dL) (hu : 101≤dU) :
    ∃ q J r0 : ℕ, 6≤q ∧ 20≤J ∧ r0%9=s0 ∧
      ∃ P : Phase q J (fun v=>B (r0+3^q*v)) (fun v=>9*B (r0+3^q*v)-1),
        (∀ v,P.y v=P.x v+3) ∧
        ∀ child : ℕ, child<3 →
          ∃ R j IL IU base : ℕ, 0<R ∧ j<3^R ∧
            base%9=s0 ∧ base=r0+3^q*j+3^(q+R)*(IL+IU+1) ∧
            (∀ v : ℕ, P.x (j+3^R*(IL+IU+1+v))%3=child) ∧
            ∀ v : ℕ, let t := base+3^(q+R)*v
              ∃ cL cU i k : ℕ,
                0<cL ∧ 0<cU ∧ cL%576=row r ∧ cU%576=row r ∧
                W cL=81000*cL ∧ W cU=81000*cU ∧
                cU<cL ∧ W cU<W cL ∧ W cL<W (B t) ∧
                2^dL*cL<B t ∧ 2^dU*cU<B t ∧ i≤IL ∧ k≤IU ∧ i<a t ∧ k<a t ∧
                shortcutStep^[i] cL=B t ∧ shortcutStep^[k] cU=9*B t-1 ∧
                ∀ P : ℕ→Prop, (∀ z,P z ↔ P (shortcutStep z)) →
                  TriplingAgreementBelowWith W P (B t) →
                  (P (B t) ↔ P 1) ∧ (P (9*B t-1) ↔ P 1) := by
  obtain ⟨q,J,r0,hq,hJ,hr0,P,hDiff,children⟩ := every_child s0 hs r L H dL dU menu
  refine ⟨q,J,r0,hq,hJ,hr0,P,hDiff,?_⟩
  intro child hc
  obtain ⟨R,j,IL,IU,hR,hj,hchild,hit⟩ := children child hc
  obtain ⟨base,hbase,hshape,hpaid⟩ :=
    late_paid r s0 r0 q R j IL IU dL dU (by omega) hr0 hl hu hit
  exact ⟨R,j,IL,IU,base,hR,hj,hbase,hshape,fun v=>hchild (IL+IU+1+v),hpaid⟩

#print axioms every_child
#print axioms late_paid
#print axioms every_child_paid
end CollatzConjecture.PureFastRawCofinalNow
