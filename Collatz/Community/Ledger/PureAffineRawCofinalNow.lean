import Collatz.Community.Ledger.WeightedCentreAffineRawRoutesNow
import Collatz.Community.Ledger.PureFastRawCofinalNow

namespace CollatzConjecture.PureAffineRawCofinalNow
open Function
open WeightedCentrePhysicalPhaseRebaseNow (Phase)
open WeightedCentreWholeFastRawCashNow (Receipt)
open WeightedCentreFixedTerminalAffineNow (precision ticks)
open WeightedCentreAffineRawRoutesNow
open WeightedCentreWholeAffineRawCashNow (whole_live_one whole_live_two whole_third)
open WeightedCentreFixedPrefixSeedNow (original_fixed_prefix_seed)
open PureFastRawCofinalNow (late_paid)
open OriginalDirectSixRowsNow (C row)
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (W)
open TriplingNineStackedThree
set_option maxHeartbeats 8000000

private theorem three_dvd_pow (R : ℕ) (h : 0<R) : 3∣(3:ℕ)^R := by
  rw [show R=R-1+1 by omega,pow_succ]
  exact ⟨3^(R-1),by ring⟩

/-- All three immediate children admit actual fixed-affine terminal
receipts. Eight literal terminal witnesses suffice; the large menu
need not be checked for this selected-witness result. -/
theorem every_child (s0 : ℕ) (hs : s0<9) (three r : Bool)
    (dL dU : ℕ) (hdL : 101≤dL) (hdU : 101≤dU) :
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
  have hg : ∀ i,g i=9*f i-1 := fun _=>rfl
  have hq : q+2≤12 := by dsimp [q];omega
  have hJ : 20≤K+5 := by omega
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
  refine ⟨q,K+5,r0,by dsimp [q];omega,hJ,hr,P,hDiff,?_⟩
  intro child hc
  rcases (by omega : child=0 ∨ child=1 ∨ child=2) with h0|h1|h2
  · subst child
    obtain ⟨n,u,R,hn,hu,hR,bu⟩ :=
      schedule_third three r (q+2) (K+5) dL dU hq hJ hdL hdU
    have hrL : n+precision three r≤R+2 := by
      have h := le_max_left (n+precision three r-2) (2*u+precision three r-1)
      rw [←hR] at h
      omega
    have hrU : 2*u+precision three r≤R+1 := by
      have h := le_max_right (n+precision three r-2) (2*u+precision three r-1)
      rw [←hR] at h
      omega
    obtain ⟨j,hj,hraw,hreceipt⟩ := whole_third (J:=K) P hDiff h32 hg three r
      dL dU n u R (by omega) (by omega) hrL hrU bu
    have hpos : 0<R := by omega
    refine ⟨R,j,K+6+n+5+ticks three r false,K+6+3*u+5+ticks three r true,hpos,hj,?_,hreceipt⟩
    intro v
    have hm := Nat.mod_eq_zero_of_dvd ((three_dvd_pow R hpos).trans (hraw v))
    omega
  · subst child
    obtain ⟨n,u,R,hn,hu,hR,bu⟩ :=
      schedule_one three r (q+2) (K+5) dL dU hq hJ hdL hdU
    have hrL : 2*n+precision three r≤R := by rw [hR];exact le_max_left _ _
    have hrU : u+precision three r≤R := by rw [hR];exact le_max_right _ _
    obtain ⟨j,hj,hraw,hreceipt⟩ := whole_live_one (J:=K+5) P hDiff hg three r
      dL dU n u R (by omega) (by omega) hrL hrU bu
    have hpos : 0<R := by omega
    refine ⟨R,j,K+5+1+3*n+5+ticks three r true,K+5+1+u+5+ticks three r false,hpos,hj,?_,hreceipt⟩
    intro v
    have hm := Nat.mod_eq_zero_of_dvd ((three_dvd_pow R hpos).trans (hraw v))
    omega
  · subst child
    obtain ⟨n,u,R,hn,hu,hR,bu⟩ :=
      schedule_two three r (q+2) (K+5) dL dU hq hJ hdL hdU
    have hrL : n+precision three r≤R := by rw [hR];exact le_max_left _ _
    have hrU : u+precision three r≤R := by rw [hR];exact le_max_right _ _
    obtain ⟨j,hj,hraw,hreceipt⟩ := whole_live_two (J:=K+3) P hDiff hfour hg three r
      dL dU n u R (by omega) (by omega) hrL hrU bu
    have hpos : 0<R := by omega
    refine ⟨R,j,K+3+n+5+ticks three r false,K+3+2+u+5+ticks three r false,hpos,hj,?_,hreceipt⟩
    intro v
    have hm := Nat.mod_eq_zero_of_dvd ((three_dvd_pow R hpos).trans (hraw v))
    omega

/-- All three immediate children of one original equal seed admit
late whole refinements on which both independent paid exact W1 donors
exist. The base equality records the actual embedding of each late
progression in its selected raw valuation child, rather than merely
preserving the original mod-nine residue. -/
theorem every_child_paid (s0 : ℕ) (hs : s0<9) (three r : Bool)
    (dL dU : ℕ) (hl : 101≤dL) (hu : 101≤dU) :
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
  obtain ⟨q,J,r0,hq,hJ,hr0,P,hDiff,children⟩ := every_child s0 hs three r dL dU hl hu
  refine ⟨q,J,r0,hq,hJ,hr0,P,hDiff,?_⟩
  intro child hc
  obtain ⟨R,j,IL,IU,hR,hj,hchild,hit⟩ := children child hc
  obtain ⟨base,hbase,hshape,hpaid⟩ :=
    late_paid r s0 r0 q R j IL IU dL dU (by omega) hr0 hl hu hit
  exact ⟨R,j,IL,IU,base,hR,hj,hbase,hshape,fun v=>hchild (IL+IU+1+v),hpaid⟩

#print axioms every_child
#print axioms every_child_paid
end CollatzConjecture.PureAffineRawCofinalNow
