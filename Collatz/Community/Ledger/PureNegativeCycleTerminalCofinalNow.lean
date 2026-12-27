import Collatz.Community.Ledger.WeightedCentreNegativeTerminalPairNow
import Collatz.Community.Ledger.WeightedCentreOriginalLiveSeedNow
import Collatz.Community.Ledger.PureCompatibleModNineBandsNow

namespace CollatzConjecture.PureNegativeCycleTerminalCofinalNow
open Function
open WeightedCentreNegativeTerminalPairNow WeightedCentreNegativeTerminalNow
open WeightedCentreOriginalLiveSeedNow
open OriginalDirectSixRowsNow (C row)
open DirectJointCentreNow (s)
open PureIntegerRelayTail (a B parent_fee)
open UniversalIntegerRelay (W)
open TriplingNineStackedThree
set_option maxHeartbeats 7000000

private theorem Bpos (t : ℕ) : 0<B t := by
  have hp : (2:ℕ)^4≤2^a t := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
  norm_num at hp
  unfold B
  omega

/-- The actual auxiliary-space pump and short physical terminals
on whole late refinements of every original coarse grade modulo nine.
The donors are distinct and paid by matching Below, not one shared
donor or a proof for every pointwise grade. -/
theorem cofinal (r : Bool) (s0 dL dU : ℕ) (hs : s0<9) (hL : 101≤dL) (hU : 101≤dU) :
    ∃ M base I K : ℕ, 2≤M ∧ base%9=s0 ∧
      M≤12*max dL dU+534 ∧ I≤18*max dL dU+816 ∧ K≤18*max dL dU+816 ∧
      ∀ v : ℕ, let t := base+3^M*v
        ∃ cL cU : ℕ,
          0<cL ∧ 0<cU ∧ cL%576=row r ∧ cU%576=row r ∧
          W cL=81000*cL ∧ W cU=81000*cU ∧ cU<cL ∧ W cU<W cL ∧ W cL<W (B t) ∧
          2^dL*cL<B t ∧ 2^dU*cU<B t ∧ I<a t ∧ K<a t ∧
          shortcutStep^[I] cL=B t ∧ shortcutStep^[K] cU=9*B t-1 ∧
          ∀ P : ℕ→Prop, (∀ z,P z ↔ P (shortcutStep z)) →
            TriplingAgreementBelowWith W P (B t) →
            (P (B t) ↔ P 1) ∧ (P (9*B t-1) ↔ P 1) := by
  obtain ⟨p,k0,r0,hp,hp',hk,hk',hr,P,hP,_⟩ := original_live_seed s0 hs
  let q := p-2
  let J := k0+2
  let D := max (dL+E r) (dU+Eupper r)
  let n := 6*(D+J+1)
  let k := extra r
  let M := q+2*n+2*k+s r
  let I := J+3*n+6+H r
  let K := J+3*n+3*k+6
  obtain ⟨b0,b1,l,hb0,hb1,hl,hit⟩ := terminal_pair P hP
    (fun v=>Bpos (r0+3^q*v)) (fun _=>rfl) r dL dU
  let base := r0+3^q*(b0+9^n*(b1+9^k*l))+3^M*(I+K+1)
  have hq : 2≤q := by dsimp [q];omega
  have hM : 2≤M := by dsimp [M];omega
  have powM : (3:ℕ)^M=3^q*9^n*9^k*3^s r := by
    dsimp only [M]
    simp only [pow_add,pow_mul]
    rfl
  have powq : (3:ℕ)^q=9*3^(q-2) := calc
    _ = 3^(2+(q-2)) := congrArg (fun h : ℕ => (3:ℕ)^h) (by omega)
    _ = _ := by rw [pow_add];rfl
  -- Use divisibility of the two added terms, not any compactness of r0.
  have hbase : base%9=s0 := by
    have he : base=r0+9*(3^(q-2)*(b0+9^n*(b1+9^k*l))+
        3^(q-2)*9^n*9^k*3^s r*(I+K+1)) := by
      dsimp only [base]
      rw [powM,powq]
      ring
    rw [he]
    omega
  have hE : E r≤11 := by cases r <;> decide
  have hEU : Eupper r≤11 := by cases r <;> decide
  have hExtra : k≤7 := by cases r <;> decide
  have hsix : s r≤6 := by cases r <;> decide
  have hWord : H r≤24 := by cases r <;> decide
  have hD : D ≤ max dL dU+11 := by
    dsimp only [D]
    have h1 := le_max_left dL dU
    have h2 := le_max_right dL dU
    exact max_le (by omega) (by omega)
  have hN : n≤6*(max dL dU+42) := by dsimp [n,J];omega
  have hMb : M≤12*max dL dU+534 := by dsimp [M,q];omega
  have hIb : I≤18*max dL dU+816 := by dsimp [I,J];omega
  have hKb : K≤18*max dL dU+816 := by dsimp [K,J];omega
  refine ⟨M,base,I,K,hM,hbase,hMb,hIb,hKb,?_⟩
  intro v
  dsimp only
  let t := base+3^M*v
  let j := I+K+1+v
  have ht : t=r0+3^q*(b0+9^n*(b1+9^k*(l+3^s r*j))) := by
    dsimp only [t,base,j]
    rw [powM]
    ring
  obtain ⟨zL,zU,pl,pu,order,sl,su,cl,cu⟩ := hit j
  obtain ⟨lp,lr,_,lf⟩ := pl
  obtain ⟨up,ur,_,uf⟩ := pu
  change 2^dL*C r zL<B (r0+3^q*(b0+9^n*(b1+9^k*(l+3^s r*j)))) at sl
  change 2^dU*C r zU<B (r0+3^q*(b0+9^n*(b1+9^k*(l+3^s r*j)))) at su
  change shortcutStep^[I] (C r zL)=B (r0+3^q*(b0+9^n*(b1+9^k*(l+3^s r*j)))) at cl
  change shortcutStep^[K] (C r zU)=9*B (r0+3^q*(b0+9^n*(b1+9^k*(l+3^s r*j))))-1 at cu
  rw [←ht] at sl su cl cu
  have hMpos : 1≤(3:ℕ)^M := Nat.succ_le_of_lt (by positivity)
  have htlarge : I+K+1≤t := by
    have hm := Nat.mul_le_mul_right (I+K+1) hMpos
    rw [one_mul] at hm
    dsimp only [t,base]
    omega
  have htI : I<a t := by unfold a;omega
  have htK : K<a t := by unfold a;omega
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
  refine ⟨C r zL,C r zU,lp,up,lr,ur,lf,uf,order,wn,wp,sl,su,htI,htK,cl,cu,?_⟩
  intro L inv below
  exact ⟨PureCompatibleModNineBandsNow.paid_label L t _ dL I _ inv below hL lp sl cl,
    PureCompatibleModNineBandsNow.paid_label L t _ dU K _ inv below hU up su cu⟩

#print axioms cofinal
end CollatzConjecture.PureNegativeCycleTerminalCofinalNow
