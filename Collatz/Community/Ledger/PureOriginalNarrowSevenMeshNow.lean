import Collatz.Community.Ledger.PureOriginalSaturatedOneArmNow
import Collatz.Community.Ledger.OriginalNarrowTwoScaleMeshNow
import Collatz.Community.Ledger.ActualInverseSevenBlockPolicyNow

namespace CollatzConjecture.PureOriginalNarrowSevenMeshNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (W)
open OriginalInverseAdaptiveRootNow (g Y endpoint)
open OriginalBoundedGradePrefixNow (grade_prefix_from)
open ActualInverseSevenBlockPolicyNow (bounded_prefix)
open OriginalDirectSixBandNow (odds physical_contact)
open OriginalInverseBandClockNow (pad slope_cash minimal)
open OriginalDirectSixRowsNow (C X row)
open PureOriginalSaturatedOneArmNow (realize_phase)
open OriginalNarrowBandArithmeticNow (narrow_cash narrow_head)
open OriginalNarrowTwoScaleMeshNow (tune_mesh)
set_option maxHeartbeats 7000000

/-- Whole compact grade refinement with actual direct upper or lower
    receipt, strictly inside a sharp fixed narrow price band.
    Use the pinned seven-block inverse policy for the coarse prefix,
    then the two-scale mesh. This reduces both the coarse-depth slope
    and the additive tuning constants without a new certificate search. -/
theorem narrow_arm (sameRow upper : Bool) (D q r : ℕ) :
    ∃ r' H I : ℕ, r≤r' ∧ 3^H≤r' ∧ r'<r+2*3^H ∧
      r'≡r [MOD 3^q] ∧ q≤H ∧ H≤3*q+2*D+488 ∧ I≤5*q+2*D+770 ∧
      ∀ v : ℕ,
        let t := r'+3^H*v
        I<a t ∧ ∃ z : ℕ,
          0<C sameRow z ∧ C sameRow z%576=row sameRow ∧ C sameRow z%9=1 ∧
          W (C sameRow z)=81000*C sameRow z ∧
          33*B t<64*(2^D*C sameRow z) ∧ 32*(2^D*C sameRow z)<17*B t ∧
          shortcutStep^[I] (C sameRow z)=Y upper t := by
  have preword : ∀ p y : ℕ, 0<y → y%3≠0 →
      ∃ K S x : ℕ, p≤K ∧ K≤(19*p+13)/7 ∧ 0<x ∧ x%3≠0 ∧
        3^p*x+S=2^K*y ∧ S≤2^K*3^p ∧
        ∀ v : ℕ, shortcutStep^[K] (x+2^K*9*v)=y+3^(p+2)*v ∧
          3^p*(x+2^K*9*v)+S=2^K*(y+3^(p+2)*v) := by
    intro p y yp yu
    obtain ⟨K,S,x,hK,hcap,xp,xu,bal,hS,word⟩ := bounded_prefix p y yp yu
    exact ⟨K,S,x,hK,by omega,xp,xu,bal,hS,word⟩
  obtain ⟨K,S,x0,m0,hK,hK7,xp,hm0,mroot0,hS,word⟩ :=
    grade_prefix_from (fun p => (19*p+13)/7) preword upper q r
  let p := q+g upper
  let o := odds sameRow
  have gs : g upper≤2 := by cases upper <;> decide
  have os : o≤4 := by cases sameRow <;> decide
  have op : 2≤o := by cases sameRow <;> decide
  obtain ⟨m1,hm,padded,mcap,mroot⟩ := pad q o K x0 m0 hm0 mroot0
  let F := K+m1
  have KF : 7*K≤19*q+51 := by omega
  have Fcap : 7*F≤19*q+105 := by
    rcases le_total (K+5) (2*(q+o+1)+5) with h|h
    · rw [max_eq_right h] at mcap
      omega
    · rw [max_eq_left h] at mcap
      omega
  let N := 2*q+2*D+34
  have cashN : (2:ℕ)^(N+F+(D+1)+7)≤3^(N+q+o) :=
    slope_cash N q o F (D+1) (by dsimp [N];omega)
  obtain ⟨n0,hn0,hn0cap,cash,prev⟩ :=
    minimal q o F (D+1) N padded (by dsimp [N];omega) cashN
  let A0 := (2:ℕ)^(n0+F+D+7)
  let Z0 := (3:ℕ)^(n0+q+o)
  have cash' : 2*A0≤Z0 := by
    dsimp [A0,Z0]
    rw [show n0+F+(D+1)+7=n0+F+D+7+1 by omega,pow_succ] at cash
    simpa [Nat.mul_comm] using cash
  have prev' : Z0<3*A0 := by
    dsimp [A0,Z0]
    rw [show n0+F+(D+1)+7=n0+F+D+7+1 by omega,pow_succ] at prev
    omega
  obtain ⟨i,j,icap,jcap,lo,hi⟩ := tune_mesh A0 Z0 (by positivity) (by positivity) prev' cash'
  let n := n0+10*i+41*j
  let m := m1+6*i+24*j
  let H := q+(n+o)
  let I := 7+n+m+K
  have hn : 2≤n := by dsimp [n];omega
  have hH : H≤3*q+2*D+488 := by dsimp [H,n,N] at *;omega
  have hI : I≤5*q+2*D+770 := by dsimp [I,n,m,N,F] at *;omega
  have hpow : ∀ l : ℕ, (2:ℕ)^(6*l)%9=1 := by
    intro v
    induction v with
    | zero => decide
    | succ k ih => rw [show 6*(k+1)=6*k+6 by omega,pow_add,Nat.mul_mod,ih];decide
  have hmod : (2:ℕ)^m*x0%9=2^m1*x0%9 := by
    have hmexp : m=m1+6*(i+4*j) := by dsimp [m];omega
    rw [hmexp,pow_add,show (2:ℕ)^m1*2^(6*(i+4*j))*x0=(2^m1*x0)*2^(6*(i+4*j)) by ring,
      Nat.mul_mod,hpow,mul_one,Nat.mod_mod]
  have root : 9∣2^m*x0+1 := by
    apply Nat.dvd_of_mod_eq_zero
    have hroot := Nat.mod_eq_zero_of_dvd mroot
    rw [Nat.add_mod,hmod,←Nat.add_mod]
    exact hroot
  have Aeq : (2:ℕ)^(I+D)=A0*2^(16*i)*2^(65*j) := by
    dsimp [I,n,m,A0,F]
    rw [←pow_add,←pow_add]
    congr 1 <;> omega
  have Zeq : (3:ℕ)^H=Z0*3^(10*i)*3^(41*j) := by
    dsimp [H,n,Z0]
    rw [←pow_add,←pow_add]
    congr 1 <;> omega
  rw [←Aeq,←Zeq] at lo hi
  have cashHead : (2:ℕ)^(I+D)≤3^H := by omega
  obtain ⟨r',hr,period,rb,ph,realize⟩ :=
    realize_phase sameRow upper q r K S x0 m n hn root word
  refine ⟨r',H,I,hr,period,rb,ph,by dsimp [H];omega,hH,hI,?_⟩
  intro v
  let t := r'+3^H*v
  obtain ⟨x,z,xpos,con,carry,shape⟩ := realize v
  have origin : 3^H≤t := by
    change 3^H≤r' at period
    dsimp [t];omega
  obtain ⟨clock,hB,head⟩ := narrow_head t H I D origin cashHead
  have src : 3^g upper*(B t-1)≤Y upper t := by
    rw [endpoint]
    cases upper <;> simp [g] <;> omega
  have tgt : Y upper t≤3^g upper*B t := by
    rw [endpoint]
    cases upper <;> simp [g] <;> omega
  have zpow : (3:ℕ)^(n+p+odds sameRow)=3^H*3^g upper := by
    rw [←pow_add]
    congr 1
    dsimp [H,p,o];omega
  have e2 : (2:ℕ)^D*2^I=2^(I+D) := by rw [←pow_add];congr 1;omega
  have low : 67*(3:ℕ)^(n+p+odds sameRow)≤128*(2^D*2^I*3^g upper) := by
    rw [zpow,e2]
    have hh := Nat.mul_le_mul_right (3^g upper) lo
    nlinarith only [hh]
  have high : 32*((2:ℕ)^D*2^I*3^g upper)<17*3^(n+p+odds sameRow) := by
    rw [zpow,e2]
    have hh := Nat.mul_lt_mul_of_pos_right hi (show 0<(3:ℕ)^g upper by positivity)
    nlinarith only [hh]
  obtain ⟨pos,res,un,fee,contact,R,hR,cap,bal⟩ :=
    physical_contact sameRow x (Y upper t) z n m p K S hn hS carry con shape
  obtain ⟨floor,shr⟩ := narrow_cash (B t) (C sameRow z) (Y upper t) (2^D)
    (2^I) (3^g upper) (3^(n+p+odds sameRow)) R
    hB (by positivity) (by positivity) (by positivity) src tgt head cap bal low high
  exact ⟨clock,z,pos,res,un,fee,floor,shr,contact⟩

#print axioms narrow_arm
end CollatzConjecture.PureOriginalNarrowSevenMeshNow
