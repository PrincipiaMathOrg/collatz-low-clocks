import Collatz.Community.Ledger.OriginalBoundedGradePrefixNow
import Collatz.Community.Ledger.OriginalInverseAffineTargetNow
import Collatz.Community.Ledger.OriginalDirectSixBandNow
import Collatz.Community.Ledger.OriginalInverseBandClockNow

namespace CollatzConjecture.PureOriginalSaturatedOneArmNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (W)
open OriginalInverseAdaptiveRootNow (g Y endpoint)
open OriginalBoundedGradePrefixNow (grade_prefix_with_carry)
open OriginalInverseAffineTargetNow (affine_target)
open OriginalDirectSixBandNow (odds physical_band)
open OriginalInverseBandClockNow (pad slope_cash minimal clock_head)
open OriginalDirectSixRowsNow (C X row s)
set_option maxHeartbeats 4000000

def Ready (sameRow upper : Bool) (d I t : ℕ) : Prop :=
    I < a t ∧ ∃ z : ℕ,
      0 < C sameRow z ∧ C sameRow z%576=row sameRow ∧ C sameRow z%9=1 ∧
      W (C sameRow z)=81000*C sameRow z ∧ B t < 2*2^d*C sameRow z ∧ 2^d*C sameRow z < B t ∧
      shortcutStep^[I] (C sameRow z)=Y upper t ∧
      (101 ≤ d → ∀ P : ℕ → Prop, (∀ j,P j ↔ P (shortcutStep j)) →
        TriplingAgreementBelowWith W P (B t) → (P (Y upper t) ↔ P 1))

/-- Realize any chosen odd stretch and mod-nine final offset on a
whole compact affine grade phase. This is independent of the wallet
band: the dyadic and rational compilers share the exact target lift. -/
theorem realize_phase (sameRow upper : Bool) (q r K S x0 m n : ℕ)
    (hn2 : 2 ≤ n) (mroot : 9∣2^m*x0+1)
    (word : ∀ j : ℕ, ∃ x : ℕ,
      let t := r+3^q*j
      0 < x ∧ shortcutStep^[K] x=Y upper t ∧
      3^(q+g upper)*x+S=2^K*Y upper t ∧
      (∀ m' n' : ℕ,
        let w := (2:ℕ)^(n'+1+m'+K+a r)
        3^q*(2^(n'+1)*(2^m'*x+1))+w=
        3^q*(2^(n'+1)*(2^m'*x0+1))+w*2^(66*3^q*j))) :
    ∃ r' : ℕ, r ≤ r' ∧ 3^(q+(n+odds sameRow)) ≤ r' ∧
      r' < r+2*3^(q+(n+odds sameRow)) ∧ r' ≡ r [MOD 3^q] ∧
      ∀ v : ℕ, ∃ x z : ℕ,
        let t := r'+3^(q+(n+odds sameRow))*v
        0 < x ∧ shortcutStep^[K] x=Y upper t ∧
        3^(q+g upper)*x+S=2^K*Y upper t ∧
        3^n*(X sameRow z+2)=2^(n+1)*(2^m*x+1) := by
  let p := q+g upper
  let o := odds sameRow
  let A := if sameRow then 37 else 483
  let h := n+o
  let H := q+h
  let w := (2:ℕ)^(n+1+m+K+a r)
  let base := 2^(n+1)*(2^m*x0+1)
  have hu : w%3 ≠ 0 := by
    dsimp [w]
    intro hz
    have cp : Nat.Coprime ((2:ℕ)^(n+1+m+K+a r)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
    have hdiv : 3 ∣ (2:ℕ)^(n+1+m+K+a r) := Nat.dvd_of_mod_eq_zero hz
    have hc := cp.symm.dvd_of_dvd_mul_left (show 3 ∣ (2:ℕ)^(n+1+m+K+a r)*1 by simpa using hdiv)
    norm_num at hc
  have hb : 9∣base := by
    obtain ⟨u,hu⟩ := mroot
    refine ⟨2^(n+1)*u,?_⟩
    dsimp [base]
    rw [hu];ring
  have ha : 9∣A*3^n := by
    refine ⟨A*3^(n-2),?_⟩
    have e : (3:ℕ)^n=9*3^(n-2) := by
      rw [show (9:ℕ)=3^2 by decide,←pow_add,show 2+(n-2)=n by omega]
    rw [e]
    ring
  have aSmall : A < 3^(o+2) := by cases sameRow <;> decide
  have size : A*3^n < 9*3^h := calc
    _ < 3^(o+2)*3^n := Nat.mul_lt_mul_of_pos_right aSmall (by positivity)
    _ = _ := by
      dsimp [h]
      have e : (3:ℕ)^(o+2)=3^o*9 := by rw [pow_add];norm_num
      rw [e,pow_add (3:ℕ) n o]
      ring
  obtain ⟨j,jlt,suffix⟩ := affine_target q h w base (A*3^n) hu hb ha size
  let P := (3:ℕ)^H
  let r' := r+3^q*j+P
  have eP : P=3^q*3^h := by dsimp [P,H];rw [pow_add]
  have small : 3^q*j < P := by rw [eP];exact Nat.mul_lt_mul_of_pos_left jlt (by positivity)
  have hr : r' ≡ r [MOD 3^q] := by
    have e : r'=r+3^q*(j+3^h) := by dsimp [r'];rw [eP];ring
    rw [e]
    change (r+3^q*(j+3^h))%3^q=r%3^q
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (show 3^q∣3^q*(j+3^h) from ⟨_,rfl⟩),Nat.add_zero,Nat.mod_mod]
  have rlo : P ≤ r' := by change P ≤ r+3^q*j+P;omega
  have rhi : r' < r+2*P := by change r+3^q*j+P < r+2*P;omega
  refine ⟨r',by dsimp [r'];omega,rlo,rhi,hr,?_⟩
  intro v
  let t := r'+P*v
  let jT := j+3^h*(1+v)
  have ht : t=r+3^q*jT := by dsimp [t,r',jT];rw [eP];ring
  have delta : 3^q*jT=3^q*j+P*(1+v) := by dsimp [jT];rw [eP];ring
  obtain ⟨x,xpos,con,carry,diff⟩ := word jT
  rw [←ht] at con carry
  have bal := diff m n
  have exp : 66*3^q*jT=66*(3^q*j+P*(1+v)) := by rw [←delta];ring
  rw [exp] at bal
  obtain ⟨z,hz⟩ := suffix v (2^(n+1)*(2^m*x+1)) bal
  have eshape : X sameRow z+2=A+3^(o+2)*z := by cases sameRow <;> simp [X,A,o,odds] <;> omega
  have shape : 3^n*(X sameRow z+2)=2^(n+1)*(2^m*x+1) := by
    rw [eshape,hz]
    dsimp [h]
    rw [show n+o+2=n+(o+2) by omega,pow_add (3:ℕ) n (o+2)]
    ring
  exact ⟨x,z,xpos,con,carry,shape⟩

/-- Actual near-saturated donor of either pure arm on an entire compact
refined phase, at any prescribed dyadic price band. -/
theorem one_arm (sameRow upper : Bool) (d q r : ℕ) :
    ∃ r' H I : ℕ, r ≤ r' ∧ 3^H ≤ r' ∧ r' < r+2*3^H ∧
      r' ≡ r [MOD 3^q] ∧ q ≤ H ∧
      H ≤ 6*q+2*d+37 ∧ I ≤ 9*q+2*d+55 ∧
      ∀ v : ℕ, Ready sameRow upper d I (r'+3^H*v) := by
  obtain ⟨K,S,x0,m0,hK,hK4,xp,hm0,mroot0,hS,word⟩ := grade_prefix_with_carry upper q r
  let p := q+g upper
  let o := odds sameRow
  have gs : g upper ≤ 2 := by cases upper <;> decide
  have os : o ≤ 4 := by cases sameRow <;> decide
  have op : 2 ≤ o := by cases sameRow <;> decide
  obtain ⟨m,hm,padded,mcap,mroot⟩ := pad q o K x0 m0 hm0 mroot0
  let F := K+m
  have Fcap : F ≤ 4*q+15 := by
    have a1 : K+5 ≤ 4*q+15 := by omega
    have a2 : 2*(q+o+1)+5 ≤ 4*q+15 := by omega
    exact mcap.trans (max_le a1 a2)
  let N := 5*q+2*d+33
  have cashN : (2:ℕ)^(N+F+d+7) ≤ 3^(N+q+o) :=
    slope_cash N q o F d (by dsimp [N];omega)
  obtain ⟨n,hn2,hn,cash,prev⟩ := minimal q o F d N padded (by dsimp [N];omega) cashN
  let h := n+o
  let H := q+h
  let I := 7+n+m+K
  have hH : H ≤ 6*q+2*d+37 := by dsimp [H,h,N] at *;omega
  have hI : I ≤ 9*q+2*d+55 := by dsimp [I,N,F] at *;omega
  have eI : n+F+d+7=I+d := by dsimp [I,F];omega
  have eH : n+q+o=H := by dsimp [H,h];omega
  rw [eI,eH] at cash prev
  obtain ⟨r',hr,period,rb,ph,realize⟩ :=
    realize_phase sameRow upper q r K S x0 m n hn2 mroot word
  refine ⟨r',H,I,hr,period,rb,ph,by dsimp [H,h];omega,hH,hI,?_⟩
  intro v
  let t := r'+3^H*v
  obtain ⟨x,z,xpos,con,carry,shape⟩ := realize v
  have origin : 3^H ≤ t := by
    change 3^H ≤ r' at period
    dsimp [t];omega
  obtain ⟨clock,hB,head⟩ := clock_head t H I d origin cash
  have src : 3^g upper*(B t-1) ≤ Y upper t := by
    rw [endpoint]
    cases upper <;> simp [g] <;> omega
  have tgt : Y upper t ≤ 3^g upper*B t := by
    rw [endpoint]
    cases upper <;> simp [g] <;> omega
  have zpow : (3:ℕ)^(n+p+odds sameRow)=3^H*3^g upper := by
    rw [←pow_add]
    congr 1
    dsimp [H,h,p,o];omega
  have e2 : (2:ℕ)^d*2^I=2^(I+d) := by rw [←pow_add];congr 1;omega
  have cash' : 2^d*2^I*3^g upper ≤ 3^(n+p+odds sameRow) := by
    rw [zpow,e2]
    exact Nat.mul_le_mul_right _ cash
  have prev' : 2*3^(n+p+odds sameRow) < 3*(2^d*2^I*3^g upper) := by
    rw [zpow,e2]
    have hh := Nat.mul_lt_mul_of_pos_right prev (show 0 < (3:ℕ)^g upper by positivity)
    nlinarith only [hh]
  obtain ⟨pos,res,un,fee,floor,shr,contact,lbl⟩ :=
    physical_band sameRow t x (Y upper t) z n m p K S d (g upper) hn2 hS carry con shape
      hB src tgt head cash' prev'
  exact ⟨clock,z,pos,res,un,fee,floor,shr,contact,lbl⟩

#print axioms realize_phase
#print axioms one_arm
end CollatzConjecture.PureOriginalSaturatedOneArmNow
