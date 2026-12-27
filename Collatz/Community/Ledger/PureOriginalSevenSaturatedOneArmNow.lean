import Collatz.Community.Ledger.PureOriginalSaturatedOneArmNow
import Collatz.Community.Ledger.ActualInverseSevenBlockPolicyNow

namespace CollatzConjecture.PureOriginalSevenSaturatedOneArmNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open OriginalInverseAdaptiveRootNow (g Y endpoint)
open OriginalBoundedGradePrefixNow (grade_prefix_from)
open OriginalDirectSixBandNow (odds physical_band)
open OriginalInverseBandClockNow (pad slope_cash minimal clock_head)
open OriginalDirectSixRowsNow (C X row s)
open PureOriginalSaturatedOneArmNow (Ready realize_phase)
set_option maxHeartbeats 4000000

/-- Use the frozen actual seven-block predecessor policy, with the
checked affine target lift and strict dyadic band. -/
theorem one_arm (sameRow upper : Bool) (d q r : ℕ) :
    ∃ r' H I : ℕ, r ≤ r' ∧ 3^H ≤ r' ∧ r' < r+2*3^H ∧
      r' ≡ r [MOD 3^q] ∧ q ≤ H ∧
      H ≤ 3*q+2*d+37 ∧ I ≤ 5*q+2*d+55 ∧
      ∀ v : ℕ, Ready sameRow upper d I (r'+3^H*v) := by
  obtain ⟨K,S,x0,m0,hK,hK4,xp,hm0,mroot0,hS,word⟩ := grade_prefix_from (fun p => (19*p+13)/7)
      (fun p y hy hu => by
        obtain ⟨K,S,x,hK,hcap,xp,xu,bal,hS,word⟩ :=
          ActualInverseSevenBlockPolicyNow.bounded_prefix p y hy hu
        exact ⟨K,S,x,hK,by omega,xp,xu,bal,hS,word⟩) upper q r
  let p := q+g upper
  let o := odds sameRow
  have gs : g upper ≤ 2 := by cases upper <;> decide
  have os : o ≤ 4 := by cases sameRow <;> decide
  have op : 2 ≤ o := by cases sameRow <;> decide
  obtain ⟨m,hm,padded,mcap,mroot⟩ := pad q o K x0 m0 hm0 mroot0
  let F := K+m
  have kcap : 7*K ≤ 19*q+51 := by omega
  have Fcap : 7*F ≤ 19*q+105 := by
    have a1 : 7*(K+5) ≤ 19*q+105 := by omega
    have a2 : 7*(2*(q+o+1)+5) ≤ 19*q+105 := by omega
    rcases le_total (K+5) (2*(q+o+1)+5) with ha|ha
    · rw [max_eq_right ha] at mcap
      dsimp [F]; omega
    · rw [max_eq_left ha] at mcap
      dsimp [F]; omega
  let N := 2*q+2*d+33
  have cashN : (2:ℕ)^(N+F+d+7) ≤ 3^(N+q+o) :=
    slope_cash N q o F d (by dsimp [N];omega)
  obtain ⟨n,hn2,hn,cash,prev⟩ := minimal q o F d N padded (by dsimp [N];omega) cashN
  let h := n+o
  let H := q+h
  let I := 7+n+m+K
  have hH : H ≤ 3*q+2*d+37 := by dsimp [H,h,N] at *;omega
  have hI : I ≤ 5*q+2*d+55 := by dsimp [I,N,F] at *;omega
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

#print axioms one_arm
end CollatzConjecture.PureOriginalSevenSaturatedOneArmNow
