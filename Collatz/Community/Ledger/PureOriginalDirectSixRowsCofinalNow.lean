import Collatz.Community.Ledger.OriginalDirectSixRowsNow
import Collatz.Community.Ledger.OriginalInverseAdaptiveRootNow
import Collatz.Community.Ledger.OriginalInverseTargetPhaseNow

namespace CollatzConjecture.PureOriginalDirectSixRowsCofinalNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (W)
open OriginalInverseAdaptiveRootNow (g D Y adaptive_root root_target endpoint_balance endpoint)
open OriginalInverseTargetPhaseNow (target_phase)
open OriginalDirectSixRowsNow (C X row s geom physical)
set_option maxHeartbeats 4000000

def Ready (sameRow upper : Bool) (d m n t z : ℕ) : Prop :=
    0 < C sameRow z ∧ C sameRow z%576=row sameRow ∧ C sameRow z%9=1 ∧ W (C sameRow z)=81000*C sameRow z ∧
    2^d*C sameRow z < B t ∧ shortcutStep^[7+n+m] (C sameRow z)=Y upper t ∧
    (∀ P : ℕ → Prop, (∀ j,P j ↔ P (shortcutStep j)) →
      TriplingAgreementBelowWith W P (B t) → (P (Y upper t) ↔ P 1)) ∧
    3^n*(X sameRow z+2)=2^(n+1)*(2^m*Y upper t+1)

/-- One actual original arm on a whole cofinal refined ternary phase. -/
theorem one_arm (sameRow upper : Bool) (d q r : ℕ) (hd : 101 ≤ d) :
    ∃ r' H m n : ℕ, r ≤ r' ∧ 3^H ≤ r' ∧ r' < r+2*3^H ∧
      r' ≡ r [MOD 3^q] ∧ q ≤ H ∧
      0 < m ∧ m ≤ n ∧ n ≤ H ∧ H=n+(if sameRow then 2 else 4)-g upper ∧
      ∀ v : ℕ, ∃ z : ℕ, Ready sameRow upper d m n (r'+3^H*v) z := by
  obtain ⟨m,R,hm,_,_,root⟩ := adaptive_root upper q r
  obtain ⟨K,hK,hR⟩ := root_target upper q r m R root
  let n := max (q+g upper+2) (2*(m+d+5+s sameRow))
  have hn : q+g upper+2 ≤ n := le_max_left _ _
  have hs : 2*(m+d+5+s sameRow) ≤ n := le_max_right _ _
  have dg : D upper ≤ 3^g upper*2^812 := by cases upper <;> decide +kernel
  let ell := if sameRow then 2 else 4
  let A := if sameRow then 37 else 483
  have hA : A < 3^(ell+2) := by cases sameRow <;> decide
  obtain ⟨r',lr,period,rb,phase,hit⟩ := target_phase (g upper) (D upper) q r m n K R ell A hn hK hR dg hA
  let H := n+ell-g upper
  have hH : q ≤ H := by dsimp [H,ell];split <;> omega
  have hnH : n ≤ H := by cases sameRow <;> cases upper <;> simp [H,ell,g] <;> omega
  refine ⟨r',H,m,n,lr,period,rb,phase,hH,hm,by omega,hnH,rfl,?_⟩
  intro v
  obtain ⟨z,hz⟩ := hit v
  let t := r'+3^H*v
  have shape : 3^n*(X sameRow z+2)=2^(n+1)*(2^m*Y upper t+1) := by
    have e : X sameRow z+2=A+3^(ell+2)*z := by
      cases sameRow <;> simp [X,A,ell] <;> omega
    rw [e]
    exact hz
  have yb := endpoint_balance upper t
  have dp : 0 < D upper := by cases upper <;> decide
  have pos : 0 < (2:ℕ)^m*D upper := Nat.mul_pos (Nat.two_pow_pos _) dp
  have lead : 2^m*Y upper t+1 ≤ (2^m*3^g upper)*2^a t := by
    have h := congrArg (fun k : ℕ => 2^m*k) yb
    rw [Nat.mul_add] at h
    rw [mul_assoc]
    omega
  have L : (3:ℕ)^g upper ≤ 16 := by cases upper <;> decide
  obtain ⟨p,res,un,fee,shr,con,lbl⟩ := physical sameRow t (Y upper t) z n m d _ hd L hs shape lead
  exact ⟨z,p,res,un,fee,shr,con,lbl,shape⟩

/-- The earlier lower donor cannot be too small compared to its fixed
odd-stretch length. This is the exact headroom used for nesting. -/
theorem lower_floor (sameRow : Bool) (t m n z : ℕ) (hm : 0 < m) (ha : n ≤ a t)
    (shape : 3^n*(X sameRow z+2)=2^(n+1)*(2^m*Y false t+1)) :
    2^(a t-n) ≤ C sameRow z := by
  have hpow : 24 ≤ (2:ℕ)^a t := by
    have h : (2:ℕ)^5 ≤ 2^a t := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
    omega
  have low : (2:ℕ)^a t ≤ 2*Y false t := by
    rw [endpoint];simp [B];omega
  have mp : 2 ≤ (2:ℕ)^m := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ m by omega)
  have hmul := Nat.mul_le_mul_right (Y false t) mp
  have hgt : (2:ℕ)^a t < 2^m*Y false t+1 := by omega
  have hg : (2:ℕ)^(a t+n+1) < 3^n*(X sameRow z+2) := by
    rw [shape,show a t+n+1=(n+1)+a t by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_left hgt (Nat.two_pow_pos _)
  have h3 : (3:ℕ)^n ≤ 2^(2*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have e : (2:ℕ)^(a t-n+1)*2^(2*n)=2^(a t+n+1) := by
    rw [←pow_add];congr 1;omega
  have lt : 2^(a t-n+1) < X sameRow z+2 := by
    by_contra! bad
    have bad' : 3^n*(X sameRow z+2) ≤ 2^(a t+n+1) := calc
      _ ≤ 2^(2*n)*(X sameRow z+2) := Nat.mul_le_mul_right _ h3
      _ ≤ 2^(2*n)*2^(a t-n+1) := Nat.mul_le_mul_left _ bad
      _ = _ := by rw [mul_comm,e]
    omega
  rw [pow_succ] at lt
  have geo := (geom sameRow z).2
  omega

/-- The conclusion records both physical donors, not just an abstract
label equivalence. The two caller clocks are zero. -/
def Joint (sameRow : Bool) (d t I J : ℕ) : Prop :=
    I < a t ∧ J < a t ∧
    ∃ CL CU : ℕ, 0 < CU ∧ CU < CL ∧
      CL%576=row sameRow ∧ CU%576=row sameRow ∧ CL%9=1 ∧ CU%9=1 ∧
      W CL=81000*CL ∧ W CU=81000*CU ∧
      2^d*CU < 2^d*CL ∧ 2^d*CL < B t ∧ W CU < W CL ∧ W CL < W (B t) ∧
      shortcutStep^[I] CL=B t ∧ shortcutStep^[J] CU=9*B t-1 ∧
      ∀ P : ℕ → Prop, (∀ j,P j ↔ P (shortcutStep j)) →
        TriplingAgreementBelowWith W P (B t) →
        (P (B t) ↔ P 1) ∧ (P (9*B t-1) ↔ P 1)

private theorem shift_mod (r M v : ℕ) : (r+M*v) ≡ r [MOD M] := by
  change (r+M*v)%M=r%M
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (show M ∣ M*v from ⟨_,rfl⟩),
    Nat.add_zero,Nat.mod_mod]

private theorem pow_dvd {q H : ℕ} (h : q ≤ H) : (3:ℕ)^q ∣ 3^H := by
  refine ⟨3^(H-q),?_⟩
  rw [←pow_add,show q+(H-q)=H by omega]

private theorem extract_phase {r t M : ℕ} (hr : r ≤ t)
    (hm : t ≡ r [MOD M]) : ∃ v : ℕ, t=r+M*v := by
  have h : t%M=r%M := hm
  have h1 := Nat.mod_add_div t M
  have h2 := Nat.mod_add_div r M
  have hq : r/M ≤ t/M := Nat.div_le_div_right hr
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hq
  rw [h,hv,Nat.mul_add] at h1
  exact ⟨v,by omega⟩

/-- Nested refinement of the lower phase by an upper phase. The sameRow
flag permits either of the two exact tariff rows, including row244. -/
theorem both_ternary (sameRow : Bool) (d q r : ℕ) :
    ∃ r' H I J : ℕ, r ≤ r' ∧ r' < r+4*3^H ∧ (r' ≡ r [MOD 3^q]) ∧ q ≤ H ∧
      ∀ v : ℕ, Joint sameRow (max d 101) (r'+3^H*v) I J := by
  let dL := max d 101
  obtain ⟨rL,HL,mL,nL,hrL,periodL,rbL,phL,hHL,hmL,hmnL,hnHL,_,lo⟩ :=
    one_arm sameRow false dL q r (le_max_right _ _)
  let dU := max dL nL
  obtain ⟨rU,HU,mU,nU,hrU,periodU,rbU,phU,hHU,hmU,hmnU,hnHU,_,hi⟩ :=
    one_arm sameRow true dU HL rL (le_trans (le_max_right d 101) (le_max_left _ _))
  let I := 7+nL+mL
  let J := 7+nU+mU
  have hPow3 : (3:ℕ)^HL ≤ 3^HU := Nat.pow_le_pow_right (by decide) hHU
  have rb : rU < r+4*3^HU := by omega
  have ph : rU ≡ r [MOD 3^q] := (phU.of_dvd (pow_dvd hHL)).trans phL
  refine ⟨rU,HU,I,J,le_trans hrL hrU,rb,ph,le_trans hHL hHU,?_⟩
  intro v
  let t := rU+3^HU*v
  have ht : t=rU+3^HU*v := rfl
  have htL : t ≡ rL [MOD 3^HL] := by
    rw [ht]
    exact ((shift_mod rU (3^HU) v).of_dvd (pow_dvd hHU)).trans phU
  have htl : rL ≤ t := by rw [ht];omega
  obtain ⟨vL,hvL⟩ := extract_phase htl htL
  obtain ⟨zL,pL,resL,unL,feeL,shL,conL,lblL,shapeL⟩ := lo vL
  obtain ⟨zU,pU,resU,unU,feeU,shU,conU,lblU,shapeU⟩ := hi v
  rw [←hvL] at shL conL lblL shapeL
  rw [←ht] at shU conU lblU shapeU
  let CL := C sameRow zL
  let CU := C sameRow zU
  have big3 (k : ℕ) : k+1 ≤ (3:ℕ)^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ];omega
  have hT : HU+1 ≤ t := by dsimp [t];have h := big3 HU;omega
  have ha : nL ≤ a t := by unfold a;omega
  have hI : I < a t := by dsimp [I,a];omega
  have hJ : J < a t := by dsimp [J,a];omega
  have fl : 2^(a t-nL) ≤ CL := lower_floor sameRow t mL nL zL hmL ha shapeL
  have hPow : (2:ℕ)^nL ≤ 2^dU := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hshr : 2^nL*CU < 2^a t := calc
    _ ≤ 2^dU*CU := Nat.mul_le_mul_right _ hPow
    _ < B t := shU
    _ ≤ _ := Nat.sub_le _ _
  have hmult : (2:ℕ)^nL*2^(a t-nL)=2^a t := by
    rw [←pow_add,show nL+(a t-nL)=a t by omega]
  have hnest : CU < CL := by
    by_contra! hbad
    have h : (2:ℕ)^nL*2^(a t-nL) ≤ 2^nL*CU := Nat.mul_le_mul_left _ (fl.trans hbad)
    rw [hmult] at h
    omega
  have hCL : CL < B t := by
    have hp : 1 ≤ (2:ℕ)^dL := by
      have h : 0 < (2:ℕ)^dL := by positivity
      exact h
    have h := Nat.mul_le_mul_right CL hp
    rw [one_mul] at h
    exact h.trans_lt shL
  change Joint sameRow dL t I J
  refine ⟨hI,hJ,CL,CU,pU,hnest,resL,resU,unL,unU,feeL,feeU,?_,shL,?_,?_,?_,?_,?_⟩
  · exact Nat.mul_lt_mul_of_pos_left hnest (by positivity)
  · rw [feeU,feeL]
    exact Nat.mul_lt_mul_of_pos_left hnest (by decide)
  · rw [feeL]
    change 81000*C sameRow zL < EvenCoverActualParent.W (B t)
    rw [PureIntegerRelayTail.parent_fee]
    exact Nat.mul_lt_mul_of_pos_left hCL (by decide)
  · simpa [CL,I,endpoint] using conL
  · simpa [CU,J,endpoint] using conU
  · intro P inv below
    exact ⟨by simpa [endpoint] using lblL P inv below,
      by simpa [endpoint] using lblU P inv below⟩

-- Same elementary CRT permutation used in the checked direct packet
-- grade theorem; no new modular census.
private theorem select_grade (N O r R : ℕ) (hN : 0 < N) (hc : Nat.Coprime N 3) :
    ∃ q : ℕ, q < N ∧ (r+3^O*q)%N=R%N := by
  let e (i : Fin N) : Fin N := ⟨(3^O*(i:ℕ)+r)%N,Nat.mod_lt _ hN⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hm : Nat.ModEq N (3^O*(x:ℕ)+r) (3^O*(y:ℕ)+r) := congrArg Fin.val hxy
    have he := (Nat.ModEq.add_right_cancel' r hm).cancel_left_of_coprime (hc.pow_right O)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using he)
  obtain ⟨i,he⟩ := ((Finite.injective_iff_bijective).1 hi).2
    (⟨R%N,Nat.mod_lt _ hN⟩ : Fin N)
  have hm : (3^O*(i:ℕ)+r)%N=R%N := congrArg Fin.val he
  exact ⟨i,i.isLt,by rw [add_comm];exact hm⟩

/-- Both original arms in every split grade congruence, at their exact
unchanged W1 tariff and both caller clocks zero. -/
theorem both_residue (sameRow : Bool) (d q N R : ℕ) (hN : 0 < N)
    (hc : Nat.Coprime N 3) :
    ∃ r H I J : ℕ, R ≤ r ∧ r < R+(N+4)*3^H ∧ q ≤ H ∧
      (r ≡ R [MOD 3^q]) ∧ (r ≡ R [MOD N]) ∧
      ∀ v : ℕ, Joint sameRow (max d 101) (r+3^H*N*v) I J := by
  obtain ⟨r0,H,I,J,hr0,rb,ph,hH,ready⟩ := both_ternary sameRow d q R
  obtain ⟨j,jlt,hj⟩ := select_grade N H r0 R hN hc
  have hb : r0+3^H*j < R+(N+4)*3^H := by
    have hj' := Nat.mul_lt_mul_of_pos_left jlt (show 0 < (3:ℕ)^H by positivity)
    rw [Nat.add_mul,mul_comm N] 
    omega
  refine ⟨r0+3^H*j,H,I,J,by omega,hb,hH,?_,hj,?_⟩
  · exact ((shift_mod r0 (3^H) j).of_dvd (pow_dvd hH)).trans ph
  intro v
  have eq : r0+3^H*j+3^H*N*v=r0+3^H*(j+N*v) := by ring
  rw [eq]
  exact ready (j+N*v)

/-- Every positive modulus decomposes into its 3-primary part and
a factor prime to 3, proved without prime-factorization computation. -/
private theorem split_three (N : ℕ) (hN : 0 < N) :
    ∃ q N0 : ℕ, 0 < N0 ∧ Nat.Coprime N0 3 ∧ N=3^q*N0 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : 3∣N
    · obtain ⟨k,hk⟩ := h
      have kp : 0 < k := by omega
      have kl : k < N := by omega
      obtain ⟨q,N0,h0,hc,he⟩ := ih k kl kp
      refine ⟨q+1,N0,h0,hc,?_⟩
      rw [hk,he,pow_succ];ring
    · exact ⟨0,N,hN,((Nat.prime_three.coprime_iff_not_dvd).2 h).symm,by simp⟩

/-- Every grade congruence modulo a positive integer contains a cofinal
subprogression with two strictly nested actual same-rank donors. Both
are in the parent's own row when sameRow=true. -/
theorem every_congruence (sameRow : Bool) (d N R : ℕ) (hN : 0 < N) :
    ∃ r M I J : ℕ, R ≤ r ∧ r < R+5*M ∧ 0 < M ∧ N∣M ∧ (r ≡ R [MOD N]) ∧
      ∀ v : ℕ, Joint sameRow (max d 101) (r+M*v) I J := by
  obtain ⟨q,N0,h0,hc,he⟩ := split_three N hN
  obtain ⟨r,H,I,J,hr,rb,hH,ph3,ph0,ready⟩ := both_residue sameRow d q N0 R h0 hc
  have hd : N∣3^H*N0 := by
    rw [he]
    obtain ⟨z,hz⟩ := pow_dvd hH
    exact ⟨z,by rw [hz];ring⟩
  have hcop : Nat.Coprime (3^q) N0 := hc.symm.pow_left _
  have hp : r ≡ R [MOD N] := by
    rw [he]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨ph3,ph0⟩
  have bound : r < R+5*(3^H*N0) := by
    have h : N0+4 ≤ 5*N0 := by omega
    have h' := Nat.mul_le_mul_right ((3:ℕ)^H) h
    have e : (5*N0)*3^H=5*(3^H*N0) := by ring
    rw [e] at h'
    omega
  exact ⟨r,3^H*N0,I,J,hr,bound,by positivity,hd,hp,ready⟩

#print axioms one_arm
#print axioms lower_floor
#print axioms both_ternary
#print axioms both_residue
#print axioms every_congruence
end CollatzConjecture.PureOriginalDirectSixRowsCofinalNow
