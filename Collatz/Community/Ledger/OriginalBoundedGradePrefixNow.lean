import Collatz.Community.Ledger.BoundedActualInversePrefixNow
import Collatz.Community.Ledger.OriginalInverseWeightedPhaseNow

namespace CollatzConjecture.OriginalBoundedGradePrefixNow
open Function TriplingNineStackedThree
open OriginalInverseAdaptiveRootNow (g D Y endpoint_balance endpoint power_mod9)
open PureIntegerRelayTail (a B)
open BoundedActualInversePrefixNow (whole_prefix_with_carry short_even)
open OriginalInverseWeightedPhaseNow (weighted_progression)
set_option maxHeartbeats 4000000

theorem unit_endpoint (upper : Bool) (t : ℕ) :
    0 < Y upper t ∧ Y upper t%3 ≠ 0 := by
  have bal := endpoint_balance upper t
  have dy := power_mod9 t
  have low : 128 ≤ (2:ℕ)^a t := by
    simpa only [show (2:ℕ)^7=128 by decide] using
      Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 7 ≤ a t by unfold a;omega)
  change (2:ℕ)^a t%9=4%9 at dy
  cases upper <;> simp [g,D] at bal <;> omega

/-- A single whole dyadic period at any coarse ternary depth.
The exact positive quotient is extracted without enumerating t. -/
theorem period_factor (q j : ℕ) :
    ∃ v : ℕ, (2:ℕ)^(66*3^q*j)=1+3^(q+2)*v := by
  have per := weighted_progression q 1 1 0 j (by simp [Nat.ModEq])
  have phase : (2:ℕ)^(66*3^q*j)%3^(q+2)=1%3^(q+2) := by
    simpa only [zero_add,one_mul,Nat.mul_assoc,Nat.ModEq] using per
  have hM : 1 < (3:ℕ)^(q+2) := by
    have h : 9 ≤ (3:ℕ)^(q+2) := by
      simpa only [show (3:ℕ)^2=9 by decide] using Nat.pow_le_pow_right (by decide : 1 ≤ (3:ℕ)) (show 2 ≤ q+2 by omega)
    omega
  rw [Nat.mod_eq_of_lt hM] at phase
  refine ⟨(2:ℕ)^(66*3^q*j)/3^(q+2),?_⟩
  have h := Nat.mod_add_div ((2:ℕ)^(66*3^q*j)) (3^(q+2))
  rw [phase] at h
  exact h.symm

/-- Linear bounded actual inverse prefix for the ENTIRE coarse grade
cylinder, its fixed odd count q+g, short last even offset, and the
exact cleared affine difference needed for the new target lift. -/
theorem grade_prefix_from (cap : ℕ → ℕ)
    (preword : ∀ p y : ℕ, 0 < y → y%3≠0 →
      ∃ K S x : ℕ, p ≤ K ∧ K ≤ cap p ∧ 0 < x ∧ x%3≠0 ∧
        3^p*x+S=2^K*y ∧ S ≤2^K*3^p ∧
        ∀ v : ℕ,
          shortcutStep^[K] (x+2^K*9*v)=y+3^(p+2)*v ∧
          3^p*(x+2^K*9*v)+S=2^K*(y+3^(p+2)*v))
    (upper : Bool) (q r : ℕ) :
    ∃ K S x0 m : ℕ, q+g upper ≤ K ∧ K ≤ cap (q+g upper) ∧ 0 < x0 ∧
      m ≤ 5 ∧ 9∣2^m*x0+1 ∧ S ≤ 2^K*3^(q+g upper) ∧
      ∀ j : ℕ, ∃ x : ℕ,
        let t := r+3^q*j
        0 < x ∧ shortcutStep^[K] x=Y upper t ∧
        3^(q+g upper)*x+S=2^K*Y upper t ∧
        (∀ m' n : ℕ,
          let w := (2:ℕ)^(n+1+m'+K+a r)
          3^q*(2^(n+1)*(2^m'*x+1))+w=
          3^q*(2^(n+1)*(2^m'*x0+1))+w*2^(66*3^q*j)) := by
  let p := q+g upper
  obtain ⟨yp,yu⟩ := unit_endpoint upper r
  obtain ⟨K,S,x0,hK,hK4,xp,xu,aff,hS,word⟩ := preword p (Y upper r) yp yu
  obtain ⟨m,hm,mroot⟩ := short_even x0 xu
  refine ⟨K,S,x0,m,hK,hK4,xp,hm,mroot,hS,?_⟩
  intro j
  obtain ⟨v,hv⟩ := period_factor q j
  let t := r+3^q*j
  let w0 := (2:ℕ)^a r
  let x := x0+2^K*9*(w0*v)
  obtain ⟨hit,carry⟩ := word (w0*v)
  have e : a t=a r+66*3^q*j := by dsimp [t];unfold a;ring
  have ep : (2:ℕ)^a t=w0*(1+3^(q+2)*v) := by rw [e,pow_add,hv] <;> rfl
  have b1 := endpoint_balance upper r
  have b2 := endpoint_balance upper t
  have yd : Y upper t=Y upper r+3^(p+2)*(w0*v) := by
    have hd : 3^(g upper)*2^a t=3^(g upper)*2^a r+3^(p+2)*(w0*v) := calc
      _ = 3^g upper*(w0*(1+3^(q+2)*v)) := by rw [ep]
      _ = 3^g upper*w0+(3^g upper*3^(q+2))*(w0*v) := by ring
      _ = _ := by
        rw [←pow_add,show g upper+(q+2)=p+2 by dsimp [p];omega] <;> rfl
    omega
  refine ⟨x,by dsimp [x];omega,?_,?_,?_⟩
  · change shortcutStep^[K] x=Y upper t
    rw [yd]
    exact hit
  · change 3^p*x+S=2^K*Y upper t
    rw [yd]
    exact carry
  · intro m' n
    let w := (2:ℕ)^(n+1+m'+K+a r)
    change 3^q*(2^(n+1)*(2^m'*x+1))+w=
      3^q*(2^(n+1)*(2^m'*x0+1))+w*2^(66*3^q*j)
    rw [hv]
    have ww : w=2^(n+1)*2^m'*2^K*w0 := by
      dsimp [w,w0]
      rw [pow_add (2:ℕ) (n+1+m'+K) (a r),pow_add (2:ℕ) (n+1+m') K,pow_add (2:ℕ) (n+1) m']
    have e3 : (3:ℕ)^(q+2)=3^q*9 := by rw [pow_add];norm_num
    rw [ww,e3]
    dsimp [x]
    ring

/-- The checked four-tick-per-odd inverse policy is one instance. -/
theorem grade_prefix_with_carry (upper : Bool) (q r : ℕ) :
    ∃ K S x0 m : ℕ, q+g upper ≤ K ∧ K ≤ 4*(q+g upper) ∧ 0 < x0 ∧
      m ≤ 5 ∧ 9∣2^m*x0+1 ∧ S ≤ 2^K*3^(q+g upper) ∧
      ∀ j : ℕ, ∃ x : ℕ,
        let t := r+3^q*j
        0 < x ∧ shortcutStep^[K] x=Y upper t ∧
        3^(q+g upper)*x+S=2^K*Y upper t ∧
        (∀ m' n : ℕ,
          let w := (2:ℕ)^(n+1+m'+K+a r)
          3^q*(2^(n+1)*(2^m'*x+1))+w=
          3^q*(2^(n+1)*(2^m'*x0+1))+w*2^(66*3^q*j)) := by
  exact grade_prefix_from (fun p => 4*p) whole_prefix_with_carry upper q r

theorem grade_prefix (upper : Bool) (q r : ℕ) :
    ∃ K S x0 m : ℕ, q+g upper ≤ K ∧ K ≤ 4*(q+g upper) ∧ 0 < x0 ∧
      m ≤ 5 ∧ 9∣2^m*x0+1 ∧
      ∀ j : ℕ, ∃ x : ℕ,
        let t := r+3^q*j
        0 < x ∧ shortcutStep^[K] x=Y upper t ∧
        3^(q+g upper)*x+S=2^K*Y upper t ∧
        (∀ n : ℕ,
          let w := (2:ℕ)^(n+1+m+K+a r)
          3^q*(2^(n+1)*(2^m*x+1))+w=
          3^q*(2^(n+1)*(2^m*x0+1))+w*2^(66*3^q*j)) := by
  obtain ⟨K,S,x0,m,hK,cap,xp,hm,root,_,all⟩ := grade_prefix_with_carry upper q r
  refine ⟨K,S,x0,m,hK,cap,xp,hm,root,?_⟩
  intro j
  obtain ⟨x,hx,hit,aff,hlift⟩ := all j
  exact ⟨x,hx,hit,aff,hlift m⟩

/-- Lead estimate which uses the recovered odd count p, not the full
preword clock as a crude dyadic expansion. -/
theorem lead (upper : Bool) (t p K S x m : ℕ) (hK : p ≤ K)
    (carry : 3^p*x+S=2^K*Y upper t) :
    2^m*x+1 ≤ (2^(m+K-p)*(3^g upper+1))*2^a t := by
  have aux : (2:ℕ)^p ≤ 3^p := Nat.pow_le_pow_left (by decide) _
  have h1 := Nat.mul_le_mul_right x aux
  have h2 : (2:ℕ)^K=2^p*2^(K-p) := by rw [←pow_add,show p+(K-p)=K by omega]
  have h3 : (2:ℕ)^p*x ≤ 2^p*(2^(K-p)*Y upper t) := by
    rw [←mul_assoc,←h2]
    omega
  have h4 : x ≤ 2^(K-p)*Y upper t := by
    by_contra! bad
    have h := Nat.mul_lt_mul_of_pos_left bad (Nat.two_pow_pos p)
    omega
  have e := Nat.mul_le_mul_left ((2:ℕ)^m) h4
  rw [←mul_assoc,←pow_add,show m+(K-p)=m+K-p by omega] at e
  have bal := endpoint_balance upper t
  have hY : Y upper t ≤ 3^g upper*2^a t := by omega
  have h5 := e.trans (Nat.mul_le_mul_left ((2:ℕ)^(m+K-p)) hY)
  have pp : 1 ≤ (2:ℕ)^(m+K-p)*2^a t := by
    have h : 0 < (2:ℕ)^(m+K-p)*2^a t := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    omega
  calc
    _ ≤ 2^(m+K-p)*(3^g upper*2^a t)+2^(m+K-p)*2^a t := by omega
    _ = _ := by ring

#print axioms unit_endpoint
#print axioms period_factor
#print axioms grade_prefix_from
#print axioms grade_prefix_with_carry
#print axioms grade_prefix
#print axioms lead
end CollatzConjecture.OriginalBoundedGradePrefixNow
