import Collatz.Community.Ledger.SymbolicAffinePotential
import Collatz.Community.Ledger.SymbolicMergerReset

namespace CollatzConjecture.SymbolicAffineWait
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicMergerReset
noncomputable section
set_option maxHeartbeats 5000000

def Exact (k : ℕ) (e : ℤ) : Prop :=
  ∃ u : ℤ, u%2=1 ∧ e=2^k*u

def High (k : ℕ) (e : ℤ) : Prop :=
  ∃ u : ℤ, e=2^k*u

private theorem even_eq (q : ℕ) (e x y : ℤ)
    (hx : e=2*x) (hy : 3*e+1-(3:ℤ)^q=2*y) :
    next (q,e) false=(q,x) ∧ next (q,e) true=(q,y) := by
  have he : e%2=0 := by omega
  have h0 : e/2=x := by omega
  have h1 : (3*e+1-(3:ℤ)^q)/2=y := by omega
  simp [next,he,h0,h1]

/-- Below the high threshold both children decrease the exact
valuation, regardless of the sign of the offset. -/
theorem low_split (q k l : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1+l+1)*u) (he : Exact (k+1) e) :
    ∃ x y : ℤ, next (q,e) false=(q,x) ∧ next (q,e) true=(q,y) ∧
      Exact k x ∧ Exact k y := by
  rcases he with ⟨v,hv,he⟩
  let c : ℤ := (2:ℤ)^(l+1)*u
  have hc : c%2=0 := by
    dsimp [c]
    rw [pow_succ]
    have hh : (2:ℤ)^l*2*u=2*((2:ℤ)^l*u) := by ring
    rw [hh]
    omega
  have hf' : (3:ℤ)^q-1=2^(k+1)*c := by
    rw [hf]
    dsimp [c]
    rw [show k+1+l+1=(k+1)+(l+1) by omega,pow_add]
    ring
  let x : ℤ := 2^k*v
  let y : ℤ := 2^k*(3*v-c)
  have hx : e=2*x := by rw [he,pow_succ];dsimp [x];ring
  have hy : 3*e+1-(3:ℤ)^q=2*y := by
    rw [he]
    dsimp [y]
    rw [pow_succ] at hf' ⊢
    linear_combination -hf'
  have hh := even_eq q e x y hx hy
  exact ⟨x,y,hh.1,hh.2,⟨v,hv,rfl⟩,⟨3*v-c,by omega,rfl⟩⟩

/-- At high valuation exactly one bit remains high and the other
has valuation one below the threshold. -/
theorem high_split (q k : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1)*u) (he : High (k+1) e) :
    ∃ x y : ℤ, next (q,e) false=(q,x) ∧ next (q,e) true=(q,y) ∧
      ((High (k+1) x ∧ Exact k y) ∨ (Exact k x ∧ High (k+1) y)) := by
  rcases he with ⟨v,he⟩
  let x : ℤ := 2^k*v
  let y : ℤ := 2^k*(3*v-u)
  have hx : e=2*x := by rw [he,pow_succ];dsimp [x];ring
  have hy : 3*e+1-(3:ℤ)^q=2*y := by
    rw [he]
    dsimp [y]
    rw [pow_succ] at hf ⊢
    linear_combination -hf
  have hh := even_eq q e x y hx hy
  refine ⟨x,y,hh.1,hh.2,?_⟩
  by_cases hv : v%2=0
  · left
    refine ⟨⟨v/2,?_⟩,⟨3*v-u,by omega,rfl⟩⟩
    have h : v=2*(v/2) := by omega
    dsimp [x]
    rw [pow_succ]
    linear_combination (2:ℤ)^k*h
  · right
    have h : (3*v-u)%2=0 := by omega
    refine ⟨⟨v,by omega,rfl⟩,⟨(3*v-u)/2,?_⟩⟩
    have h' : 3*v-u=2*((3*v-u)/2) := by omega
    dsimp [y]
    rw [pow_succ]
    linear_combination (2:ℤ)^k*h'

/-- Mean potential at the odd-offset exit or at a fixed tick cap,
whichever comes first. -/
def waitMoment : ℕ → State → ℝ
  | 0,s => V s
  | n+1,s => if s.2%2=1 then V s else
      (waitMoment n (next s false)+waitMoment n (next s true))/2

theorem low_moment (n q k τ : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^τ*u) (hk : k<τ) (he : Exact k e) :
    waitMoment n (q,e)=moment (min n k) (q,e) := by
  induction n generalizing k e with
  | zero => simp [waitMoment,moment]
  | succ n ih =>
    cases k with
    | zero =>
      rcases he with ⟨v,hv,h⟩
      have ho : e%2=1 := by simpa using (show e%2=1 by simpa [h] using hv)
      simp [waitMoment,moment,ho]
    | succ k =>
      have hx : e%2=0 := by
        rcases he with ⟨v,hv,h⟩
        rw [h,pow_succ]
        rw [show (2:ℤ)^k*2*v=2*((2:ℤ)^k*v) by ring]
        omega
      have hτ : τ=k+1+(τ-(k+2))+1 := by omega
      have hf' : (3:ℤ)^q-1=2^(k+1+(τ-(k+2))+1)*u := by rwa [←hτ]
      rcases low_split q k (τ-(k+2)) u e hu hf' he with
        ⟨x,y,h0,h1,hx',hy'⟩
      have hm : min (n+1) (k+1)=min n k+1 := by omega
      simp only [waitMoment,Prod.snd,hx,zero_ne_one,if_false,hm,moment,h0,h1]
      rw [ih k x (by omega) hx',ih k y (by omega) hy']

/-- Uniform unconditioned capped wait bound, including at high
valuation. The half probability of exiting the high region prevents
the additive overhead from accumulating without bound. -/
theorem high_moment (n q k : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1)*u) (he : High (k+1) e) :
    waitMoment n (q,e)≤V (q,e)+34 := by
  induction n generalizing e with
  | zero => simp only [waitMoment];linarith
  | succ n ih =>
    have heven : e%2=0 := by
      rcases he with ⟨v,h⟩
      rw [h,pow_succ]
      rw [show (2:ℤ)^k*2*v=2*((2:ℤ)^k*v) by ring]
      omega
    rcases high_split q k u e hu hf he with ⟨x,y,h0,h1,hs⟩
    have h := fair_drift (q,e)
    rw [h0,h1] at h
    have hr : rho≤1 := by norm_num [rho]
    have hv := mul_le_mul_of_nonneg_right hr (V_nonneg (q,e))
    simp only [waitMoment,Prod.snd,heven,zero_ne_one,if_false,h0,h1]
    rcases hs with ⟨hx,hy⟩|⟨hx,hy⟩
    · have hix := ih x hx
      have hiy := moment_le_add (min n k) (q,y)
      rw [←low_moment n q k (k+1) u y hu hf (by omega) hy] at hiy
      linarith
    · have hix := moment_le_add (min n k) (q,x)
      rw [←low_moment n q k (k+1) u x hu hf (by omega) hx] at hix
      have hiy := ih y hy
      linarith

theorem wait_moment (n q k : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1)*u) :
    waitMoment n (q,e)≤V (q,e)+34 := by
  rcases factor_or_dvd (k+1) e with he|⟨l,hl,v,hv,he⟩
  · exact high_moment n q k u e hu hf he
  · rw [low_moment n q l (k+1) u e hu hf hl ⟨v,hv,he⟩]
    have h := moment_le_add (min n l) (q,e)
    linarith

/-- At zero exponent the even waiting stage is multiplicatively
contractive, including even offset zero; there is no additive cost. -/
theorem zero_wait_moment (n : ℕ) (e : ℤ) :
    waitMoment n (0,e)≤V (0,e) := by
  induction n generalizing e with
  | zero => simp [waitMoment]
  | succ n ih =>
    by_cases h : e%2=1
    · simp [waitMoment,h]
    · have he : e%2=0 := by omega
      have h0 : (next (0,e) false).1=0 := by simp [next,he]
      have h1 : (next (0,e) true).1=0 := by simp [next,he]
      have p0 : (0,(next (0,e) false).2)=next (0,e) false :=
        Prod.ext h0.symm rfl
      have p1 : (0,(next (0,e) true).2)=next (0,e) true :=
        Prod.ext h1.symm rfl
      have hh0 := ih (next (0,e) false).2
      have hh1 := ih (next (0,e) true).2
      rw [p0] at hh0
      rw [p1] at hh1
      have hd := zero_even_drift e he
      have hρ : rho≤1 := by norm_num [rho]
      have hv := mul_le_mul_of_nonneg_right hρ (V_nonneg (0,e))
      simp only [waitMoment,Prod.snd,h,if_false]
      linarith

#print axioms low_split
#print axioms high_split
#print axioms low_moment
#print axioms high_moment
#print axioms wait_moment
#print axioms zero_wait_moment
end
end CollatzConjecture.SymbolicAffineWait
