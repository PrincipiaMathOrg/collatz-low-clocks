import Collatz.Community.Ledger.SymbolicMergerReset

namespace CollatzConjecture.SymbolicMergerValuation
open SymbolicMergerClocks SymbolicMergerReset
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

/-- The finite dyadic valuation of a positive natural, with value
zero at zero (which is never used as a positive exponent). -/
def nu (n : ℕ) : ℕ :=
  if n=0 then 0 else if n%2=1 then 0 else 1+nu (n/2)
termination_by n
decreasing_by omega

def tau (n : ℕ) : ℕ := if n%2=0 then 2+nu n else 1

private theorem nu_odd (n : ℕ) (h : n%2=1) : nu n=0 := by
  rw [nu]
  have hn : n≠0 := by omega
  simp [hn,h]

private theorem nu_even (n : ℕ) (hp : 0<n) (he : n%2=0) :
    nu n=1+nu (n/2) := by
  rw [nu]
  have hn : n≠0 := by omega
  simp [hn,he]

private theorem three_even (k : ℕ) : (3:ℤ)^(2*k)%8=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,pow_add,Int.mul_emod,ih]
    decide

private theorem three_odd (k : ℕ) : (3:ℤ)^(2*k+1)%8=3 := by
  rw [pow_add,Int.mul_emod,three_even]
  decide

/-- Exact (not merely lower) two-adic valuation of 3^n-1. -/
theorem ternary_valuation (n : ℕ) (hn : 0<n) :
    ∃ u : ℤ, u%2=1 ∧ (3:ℤ)^n-1=2^(tau n)*u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n%2=0
    · let k := n/2
      have hk : n=2*k := by dsimp [k];omega
      have kp : 0<k := by omega
      have kl : k<n := by omega
      obtain ⟨u,hu,hf⟩ := ih k kl kp
      have hnu : nu n=1+nu k := nu_even n hn he
      have hprod : (3:ℤ)^n-1=((3:ℤ)^k-1)*((3:ℤ)^k+1) := by
        rw [show n=k+k by omega,pow_add]
        ring
      by_cases hke : k%2=0
      · have hm : (3:ℤ)^k%8=1 := by
          rw [show k=2*(k/2) by omega]
          exact three_even (k/2)
        let w : ℤ := ((3:ℤ)^k+1)/2
        have hw : (3:ℤ)^k+1=2*w := by dsimp [w];omega
        have hwo : w%2=1 := by dsimp [w];omega
        have ht : tau n=tau k+1 := by simp [tau,he,hke,hnu];omega
        refine ⟨u*w,by rw [Int.mul_emod,hu,hwo];decide,?_⟩
        rw [hprod,hf,hw,ht,pow_succ]
        ring
      · have hko : k%2=1 := by omega
        have hm : (3:ℤ)^k%8=3 := by
          rw [show k=2*(k/2)+1 by omega]
          exact three_odd (k/2)
        let w : ℤ := ((3:ℤ)^k+1)/4
        have hw : (3:ℤ)^k+1=4*w := by dsimp [w];omega
        have hwo : w%2=1 := by dsimp [w];omega
        have ht : tau n=tau k+2 := by
          simp [tau,he,hke,hnu,nu_odd k hko]
        refine ⟨u*w,by rw [Int.mul_emod,hu,hwo];decide,?_⟩
        rw [hprod,hf,hw,ht,pow_add]
        norm_num <;> ring
    · have hm : (3:ℤ)^n%8=3 := by
        rw [show n=2*(n/2)+1 by omega]
        exact three_odd (n/2)
      let u : ℤ := ((3:ℤ)^n-1)/2
      have hu : u%2=1 := by dsimp [u];omega
      have hf : (3:ℤ)^n-1=2*u := by dsimp [u];omega
      exact ⟨u,hu,by simpa [tau,he] using hf⟩

/-- This recursive sum is floor(n/2)+floor(n/4)+..., without
factorials or an external analytic estimate. -/
def floorSum (n : ℕ) : ℕ :=
  if n=0 then 0 else n/2+floorSum (n/2)
termination_by n
decreasing_by omega

private theorem floor_pos (n : ℕ) (h : 0<n) :
    floorSum n=n/2+floorSum (n/2) := by
  rw [floorSum]
  have hn : n≠0 := by omega
  simp [hn]

theorem floorSum_le (n : ℕ) : floorSum n≤n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=0
    · subst n;rw [floorSum];simp
    · rw [floor_pos n (by omega)]
      have hh := ih (n/2) (by omega)
      omega

/-- Consecutive increments are the exact dyadic valuations. -/
theorem floor_increment (n : ℕ) (hn : 0<n) :
    floorSum n=floorSum (n-1)+nu n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=1
    · subst n
      rw [floor_pos 1 (by decide),nu_odd 1 (by decide)]
      norm_num
    · have hp : 0<n-1 := by omega
      rw [floor_pos n hn,floor_pos (n-1) hp]
      by_cases he : n%2=0
      · rw [nu_even n hn he,show (n-1)/2=n/2-1 by omega]
        have hk := ih (n/2) (by omega) (by omega)
        omega
      · rw [nu_odd n (by omega),show (n-1)/2=n/2 by omega]
        omega

/-- Total number of ticks budgeted for reducing q to zero. -/
def budget (n : ℕ) : ℕ := 2*n+n/2+floorSum n

theorem budget_step (n : ℕ) (hn : 0<n) :
    budget n=budget (n-1)+(tau n+1) := by
  unfold budget tau
  have h := floor_increment n hn
  by_cases he : n%2=0
  · simp only [he,if_true]
    omega
  · simp only [he,if_false]
    have hu := nu_odd n (by omega)
    omega

theorem budget_le (n : ℕ) : budget n≤3*n+n/2 := by
  unfold budget
  have h := floorSum_le n
  omega

/-- Reduction to q=0 with linear clock cost and bounded offset.
The budget counts exact valuations, not the worst possible stripping
cost repeated q times. -/
theorem reduce (q : ℕ) (S e : ℤ) (hS : 0<S) (hpow : (3:ℤ)^q<S)
    (hlo : -2*S<e) (hhi : e<2*S) :
    ∃ l : ℕ, l≤budget q ∧ ∃ f : ℤ, -2*S<f ∧ f<2*S ∧
      ∀ H : ℕ, At 0 f H → At q e (H+l) := by
  induction q generalizing e with
  | zero => exact ⟨0,Nat.zero_le _,e,hlo,hhi,by intro H h;simpa using h⟩
  | succ q ih =>
    obtain ⟨u,hu,hf⟩ := ternary_valuation (q+1) (by omega)
    have ht : 0<tau (q+1) := by unfold tau; split <;> omega
    obtain ⟨l,hl,e',elo,ehi,go⟩ :=
      decrement q (tau (q+1)) e S u ht hu hf hS hpow hlo hhi
    have hpow' : (3:ℤ)^q<S := by
      rw [pow_succ] at hpow
      have hp : 0<(3:ℤ)^q := by positivity
      omega
    obtain ⟨k,hk,f,flo,fhi,back⟩ := ih e' hpow' elo ehi
    have hb := budget_step (q+1) (by omega)
    have hb' : budget (q+1)=budget q+(tau (q+1)+1) := by simpa using hb
    refine ⟨k+l,by omega,f,flo,fhi,?_⟩
    intro H h
    have h' := go (H+k) (back H h)
    simpa [Nat.add_assoc] using h'

/-- Full signed linear residual clock bound, for a common bit bound
on the input offset and ternary slope. This is not pointwise. -/
theorem linear_merger (q K : ℕ) (e : ℤ)
    (he : e.natAbs<2^K) (hp : (3:ℕ)^q<2^K) :
    ∃ H : ℕ, At q e H ∧ H≤3*q+q/2+5*K+7 := by
  let S : ℤ := 2^K
  have sPos : 0<S := by dsimp [S];positivity
  have hpow : (3:ℤ)^q<S := by dsimp [S];exact_mod_cast hp
  obtain ⟨heL,heU⟩ := (abs_interval e (2^K)).mp he
  push_cast at heL heU
  change -S<e at heL
  change e<S at heU
  have hlo : -2*S<e := by omega
  have hhi : e<2*S := by omega
  obtain ⟨l,hl,f,flo,fhi,go⟩ := reduce q S e sPos hpow hlo hhi
  have hSf : (2:ℤ)^(K+1)=2*S := by dsimp [S];rw [pow_succ];ring
  have habs : f.natAbs<2^(K+1) := by
    apply (abs_interval f (2^(K+1))).mpr
    push_cast
    rw [hSf]
    constructor <;> omega
  obtain ⟨H,hH,hbound⟩ := cleanup_bits f (K+1) habs
  have hb := budget_le q
  refine ⟨H+l,go H hH,by omega⟩

#print axioms ternary_valuation
#print axioms budget_step
#print axioms linear_merger
end CollatzConjecture.SymbolicMergerValuation
