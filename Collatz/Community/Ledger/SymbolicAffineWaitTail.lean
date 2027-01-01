import Collatz.Community.Ledger.SymbolicAffineWait
import Mathlib

namespace CollatzConjecture.SymbolicAffineWaitTail
open SymbolicAffineFairBits SymbolicAffineWait
noncomputable section
set_option maxHeartbeats 5000000

/-- Failure to have reached an odd offset after n fair ticks,
counting an already odd initial offset as exited at n=0. -/
def unexited : ℕ → State → ℝ
  | 0,s => if s.2%2=1 then 0 else 1
  | n+1,s => if s.2%2=1 then 0 else
      (unexited n (next s false)+unexited n (next s true))/2

theorem low_tail (n q k τ : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^τ*u) (hk : k<τ) (he : Exact k e) :
    unexited n (q,e)=if n<k then 1 else 0 := by
  induction n generalizing k e with
  | zero =>
    cases k with
    | zero =>
      rcases he with ⟨v,hv,h⟩
      have hodd : e%2=1 := by simpa [h] using hv
      simp [unexited,hodd]
    | succ k =>
      have hEven : e%2=0 := by
        rcases he with ⟨v,hv,h⟩
        rw [h,pow_succ,show (2:ℤ)^k*2*v=2*((2:ℤ)^k*v) by ring]
        omega
      simp [unexited,hEven]
  | succ n ih =>
    cases k with
    | zero =>
      rcases he with ⟨v,hv,h⟩
      have hodd : e%2=1 := by simpa [h] using hv
      simp [unexited,hodd]
    | succ k =>
      have hEven : e%2=0 := by
        rcases he with ⟨v,hv,h⟩
        rw [h,pow_succ,show (2:ℤ)^k*2*v=2*((2:ℤ)^k*v) by ring]
        omega
      have hτ : τ=k+1+(τ-(k+2))+1 := by omega
      have hf' : (3:ℤ)^q-1=2^(k+1+(τ-(k+2))+1)*u := by rwa [←hτ]
      rcases low_split q k (τ-(k+2)) u e hu hf' he with ⟨x,y,h0,h1,hx,hy⟩
      simp only [unexited,Prod.snd,hEven,zero_ne_one,if_false,h0,h1]
      rw [ih k x (by omega) hx,ih k y (by omega) hy]
      by_cases h : n<k
      · have h' : n+1<k+1 := by omega
        norm_num [h,h']
      · have h' : ¬n+1<k+1 := by omega
        norm_num [h,h']

/-- The high phase has an exact geometric tail, followed by a
deterministic low countdown of k ticks. There is no offset-size term. -/
theorem high_tail (n q k : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1)*u) (he : High (k+1) e) :
    unexited n (q,e)=(1/2:ℝ)^(n-k) := by
  have heven (z : ℤ) (hz : High (k+1) z) : z%2=0 := by
    rcases hz with ⟨v,h⟩
    rw [h,pow_succ,show (2:ℤ)^k*2*v=2*((2:ℤ)^k*v) by ring]
    omega
  induction n generalizing e with
  | zero => simp [unexited,heven e he]
  | succ n ih =>
    rcases high_split q k u e hu hf he with ⟨x,y,h0,h1,hs⟩
    simp only [unexited,Prod.snd,heven e he,zero_ne_one,if_false,h0,h1]
    have arith :
        (((1/2:ℝ)^(n-k))+(if n<k then 1 else 0))/2=(1/2:ℝ)^(n+1-k) := by
      by_cases hh : n<k
      · have hz : n-k=0 := by omega
        have hz' : n+1-k=0 := by omega
        norm_num [hh,hz,hz']
      · have hp : n+1-k=(n-k)+1 := by omega
        rw [hp,pow_succ]
        simp [hh,div_eq_mul_inv]
    rcases hs with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [ih x hx,low_tail n q k (k+1) u y hu hf (by omega) hy]
      exact arith
    · rw [low_tail n q k (k+1) u x hu hf (by omega) hx,ih y hy]
      linarith

theorem unexited_bound (n q k : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1)*u) :
    unexited n (q,e)≤(1/2:ℝ)^(n-k) := by
  rcases SymbolicMergerReset.factor_or_dvd (k+1) e with he|⟨l,hl,v,hv,he⟩
  · exact le_of_eq (high_tail n q k u e hu hf he)
  · rw [low_tail n q l (k+1) u e hu hf hl ⟨v,hv,he⟩]
    by_cases h : n<l
    · have h0 : n-k=0 := by omega
      simp [h,h0]
    · simpa [h] using (pow_nonneg (by norm_num : (0:ℝ)≤1/2) (n-k))

/-- Exact finite geometric majorant for all capped waiting clocks. -/
theorem geometric_sum_bound (N k : ℕ) :
    (∑ i ∈ Finset.range N, (1/2:ℝ)^(i-k))≤(k:ℝ)+2 := by
  have stronger (N : ℕ) :
      (∑ i ∈ Finset.range N, (1/2:ℝ)^(i-k))≤
        (min N k:ℕ)+2*(1-(1/2:ℝ)^(N-k)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases h : N<k
      · have h0 : N-k=0 := by omega
        have h1 : N+1-k=0 := by omega
        have hm : min N k=N := min_eq_left (by omega)
        have hm' : min (N+1) k=N+1 := min_eq_left (by omega)
        simp [h0,h1,hm,hm'] at ih ⊢
        linarith
      · have hm : min N k=k := min_eq_right (by omega)
        have hm' : min (N+1) k=k := min_eq_right (by omega)
        have hp : N+1-k=(N-k)+1 := by omega
        rw [hm] at ih
        rw [hm',hp,pow_succ]
        nlinarith
  have h := stronger N
  have hmin : ((min N k:ℕ):ℝ)≤k := by exact_mod_cast min_le_right N k
  have hpow : 0≤(1/2:ℝ)^(N-k) := by positivity
  linarith

/-- Uniform expected capped waiting length ≤ k+2, where tau=k+1.
Adding the ensuing one-tick directional jump gives tau+2. -/
theorem capped_wait_clock (N q k : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1)*u) :
    (∑ i ∈ Finset.range N, unexited i (q,e))≤(k:ℝ)+2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, (1/2:ℝ)^(i-k) :=
      Finset.sum_le_sum (fun i hi => unexited_bound i q k u e hu hf)
    _ ≤ _ := geometric_sum_bound N k

#print axioms low_tail
#print axioms high_tail
#print axioms unexited_bound
#print axioms capped_wait_clock
end
end CollatzConjecture.SymbolicAffineWaitTail
