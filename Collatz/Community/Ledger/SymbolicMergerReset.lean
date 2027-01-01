import Collatz.Community.Ledger.SymbolicMergerClocks

namespace CollatzConjecture.SymbolicMergerReset
open SymbolicMergerClocks
open private odd_pow from Collatz.Community.Ledger.SymbolicAffineMerger
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

/-- Either the signed offset has n factors of two, or it admits
a precise shorter factorization with an odd quotient. No division
by zero and no assumption on the sign of the offset. -/
theorem factor_or_dvd (n : ℕ) (e : ℤ) :
    (∃ v : ℤ, e=2^n*v) ∨
    (∃ k : ℕ, k<n ∧ ∃ u : ℤ, u%2=1 ∧ e=2^k*u) := by
  induction n generalizing e with
  | zero => exact Or.inl ⟨e,by simp⟩
  | succ n ih =>
    by_cases h : e%2=0
    · let w := e/2
      have hw : e=2*w := by dsimp [w];omega
      rcases ih w with ⟨v,hv⟩|⟨k,hk,u,hu,hf⟩
      · exact Or.inl ⟨v,by rw [hw,hv,pow_succ];ring⟩
      · exact Or.inr ⟨k+1,by omega,u,hu,by rw [hw,hf,pow_succ];ring⟩
    · exact Or.inr ⟨0,by omega,e,by omega,by simp⟩

/-- Multiplication by a positive integer cannot decrease a
nonnegative integer or increase a nonpositive integer. -/
private theorem quotient_window (p x S : ℤ) (hp : 1≤p)
    (hlo : -S<p*x) (hhi : p*x<S) : -S<x ∧ x<S := by
  by_cases hx : 0≤x
  · have h : x≤p*x := by nlinarith [mul_nonneg (show 0≤p-1 by omega) hx]
    have hs : 0<S := by nlinarith
    omega
  · have h : p*x≤x := by
      nlinarith [mul_nonneg (show 0≤p-1 by omega) (show 0≤-x by omega)]
    have hs : 0<S := by nlinarith
    omega

/-- One decrement of the ternary slope, with valuation-dependent
cost and a preserved signed interval. S need not be a power of 2.
The chosen branch is determined by the divisibility of the *offset*;
the valuation of 3^(q+1)-1 is a separate input. -/
theorem decrement (q τ : ℕ) (e S u : ℤ)
    (hτ : 0<τ) (hu : u%2=1)
    (hfactor : (3:ℤ)^(q+1)-1=2^τ*u)
    (hS : 0<S) (hpow : (3:ℤ)^(q+1)<S)
    (hlo : -2*S<e) (hhi : e<2*S) :
    ∃ l : ℕ, l≤τ+1 ∧ ∃ e' : ℤ, -2*S<e' ∧ e'<2*S ∧
      ∀ H : ℕ, At q e' H → At (q+1) e (H+l) := by
  have pow3 : (3:ℤ)^(q+1)=3*(3:ℤ)^q := by rw [pow_succ];ring
  have pow3pos : 0<(3:ℤ)^q := by positivity
  have pow2pos (k : ℕ) : 0<(2:ℤ)^k := by positivity
  have pow2one (k : ℕ) : 1≤(2:ℤ)^k := by
    have h := pow2pos k
    omega
  rcases factor_or_dvd (τ+1) e with ⟨v,hv⟩|⟨k,hk,w,hw,hf⟩
  · let l := τ-1
    have hl : l+1=τ := by dsimp [l];omega
    have h2 : (2:ℤ)^τ=2*2^l := by rw [←hl,pow_succ];ring
    have h4 : (2:ℤ)^(τ+1)=4*2^l := by rw [pow_succ,h2];ring
    have hv' : e=(2:ℤ)^l*(4*v) := by rw [hv,h4];ring
    have vwindow := quotient_window ((2:ℤ)^l) (4*v) (2*S)
      (pow2one l) (by rw [←hv'];omega) (by rwa [←hv'])
    have hu' : 3*(3:ℤ)^q-1=(2:ℤ)^l*(2*u) := by
      rw [←pow3,hfactor,h2];ring
    have upos : 0<u := by
      have hp : 0<(2:ℤ)^τ := by positivity
      by_contra h
      have hnon := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (show u≤0 by omega)
      omega
    have uwindow := quotient_window ((2:ℤ)^l) (2*u) S
      (pow2one l) (by rw [←hu'];omega) (by rw [←hu'];omega)
    let w : ℤ := 6*v-u
    have wp : w%2=1 := by dsimp [w];omega
    let f : ℤ := (w-(3:ℤ)^q)/2
    have fh : w=(3:ℤ)^q+2*f := by
      have hp := odd_pow q
      dsimp [f]
      omega
    have flow : -2*S<f := by dsimp [w] at fh;omega
    have fhi : f<2*S := by dsimp [w] at fh;omega
    refine ⟨l+2,by omega,f,flow,fhi,?_⟩
    intro H hH
    have hstep := lower_q q H f hH
    rw [←fh] at hstep
    have hstrip := many_even (q+1) (H+1) l w hstep
    let c : ℤ := -2^l*u
    have hc : 2*c=1-(3:ℤ)^(q+1) := by
      have hh := hfactor
      rw [h2] at hh
      dsimp [c]
      linear_combination hh
    have heq : (2:ℤ)^l*w=3*((2:ℤ)^τ*v)+c := by
      dsimp [w,c]
      rw [h2]
      ring
    rw [heq] at hstrip
    have hfinal := both_odd (q+1) (H+1+l) ((2:ℤ)^τ*v) c hc hstrip
    have hinit : 2*((2:ℤ)^τ*v)=e := by rw [hv,pow_succ];ring
    rw [hinit] at hfinal
    convert hfinal using 1 <;> omega
  · have wwindow := quotient_window ((2:ℤ)^k) w (2*S)
      (pow2one k) (by rw [←hf];omega) (by rwa [←hf])
    let f : ℤ := (w-(3:ℤ)^q)/2
    have fh : w=(3:ℤ)^q+2*f := by
      have hp := odd_pow q
      dsimp [f]
      omega
    have flow : -2*S<f := by omega
    have fhi : f<2*S := by omega
    refine ⟨k+1,by omega,f,flow,fhi,?_⟩
    intro H hH
    have hstep := lower_q q H f hH
    rw [←fh] at hstep
    have hstrip := many_even (q+1) (H+1) k w hstep
    rw [←hf] at hstrip
    convert hstrip using 1 <;> omega

#print axioms factor_or_dvd
#print axioms decrement
end CollatzConjecture.SymbolicMergerReset
