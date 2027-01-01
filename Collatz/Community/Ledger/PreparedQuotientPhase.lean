import Collatz.Community.Ledger.PreparedDyadicPhases

namespace CollatzConjecture.PreparedQuotientPhase
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem odd_power (A : ℤ) (ha : A%2=1) (k : ℕ) :
    A^k%2=1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Int.mul_emod,ih,ha];decide

/-- A quotient by the exact fixed dyadic prefix changes its next bit
when the corresponding parameter bit is toggled. No trajectory
search, exponent truncation or random-distribution hypothesis. -/
theorem quotient_delta (A z X m : ℕ) (C : ℤ) (f : ℕ → ℤ)
    (hA : A=1+8*z) (hz : z%2=1) (hX : X%2=1)
    (hf : ∀ v : ℕ, (2:ℤ)^(m+3)*f v=(X:ℤ)*(A:ℤ)^(2^m*v)+C)
    (i v : ℕ) :
    ∃ u : ℤ, u%2=1 ∧ f (v+2^i)=f v+2^i*u := by
  obtain ⟨w,hw,hp⟩ := PreparedDyadicPhases.dyadic_power A z hA hz (m+i)
  have hp' : (A:ℤ)^(2^(m+i))=1+2^(m+i+3)*(w:ℤ) := by exact_mod_cast hp
  have hA' : (A:ℤ)%2=1 := by
    have h : A%2=1 := by omega
    exact_mod_cast h
  have hX' : (X:ℤ)%2=1 := by exact_mod_cast hX
  have hw' : (w:ℤ)%2=1 := by exact_mod_cast hw
  let u : ℤ := (X:ℤ)*(A:ℤ)^(2^m*v)*(w:ℤ)
  refine ⟨u,?_,?_⟩
  · dsimp [u]
    have hprod : ((X:ℤ)*(A:ℤ)^(2^m*v))%2=1 := by
      rw [Int.mul_emod,hX',odd_power _ hA']
      decide
    rw [Int.mul_emod,hprod,hw']
    decide
  · have h1 := hf (v+2^i)
    have h2 := hf v
    rw [show (2:ℕ)^m*(v+2^i)=2^m*v+2^(m+i) by rw [Nat.mul_add,pow_add],
      pow_add (A:ℤ) (2^m*v) (2^(m+i)),hp'] at h1
    have hp2 : (2:ℤ)^(m+i+3)=2^(m+3)*2^i := by
      rw [←pow_add]
      congr 1 <;> omega
    rw [hp2] at h1
    have h3 : (2:ℤ)^(m+3)*f (v+2^i)=(2:ℤ)^(m+3)*(f v+2^i*u) := by
      dsimp [u]
      linear_combination h1-h2
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(m+3)≠0) h3

/-- Iterated bitwise inversion of any integer-valued map with this
exact dyadic difference condition. -/
theorem lift_base (f : ℕ → ℤ)
    (delta : ∀ i v : ℕ, ∃ u : ℤ, u%2=1 ∧ f (v+2^i)=f v+2^i*u)
    (r : ℤ) (H : ℕ) :
    ∃ s : ℕ, ∃ k : ℤ, s<2^H ∧ f s=r+2^H*k := by
  induction H with
  | zero => exact ⟨0,f 0-r,by decide,by norm_num <;> ring⟩
  | succ H ih =>
    obtain ⟨s,k,hs,hk⟩ := ih
    by_cases he : k%2=0
    · refine ⟨s,k/2,by rw [pow_succ];omega,?_⟩
      have hh : 2*(k/2)=k := by omega
      rw [hk,pow_succ,show (2:ℤ)^H*2*(k/2)=2^H*(2*(k/2)) by ring,hh]
    · obtain ⟨u,hu,hdu⟩ := delta H s
      refine ⟨s+2^H,(k+u)/2,by rw [pow_succ];omega,?_⟩
      have hh : 2*((k+u)/2)=k+u := by omega
      rw [hdu,hk,pow_succ,show (2:ℤ)^H*2*((k+u)/2)=2^H*(2*((k+u)/2)) by ring,hh]
      ring

/-- The chosen residue gives the entire arithmetic progression,
not merely one point. -/
theorem lift_progression (f : ℕ → ℤ)
    (delta : ∀ i v : ℕ, ∃ u : ℤ, u%2=1 ∧ f (v+2^i)=f v+2^i*u)
    (r : ℤ) (H : ℕ) :
    ∃ s : ℕ, s<2^H ∧ ∀ v : ℕ, ∃ k : ℤ, f (s+2^H*v)=r+2^H*k := by
  obtain ⟨s,k,hs,hk⟩ := lift_base f delta r H
  refine ⟨s,hs,?_⟩
  intro v
  induction v with
  | zero => exact ⟨k,by simpa using hk⟩
  | succ v ih =>
    obtain ⟨k',hk'⟩ := ih
    obtain ⟨u,_,hu⟩ := delta H (s+2^H*v)
    refine ⟨k'+u,?_⟩
    rw [Nat.mul_succ,←Nat.add_assoc,hu,hk']
    ring

/-- Every dyadic residual phase occurs in the prepared quotient on
an entire nested parameter cylinder. -/
theorem quotient_progression (A z X m : ℕ) (C : ℤ) (f : ℕ → ℤ)
    (hA : A=1+8*z) (hz : z%2=1) (hX : X%2=1)
    (hf : ∀ v : ℕ, (2:ℤ)^(m+3)*f v=(X:ℤ)*(A:ℤ)^(2^m*v)+C)
    (r : ℤ) (H : ℕ) :
    ∃ s : ℕ, s<2^H ∧ ∀ v : ℕ, ∃ k : ℤ, f (s+2^H*v)=r+2^H*k :=
  lift_progression f (quotient_delta A z X m C f hA hz hX hf) r H

#print axioms quotient_delta
#print axioms quotient_progression
end CollatzConjecture.PreparedQuotientPhase
