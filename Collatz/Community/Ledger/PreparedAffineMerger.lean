import Collatz.Community.Ledger.SymbolicAffineMerger
import Collatz.Community.Ledger.PreparedQuotientPhase

namespace CollatzConjecture.PreparedAffineMerger
open Function
open private periodic_power from Collatz.Community.Ledger.PreparedDyadicPhases
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

/-- The actual L=m+3 step exit on a dyadic grade cylinder has an
exact affine expression in A^(2^m*v), with a bare power of three as
its leading coefficient and a constant signed carry. -/
theorem prefix_form (A z b D m : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hD : D≤3^b) :
    ∃ p : ℕ, ∃ C : ℤ, ∀ v : ℕ,
      (2:ℤ)^(m+3)*(shortcutStep^[m+3] (3^b*A^(2^m*v)-D) : ℤ)
        =3^p*(A:ℤ)^(2^m*v)+C := by
  let L := m+3
  let x := (3:ℕ)^b-D
  let o := shortcutOddCount L x
  let C := (2:ℤ)^L*(shortcutStep^[L] x:ℤ)-3^(b+o)
  refine ⟨b+o,C,?_⟩
  intro v
  obtain ⟨u,_,hu⟩ := PreparedDyadicPhases.dyadic_power A z hA hz m
  obtain ⟨w,hw⟩ := periodic_power A (2^m) (2^L) u hu v
  have hstart : (3:ℕ)^b*A^(2^m*v)-D=x+2^L*(3^b*w) := by
    rw [hw,Nat.mul_add,Nat.mul_one,show 3^b*(2^L*w)=2^L*(3^b*w) by ring]
    dsimp [x]
    omega
  change (2:ℤ)^L*(shortcutStep^[L] (3^b*A^(2^m*v)-D):ℤ)
    =3^(b+o)*(A:ℤ)^(2^m*v)+C
  rw [hstart,shortcutIterate_add_two_pow_mul]
  have hw' : (A:ℤ)^(2^m*v)=1+2^L*(w:ℤ) := by exact_mod_cast hw
  push_cast
  change (2:ℤ)^L*((shortcutStep^[L] x:ℤ)+3^o*(3^b*(w:ℤ)))=_
  rw [hw',pow_add (3:ℤ) b o]
  dsimp only [C]
  rw [pow_add (3:ℤ) b o]
  ring

/-- When one leading ternary exponent is no larger than the other,
the two actual prefix exits have a constant signed relative offset.
The dyadic quotient realizes the symbolic merger residue. -/
theorem oriented_merge (A z m p q : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hpq : p≤q) (f g : ℕ → ℕ) (C D : ℤ)
    (hf : ∀ v : ℕ, (2:ℤ)^(m+3)*(f v:ℤ)=3^p*(A:ℤ)^(2^m*v)+C)
    (hg : ∀ v : ℕ, (2:ℤ)^(m+3)*(g v:ℤ)=3^q*(A:ℤ)^(2^m*v)+D) :
    ∃ H s : ℕ, s<2^H ∧ ∀ v : ℕ,
      shortcutStep^[H] (f (s+2^H*v))=shortcutStep^[H] (g (s+2^H*v)) := by
  let k := q-p
  let e : ℤ := (g 0:ℤ)-3^k*(f 0:ℤ)
  have hpow : (3:ℤ)^q=3^p*3^k := by
    rw [←pow_add,show p+k=q by dsimp [k];omega]
  have hconstant : (2:ℤ)^(m+3)*e=D-3^k*C := by
    have h0 := hf 0
    have h1 := hg 0
    rw [hpow] at h1
    dsimp [e]
    linear_combination h1-3^k*h0
  have hrel : ∀ v : ℕ, (g v:ℤ)=3^k*(f v:ℤ)+e := by
    intro v
    have h0 := hf v
    have h1 := hg v
    rw [hpow] at h1
    have hh : (2:ℤ)^(m+3)*(g v:ℤ)=(2:ℤ)^(m+3)*(3^k*(f v:ℤ)+e) := by
      linear_combination h1-3^k*h0-hconstant
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(m+3)≠0) hh
  obtain ⟨H,r,hr⟩ := SymbolicAffineMerger.affine_merger k e
  have ho : (3:ℕ)^p%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hcast : ∀ v : ℕ, (2:ℤ)^(m+3)*(f v:ℤ)=((3:ℕ)^p:ℤ)*(A:ℤ)^(2^m*v)+C := by
    intro v
    push_cast
    exact hf v
  obtain ⟨s,hs,hall⟩ := PreparedQuotientPhase.quotient_progression A z (3^p) m C
    (fun v => (f v:ℤ)) hA hz ho hcast r H
  refine ⟨H,s,hs,?_⟩
  intro v
  obtain ⟨w,hw⟩ := hall v
  have hh := hr w
  change (f (s+2^H*v):ℤ)=r+2^H*w at hw
  rw [←hw,←hrel] at hh
  have hstep : ∀ n : ℕ, SymbolicAffineMerger.step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := SymbolicAffineMerger.step) (fun _ => rfl)
  rw [natCast_shortcutIterate hstep,natCast_shortcutIterate hstep] at hh
  exact_mod_cast hh

/-- For any fixed grade cylinder two actual power-minus-defect
starts with the same exponential multiplier meet at a common
finite clock on a nested entire grade cylinder. No bounded search. -/
theorem prepared_progression (A z b c D E m : ℕ)
    (hA : A=1+8*z) (hz : z%2=1) (hD : D≤3^b) (hE : E≤3^c) :
    ∃ H s : ℕ, s<2^H ∧ ∀ v : ℕ,
      let w := s+2^H*v
      shortcutStep^[m+3+H] (3^b*A^(2^m*w)-D)=
        shortcutStep^[m+3+H] (3^c*A^(2^m*w)-E) := by
  obtain ⟨p,C,hf⟩ := prefix_form A z b D m hA hz hD
  obtain ⟨q,F,hg⟩ := prefix_form A z c E m hA hz hE
  let f := fun v : ℕ => shortcutStep^[m+3] (3^b*A^(2^m*v)-D)
  let g := fun v : ℕ => shortcutStep^[m+3] (3^c*A^(2^m*v)-E)
  have merger : ∃ H s : ℕ, s<2^H ∧ ∀ v : ℕ,
      shortcutStep^[H] (f (s+2^H*v))=shortcutStep^[H] (g (s+2^H*v)) := by
    rcases le_total p q with h|h
    · exact oriented_merge A z m p q hA hz h f g C F hf hg
    · obtain ⟨H,s,hs,hm⟩ := oriented_merge A z m q p hA hz h g f F C hg hf
      exact ⟨H,s,hs,fun v => (hm v).symm⟩
  obtain ⟨H,s,hs,hm⟩ := merger
  refine ⟨H,s,hs,?_⟩
  intro v
  change shortcutStep^[m+3+H] (3^b*A^(2^m*(s+2^H*v))-D)=
    shortcutStep^[m+3+H] (3^c*A^(2^m*(s+2^H*v))-E)
  rw [show m+3+H=H+(m+3) by omega]
  simp only [iterate_add_apply]
  exact hm v

#print axioms prefix_form
#print axioms oriented_merge
#print axioms prepared_progression
end CollatzConjecture.PreparedAffineMerger
