import Mathlib

/- Excess class T-invariance and sector cross-term vanishing:
abstract core. Staged slice of lean-e134a9dbe3a6. The cos
partial-product identity was already landed by another worker
(CosPartialProduct.lean). The concrete S11/S12 excess-class
definitions, the twisted transfer operator T_zeta, Haar_U
integration, and estimate (E3) are NOT established here; the
definitions are not supplied in the part or its thread. This file
proves the abstract layer those definitions must instantiate:
a class preserved by an operator contains every iterate of any
member (in particular T^R 1); and a finite sector sum paired by a
fixed-point-free involution with sign-reversing summands vanishes
exactly, which is the u <-> u + 2^m pairing mechanism for modes
m >= 3. Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.ExcessClassInvarianceCore

variable {State : Type}

/-- Invariance: if `T` preserves the excess class, every iterate
of a member stays in the class. Applied with the constant state
this gives `T^R 1` containment from `1` in the class. -/
theorem iterate_mem_of_invariant {Excess : State → Prop} {T : State → State}
    (hT : ∀ s, Excess s → Excess (T s))
    {s : State} (hs : Excess s) :
    ∀ R : ℕ, Excess (T^[R] s) := by
  intro R
  induction R with
  | zero => simpa using hs
  | succ R ih => simpa [Function.iterate_succ_apply'] using hT _ ih

/-- Sector vanishing by pairing: on a finite index set with a
fixed-point-free involution `pair` (the u <-> u + 2^m pairing),
summands that reverse sign under the pairing sum to exactly zero. -/
theorem sum_eq_zero_of_pairing {ι : Type} [DecidableEq ι]
    (S : Finset ι) (pair : ι → ι) (f : ι → ℤ)
    (hmem : ∀ i ∈ S, pair i ∈ S)
    (hinv : ∀ i ∈ S, pair (pair i) = i)
    (hfree : ∀ i ∈ S, pair i ≠ i)
    (hsign : ∀ i ∈ S, f (pair i) = -f i) :
    ∑ i ∈ S, f i = 0 := by
  have h : ∑ i ∈ S, f i = 0 := Finset.sum_involution (fun i _ => pair i)
    (fun i hi => by
      have := hsign i hi
      omega)
    (fun i hi _ => hfree i hi)
    (fun i hi => hmem i hi)
    (fun i hi => hinv i hi)
  simpa using h

/-- Rational-valued version of the pairing vanishing, for sector
cross-terms stated over ℚ. -/
theorem sum_eq_zero_of_pairing_rat {ι : Type} [DecidableEq ι]
    (S : Finset ι) (pair : ι → ι) (f : ι → ℚ)
    (hmem : ∀ i ∈ S, pair i ∈ S)
    (hinv : ∀ i ∈ S, pair (pair i) = i)
    (hfree : ∀ i ∈ S, pair i ≠ i)
    (hsign : ∀ i ∈ S, f (pair i) = -f i) :
    ∑ i ∈ S, f i = 0 := by
  have h : ∑ i ∈ S, f i = 0 := Finset.sum_involution (fun i _ => pair i)
    (fun i hi => by
      have := hsign i hi
      linarith)
    (fun i hi _ => hfree i hi)
    (fun i hi => hmem i hi)
    (fun i hi => hinv i hi)
  simpa using h

/-- Conductor form of invariance: if the excess class is cut out
by a conductor bound and `T` does not increase the relevant
conductor ratio, iterates stay in the class. -/
theorem iterate_mem_of_conductor_bound {condU condY : State → ℕ}
    {T : State → State}
    (hT : ∀ s, condU s ≤ condY s → condU (T s) ≤ condY (T s))
    {s : State} (hs : condU s ≤ condY s) :
    ∀ R : ℕ, condU (T^[R] s) ≤ condY (T^[R] s) :=
  iterate_mem_of_invariant hT hs

end CollatzConjecture.ExcessClassInvarianceCore
