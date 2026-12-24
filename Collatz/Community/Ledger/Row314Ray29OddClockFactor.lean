import Collatz.Community.Ledger.CollatzCompletionExponent
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Field.ZMod

namespace CollatzConjecture.Row314Ray29OddClockFactor

open CollatzSequentialRay (state event ray29)
open CollatzCompletionExponent (Model)
open CoefficientForms (shortcut)
open Polynomial

private def hit (s : ℕ × ℕ) := decide (shortcut s.2 = 1)

private def nextState (B : ℕ → ℕ) (s : ℕ × ℕ) :=
  if shortcut s.2 = 1 then (s.1+1, B (s.1+1)) else (s.1, shortcut s.2)

private def scan (B : ℕ → ℕ) : ℕ → ℕ × ℕ → List Bool
  | 0, _ => []
  | h+1, s => hit s :: scan B h (nextState B s)

private theorem scan_spec (B : ℕ → ℕ) (H t i : ℕ) (hi : i < H) :
    (scan B H (state B t))[i]? = some (hit (state B (t+i))) := by
  induction H generalizing t i with
  | zero => omega
  | succ H ih =>
    cases i with
    | zero => simp [scan]
    | succ i =>
      have hs : nextState B (state B t) = state B (t+1) := rfl
      simpa only [scan,List.getElem?_cons_succ,hs,show t+(i+1)=(t+1)+i by omega]
        using ih (t+1) i (by omega)

private def marked (h : ℕ) : Bool :=
  decide (h=257 ∨ h=457 ∨ h=705 ∨ h=1077 ∨ h=1313 ∨ h=1519 ∨ h=1700)

set_option maxRecDepth 32768
set_option maxHeartbeats 800000

private theorem initial_scan :
    scan ray29 1701 (state ray29 0) = (List.range 1701).map marked := by decide +kernel

/-- Exact events in the first seven ordinary lower-buyer completions.
The event at step h produces the occupied clock h+1. -/
theorem seven_events (h : ℕ) (hh : h < 1701) :
    event ray29 h ↔
      h=257 ∨ h=457 ∨ h=705 ∨ h=1077 ∨ h=1313 ∨ h=1519 ∨ h=1700 := by
  have eqn := scan_spec ray29 1701 0 h hh
  rw [initial_scan] at eqn
  change (shortcut (state ray29 h).2 = 1) ↔ _
  simpa [List.getElem?_map,List.getElem?_range,hh,marked,hit] using
    (congrArg (fun o : Option Bool => o = some true) eqn).symm

/-- The time polynomial with its first 258 powers of X removed. -/
noncomputable def tailPolynomial (E shift : ℕ) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range (E+1), monomial j (if E.testBit (j+shift) then 1 else 0)

noncomputable def normalized (E : ℕ) := tailPolynomial E 258

theorem coeff_tail (E shift j : ℕ) : (tailPolynomial E shift).coeff j =
    if E.testBit (j+shift) then 1 else 0 := by
  classical
  by_cases hj : j < E+1
  · simp [tailPolynomial,coeff_monomial,Finsupp.single_apply,hj]
  · have grow := Nat.lt_two_pow_self (n:=j+shift)
    have no := Nat.testBit_lt_two_pow (show E<2^(j+shift) by omega)
    simp [tailPolynomial,coeff_monomial,Finsupp.single_apply,hj,no]

theorem coeff_normalized (E j : ℕ) : (normalized E).coeff j =
    if E.testBit (j+258) then 1 else 0 := coeff_tail E 258 j

/-- The full finite event-time polynomial is exactly X^258 times the normalization. -/
theorem raw_factor {E : ℕ} (model : Model ray29 E) :
    tailPolynomial E 0 = X^258 * normalized E := by
  ext j
  rw [coeff_tail,Nat.add_zero,coeff_X_pow_mul']
  by_cases hj : 258 ≤ j
  · rw [ite_eq_left hj,coeff_normalized, Nat.sub_add_cancel hj]
  · have no : E.testBit j = false := by
      cases j with
      | zero => exact model.1
      | succ i =>
        apply Bool.eq_false_iff.mpr
        intro yes
        have ev := (model.2 i).mp yes
        have inlist := (seven_events i (by omega)).mp ev
        omega
    simp [hj,no]

private theorem bit_prefix {E : ℕ} (model : Model ray29 E) (j : ℕ) (hj : j ≤ 1443) :
    E.testBit (j+258) = true ↔
    j=0 ∨ j=200 ∨ j=448 ∨ j=820 ∨ j=1056 ∨ j=1262 ∨ j=1443 := by
  have eqn := (model.2 (j+257)).trans (seven_events (j+257) (by omega))
  simpa only [show j+257+1=j+258 by omega] using eqn.trans (by omega)

theorem physical_coefficients {E : ℕ} (model : Model ray29 E) :
    (normalized E).coeff 0 = 1 ∧ (normalized E).coeff 1443 = 1 ∧
    ∀ j<1443, j%2=1 → (normalized E).coeff j=0 := by
  constructor
  · rw [coeff_normalized,ite_eq_left ((bit_prefix model 0 (by decide)).mpr (by omega))]
  constructor
  · rw [coeff_normalized,ite_eq_left ((bit_prefix model 1443 (by decide)).mpr (by omega))]
  · intro j hj odd
    rw [coeff_normalized,ite_eq_right]
    exact fun yes => by have := (bit_prefix model j (by omega)).mp yes; omega

/-- In characteristic two, square factors cannot contribute the first odd
coefficient of a polynomial with nonzero constant term. -/
theorem odd_factor_degree {D R S : Polynomial (ZMod 2)} {k : ℕ}
    (constant : D.coeff 0 ≠ 0) (occupied : D.coeff (2*k+1) ≠ 0)
    (previous : ∀ j<2*k+1, j%2=1 → D.coeff j=0)
    (factor : D=R*S^2) : 2*k+1 ≤ R.natDegree := by
  have two : (2:ZMod 2)=0 := by decide
  have dslot : D.derivative.coeff (2*k) ≠ 0 := by
    simpa [coeff_derivative,Nat.cast_mul,two] using occupied
  have dn : D.derivative ≠ 0 := by intro eqn; simp [eqn] at dslot
  have before : 2*k ≤ D.derivative.natTrailingDegree := by
    apply le_natTrailingDegree dn
    intro j hj
    rw [coeff_derivative]
    by_cases odd : (j+1)%2=1
    · rw [previous (j+1) (by omega) odd,zero_mul]
    · have eqn : j+1=2*((j+1)/2) := by omega
      have even : (j : ZMod 2)+1 = 0 := by
        rw [← Nat.cast_succ]
        change ((j+1:ℕ):ZMod 2)=0
        rw [eqn,Nat.cast_mul,show ((2:ℕ):ZMod 2)=0 by decide,zero_mul]
      rw [even,mul_zero]
  have sc : (S^2).coeff 0 ≠ 0 := by
    intro no
    apply constant
    rw [factor,mul_coeff_zero,no,mul_zero]
  have sn : S^2 ≠ 0 := by intro no; simp [no] at sc
  have df : D.derivative=R.derivative*S^2 := by
    rw [factor,derivative_mul,derivative_sq]
    simp [two]
  have rn : R.derivative ≠ 0 := by intro no; simp [df,no] at dn
  rw [df,natTrailingDegree_mul rn sn,natTrailingDegree_eq_zero.mpr (Or.inr sc),Nat.add_zero] at before
  have nz := coeff_natTrailingDegree_ne_zero.mpr rn
  have c : R.coeff (R.derivative.natTrailingDegree+1) ≠ 0 := by
    intro no
    exact nz (by rw [coeff_derivative,no,zero_mul])
  exact (Nat.succ_le_succ before).trans (le_natDegree_of_ne_zero c)

/-- Every square-factor presentation of the actual finite normalized clock
polynomial leaves degree at least 1443 in its first factor. -/
theorem ray29_degree {E : ℕ} (model : Model ray29 E) (R S : Polynomial (ZMod 2))
    (factor : normalized E = R*S^2) : 1443 ≤ R.natDegree := by
  obtain ⟨c,b,h⟩ := physical_coefficients model
  exact odd_factor_degree (k:=721) (by rw [c]; decide) (by change (normalized E).coeff 1443 ≠ 0; rw [b]; decide) h factor

#print axioms seven_events
#print axioms raw_factor
#print axioms coeff_normalized
#print axioms physical_coefficients
#print axioms odd_factor_degree
#print axioms ray29_degree

end CollatzConjecture.Row314Ray29OddClockFactor
