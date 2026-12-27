import Collatz.Community.Ledger.HeightOneInverseWordUnits
import Mathlib.Tactic.Ring

namespace CollatzConjecture.HeightOneInverseWordIntegerGap

/-- Removing all powers of three from an equality leaves the two original positive unit heads equal. -/
theorem cancel_unit_powers (a b : ℕ) (X Y : ℕ) (ux : X%3≠0) (uy : Y%3≠0)
    (eq : 3^a*X=3^b*Y) : X=Y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using eq
    | succ b =>
      have h : X=3*(3^b*Y) := by simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using eq
      omega
  | succ a ih =>
    cases b with
    | zero =>
      have h : 3*(3^a*X)=Y := by simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using eq
      omega
    | succ b =>
      have h : 3*(3^a*X)=3*(3^b*Y) := by simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using eq
      exact ih b (by omega)

/-- A synchronized pair of initial words ending at distinct physical heads
has a strictly positive integer separation after any common all-E completion. -/
theorem nonzero_at_prefix (n a b X Y L U : ℕ) (distinct : L≠U) (ux : X%3≠0) (uy : Y%3≠0)
    (physicalL : (shortcutStep^[n]) X = L) (physicalU : (shortcutStep^[n]) Y = U) :
    3^a*X≠3^b*Y := by
  intro equality
  obtain rfl := cancel_unit_powers a b X Y ux uy equality
  exact distinct (physicalL.symm.trans physicalU)

theorem gap_at_original (D n a b g L U : ℕ) (one : D%3=1) (distinct : L≠U)
    (physicalL : (shortcutStep^[n]) ((shortcutStep^[g]) D) = L)
    (physicalU : (shortcutStep^[n]) ((shortcutStep^[g]) (9*D-1)) = U) :
    3^a*((shortcutStep^[g]) D) ≠ 3^b*((shortcutStep^[g]) (9*D-1)) := by
  obtain ⟨ux,uy⟩ := HeightOneInverseWordUnits.original_ports D one g
  exact nonzero_at_prefix n a b _ _ L U distinct ux uy physicalL physicalU

#print axioms cancel_unit_powers
#print axioms nonzero_at_prefix
#print axioms gap_at_original

end CollatzConjecture.HeightOneInverseWordIntegerGap
