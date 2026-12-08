import Collatz.Community.Ledger.TriplingCrossClockShift

namespace CollatzConjecture.TriplingEvenPrefixFold
open Function

/-- Given an ordinary prefix landing on the positive two-cycle's dyadic
progression, compute the two consecutive states at the end of the fold. -/
theorem even_fold {L h u v : ℕ}
    (start : shortcutStep^[L] u = 1+2^(1+2*h)*v) :
    shortcutStep^[L+2*h] u = 1+2*3^h*v ∧
    shortcutStep^[L+2*h+1] u = 2+3^(h+1)*v := by
  have input : 1+2^(1+2*h)*v = 4^h*(2*v)+1 := by
    rw [pow_add,pow_mul]
    ring
  have center : shortcutStep^[L+2*h] u = 1+2*3^h*v := by
    rw [Nat.add_comm L,iterate_add_apply,start,input,
      TriplingCrossClockSignedFold.positiveCycleLift]
    ring
  refine ⟨center,?_⟩
  rw [iterate_succ_apply',center,pow_succ]
  have odd : ¬ Even (1+2*3^h*v) := by
    rw [Nat.even_iff, Nat.mul_assoc 2]
    omega
  rw [shortcutStep,ite_eq_right odd]
  have eqn : 3*(1+2*3^h*v)+1 = 2*(2+3^h*3*v) := by ring
  rw [eqn,Nat.mul_div_cancel_left _ (by decide)]

#print axioms even_fold
end CollatzConjecture.TriplingEvenPrefixFold
