import Collatz.Community.Ledger.TriplingCrossClockSignedFold

namespace CollatzConjecture.TriplingCrossClockSignedFold
open Function

/-- A complete turn around the 1--2 shortcut cycle sends 4z+1 to 3z+1. -/
theorem positiveCycleLift (t z : ℕ) : shortcutStep^[2*t] (4^t*z+1)=3^t*z+1 := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [show 2*(t+1)=2*t+2 by omega,Function.iterate_add_apply]
    have first : shortcutStep^[2] (4^(t+1)*z+1)=4^t*(3*z)+1 := by
      rw [show 4^(t+1)*z+1=1+2^2*(4^t*z) by rw [pow_succ];ring,
        shortcutIterate_add_pow,show shortcutStep^[2] 1=1 by decide,
        show shortcutSlope 2 1=3 by decide]
      ring
    rw [first,ih,pow_succ]
    ring

/-- Raising the clock by an even amount transports the same signed word
with a known new coefficient on the cofactor. -/
theorem raiseClockEven {r : Certificate} {g p A v : ℕ} (cert : r.Valid g p)
    (t : ℕ) (physical : 3^p*A=1+2^(g+2*t)*v) :
    shortcutStep^[g+2*t] (A-1)=3^(t+1)*v+1 := by
  have old : 3^p*A=1+2^g*(2^(2*t)*v) := by simpa only [pow_add,Nat.mul_assoc] using physical
  rw [show g+2*t=2*t+g by omega,Function.iterate_add_apply,ordinaryFold cert old]
  rw [show 3*(2^(2*t)*v)+1=4^t*(3*v)+1 by rw [pow_mul];ring,positiveCycleLift,pow_succ]
  ring

/-- An odd clock increment produces the companion endpoint with constant 2. -/
theorem raiseClockOdd {r : Certificate} {g p A v : ℕ} (cert : r.Valid g p)
    (t : ℕ) (physical : 3^p*A=1+2^(g+2*t+1)*v) :
    shortcutStep^[g+2*t+1] (A-1)=3^(t+2)*v+2 := by
  have pre : 3^p*A=1+2^(g+2*t)*(2*v) := by simpa only [pow_succ,Nat.mul_assoc] using physical
  rw [iterate_succ_apply',raiseClockEven cert t pre]
  rw [show 3^(t+1)*(2*v)+1=2*(3^(t+1)*v)+1 by ring]
  rw [show 3^(t+2)*v+2=3*(3^(t+1)*v)+2 by rw [pow_succ (3:ℕ) (t+1)];ring]
  generalize 3^(t+1)*v = z
  simp [shortcutStep]
  omega

#print axioms positiveCycleLift
#print axioms raiseClockEven
#print axioms raiseClockOdd

end CollatzConjecture.TriplingCrossClockSignedFold
