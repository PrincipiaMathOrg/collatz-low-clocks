import Collatz.Community.Ledger.CollatzSameClockFirstHit

namespace CollatzConjecture.Row314Ray29EightConsecutive

open CoefficientForms (shortcut)
open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (run)

private theorem commute (h x : Nat) : run h (shortcut x) = shortcut (run h x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

private theorem step_shift (a z : Nat) :
    shortcut (a + 2*z) = shortcut a + (if a%2=0 then z else 3*z) := by
  unfold shortcut
  by_cases e : a%2=0
  · have ea : (a+2*z)%2=0 := by omega
    rw [ite_eq_left e, ite_eq_left ea, ite_eq_left e]
    omega
  · have ea : (a+2*z)%2≠0 := by omega
    rw [ite_eq_right e, ite_eq_right ea, ite_eq_right e]
    omega

/-- Reduce the intercept and update the slope after one known binary digit. -/
private def trace : Nat → Nat → Nat → Nat × Nat
  | 0, a, p => (a,p)
  | h+1, a, p => trace h (shortcut a) (if a%2=0 then p else 3*p)

private theorem sound (h a p v : Nat) :
    run h (a+2^h*p*v) = (trace h a p).1 + (trace h a p).2*v := by
  induction h generalizing a p with
  | zero =>
    change a + 2^0 * p * v = a + p * v
    simp
  | succ h ih =>
    change shortcut (run h (a+2^(h+1)*p*v)) = _
    rw [← commute, show 2^(h+1)*p*v=2*(2^h*p*v) by rw [Nat.pow_succ]; ac_rfl,
      step_shift]
    by_cases even : a%2=0
    · simpa only [trace, ite_eq_left even] using ih (shortcut a) p
    · have group : 3*(2^h*p*v)=2^h*(3*p)*v := by ac_rfl
      simp only [trace, ite_eq_right even, group]
      exact ih (shortcut a) (3*p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem controls : ∀ i : Fin 8,
    trace 253 (ray29 (275243+i.val)) 177147 = (668,3^139) := by
  decide +kernel

/-- All eight consecutive original buyers reach the same affine frontier
at the same physical clock, on the entire indicated progression. -/
theorem meet (v i : Nat) (hi : i<8) :
    run 253 (ray29 (275243+2^229*v+i)) = 668+3^139*v := by
  have addr : ray29 (275243+2^229*v+i) = ray29 (275243+i)+2^253*177147*v := by
    unfold ray29
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have eq : (2972033482752:Nat)*2^229=2^253*177147 := by decide +kernel
    rw [eq]
    omega
  rw [addr, sound, controls ⟨i,hi⟩]

#print axioms meet

end CollatzConjecture.Row314Ray29EightConsecutive
