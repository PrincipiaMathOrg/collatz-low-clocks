import Collatz.Community.Ledger.B09ShiftCenter
import Collatz.Community.Ledger.B09PairLift

/-! Each successful descent settles every higher lift in a progression. -/
namespace CollatzConjecture.B09ShiftLift
open B09ShiftCenter B09BottomDescent B09PairLift AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
theorem plus {i a k : ℕ}
    (hit : 128*shortcutStep^[k] (2*U i-1) < 2*U i-1)
    (shift : 2^k ∣ 32*a)
    (paid : Paid P (h (4+32*(i+a)))) : Plus P (i+a) := by
  have e : 2*U (i+a)-1=2*U i-1+3^19*(32*a) := by unfold U A;omega
  have g := propagate hit (dvd_mul_of_dvd_right shift (3^19))
  rw [←e] at g
  apply (plusCore inv _ paid).1.mpr
  apply (invariantLabel_iterate inv k _).trans
  apply interval inv paid (shortcutIterate_pos (by unfold U A;omega) k)
  have l : 16*(2*U (i+a)-1)<h (4+32*(i+a)) := by unfold h b9 j U A;omega
  omega

theorem minus {i a k : ℕ}
    (hit : 64*shortcutStep^[k] (2*V i-1) < 2*V i-1)
    (shift : 2^k ∣ 2*a)
    (paid : Paid P (h (120+128*(i+a)))) : Minus P (i+a) := by
  have e : 2*V (i+a)-1=2*V i-1+3^22*(2*a) := by unfold V;omega
  have g := propagate hit (dvd_mul_of_dvd_right shift (3^22))
  rw [←e] at g
  apply (minusCore inv _ paid).1.mpr
  apply (invariantLabel_iterate inv k _).trans
  apply interval inv paid (shortcutIterate_pos (by unfold V;omega) k)
  have l : 32*(2*V (i+a)-1)<h (120+128*(i+a)) := by unfold h b9 j V;omega
  omega

end CollatzConjecture.B09ShiftLift
