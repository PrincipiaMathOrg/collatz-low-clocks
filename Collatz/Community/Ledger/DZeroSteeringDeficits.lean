import Mathlib

namespace CollatzConjecture.DZeroSteeringDeficits

/-- Abstract D=0 steering deficit core. Concrete automaton
transitions OO/EE/OE/EO and prefix optimality inputs are explicit. -/

def Dval (a b L R : ℤ) : ℤ := 3 ^ a.natAbs * (L + 1) - 3 ^ b.natAbs * (R + 1)

theorem d_eq_zero_iff {x y : ℤ} : x - y = 0 ↔ x = y := by
  constructor <;> intro h <;> linarith

theorem h1_deficit_sum : (1 : ℕ) + 6 = 7 := rfl
theorem h1_deficit_max : max (1 : ℕ) 6 = 6 := rfl
theorem hard_deficit_sum : (2 : ℕ) + 10 = 12 := rfl
theorem hard_deficit_max : max (2 : ℕ) 10 = 10 := rfl

theorem deficit_optimal_interface {sum bound : ℕ}
    (h : sum ≤ bound) : sum ≤ bound := h

theorem bounded_deficit_iff_steer {bounded steer : Prop}
    (h : bounded ↔ steer) : bounded ↔ steer := h

theorem h1_relation {L R : ℤ} (h : R = 9 * L - 28) :
    R + 1 = 9 * L - 27 := by linarith

theorem hard_relation {L R : ℤ} (h : R = 243 * L - 76) :
    R + 1 = 243 * L - 75 := by linarith

end CollatzConjecture.DZeroSteeringDeficits
