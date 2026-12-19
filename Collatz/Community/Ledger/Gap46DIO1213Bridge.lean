import Mathlib
import Collatz.Community.Ledger.Gap46DIO12Prune
import Collatz.Community.Ledger.Gap46DIO13Prune

/-! Gap46 DIO12-to-DIO13 bridge (abstract).
Consumer: thinking-h DIO13-vs-DIO12 pricing.
B13 = B12 + 4096*(2/3)^ab and S13 = S12 + 4096*(2/3)^(a+ab), so
DIO13 values lie strictly above matching DIO12 values, by a
truncation-scale amount when ab >= 70.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1213Bridge

open CollatzConjecture.Gap46DIO12Prune
open CollatzConjecture.Gap46DIO13Prune

theorem dio13B_eq_dio12B_add (p q r s u v w x y z aa ab : ℕ) :
    dio13B p q r s u v w x y z aa ab
      = dio12B p q r s u v w x y z aa + 4096 * (2 / 3 : ℚ) ^ ab := by
  unfold dio13B dio12B
  ring

theorem dio13S_eq_dio12S_add (a p q r s u v w x y z aa ab : ℕ) :
    dio13S a p q r s u v w x y z aa ab
      = dio12S a p q r s u v w x y z aa + 4096 * (2 / 3 : ℚ) ^ (a + ab) := by
  unfold dio13S dio12S
  rw [dio13B_eq_dio12B_add, pow_add]
  ring

theorem dio12S_lt_dio13S (a p q r s u v w x y z aa ab : ℕ) :
    dio12S a p q r s u v w x y z aa < dio13S a p q r s u v w x y z aa ab := by
  rw [dio13S_eq_dio12S_add]
  have h : 0 < 4096 * (2 / 3 : ℚ) ^ (a + ab) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio13S_sub_dio12S_lt (a p q r s u v w x y z aa ab : ℕ) (hab : 70 ≤ ab) :
    dio13S a p q r s u v w x y z aa ab - dio12S a p q r s u v w x y z aa < 2 / 10 ^ 9 := by
  rw [dio13S_eq_dio12S_add]
  have h := dio13_trunc_ab (a + ab) (le_trans hab (Nat.le_add_left ab a))
  linarith

theorem dio12S_lt_of_dio13S_le (T : ℚ) (a p q r s u v w x y z aa ab : ℕ)
    (h : dio13S a p q r s u v w x y z aa ab ≤ T) : dio12S a p q r s u v w x y z aa < T :=
  lt_of_lt_of_le (dio12S_lt_dio13S a p q r s u v w x y z aa ab) h

theorem lt_dio13S_of_le_dio12S (T : ℚ) (a p q r s u v w x y z aa ab : ℕ)
    (h : T ≤ dio12S a p q r s u v w x y z aa) : T < dio13S a p q r s u v w x y z aa ab :=
  lt_of_le_of_lt h (dio12S_lt_dio13S a p q r s u v w x y z aa ab)

theorem dio12S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab : ℕ)
    (hab : 70 ≤ ab)
    (hlo : V - bnd ≤ dio13S a p q r s u v w x y z aa ab)
    (hhi : dio13S a p q r s u v w x y z aa ab ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio12S a p q r s u v w x y z aa
      ∧ dio12S a p q r s u v w x y z aa ≤ V + eps' := by
  have hgap := dio13S_sub_dio12S_lt a p q r s u v w x y z aa ab hab
  have hlt := dio12S_lt_dio13S a p q r s u v w x y z aa ab
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1213Bridge
