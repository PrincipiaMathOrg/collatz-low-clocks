import Mathlib
import Collatz.Community.Ledger.Gap46DIO20Prune
import Collatz.Community.Ledger.Gap46DIO21Prune

/-! Gap46 DIO20-to-DIO21 bridge (abstract).
Consumer: thinking-h DIO21-vs-DIO20 pricing.
B21 = B20 + 1048576*(2/3)^aj and S21 = S20 + 1048576*(2/3)^(a+aj), so
DIO21 values lie strictly above matching DIO20 values, by a
truncation-scale amount when aj >= 84.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2021Bridge

open CollatzConjecture.Gap46DIO20Prune
open CollatzConjecture.Gap46DIO21Prune

theorem dio21B_eq_dio20B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj : ℕ) :
    dio21B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj
      = dio20B p q r s u v w x y z aa ab ac ad ae af ag ah ai + 1048576 * (2 / 3 : ℚ) ^ aj := by
  unfold dio21B dio20B
  ring

theorem dio21S_eq_dio20S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj : ℕ) :
    dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj
      = dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai + 1048576 * (2 / 3 : ℚ) ^ (a + aj) := by
  unfold dio21S dio20S
  rw [dio21B_eq_dio20B_add, pow_add]
  ring

theorem dio20S_lt_dio21S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj : ℕ) :
    dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai < dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj := by
  rw [dio21S_eq_dio20S_add]
  have h : 0 < 1048576 * (2 / 3 : ℚ) ^ (a + aj) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio21S_sub_dio20S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj : ℕ) (haj : 84 ≤ aj) :
    dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj - dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai < 2 / 10 ^ 9 := by
  rw [dio21S_eq_dio20S_add]
  have h := dio21_trunc_aj (a + aj) (le_trans haj (Nat.le_add_left aj a))
  linarith

theorem dio20S_lt_of_dio21S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj : ℕ)
    (h : dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ≤ T) : dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai < T :=
  lt_of_lt_of_le (dio20S_lt_dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj) h

theorem lt_dio21S_of_le_dio20S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj : ℕ)
    (h : T ≤ dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai) : T < dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj :=
  lt_of_le_of_lt h (dio20S_lt_dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj)

theorem dio20S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj : ℕ)
    (haj : 84 ≤ aj)
    (hlo : V - bnd ≤ dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj)
    (hhi : dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai
      ∧ dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai ≤ V + eps' := by
  have hgap := dio21S_sub_dio20S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj haj
  have hlt := dio20S_lt_dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2021Bridge
