import Mathlib
import Collatz.Community.Ledger.Gap46DIO19Prune
import Collatz.Community.Ledger.Gap46DIO20Prune

/-! Gap46 DIO19-to-DIO20 bridge (abstract).
Consumer: thinking-h DIO20-vs-DIO19 pricing.
B20 = B19 + 524288*(2/3)^ai and S20 = S19 + 524288*(2/3)^(a+ai), so
DIO20 values lie strictly above matching DIO19 values, by a
truncation-scale amount when ai >= 82.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1920Bridge

open CollatzConjecture.Gap46DIO19Prune
open CollatzConjecture.Gap46DIO20Prune

theorem dio20B_eq_dio19B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai : ℕ) :
    dio20B p q r s u v w x y z aa ab ac ad ae af ag ah ai
      = dio19B p q r s u v w x y z aa ab ac ad ae af ag ah + 524288 * (2 / 3 : ℚ) ^ ai := by
  unfold dio20B dio19B
  ring

theorem dio20S_eq_dio19S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai : ℕ) :
    dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai
      = dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah + 524288 * (2 / 3 : ℚ) ^ (a + ai) := by
  unfold dio20S dio19S
  rw [dio20B_eq_dio19B_add, pow_add]
  ring

theorem dio19S_lt_dio20S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai : ℕ) :
    dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah < dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai := by
  rw [dio20S_eq_dio19S_add]
  have h : 0 < 524288 * (2 / 3 : ℚ) ^ (a + ai) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio20S_sub_dio19S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai : ℕ) (hai : 82 ≤ ai) :
    dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai - dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah < 2 / 10 ^ 9 := by
  rw [dio20S_eq_dio19S_add]
  have h := dio20_trunc_ai (a + ai) (le_trans hai (Nat.le_add_left ai a))
  linarith

theorem dio19S_lt_of_dio20S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai : ℕ)
    (h : dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai ≤ T) : dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah < T :=
  lt_of_lt_of_le (dio19S_lt_dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai) h

theorem lt_dio20S_of_le_dio19S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai : ℕ)
    (h : T ≤ dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah) : T < dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai :=
  lt_of_le_of_lt h (dio19S_lt_dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai)

theorem dio19S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai : ℕ)
    (hai : 82 ≤ ai)
    (hlo : V - bnd ≤ dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai)
    (hhi : dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah
      ∧ dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah ≤ V + eps' := by
  have hgap := dio20S_sub_dio19S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai hai
  have hlt := dio19S_lt_dio20S a p q r s u v w x y z aa ab ac ad ae af ag ah ai
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1920Bridge
