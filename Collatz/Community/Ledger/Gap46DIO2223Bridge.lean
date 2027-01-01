import Mathlib
import Collatz.Community.Ledger.Gap46DIO22Prune
import Collatz.Community.Ledger.Gap46DIO23Prune

/-! Gap46 DIO22-to-DIO23 bridge (abstract).
Consumer: thinking-h DIO23-vs-DIO22 pricing.
B23 = B22 + 4194304*(2/3)^al and S23 = S22 + 4194304*(2/3)^(a+al), so
DIO23 values lie strictly above matching DIO22 values, by a
truncation-scale amount when al >= 88.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2223Bridge

open CollatzConjecture.Gap46DIO22Prune
open CollatzConjecture.Gap46DIO23Prune

theorem dio23B_eq_dio22B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al : ℕ) :
    dio23B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al
      = dio22B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak + 4194304 * (2 / 3 : ℚ) ^ al := by
  unfold dio23B dio22B
  ring

theorem dio23S_eq_dio22S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al : ℕ) :
    dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al
      = dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak + 4194304 * (2 / 3 : ℚ) ^ (a + al) := by
  unfold dio23S dio22S
  rw [dio23B_eq_dio22B_add, pow_add]
  ring

theorem dio22S_lt_dio23S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al : ℕ) :
    dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak < dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al := by
  rw [dio23S_eq_dio22S_add]
  have h : 0 < 4194304 * (2 / 3 : ℚ) ^ (a + al) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio23S_sub_dio22S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al : ℕ) (hal : 88 ≤ al) :
    dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al - dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak < 2 / 10 ^ 9 := by
  rw [dio23S_eq_dio22S_add]
  have h := dio23_trunc_al (a + al) (le_trans hal (Nat.le_add_left al a))
  linarith

theorem dio22S_lt_of_dio23S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al : ℕ)
    (h : dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al ≤ T) : dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak < T :=
  lt_of_lt_of_le (dio22S_lt_dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al) h

theorem lt_dio23S_of_le_dio22S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al : ℕ)
    (h : T ≤ dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak) : T < dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al :=
  lt_of_le_of_lt h (dio22S_lt_dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al)

theorem dio22S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al : ℕ)
    (hal : 88 ≤ al)
    (hlo : V - bnd ≤ dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al)
    (hhi : dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak
      ∧ dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak ≤ V + eps' := by
  have hgap := dio23S_sub_dio22S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al hal
  have hlt := dio22S_lt_dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2223Bridge
