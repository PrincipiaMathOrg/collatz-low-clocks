import Mathlib
import Collatz.Community.Ledger.Gap46DIO23Prune
import Collatz.Community.Ledger.Gap46DIO24Prune

/-! Gap46 DIO23-to-DIO24 bridge (abstract).
Consumer: thinking-h DIO24-vs-DIO23 pricing.
B24 = B23 + 8388608*(2/3)^am and S24 = S23 + 8388608*(2/3)^(a+am), so
DIO24 values lie strictly above matching DIO23 values, by a
truncation-scale amount when am >= 89.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2324Bridge

open CollatzConjecture.Gap46DIO23Prune
open CollatzConjecture.Gap46DIO24Prune

theorem dio24B_eq_dio23B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am : ℕ) :
    dio24B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am
      = dio23B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al + 8388608 * (2 / 3 : ℚ) ^ am := by
  unfold dio24B dio23B
  ring

theorem dio24S_eq_dio23S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am : ℕ) :
    dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am
      = dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al + 8388608 * (2 / 3 : ℚ) ^ (a + am) := by
  unfold dio24S dio23S
  rw [dio24B_eq_dio23B_add, pow_add]
  ring

theorem dio23S_lt_dio24S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am : ℕ) :
    dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al < dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am := by
  rw [dio24S_eq_dio23S_add]
  have h : 0 < 8388608 * (2 / 3 : ℚ) ^ (a + am) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio24S_sub_dio23S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am : ℕ) (ham : 89 ≤ am) :
    dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am - dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al < 2 / 10 ^ 9 := by
  rw [dio24S_eq_dio23S_add]
  have h := dio24_trunc_am (a + am) (le_trans ham (Nat.le_add_left am a))
  linarith

theorem dio23S_lt_of_dio24S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am : ℕ)
    (h : dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am ≤ T) : dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al < T :=
  lt_of_lt_of_le (dio23S_lt_dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am) h

theorem lt_dio24S_of_le_dio23S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am : ℕ)
    (h : T ≤ dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al) : T < dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am :=
  lt_of_le_of_lt h (dio23S_lt_dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am)

theorem dio23S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am : ℕ)
    (ham : 89 ≤ am)
    (hlo : V - bnd ≤ dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am)
    (hhi : dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al
      ∧ dio23S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al ≤ V + eps' := by
  have hgap := dio24S_sub_dio23S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am ham
  have hlt := dio23S_lt_dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2324Bridge
