import Mathlib
import Collatz.Community.Ledger.Gap46DIO28Prune
import Collatz.Community.Ledger.Gap46DIO29Prune

/-! Gap46 DIO28-to-DIO29 bridge (abstract).
Consumer: thinking-h DIO29-vs-DIO28 pricing.
B29 = B28 + 268435456*(2/3)^ar and S29 = S28 + 268435456*(2/3)^(a+ar), so
DIO29 values lie strictly above matching DIO28 values, by a
truncation-scale amount when ar >= 98.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2829Bridge

open CollatzConjecture.Gap46DIO28Prune
open CollatzConjecture.Gap46DIO29Prune

theorem dio29B_eq_dio28B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar : ℕ) :
    dio29B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar
      = dio28B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq + 268435456 * (2 / 3 : ℚ) ^ ar := by
  unfold dio29B dio28B
  ring

theorem dio29S_eq_dio28S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar : ℕ) :
    dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar
      = dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq + 268435456 * (2 / 3 : ℚ) ^ (a + ar) := by
  unfold dio29S dio28S
  rw [dio29B_eq_dio28B_add, pow_add]
  ring

theorem dio28S_lt_dio29S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar : ℕ) :
    dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq < dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar := by
  rw [dio29S_eq_dio28S_add]
  have h : 0 < 268435456 * (2 / 3 : ℚ) ^ (a + ar) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio29S_sub_dio28S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar : ℕ) (har : 98 ≤ ar) :
    dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar - dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq < 2 / 10 ^ 9 := by
  rw [dio29S_eq_dio28S_add]
  have h := dio29_trunc_ar (a + ar) (le_trans har (Nat.le_add_left ar a))
  linarith

theorem dio28S_lt_of_dio29S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar : ℕ)
    (h : dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar ≤ T) : dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq < T :=
  lt_of_lt_of_le (dio28S_lt_dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar) h

theorem lt_dio29S_of_le_dio28S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar : ℕ)
    (h : T ≤ dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq) : T < dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar :=
  lt_of_le_of_lt h (dio28S_lt_dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar)

theorem dio28S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar : ℕ)
    (har : 98 ≤ ar)
    (hlo : V - bnd ≤ dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar)
    (hhi : dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq
      ∧ dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ≤ V + eps' := by
  have hgap := dio29S_sub_dio28S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar har
  have hlt := dio28S_lt_dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2829Bridge
