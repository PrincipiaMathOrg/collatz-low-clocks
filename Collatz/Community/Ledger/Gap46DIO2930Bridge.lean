import Mathlib
import Collatz.Community.Ledger.Gap46DIO29Prune
import Collatz.Community.Ledger.Gap46DIO30Prune

/-! Gap46 DIO29-to-DIO30 bridge (abstract).
Consumer: thinking-h DIO30-vs-DIO29 pricing.
B30 = B29 + 536870912*(2/3)^as and S30 = S29 + 536870912*(2/3)^(a+as), so
DIO30 values lie strictly above matching DIO29 values, by a
truncation-scale amount when as >= 99.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2930Bridge

open CollatzConjecture.Gap46DIO29Prune
open CollatzConjecture.Gap46DIO30Prune

theorem dio30B_eq_dio29B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) :
    dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
      = dio29B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar + 536870912 * (2 / 3 : ℚ) ^ as := by
  unfold dio30B dio29B
  ring

theorem dio30S_eq_dio29S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) :
    dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
      = dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar + 536870912 * (2 / 3 : ℚ) ^ (a + as) := by
  unfold dio30S dio29S
  rw [dio30B_eq_dio29B_add, pow_add]
  ring

theorem dio29S_lt_dio30S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) :
    dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar < dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as := by
  rw [dio30S_eq_dio29S_add]
  have h : 0 < 536870912 * (2 / 3 : ℚ) ^ (a + as) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio30S_sub_dio29S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ) (has : 99 ≤ as) :
    dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as - dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar < 2 / 10 ^ 9 := by
  rw [dio30S_eq_dio29S_add]
  have h := dio30_trunc_as (a + as) (le_trans has (Nat.le_add_left as a))
  linarith

theorem dio29S_lt_of_dio30S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ)
    (h : dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ T) : dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar < T :=
  lt_of_lt_of_le (dio29S_lt_dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as) h

theorem lt_dio30S_of_le_dio29S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ)
    (h : T ≤ dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar) : T < dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as :=
  lt_of_le_of_lt h (dio29S_lt_dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as)

theorem dio29S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as : ℕ)
    (has : 99 ≤ as)
    (hlo : V - bnd ≤ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as)
    (hhi : dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar
      ∧ dio29S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar ≤ V + eps' := by
  have hgap := dio30S_sub_dio29S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as has
  have hlt := dio29S_lt_dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2930Bridge
