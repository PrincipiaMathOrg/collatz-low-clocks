import Mathlib
import Collatz.Community.Ledger.Gap46DIO30Prune
import Collatz.Community.Ledger.Gap46DIO31Prune

/-! Gap46 DIO30-to-DIO31 bridge (abstract).
Consumer: thinking-h DIO31-vs-DIO30 pricing.
B31 = B30 + 1073741824*(2/3)^atx and S31 = S30 + 1073741824*(2/3)^(a+atx), so
DIO31 values lie strictly above matching DIO30 values, by a
truncation-scale amount when atx >= 101.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO3031Bridge

open CollatzConjecture.Gap46DIO30Prune
open CollatzConjecture.Gap46DIO31Prune

theorem dio31B_eq_dio30B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx : ℕ) :
    dio31B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx
      = dio30B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as + 1073741824 * (2 / 3 : ℚ) ^ atx := by
  unfold dio31B dio30B
  ring

theorem dio31S_eq_dio30S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx : ℕ) :
    dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx
      = dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as + 1073741824 * (2 / 3 : ℚ) ^ (a + atx) := by
  unfold dio31S dio30S
  rw [dio31B_eq_dio30B_add, pow_add]
  ring

theorem dio30S_lt_dio31S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx : ℕ) :
    dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as < dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx := by
  rw [dio31S_eq_dio30S_add]
  have h : 0 < 1073741824 * (2 / 3 : ℚ) ^ (a + atx) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio31S_sub_dio30S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx : ℕ) (hat : 101 ≤ atx) :
    dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx - dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as < 2 / 10 ^ 9 := by
  rw [dio31S_eq_dio30S_add]
  have h := dio31_trunc_at (a + atx) (le_trans hat (Nat.le_add_left atx a))
  linarith

theorem dio30S_lt_of_dio31S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx : ℕ)
    (h : dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx ≤ T) : dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as < T :=
  lt_of_lt_of_le (dio30S_lt_dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx) h

theorem lt_dio31S_of_le_dio30S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx : ℕ)
    (h : T ≤ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as) : T < dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx :=
  lt_of_le_of_lt h (dio30S_lt_dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx)

theorem dio30S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx : ℕ)
    (hat : 101 ≤ atx)
    (hlo : V - bnd ≤ dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx)
    (hhi : dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as
      ∧ dio30S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as ≤ V + eps' := by
  have hgap := dio31S_sub_dio30S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx hat
  have hlt := dio30S_lt_dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx
  constructor <;> linarith

end CollatzConjecture.Gap46DIO3031Bridge
