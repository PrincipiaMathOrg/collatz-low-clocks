import Mathlib
import Collatz.Community.Ledger.Gap46DIO33Prune
import Collatz.Community.Ledger.Gap46DIO34Prune

/-! Gap46 DIO33-to-DIO34 bridge (abstract).
Consumer: thinking-h DIO34-vs-DIO33 pricing.
B34 = B33 + 8589934592*(2/3)^aw and S34 = S33 + 8589934592*(2/3)^(a+aw), so
DIO34 values lie strictly above matching DIO33 values, by a
truncation-scale amount when aw >= 106.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO3334Bridge

open CollatzConjecture.Gap46DIO33Prune
open CollatzConjecture.Gap46DIO34Prune

theorem dio34B_eq_dio33B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw : ℕ) :
    dio34B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw
      = dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av + 8589934592 * (2 / 3 : ℚ) ^ aw := by
  unfold dio34B dio33B
  ring

theorem dio34S_eq_dio33S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw : ℕ) :
    dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw
      = dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av + 8589934592 * (2 / 3 : ℚ) ^ (a + aw) := by
  unfold dio34S dio33S
  rw [dio34B_eq_dio33B_add, pow_add]
  ring

theorem dio33S_lt_dio34S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw : ℕ) :
    dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av < dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw := by
  rw [dio34S_eq_dio33S_add]
  have h : 0 < 8589934592 * (2 / 3 : ℚ) ^ (a + aw) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio34S_sub_dio33S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw : ℕ) (haw : 106 ≤ aw) :
    dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw - dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av < 2 / 10 ^ 9 := by
  rw [dio34S_eq_dio33S_add]
  have h := dio34_trunc_aw (a + aw) (le_trans haw (Nat.le_add_left aw a))
  linarith

theorem dio33S_lt_of_dio34S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw : ℕ)
    (h : dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ≤ T) : dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av < T :=
  lt_of_lt_of_le (dio33S_lt_dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw) h

theorem lt_dio34S_of_le_dio33S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw : ℕ)
    (h : T ≤ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av) : T < dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw :=
  lt_of_le_of_lt h (dio33S_lt_dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw)

theorem dio33S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw : ℕ)
    (haw : 106 ≤ aw)
    (hlo : V - bnd ≤ dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw)
    (hhi : dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
      ∧ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ≤ V + eps' := by
  have hgap := dio34S_sub_dio33S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw haw
  have hlt := dio33S_lt_dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw
  constructor <;> linarith

end CollatzConjecture.Gap46DIO3334Bridge
