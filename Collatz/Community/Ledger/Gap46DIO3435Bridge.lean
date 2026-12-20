import Mathlib
import Collatz.Community.Ledger.Gap46DIO34Prune
import Collatz.Community.Ledger.Gap46DIO35Prune

/-! Gap46 DIO34-to-DIO35 bridge (abstract).
Consumer: thinking-h DIO35-vs-DIO34 pricing.
B35 = B34 + 17179869184*(2/3)^ax and S35 = S34 + 17179869184*(2/3)^(a+ax), so
DIO35 values lie strictly above matching DIO34 values, by a
truncation-scale amount when ax >= 108.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO3435Bridge

open CollatzConjecture.Gap46DIO34Prune
open CollatzConjecture.Gap46DIO35Prune

theorem dio35B_eq_dio34B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax : ℕ) :
    dio35B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax
      = dio34B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw + 17179869184 * (2 / 3 : ℚ) ^ ax := by
  unfold dio35B dio34B
  ring

theorem dio35S_eq_dio34S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax : ℕ) :
    dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax
      = dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw + 17179869184 * (2 / 3 : ℚ) ^ (a + ax) := by
  unfold dio35S dio34S
  rw [dio35B_eq_dio34B_add, pow_add]
  ring

theorem dio34S_lt_dio35S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax : ℕ) :
    dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw < dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax := by
  rw [dio35S_eq_dio34S_add]
  have h : 0 < 17179869184 * (2 / 3 : ℚ) ^ (a + ax) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio35S_sub_dio34S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax : ℕ) (hax : 108 ≤ ax) :
    dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax - dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw < 2 / 10 ^ 9 := by
  rw [dio35S_eq_dio34S_add]
  have h := dio35_trunc_ax (a + ax) (le_trans hax (Nat.le_add_left ax a))
  linarith

theorem dio34S_lt_of_dio35S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax : ℕ)
    (h : dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax ≤ T) : dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw < T :=
  lt_of_lt_of_le (dio34S_lt_dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax) h

theorem lt_dio35S_of_le_dio34S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax : ℕ)
    (h : T ≤ dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw) : T < dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax :=
  lt_of_le_of_lt h (dio34S_lt_dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax)

theorem dio34S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax : ℕ)
    (hax : 108 ≤ ax)
    (hlo : V - bnd ≤ dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax)
    (hhi : dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw
      ∧ dio34S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ≤ V + eps' := by
  have hgap := dio35S_sub_dio34S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax hax
  have hlt := dio34S_lt_dio35S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av aw ax
  constructor <;> linarith

end CollatzConjecture.Gap46DIO3435Bridge
