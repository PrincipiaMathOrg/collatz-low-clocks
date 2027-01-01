import Mathlib
import Collatz.Community.Ledger.Gap46DIO32Prune
import Collatz.Community.Ledger.Gap46DIO33Prune

/-! Gap46 DIO32-to-DIO33 bridge (abstract).
Consumer: thinking-h DIO33-vs-DIO32 pricing.
B33 = B32 + 4294967296*(2/3)^av and S33 = S32 + 4294967296*(2/3)^(a+av), so
DIO33 values lie strictly above matching DIO32 values, by a
truncation-scale amount when av >= 105.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO3233Bridge

open CollatzConjecture.Gap46DIO32Prune
open CollatzConjecture.Gap46DIO33Prune

theorem dio33B_eq_dio32B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) :
    dio33B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
      = dio32B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au + 4294967296 * (2 / 3 : ℚ) ^ av := by
  unfold dio33B dio32B
  ring

theorem dio33S_eq_dio32S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) :
    dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
      = dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au + 4294967296 * (2 / 3 : ℚ) ^ (a + av) := by
  unfold dio33S dio32S
  rw [dio33B_eq_dio32B_add, pow_add]
  ring

theorem dio32S_lt_dio33S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) :
    dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au < dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av := by
  rw [dio33S_eq_dio32S_add]
  have h : 0 < 4294967296 * (2 / 3 : ℚ) ^ (a + av) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio33S_sub_dio32S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ) (hav : 105 ≤ av) :
    dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av - dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au < 2 / 10 ^ 9 := by
  rw [dio33S_eq_dio32S_add]
  have h := dio33_trunc_av (a + av) (le_trans hav (Nat.le_add_left av a))
  linarith

theorem dio32S_lt_of_dio33S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ)
    (h : dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ≤ T) : dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au < T :=
  lt_of_lt_of_le (dio32S_lt_dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av) h

theorem lt_dio33S_of_le_dio32S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ)
    (h : T ≤ dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au) : T < dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av :=
  lt_of_le_of_lt h (dio32S_lt_dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av)

theorem dio32S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av : ℕ)
    (hav : 105 ≤ av)
    (hlo : V - bnd ≤ dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av)
    (hhi : dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au
      ∧ dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au ≤ V + eps' := by
  have hgap := dio33S_sub_dio32S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av hav
  have hlt := dio32S_lt_dio33S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au av
  constructor <;> linarith

end CollatzConjecture.Gap46DIO3233Bridge
