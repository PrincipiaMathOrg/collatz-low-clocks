import Mathlib
import Collatz.Community.Ledger.Gap46DIO31Prune
import Collatz.Community.Ledger.Gap46DIO32Prune

/-! Gap46 DIO31-to-DIO32 bridge (abstract).
Consumer: thinking-h DIO32-vs-DIO31 pricing.
B32 = B31 + 2147483648*(2/3)^au and S32 = S31 + 2147483648*(2/3)^(a+au), so
DIO32 values lie strictly above matching DIO31 values, by a
truncation-scale amount when au >= 103.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO3132Bridge

open CollatzConjecture.Gap46DIO31Prune
open CollatzConjecture.Gap46DIO32Prune

theorem dio32B_eq_dio31B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au : ℕ) :
    dio32B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au
      = dio31B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx + 2147483648 * (2 / 3 : ℚ) ^ au := by
  unfold dio32B dio31B
  ring

theorem dio32S_eq_dio31S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au : ℕ) :
    dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au
      = dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx + 2147483648 * (2 / 3 : ℚ) ^ (a + au) := by
  unfold dio32S dio31S
  rw [dio32B_eq_dio31B_add, pow_add]
  ring

theorem dio31S_lt_dio32S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au : ℕ) :
    dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx < dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au := by
  rw [dio32S_eq_dio31S_add]
  have h : 0 < 2147483648 * (2 / 3 : ℚ) ^ (a + au) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio32S_sub_dio31S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au : ℕ) (hau : 103 ≤ au) :
    dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au - dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx < 2 / 10 ^ 9 := by
  rw [dio32S_eq_dio31S_add]
  have h := dio32_trunc_au (a + au) (le_trans hau (Nat.le_add_left au a))
  linarith

theorem dio31S_lt_of_dio32S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au : ℕ)
    (h : dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au ≤ T) : dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx < T :=
  lt_of_lt_of_le (dio31S_lt_dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au) h

theorem lt_dio32S_of_le_dio31S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au : ℕ)
    (h : T ≤ dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx) : T < dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au :=
  lt_of_le_of_lt h (dio31S_lt_dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au)

theorem dio31S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au : ℕ)
    (hau : 103 ≤ au)
    (hlo : V - bnd ≤ dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au)
    (hhi : dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx
      ∧ dio31S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx ≤ V + eps' := by
  have hgap := dio32S_sub_dio31S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au hau
  have hlt := dio31S_lt_dio32S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as atx au
  constructor <;> linarith

end CollatzConjecture.Gap46DIO3132Bridge
