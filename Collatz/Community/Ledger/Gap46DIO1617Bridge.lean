import Mathlib
import Collatz.Community.Ledger.Gap46DIO16Prune
import Collatz.Community.Ledger.Gap46DIO17Prune

/-! Gap46 DIO16-to-DIO17 bridge (abstract).
Consumer: thinking-h DIO17-vs-DIO16 pricing.
B17 = B16 + 65536*(2/3)^af and S17 = S16 + 65536*(2/3)^(a+af), so
DIO17 values lie strictly above matching DIO16 values, by a
truncation-scale amount when af >= 77.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1617Bridge

open CollatzConjecture.Gap46DIO16Prune
open CollatzConjecture.Gap46DIO17Prune

theorem dio17B_eq_dio16B_add (p q r s u v w x y z aa ab ac ad ae af : ℕ) :
    dio17B p q r s u v w x y z aa ab ac ad ae af
      = dio16B p q r s u v w x y z aa ab ac ad ae + 65536 * (2 / 3 : ℚ) ^ af := by
  unfold dio17B dio16B
  ring

theorem dio17S_eq_dio16S_add (a p q r s u v w x y z aa ab ac ad ae af : ℕ) :
    dio17S a p q r s u v w x y z aa ab ac ad ae af
      = dio16S a p q r s u v w x y z aa ab ac ad ae + 65536 * (2 / 3 : ℚ) ^ (a + af) := by
  unfold dio17S dio16S
  rw [dio17B_eq_dio16B_add, pow_add]
  ring

theorem dio16S_lt_dio17S (a p q r s u v w x y z aa ab ac ad ae af : ℕ) :
    dio16S a p q r s u v w x y z aa ab ac ad ae < dio17S a p q r s u v w x y z aa ab ac ad ae af := by
  rw [dio17S_eq_dio16S_add]
  have h : 0 < 65536 * (2 / 3 : ℚ) ^ (a + af) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio17S_sub_dio16S_lt (a p q r s u v w x y z aa ab ac ad ae af : ℕ) (haf : 77 ≤ af) :
    dio17S a p q r s u v w x y z aa ab ac ad ae af - dio16S a p q r s u v w x y z aa ab ac ad ae < 2 / 10 ^ 9 := by
  rw [dio17S_eq_dio16S_add]
  have h := dio17_trunc_af (a + af) (le_trans haf (Nat.le_add_left af a))
  linarith

theorem dio16S_lt_of_dio17S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af : ℕ)
    (h : dio17S a p q r s u v w x y z aa ab ac ad ae af ≤ T) : dio16S a p q r s u v w x y z aa ab ac ad ae < T :=
  lt_of_lt_of_le (dio16S_lt_dio17S a p q r s u v w x y z aa ab ac ad ae af) h

theorem lt_dio17S_of_le_dio16S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af : ℕ)
    (h : T ≤ dio16S a p q r s u v w x y z aa ab ac ad ae) : T < dio17S a p q r s u v w x y z aa ab ac ad ae af :=
  lt_of_le_of_lt h (dio16S_lt_dio17S a p q r s u v w x y z aa ab ac ad ae af)

theorem dio16S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af : ℕ)
    (haf : 77 ≤ af)
    (hlo : V - bnd ≤ dio17S a p q r s u v w x y z aa ab ac ad ae af)
    (hhi : dio17S a p q r s u v w x y z aa ab ac ad ae af ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio16S a p q r s u v w x y z aa ab ac ad ae
      ∧ dio16S a p q r s u v w x y z aa ab ac ad ae ≤ V + eps' := by
  have hgap := dio17S_sub_dio16S_lt a p q r s u v w x y z aa ab ac ad ae af haf
  have hlt := dio16S_lt_dio17S a p q r s u v w x y z aa ab ac ad ae af
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1617Bridge
