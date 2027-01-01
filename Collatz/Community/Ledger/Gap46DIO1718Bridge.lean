import Mathlib
import Collatz.Community.Ledger.Gap46DIO17Prune
import Collatz.Community.Ledger.Gap46DIO18Prune

/-! Gap46 DIO17-to-DIO18 bridge (abstract).
Consumer: thinking-h DIO18-vs-DIO17 pricing.
B18 = B17 + 131072*(2/3)^ag and S18 = S17 + 131072*(2/3)^(a+ag), so
DIO18 values lie strictly above matching DIO17 values, by a
truncation-scale amount when ag >= 79.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1718Bridge

open CollatzConjecture.Gap46DIO17Prune
open CollatzConjecture.Gap46DIO18Prune

theorem dio18B_eq_dio17B_add (p q r s u v w x y z aa ab ac ad ae af ag : ℕ) :
    dio18B p q r s u v w x y z aa ab ac ad ae af ag
      = dio17B p q r s u v w x y z aa ab ac ad ae af + 131072 * (2 / 3 : ℚ) ^ ag := by
  unfold dio18B dio17B
  ring

theorem dio18S_eq_dio17S_add (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ) :
    dio18S a p q r s u v w x y z aa ab ac ad ae af ag
      = dio17S a p q r s u v w x y z aa ab ac ad ae af + 131072 * (2 / 3 : ℚ) ^ (a + ag) := by
  unfold dio18S dio17S
  rw [dio18B_eq_dio17B_add, pow_add]
  ring

theorem dio17S_lt_dio18S (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ) :
    dio17S a p q r s u v w x y z aa ab ac ad ae af < dio18S a p q r s u v w x y z aa ab ac ad ae af ag := by
  rw [dio18S_eq_dio17S_add]
  have h : 0 < 131072 * (2 / 3 : ℚ) ^ (a + ag) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio18S_sub_dio17S_lt (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ) (hag : 79 ≤ ag) :
    dio18S a p q r s u v w x y z aa ab ac ad ae af ag - dio17S a p q r s u v w x y z aa ab ac ad ae af < 2 / 10 ^ 9 := by
  rw [dio18S_eq_dio17S_add]
  have h := dio18_trunc_ag (a + ag) (le_trans hag (Nat.le_add_left ag a))
  linarith

theorem dio17S_lt_of_dio18S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ)
    (h : dio18S a p q r s u v w x y z aa ab ac ad ae af ag ≤ T) : dio17S a p q r s u v w x y z aa ab ac ad ae af < T :=
  lt_of_lt_of_le (dio17S_lt_dio18S a p q r s u v w x y z aa ab ac ad ae af ag) h

theorem lt_dio18S_of_le_dio17S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ)
    (h : T ≤ dio17S a p q r s u v w x y z aa ab ac ad ae af) : T < dio18S a p q r s u v w x y z aa ab ac ad ae af ag :=
  lt_of_le_of_lt h (dio17S_lt_dio18S a p q r s u v w x y z aa ab ac ad ae af ag)

theorem dio17S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag : ℕ)
    (hag : 79 ≤ ag)
    (hlo : V - bnd ≤ dio18S a p q r s u v w x y z aa ab ac ad ae af ag)
    (hhi : dio18S a p q r s u v w x y z aa ab ac ad ae af ag ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio17S a p q r s u v w x y z aa ab ac ad ae af
      ∧ dio17S a p q r s u v w x y z aa ab ac ad ae af ≤ V + eps' := by
  have hgap := dio18S_sub_dio17S_lt a p q r s u v w x y z aa ab ac ad ae af ag hag
  have hlt := dio17S_lt_dio18S a p q r s u v w x y z aa ab ac ad ae af ag
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1718Bridge
