import Mathlib
import Collatz.Community.Ledger.Gap46DIO25Prune
import Collatz.Community.Ledger.Gap46DIO26Prune

/-! Gap46 DIO25-to-DIO26 bridge (abstract).
Consumer: thinking-h DIO26-vs-DIO25 pricing.
B26 = B25 + 33554432*(2/3)^ao and S26 = S25 + 33554432*(2/3)^(a+ao), so
DIO26 values lie strictly above matching DIO25 values, by a
truncation-scale amount when ao >= 93.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2526Bridge

open CollatzConjecture.Gap46DIO25Prune
open CollatzConjecture.Gap46DIO26Prune

theorem dio26B_eq_dio25B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao : ℕ) :
    dio26B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao
      = dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an + 33554432 * (2 / 3 : ℚ) ^ ao := by
  unfold dio26B dio25B
  ring

theorem dio26S_eq_dio25S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao : ℕ) :
    dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao
      = dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an + 33554432 * (2 / 3 : ℚ) ^ (a + ao) := by
  unfold dio26S dio25S
  rw [dio26B_eq_dio25B_add, pow_add]
  ring

theorem dio25S_lt_dio26S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao : ℕ) :
    dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an < dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao := by
  rw [dio26S_eq_dio25S_add]
  have h : 0 < 33554432 * (2 / 3 : ℚ) ^ (a + ao) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio26S_sub_dio25S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao : ℕ) (hao : 93 ≤ ao) :
    dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao - dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an < 2 / 10 ^ 9 := by
  rw [dio26S_eq_dio25S_add]
  have h := dio26_trunc_ao (a + ao) (le_trans hao (Nat.le_add_left ao a))
  linarith

theorem dio25S_lt_of_dio26S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao : ℕ)
    (h : dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ≤ T) : dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an < T :=
  lt_of_lt_of_le (dio25S_lt_dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao) h

theorem lt_dio26S_of_le_dio25S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao : ℕ)
    (h : T ≤ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an) : T < dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao :=
  lt_of_le_of_lt h (dio25S_lt_dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao)

theorem dio25S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao : ℕ)
    (hao : 93 ≤ ao)
    (hlo : V - bnd ≤ dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao)
    (hhi : dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
      ∧ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ≤ V + eps' := by
  have hgap := dio26S_sub_dio25S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao hao
  have hlt := dio25S_lt_dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2526Bridge
