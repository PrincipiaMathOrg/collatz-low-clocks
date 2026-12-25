import Mathlib
import Collatz.Community.Ledger.Gap46DIO24Prune
import Collatz.Community.Ledger.Gap46DIO25Prune

/-! Gap46 DIO24-to-DIO25 bridge (abstract).
Consumer: thinking-h DIO25-vs-DIO24 pricing.
B25 = B24 + 16777216*(2/3)^an and S25 = S24 + 16777216*(2/3)^(a+an), so
DIO25 values lie strictly above matching DIO24 values, by a
truncation-scale amount when an >= 91.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2425Bridge

open CollatzConjecture.Gap46DIO24Prune
open CollatzConjecture.Gap46DIO25Prune

theorem dio25B_eq_dio24B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) :
    dio25B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
      = dio24B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am + 16777216 * (2 / 3 : ℚ) ^ an := by
  unfold dio25B dio24B
  ring

theorem dio25S_eq_dio24S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) :
    dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
      = dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am + 16777216 * (2 / 3 : ℚ) ^ (a + an) := by
  unfold dio25S dio24S
  rw [dio25B_eq_dio24B_add, pow_add]
  ring

theorem dio24S_lt_dio25S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) :
    dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am < dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an := by
  rw [dio25S_eq_dio24S_add]
  have h : 0 < 16777216 * (2 / 3 : ℚ) ^ (a + an) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio25S_sub_dio24S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ) (han : 91 ≤ an) :
    dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an - dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am < 2 / 10 ^ 9 := by
  rw [dio25S_eq_dio24S_add]
  have h := dio25_trunc_an (a + an) (le_trans han (Nat.le_add_left an a))
  linarith

theorem dio24S_lt_of_dio25S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ)
    (h : dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ≤ T) : dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am < T :=
  lt_of_lt_of_le (dio24S_lt_dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an) h

theorem lt_dio25S_of_le_dio24S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ)
    (h : T ≤ dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am) : T < dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an :=
  lt_of_le_of_lt h (dio24S_lt_dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an)

theorem dio24S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an : ℕ)
    (han : 91 ≤ an)
    (hlo : V - bnd ≤ dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an)
    (hhi : dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am
      ∧ dio24S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am ≤ V + eps' := by
  have hgap := dio25S_sub_dio24S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an han
  have hlt := dio24S_lt_dio25S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2425Bridge
