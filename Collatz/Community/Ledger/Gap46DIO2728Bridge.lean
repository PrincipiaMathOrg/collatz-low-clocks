import Mathlib
import Collatz.Community.Ledger.Gap46DIO27Prune
import Collatz.Community.Ledger.Gap46DIO28Prune

/-! Gap46 DIO27-to-DIO28 bridge (abstract).
Consumer: thinking-h DIO28-vs-DIO27 pricing.
B28 = B27 + 134217728*(2/3)^aq and S28 = S27 + 134217728*(2/3)^(a+aq), so
DIO28 values lie strictly above matching DIO27 values, by a
truncation-scale amount when aq >= 96.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2728Bridge

open CollatzConjecture.Gap46DIO27Prune
open CollatzConjecture.Gap46DIO28Prune

theorem dio28B_eq_dio27B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq : ℕ) :
    dio28B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq
      = dio27B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap + 134217728 * (2 / 3 : ℚ) ^ aq := by
  unfold dio28B dio27B
  ring

theorem dio28S_eq_dio27S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq : ℕ) :
    dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq
      = dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap + 134217728 * (2 / 3 : ℚ) ^ (a + aq) := by
  unfold dio28S dio27S
  rw [dio28B_eq_dio27B_add, pow_add]
  ring

theorem dio27S_lt_dio28S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq : ℕ) :
    dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap < dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq := by
  rw [dio28S_eq_dio27S_add]
  have h : 0 < 134217728 * (2 / 3 : ℚ) ^ (a + aq) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio28S_sub_dio27S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq : ℕ) (haq : 96 ≤ aq) :
    dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq - dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap < 2 / 10 ^ 9 := by
  rw [dio28S_eq_dio27S_add]
  have h := dio28_trunc_aq (a + aq) (le_trans haq (Nat.le_add_left aq a))
  linarith

theorem dio27S_lt_of_dio28S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq : ℕ)
    (h : dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ≤ T) : dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap < T :=
  lt_of_lt_of_le (dio27S_lt_dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq) h

theorem lt_dio28S_of_le_dio27S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq : ℕ)
    (h : T ≤ dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap) : T < dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq :=
  lt_of_le_of_lt h (dio27S_lt_dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq)

theorem dio27S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq : ℕ)
    (haq : 96 ≤ aq)
    (hlo : V - bnd ≤ dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq)
    (hhi : dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap
      ∧ dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap ≤ V + eps' := by
  have hgap := dio28S_sub_dio27S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq haq
  have hlt := dio27S_lt_dio28S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2728Bridge
