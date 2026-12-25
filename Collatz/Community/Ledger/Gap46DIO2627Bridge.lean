import Mathlib
import Collatz.Community.Ledger.Gap46DIO26Prune
import Collatz.Community.Ledger.Gap46DIO27Prune

/-! Gap46 DIO26-to-DIO27 bridge (abstract).
Consumer: thinking-h DIO27-vs-DIO26 pricing.
B27 = B26 + 67108864*(2/3)^ap and S27 = S26 + 67108864*(2/3)^(a+ap), so
DIO27 values lie strictly above matching DIO26 values, by a
truncation-scale amount when ap >= 94.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2627Bridge

open CollatzConjecture.Gap46DIO26Prune
open CollatzConjecture.Gap46DIO27Prune

theorem dio27B_eq_dio26B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap : ℕ) :
    dio27B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap
      = dio26B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao + 67108864 * (2 / 3 : ℚ) ^ ap := by
  unfold dio27B dio26B
  ring

theorem dio27S_eq_dio26S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap : ℕ) :
    dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap
      = dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao + 67108864 * (2 / 3 : ℚ) ^ (a + ap) := by
  unfold dio27S dio26S
  rw [dio27B_eq_dio26B_add, pow_add]
  ring

theorem dio26S_lt_dio27S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap : ℕ) :
    dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao < dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap := by
  rw [dio27S_eq_dio26S_add]
  have h : 0 < 67108864 * (2 / 3 : ℚ) ^ (a + ap) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio27S_sub_dio26S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap : ℕ) (hap : 94 ≤ ap) :
    dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap - dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao < 2 / 10 ^ 9 := by
  rw [dio27S_eq_dio26S_add]
  have h := dio27_trunc_ap (a + ap) (le_trans hap (Nat.le_add_left ap a))
  linarith

theorem dio26S_lt_of_dio27S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap : ℕ)
    (h : dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap ≤ T) : dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao < T :=
  lt_of_lt_of_le (dio26S_lt_dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap) h

theorem lt_dio27S_of_le_dio26S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap : ℕ)
    (h : T ≤ dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao) : T < dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap :=
  lt_of_le_of_lt h (dio26S_lt_dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap)

theorem dio26S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap : ℕ)
    (hap : 94 ≤ ap)
    (hlo : V - bnd ≤ dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap)
    (hhi : dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao
      ∧ dio26S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ≤ V + eps' := by
  have hgap := dio27S_sub_dio26S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap hap
  have hlt := dio26S_lt_dio27S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak al am an ao ap
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2627Bridge
