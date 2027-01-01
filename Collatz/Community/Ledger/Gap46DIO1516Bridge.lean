import Mathlib
import Collatz.Community.Ledger.Gap46DIO15Prune
import Collatz.Community.Ledger.Gap46DIO16Prune

/-! Gap46 DIO15-to-DIO16 bridge (abstract).
Consumer: thinking-h DIO16-vs-DIO15 pricing.
B16 = B15 + 32768*(2/3)^ae and S16 = S15 + 32768*(2/3)^(a+ae), so
DIO16 values lie strictly above matching DIO15 values, by a
truncation-scale amount when ae >= 76.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1516Bridge

open CollatzConjecture.Gap46DIO15Prune
open CollatzConjecture.Gap46DIO16Prune

theorem dio16B_eq_dio15B_add (p q r s u v w x y z aa ab ac ad ae : ℕ) :
    dio16B p q r s u v w x y z aa ab ac ad ae
      = dio15B p q r s u v w x y z aa ab ac ad + 32768 * (2 / 3 : ℚ) ^ ae := by
  unfold dio16B dio15B
  ring

theorem dio16S_eq_dio15S_add (a p q r s u v w x y z aa ab ac ad ae : ℕ) :
    dio16S a p q r s u v w x y z aa ab ac ad ae
      = dio15S a p q r s u v w x y z aa ab ac ad + 32768 * (2 / 3 : ℚ) ^ (a + ae) := by
  unfold dio16S dio15S
  rw [dio16B_eq_dio15B_add, pow_add]
  ring

theorem dio15S_lt_dio16S (a p q r s u v w x y z aa ab ac ad ae : ℕ) :
    dio15S a p q r s u v w x y z aa ab ac ad < dio16S a p q r s u v w x y z aa ab ac ad ae := by
  rw [dio16S_eq_dio15S_add]
  have h : 0 < 32768 * (2 / 3 : ℚ) ^ (a + ae) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio16S_sub_dio15S_lt (a p q r s u v w x y z aa ab ac ad ae : ℕ) (hae : 76 ≤ ae) :
    dio16S a p q r s u v w x y z aa ab ac ad ae - dio15S a p q r s u v w x y z aa ab ac ad < 2 / 10 ^ 9 := by
  rw [dio16S_eq_dio15S_add]
  have h := dio16_trunc_ae (a + ae) (le_trans hae (Nat.le_add_left ae a))
  linarith

theorem dio15S_lt_of_dio16S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae : ℕ)
    (h : dio16S a p q r s u v w x y z aa ab ac ad ae ≤ T) : dio15S a p q r s u v w x y z aa ab ac ad < T :=
  lt_of_lt_of_le (dio15S_lt_dio16S a p q r s u v w x y z aa ab ac ad ae) h

theorem lt_dio16S_of_le_dio15S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae : ℕ)
    (h : T ≤ dio15S a p q r s u v w x y z aa ab ac ad) : T < dio16S a p q r s u v w x y z aa ab ac ad ae :=
  lt_of_le_of_lt h (dio15S_lt_dio16S a p q r s u v w x y z aa ab ac ad ae)

theorem dio15S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae : ℕ)
    (hae : 76 ≤ ae)
    (hlo : V - bnd ≤ dio16S a p q r s u v w x y z aa ab ac ad ae)
    (hhi : dio16S a p q r s u v w x y z aa ab ac ad ae ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio15S a p q r s u v w x y z aa ab ac ad
      ∧ dio15S a p q r s u v w x y z aa ab ac ad ≤ V + eps' := by
  have hgap := dio16S_sub_dio15S_lt a p q r s u v w x y z aa ab ac ad ae hae
  have hlt := dio15S_lt_dio16S a p q r s u v w x y z aa ab ac ad ae
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1516Bridge
