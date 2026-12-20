import Mathlib
import Collatz.Community.Ledger.Gap46DIO18Prune
import Collatz.Community.Ledger.Gap46DIO19Prune

/-! Gap46 DIO18-to-DIO19 bridge (abstract).
Consumer: thinking-h DIO19-vs-DIO18 pricing.
B19 = B18 + 262144*(2/3)^ah and S19 = S18 + 262144*(2/3)^(a+ah), so
DIO19 values lie strictly above matching DIO18 values, by a
truncation-scale amount when ah >= 81.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1819Bridge

open CollatzConjecture.Gap46DIO18Prune
open CollatzConjecture.Gap46DIO19Prune

theorem dio19B_eq_dio18B_add (p q r s u v w x y z aa ab ac ad ae af ag ah : ℕ) :
    dio19B p q r s u v w x y z aa ab ac ad ae af ag ah
      = dio18B p q r s u v w x y z aa ab ac ad ae af ag + 262144 * (2 / 3 : ℚ) ^ ah := by
  unfold dio19B dio18B
  ring

theorem dio19S_eq_dio18S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah : ℕ) :
    dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah
      = dio18S a p q r s u v w x y z aa ab ac ad ae af ag + 262144 * (2 / 3 : ℚ) ^ (a + ah) := by
  unfold dio19S dio18S
  rw [dio19B_eq_dio18B_add, pow_add]
  ring

theorem dio18S_lt_dio19S (a p q r s u v w x y z aa ab ac ad ae af ag ah : ℕ) :
    dio18S a p q r s u v w x y z aa ab ac ad ae af ag < dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah := by
  rw [dio19S_eq_dio18S_add]
  have h : 0 < 262144 * (2 / 3 : ℚ) ^ (a + ah) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio19S_sub_dio18S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah : ℕ) (hah : 81 ≤ ah) :
    dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah - dio18S a p q r s u v w x y z aa ab ac ad ae af ag < 2 / 10 ^ 9 := by
  rw [dio19S_eq_dio18S_add]
  have h := dio19_trunc_ah (a + ah) (le_trans hah (Nat.le_add_left ah a))
  linarith

theorem dio18S_lt_of_dio19S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah : ℕ)
    (h : dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah ≤ T) : dio18S a p q r s u v w x y z aa ab ac ad ae af ag < T :=
  lt_of_lt_of_le (dio18S_lt_dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah) h

theorem lt_dio19S_of_le_dio18S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah : ℕ)
    (h : T ≤ dio18S a p q r s u v w x y z aa ab ac ad ae af ag) : T < dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah :=
  lt_of_le_of_lt h (dio18S_lt_dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah)

theorem dio18S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah : ℕ)
    (hah : 81 ≤ ah)
    (hlo : V - bnd ≤ dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah)
    (hhi : dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio18S a p q r s u v w x y z aa ab ac ad ae af ag
      ∧ dio18S a p q r s u v w x y z aa ab ac ad ae af ag ≤ V + eps' := by
  have hgap := dio19S_sub_dio18S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah hah
  have hlt := dio18S_lt_dio19S a p q r s u v w x y z aa ab ac ad ae af ag ah
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1819Bridge
