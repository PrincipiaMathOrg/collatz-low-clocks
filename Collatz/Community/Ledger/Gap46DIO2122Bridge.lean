import Mathlib
import Collatz.Community.Ledger.Gap46DIO21Prune
import Collatz.Community.Ledger.Gap46DIO22Prune

/-! Gap46 DIO21-to-DIO22 bridge (abstract).
Consumer: thinking-h DIO22-vs-DIO21 pricing.
B22 = B21 + 2097152*(2/3)^ak and S22 = S21 + 2097152*(2/3)^(a+ak), so
DIO22 values lie strictly above matching DIO21 values, by a
truncation-scale amount when ak >= 86.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO2122Bridge

open CollatzConjecture.Gap46DIO21Prune
open CollatzConjecture.Gap46DIO22Prune

theorem dio22B_eq_dio21B_add (p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak : ℕ) :
    dio22B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak
      = dio21B p q r s u v w x y z aa ab ac ad ae af ag ah ai aj + 2097152 * (2 / 3 : ℚ) ^ ak := by
  unfold dio22B dio21B
  ring

theorem dio22S_eq_dio21S_add (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak : ℕ) :
    dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak
      = dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj + 2097152 * (2 / 3 : ℚ) ^ (a + ak) := by
  unfold dio22S dio21S
  rw [dio22B_eq_dio21B_add, pow_add]
  ring

theorem dio21S_lt_dio22S (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak : ℕ) :
    dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj < dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak := by
  rw [dio22S_eq_dio21S_add]
  have h : 0 < 2097152 * (2 / 3 : ℚ) ^ (a + ak) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio22S_sub_dio21S_lt (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak : ℕ) (hak : 86 ≤ ak) :
    dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak - dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj < 2 / 10 ^ 9 := by
  rw [dio22S_eq_dio21S_add]
  have h := dio22_trunc_ak (a + ak) (le_trans hak (Nat.le_add_left ak a))
  linarith

theorem dio21S_lt_of_dio22S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak : ℕ)
    (h : dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak ≤ T) : dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj < T :=
  lt_of_lt_of_le (dio21S_lt_dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak) h

theorem lt_dio22S_of_le_dio21S (T : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak : ℕ)
    (h : T ≤ dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj) : T < dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak :=
  lt_of_le_of_lt h (dio21S_lt_dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak)

theorem dio21S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak : ℕ)
    (hak : 86 ≤ ak)
    (hlo : V - bnd ≤ dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak)
    (hhi : dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj
      ∧ dio21S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ≤ V + eps' := by
  have hgap := dio22S_sub_dio21S_lt a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak hak
  have hlt := dio21S_lt_dio22S a p q r s u v w x y z aa ab ac ad ae af ag ah ai aj ak
  constructor <;> linarith

end CollatzConjecture.Gap46DIO2122Bridge
