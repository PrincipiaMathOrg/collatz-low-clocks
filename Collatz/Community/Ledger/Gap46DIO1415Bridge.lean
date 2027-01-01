import Mathlib
import Collatz.Community.Ledger.Gap46DIO14Prune
import Collatz.Community.Ledger.Gap46DIO15Prune

/-! Gap46 DIO14-to-DIO15 bridge (abstract).
Consumer: thinking-h DIO15-vs-DIO14 pricing.
B15 = B14 + 16384*(2/3)^ad and S15 = S14 + 16384*(2/3)^(a+ad), so
DIO15 values lie strictly above matching DIO14 values, by a
truncation-scale amount when ad >= 74.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1415Bridge

open CollatzConjecture.Gap46DIO14Prune
open CollatzConjecture.Gap46DIO15Prune

theorem dio15B_eq_dio14B_add (p q r s u v w x y z aa ab ac ad : ℕ) :
    dio15B p q r s u v w x y z aa ab ac ad
      = dio14B p q r s u v w x y z aa ab ac + 16384 * (2 / 3 : ℚ) ^ ad := by
  unfold dio15B dio14B
  ring

theorem dio15S_eq_dio14S_add (a p q r s u v w x y z aa ab ac ad : ℕ) :
    dio15S a p q r s u v w x y z aa ab ac ad
      = dio14S a p q r s u v w x y z aa ab ac + 16384 * (2 / 3 : ℚ) ^ (a + ad) := by
  unfold dio15S dio14S
  rw [dio15B_eq_dio14B_add, pow_add]
  ring

theorem dio14S_lt_dio15S (a p q r s u v w x y z aa ab ac ad : ℕ) :
    dio14S a p q r s u v w x y z aa ab ac < dio15S a p q r s u v w x y z aa ab ac ad := by
  rw [dio15S_eq_dio14S_add]
  have h : 0 < 16384 * (2 / 3 : ℚ) ^ (a + ad) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio15S_sub_dio14S_lt (a p q r s u v w x y z aa ab ac ad : ℕ) (had : 74 ≤ ad) :
    dio15S a p q r s u v w x y z aa ab ac ad - dio14S a p q r s u v w x y z aa ab ac < 2 / 10 ^ 9 := by
  rw [dio15S_eq_dio14S_add]
  have h := dio15_trunc_ad (a + ad) (le_trans had (Nat.le_add_left ad a))
  linarith

theorem dio14S_lt_of_dio15S_le (T : ℚ) (a p q r s u v w x y z aa ab ac ad : ℕ)
    (h : dio15S a p q r s u v w x y z aa ab ac ad ≤ T) : dio14S a p q r s u v w x y z aa ab ac < T :=
  lt_of_lt_of_le (dio14S_lt_dio15S a p q r s u v w x y z aa ab ac ad) h

theorem lt_dio15S_of_le_dio14S (T : ℚ) (a p q r s u v w x y z aa ab ac ad : ℕ)
    (h : T ≤ dio14S a p q r s u v w x y z aa ab ac) : T < dio15S a p q r s u v w x y z aa ab ac ad :=
  lt_of_le_of_lt h (dio14S_lt_dio15S a p q r s u v w x y z aa ab ac ad)

theorem dio14S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac ad : ℕ)
    (had : 74 ≤ ad)
    (hlo : V - bnd ≤ dio15S a p q r s u v w x y z aa ab ac ad)
    (hhi : dio15S a p q r s u v w x y z aa ab ac ad ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio14S a p q r s u v w x y z aa ab ac
      ∧ dio14S a p q r s u v w x y z aa ab ac ≤ V + eps' := by
  have hgap := dio15S_sub_dio14S_lt a p q r s u v w x y z aa ab ac ad had
  have hlt := dio14S_lt_dio15S a p q r s u v w x y z aa ab ac ad
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1415Bridge
