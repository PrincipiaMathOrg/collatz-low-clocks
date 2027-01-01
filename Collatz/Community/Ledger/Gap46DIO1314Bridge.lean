import Mathlib
import Collatz.Community.Ledger.Gap46DIO13Prune
import Collatz.Community.Ledger.Gap46DIO14Prune

/-! Gap46 DIO13-to-DIO14 bridge (abstract).
Consumer: thinking-h DIO14-vs-DIO13 pricing.
B14 = B13 + 8192*(2/3)^ac and S14 = S13 + 8192*(2/3)^(a+ac), so
DIO14 values lie strictly above matching DIO13 values, by a
truncation-scale amount when ac >= 72.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1314Bridge

open CollatzConjecture.Gap46DIO13Prune
open CollatzConjecture.Gap46DIO14Prune

theorem dio14B_eq_dio13B_add (p q r s u v w x y z aa ab ac : ℕ) :
    dio14B p q r s u v w x y z aa ab ac
      = dio13B p q r s u v w x y z aa ab + 8192 * (2 / 3 : ℚ) ^ ac := by
  unfold dio14B dio13B
  ring

theorem dio14S_eq_dio13S_add (a p q r s u v w x y z aa ab ac : ℕ) :
    dio14S a p q r s u v w x y z aa ab ac
      = dio13S a p q r s u v w x y z aa ab + 8192 * (2 / 3 : ℚ) ^ (a + ac) := by
  unfold dio14S dio13S
  rw [dio14B_eq_dio13B_add, pow_add]
  ring

theorem dio13S_lt_dio14S (a p q r s u v w x y z aa ab ac : ℕ) :
    dio13S a p q r s u v w x y z aa ab < dio14S a p q r s u v w x y z aa ab ac := by
  rw [dio14S_eq_dio13S_add]
  have h : 0 < 8192 * (2 / 3 : ℚ) ^ (a + ac) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio14S_sub_dio13S_lt (a p q r s u v w x y z aa ab ac : ℕ) (hac : 72 ≤ ac) :
    dio14S a p q r s u v w x y z aa ab ac - dio13S a p q r s u v w x y z aa ab < 2 / 10 ^ 9 := by
  rw [dio14S_eq_dio13S_add]
  have h := dio14_trunc_ac (a + ac) (le_trans hac (Nat.le_add_left ac a))
  linarith

theorem dio13S_lt_of_dio14S_le (T : ℚ) (a p q r s u v w x y z aa ab ac : ℕ)
    (h : dio14S a p q r s u v w x y z aa ab ac ≤ T) : dio13S a p q r s u v w x y z aa ab < T :=
  lt_of_lt_of_le (dio13S_lt_dio14S a p q r s u v w x y z aa ab ac) h

theorem lt_dio14S_of_le_dio13S (T : ℚ) (a p q r s u v w x y z aa ab ac : ℕ)
    (h : T ≤ dio13S a p q r s u v w x y z aa ab) : T < dio14S a p q r s u v w x y z aa ab ac :=
  lt_of_le_of_lt h (dio13S_lt_dio14S a p q r s u v w x y z aa ab ac)

theorem dio13S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa ab ac : ℕ)
    (hac : 72 ≤ ac)
    (hlo : V - bnd ≤ dio14S a p q r s u v w x y z aa ab ac)
    (hhi : dio14S a p q r s u v w x y z aa ab ac ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio13S a p q r s u v w x y z aa ab
      ∧ dio13S a p q r s u v w x y z aa ab ≤ V + eps' := by
  have hgap := dio14S_sub_dio13S_lt a p q r s u v w x y z aa ab ac hac
  have hlt := dio13S_lt_dio14S a p q r s u v w x y z aa ab ac
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1314Bridge
