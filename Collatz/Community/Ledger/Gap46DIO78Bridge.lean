import Mathlib
import Collatz.Community.Ledger.Gap46DIO7Prune
import Collatz.Community.Ledger.Gap46DIO8Prune

/-! Gap46 DIO7-to-DIO8 bridge (abstract).
Consumer: thinking-h DIO8-vs-DIO7 pricing bin48/bin49.
B8 = B7 + 128*(2/3)^w and S8 = S7 + 128*(2/3)^(a+w), so
DIO8 values lie strictly above matching DIO7 values, by a
truncation-scale amount when w >= 62.
Enumerations/identifications certificate hypotheses only;
x < 2^48 / x < 2^49 NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO78Bridge

open CollatzConjecture.Gap46DIO7Prune
open CollatzConjecture.Gap46DIO8Prune

theorem dio8B_eq_dio7B_add (p q r s u v w : ℕ) :
    dio8B p q r s u v w = dio7B p q r s u v + 128 * (2 / 3 : ℚ) ^ w := by
  unfold dio8B dio7B
  ring

theorem dio8S_eq_dio7S_add (a p q r s u v w : ℕ) :
    dio8S a p q r s u v w
      = dio7S a p q r s u v + 128 * (2 / 3 : ℚ) ^ (a + w) := by
  unfold dio8S dio7S
  rw [dio8B_eq_dio7B_add, pow_add]
  ring

theorem dio7S_lt_dio8S (a p q r s u v w : ℕ) :
    dio7S a p q r s u v < dio8S a p q r s u v w := by
  rw [dio8S_eq_dio7S_add]
  have h : 0 < 128 * (2 / 3 : ℚ) ^ (a + w) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio8S_sub_dio7S_lt (a p q r s u v w : ℕ) (hw : 62 ≤ w) :
    dio8S a p q r s u v w - dio7S a p q r s u v < 2 / 10 ^ 9 := by
  rw [dio8S_eq_dio7S_add]
  have h := dio8_trunc_w (a + w) (le_trans hw (Nat.le_add_left w a))
  linarith

theorem dio7S_lt_of_dio8S_le (T : ℚ) (a p q r s u v w : ℕ)
    (h : dio8S a p q r s u v w ≤ T) : dio7S a p q r s u v < T :=
  lt_of_lt_of_le (dio7S_lt_dio8S a p q r s u v w) h

theorem lt_dio8S_of_le_dio7S (T : ℚ) (a p q r s u v w : ℕ)
    (h : T ≤ dio7S a p q r s u v) : T < dio8S a p q r s u v w :=
  lt_of_le_of_lt h (dio7S_lt_dio8S a p q r s u v w)

theorem dio7S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w : ℕ)
    (hw : 62 ≤ w)
    (hlo : V - bnd ≤ dio8S a p q r s u v w)
    (hhi : dio8S a p q r s u v w ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio7S a p q r s u v
      ∧ dio7S a p q r s u v ≤ V + eps' := by
  have hgap := dio8S_sub_dio7S_lt a p q r s u v w hw
  have hlt := dio7S_lt_dio8S a p q r s u v w
  constructor <;> linarith

end CollatzConjecture.Gap46DIO78Bridge
