import Mathlib
import Collatz.Community.Ledger.Gap46DIO8Prune
import Collatz.Community.Ledger.Gap46DIO9Prune

/-! Gap46 DIO8-to-DIO9 bridge (abstract).
Consumer: thinking-h DIO9-vs-DIO8 pricing bin47/bin48.
B9 = B8 + 256*(2/3)^x and S9 = S8 + 256*(2/3)^(a+x), so
DIO9 values lie strictly above matching DIO8 values, by a
truncation-scale amount when x >= 64.
Enumerations/identifications certificate hypotheses only;
x < 2^47 / x < 2^48 NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO89Bridge

open CollatzConjecture.Gap46DIO8Prune
open CollatzConjecture.Gap46DIO9Prune

theorem dio9B_eq_dio8B_add (p q r s u v w x : ℕ) :
    dio9B p q r s u v w x
      = dio8B p q r s u v w + 256 * (2 / 3 : ℚ) ^ x := by
  unfold dio9B dio8B
  ring

theorem dio9S_eq_dio8S_add (a p q r s u v w x : ℕ) :
    dio9S a p q r s u v w x
      = dio8S a p q r s u v w + 256 * (2 / 3 : ℚ) ^ (a + x) := by
  unfold dio9S dio8S
  rw [dio9B_eq_dio8B_add, pow_add]
  ring

theorem dio8S_lt_dio9S (a p q r s u v w x : ℕ) :
    dio8S a p q r s u v w < dio9S a p q r s u v w x := by
  rw [dio9S_eq_dio8S_add]
  have h : 0 < 256 * (2 / 3 : ℚ) ^ (a + x) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio9S_sub_dio8S_lt (a p q r s u v w x : ℕ) (hx : 64 ≤ x) :
    dio9S a p q r s u v w x - dio8S a p q r s u v w < 2 / 10 ^ 9 := by
  rw [dio9S_eq_dio8S_add]
  have h := dio9_trunc_x (a + x) (le_trans hx (Nat.le_add_left x a))
  linarith

theorem dio8S_lt_of_dio9S_le (T : ℚ) (a p q r s u v w x : ℕ)
    (h : dio9S a p q r s u v w x ≤ T) : dio8S a p q r s u v w < T :=
  lt_of_lt_of_le (dio8S_lt_dio9S a p q r s u v w x) h

theorem lt_dio9S_of_le_dio8S (T : ℚ) (a p q r s u v w x : ℕ)
    (h : T ≤ dio8S a p q r s u v w) : T < dio9S a p q r s u v w x :=
  lt_of_le_of_lt h (dio8S_lt_dio9S a p q r s u v w x)

theorem dio8S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x : ℕ)
    (hx : 64 ≤ x)
    (hlo : V - bnd ≤ dio9S a p q r s u v w x)
    (hhi : dio9S a p q r s u v w x ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio8S a p q r s u v w
      ∧ dio8S a p q r s u v w ≤ V + eps' := by
  have hgap := dio9S_sub_dio8S_lt a p q r s u v w x hx
  have hlt := dio8S_lt_dio9S a p q r s u v w x
  constructor <;> linarith

end CollatzConjecture.Gap46DIO89Bridge
