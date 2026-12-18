import Mathlib
import Collatz.Community.Ledger.Gap46DIO9Prune
import Collatz.Community.Ledger.Gap46DIO10Prune

/-! Gap46 DIO9-to-DIO10 bridge (abstract).
Consumer: thinking-h DIO10-vs-DIO9 pricing bin46/bin47.
B10 = B9 + 512*(2/3)^y and S10 = S9 + 512*(2/3)^(a+y), so
DIO10 values lie strictly above matching DIO9 values, by a
truncation-scale amount when y >= 65.
Enumerations/identifications certificate hypotheses only;
x < 2^46 / x < 2^47 NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO910Bridge

open CollatzConjecture.Gap46DIO9Prune
open CollatzConjecture.Gap46DIO10Prune

theorem dio10B_eq_dio9B_add (p q r s u v w x y : ℕ) :
    dio10B p q r s u v w x y
      = dio9B p q r s u v w x + 512 * (2 / 3 : ℚ) ^ y := by
  unfold dio10B dio9B
  ring

theorem dio10S_eq_dio9S_add (a p q r s u v w x y : ℕ) :
    dio10S a p q r s u v w x y
      = dio9S a p q r s u v w x + 512 * (2 / 3 : ℚ) ^ (a + y) := by
  unfold dio10S dio9S
  rw [dio10B_eq_dio9B_add, pow_add]
  ring

theorem dio9S_lt_dio10S (a p q r s u v w x y : ℕ) :
    dio9S a p q r s u v w x < dio10S a p q r s u v w x y := by
  rw [dio10S_eq_dio9S_add]
  have h : 0 < 512 * (2 / 3 : ℚ) ^ (a + y) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio10S_sub_dio9S_lt (a p q r s u v w x y : ℕ) (hy : 65 ≤ y) :
    dio10S a p q r s u v w x y - dio9S a p q r s u v w x < 2 / 10 ^ 9 := by
  rw [dio10S_eq_dio9S_add]
  have h := dio10_trunc_y (a + y) (le_trans hy (Nat.le_add_left y a))
  linarith

theorem dio9S_lt_of_dio10S_le (T : ℚ) (a p q r s u v w x y : ℕ)
    (h : dio10S a p q r s u v w x y ≤ T) : dio9S a p q r s u v w x < T :=
  lt_of_lt_of_le (dio9S_lt_dio10S a p q r s u v w x y) h

theorem lt_dio10S_of_le_dio9S (T : ℚ) (a p q r s u v w x y : ℕ)
    (h : T ≤ dio9S a p q r s u v w x) : T < dio10S a p q r s u v w x y :=
  lt_of_le_of_lt h (dio9S_lt_dio10S a p q r s u v w x y)

theorem dio9S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y : ℕ)
    (hy : 65 ≤ y)
    (hlo : V - bnd ≤ dio10S a p q r s u v w x y)
    (hhi : dio10S a p q r s u v w x y ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio9S a p q r s u v w x
      ∧ dio9S a p q r s u v w x ≤ V + eps' := by
  have hgap := dio10S_sub_dio9S_lt a p q r s u v w x y hy
  have hlt := dio9S_lt_dio10S a p q r s u v w x y
  constructor <;> linarith

end CollatzConjecture.Gap46DIO910Bridge
