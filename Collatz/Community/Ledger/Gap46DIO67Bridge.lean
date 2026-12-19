import Mathlib
import Collatz.Community.Ledger.Gap46DIO6Prune
import Collatz.Community.Ledger.Gap46DIO7Prune

/-! Gap46 DIO6-to-DIO7 bridge (abstract).
Consumer: thinking-h DIO7-vs-DIO6 pricing for bin49/bin50.
B7 = B6 + 64*(2/3)^v and S7 = S6 + 64*(2/3)^(a+v), so
DIO7 representable values lie strictly above the matching
DIO6 values, by a truncation-scale amount when v >= 60.
Enumerations/identifications remain certificate hypotheses;
x < 2^49 / x < 2^50 NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO67Bridge

open CollatzConjecture.Gap46DIO6Prune
open CollatzConjecture.Gap46DIO7Prune

theorem dio7B_eq_dio6B_add (p q r s u v : ℕ) :
    dio7B p q r s u v = dio6B p q r s u + 64 * (2 / 3 : ℚ) ^ v := by
  unfold dio7B dio6B
  ring

theorem dio7S_eq_dio6S_add (a p q r s u v : ℕ) :
    dio7S a p q r s u v
      = dio6S a p q r s u + 64 * (2 / 3 : ℚ) ^ (a + v) := by
  unfold dio7S dio6S
  rw [dio7B_eq_dio6B_add, pow_add]
  ring

theorem dio6S_lt_dio7S (a p q r s u v : ℕ) :
    dio6S a p q r s u < dio7S a p q r s u v := by
  rw [dio7S_eq_dio6S_add]
  have h : 0 < 64 * (2 / 3 : ℚ) ^ (a + v) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

/-- For v >= 60 the DIO7 correction over DIO6 is below
the 2e-9 truncation tolerance (a >= 0 only helps). -/
theorem dio7S_sub_dio6S_lt (a p q r s u v : ℕ) (hv : 60 ≤ v) :
    dio7S a p q r s u v - dio6S a p q r s u < 2 / 10 ^ 9 := by
  rw [dio7S_eq_dio6S_add]
  have h := dio7_trunc_v (a + v) (le_trans hv (Nat.le_add_left v a))
  linarith

/-- Prune transfer: a DIO7 value at or below a threshold forces the
matching DIO6 value strictly below it. -/
theorem dio6S_lt_of_dio7S_le (T : ℚ) (a p q r s u v : ℕ)
    (h : dio7S a p q r s u v ≤ T) : dio6S a p q r s u < T :=
  lt_of_lt_of_le (dio6S_lt_dio7S a p q r s u v) h

/-- Prune transfer: a DIO6 value at or above a threshold forces the
matching DIO7 value strictly above it. -/
theorem lt_dio7S_of_le_dio6S (T : ℚ) (a p q r s u v : ℕ)
    (h : T ≤ dio6S a p q r s u) : T < dio7S a p q r s u v :=
  lt_of_le_of_lt h (dio6S_lt_dio7S a p q r s u v)

/-- Interval transfer with truncation slack: if the DIO7 value lies
in [V - bnd, V + eps'] and v >= 60, the DIO6 value lies in the
2e-9-widened interval. -/
theorem dio6S_mem_widened (V bnd eps' : ℚ) (a p q r s u v : ℕ)
    (hv : 60 ≤ v)
    (hlo : V - bnd ≤ dio7S a p q r s u v)
    (hhi : dio7S a p q r s u v ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio6S a p q r s u
      ∧ dio6S a p q r s u ≤ V + eps' := by
  have hgap := dio7S_sub_dio6S_lt a p q r s u v hv
  have hlt := dio6S_lt_dio7S a p q r s u v
  constructor <;> linarith


end CollatzConjecture.Gap46DIO67Bridge
