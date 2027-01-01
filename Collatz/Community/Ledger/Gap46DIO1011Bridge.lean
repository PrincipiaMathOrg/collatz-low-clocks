import Mathlib
import Collatz.Community.Ledger.Gap46DIO10Prune
import Collatz.Community.Ledger.Gap46DIO11Prune

/-! Gap46 DIO10-to-DIO11 bridge (abstract).
Consumer: thinking-h DIO11-vs-DIO10 pricing.
B11 = B10 + 1024*(2/3)^z and S11 = S10 + 1024*(2/3)^(a+z), so
DIO11 values lie strictly above matching DIO10 values, by a
truncation-scale amount when z >= 67.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1011Bridge

open CollatzConjecture.Gap46DIO10Prune
open CollatzConjecture.Gap46DIO11Prune

theorem dio11B_eq_dio10B_add (p q r s u v w x y z : ℕ) :
    dio11B p q r s u v w x y z
      = dio10B p q r s u v w x y + 1024 * (2 / 3 : ℚ) ^ z := by
  unfold dio11B dio10B
  ring

theorem dio11S_eq_dio10S_add (a p q r s u v w x y z : ℕ) :
    dio11S a p q r s u v w x y z
      = dio10S a p q r s u v w x y + 1024 * (2 / 3 : ℚ) ^ (a + z) := by
  unfold dio11S dio10S
  rw [dio11B_eq_dio10B_add, pow_add]
  ring

theorem dio10S_lt_dio11S (a p q r s u v w x y z : ℕ) :
    dio10S a p q r s u v w x y < dio11S a p q r s u v w x y z := by
  rw [dio11S_eq_dio10S_add]
  have h : 0 < 1024 * (2 / 3 : ℚ) ^ (a + z) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio11S_sub_dio10S_lt (a p q r s u v w x y z : ℕ) (hz : 67 ≤ z) :
    dio11S a p q r s u v w x y z - dio10S a p q r s u v w x y < 2 / 10 ^ 9 := by
  rw [dio11S_eq_dio10S_add]
  have h := dio11_trunc_z (a + z) (le_trans hz (Nat.le_add_left z a))
  linarith

theorem dio10S_lt_of_dio11S_le (T : ℚ) (a p q r s u v w x y z : ℕ)
    (h : dio11S a p q r s u v w x y z ≤ T) : dio10S a p q r s u v w x y < T :=
  lt_of_lt_of_le (dio10S_lt_dio11S a p q r s u v w x y z) h

theorem lt_dio11S_of_le_dio10S (T : ℚ) (a p q r s u v w x y z : ℕ)
    (h : T ≤ dio10S a p q r s u v w x y) : T < dio11S a p q r s u v w x y z :=
  lt_of_le_of_lt h (dio10S_lt_dio11S a p q r s u v w x y z)

theorem dio10S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z : ℕ)
    (hz : 67 ≤ z)
    (hlo : V - bnd ≤ dio11S a p q r s u v w x y z)
    (hhi : dio11S a p q r s u v w x y z ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio10S a p q r s u v w x y
      ∧ dio10S a p q r s u v w x y ≤ V + eps' := by
  have hgap := dio11S_sub_dio10S_lt a p q r s u v w x y z hz
  have hlt := dio10S_lt_dio11S a p q r s u v w x y z
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1011Bridge
