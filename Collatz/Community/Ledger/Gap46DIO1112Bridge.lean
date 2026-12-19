import Mathlib
import Collatz.Community.Ledger.Gap46DIO11Prune
import Collatz.Community.Ledger.Gap46DIO12Prune

/-! Gap46 DIO11-to-DIO12 bridge (abstract).
Consumer: thinking-h DIO12-vs-DIO11 pricing.
B12 = B11 + 2048*(2/3)^aa and S12 = S11 + 2048*(2/3)^(a+aa), so
DIO12 values lie strictly above matching DIO11 values, by a
truncation-scale amount when aa >= 69.
Enumerations/identifications certificate hypotheses only;
x bounds NOT Lean-established; no S-cover claim. -/

namespace CollatzConjecture.Gap46DIO1112Bridge

open CollatzConjecture.Gap46DIO11Prune
open CollatzConjecture.Gap46DIO12Prune

theorem dio12B_eq_dio11B_add (p q r s u v w x y z aa : ℕ) :
    dio12B p q r s u v w x y z aa
      = dio11B p q r s u v w x y z + 2048 * (2 / 3 : ℚ) ^ aa := by
  unfold dio12B dio11B
  ring

theorem dio12S_eq_dio11S_add (a p q r s u v w x y z aa : ℕ) :
    dio12S a p q r s u v w x y z aa
      = dio11S a p q r s u v w x y z + 2048 * (2 / 3 : ℚ) ^ (a + aa) := by
  unfold dio12S dio11S
  rw [dio12B_eq_dio11B_add, pow_add]
  ring

theorem dio11S_lt_dio12S (a p q r s u v w x y z aa : ℕ) :
    dio11S a p q r s u v w x y z < dio12S a p q r s u v w x y z aa := by
  rw [dio12S_eq_dio11S_add]
  have h : 0 < 2048 * (2 / 3 : ℚ) ^ (a + aa) :=
    mul_pos (by norm_num) (pow_pos (by norm_num) _)
  linarith

theorem dio12S_sub_dio11S_lt (a p q r s u v w x y z aa : ℕ) (haa : 69 ≤ aa) :
    dio12S a p q r s u v w x y z aa - dio11S a p q r s u v w x y z < 2 / 10 ^ 9 := by
  rw [dio12S_eq_dio11S_add]
  have h := dio12_trunc_aa (a + aa) (le_trans haa (Nat.le_add_left aa a))
  linarith

theorem dio11S_lt_of_dio12S_le (T : ℚ) (a p q r s u v w x y z aa : ℕ)
    (h : dio12S a p q r s u v w x y z aa ≤ T) : dio11S a p q r s u v w x y z < T :=
  lt_of_lt_of_le (dio11S_lt_dio12S a p q r s u v w x y z aa) h

theorem lt_dio12S_of_le_dio11S (T : ℚ) (a p q r s u v w x y z aa : ℕ)
    (h : T ≤ dio11S a p q r s u v w x y z) : T < dio12S a p q r s u v w x y z aa :=
  lt_of_le_of_lt h (dio11S_lt_dio12S a p q r s u v w x y z aa)

theorem dio11S_mem_widened (V bnd eps' : ℚ) (a p q r s u v w x y z aa : ℕ)
    (haa : 69 ≤ aa)
    (hlo : V - bnd ≤ dio12S a p q r s u v w x y z aa)
    (hhi : dio12S a p q r s u v w x y z aa ≤ V + eps') :
    V - bnd - 2 / 10 ^ 9 ≤ dio11S a p q r s u v w x y z
      ∧ dio11S a p q r s u v w x y z ≤ V + eps' := by
  have hgap := dio12S_sub_dio11S_lt a p q r s u v w x y z aa haa
  have hlt := dio11S_lt_dio12S a p q r s u v w x y z aa
  constructor <;> linarith

end CollatzConjecture.Gap46DIO1112Bridge
