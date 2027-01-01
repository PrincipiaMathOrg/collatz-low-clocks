import Collatz.Community.Ledger.Row314D7NotSplus

/-! # The all-`w` straight helper `c` for `D` (part lean-a3ecf3d96f96)

Notation:
- `c w = 66689657629138 + 400771988324352 w`
- `D w = 15825768363154 + 95105071448064 w`
- `B7 w = 1200413837323666 + 7213895789838336 w`
- `b w = 117360281746 + 705277476864 w`

For every `w`:
* `c_phase`: `c ≡ 82 (mod 576)` and `B7 ≡ 82 (mod 576)`.
* `c_lt`: `c < B7`.
* `contacts`: `T^28 c = T^18 D` and `T^34 (9c-1) = T^24 (9D-1)`. These are affine form identities,
  valid for every `w`.
* `cheaper`: if `Splus (c w)` and `Splus (B7 w)`, then
  `Row314D7Kernel.weight L (c w) < Row314D7Kernel.weight L (B7 w)`. Both weights are `2^30 · n`.
* `source_gate`: `9 b - 1 = T^15 D`. `source_interior`: `b = parent (h_b)` with
  `h_b ≡ 10930 (mod 13824)`, so `Row314JointInterior.Interior h_b` holds through its `Part0` cell. -/

namespace CollatzConjecture.Row314D7StraightHelper

open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314TariffBottom (parent)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000

def c (w : ℕ) : ℕ := 66689657629138+400771988324352*w
def B7 (w : ℕ) : ℕ := 1200413837323666+7213895789838336*w
def b (w : ℕ) : ℕ := 117360281746+705277476864*w
abbrev D := Row314D7NotSplus.D

def cForm : Form := ⟨66689657629138, 400771988324352⟩
def DForm : Form := ⟨15825768363154, 95105071448064⟩
def bForm : Form := ⟨117360281746, 705277476864⟩

private theorem c_val (w : ℕ) : c w = value cForm w := rfl
private theorem D_val (w : ℕ) : D w = value DForm w := rfl
private theorem b_val (w : ℕ) : b w = value bForm w := rfl

theorem c_phase (w : ℕ) : c w % 576 = 82 ∧ B7 w % 576 = 82 := by
  unfold c B7
  omega

theorem c_lt (w : ℕ) : c w < B7 w := by
  unfold c B7
  omega

theorem contacts (w : ℕ) :
    shortcutStep^[28] (c w) = shortcutStep^[18] (D w) ∧
      shortcutStep^[34] (9*c w-1) = shortcutStep^[24] (9*D w-1) := by
  have lo : endpoint cForm 28 = endpoint DForm 18 := by decide +kernel
  have hi : endpoint (upper cForm) 34 = endpoint (upper DForm) 24 := by decide +kernel
  constructor
  · rw [c_val, D_val, endpoint_value cForm 28 w (by decide +kernel), lo,
      endpoint_value DForm 18 w (by decide +kernel)]
  · rw [c_val, D_val, ← upper_value cForm w (by decide), ← upper_value DForm w (by decide),
      endpoint_value (upper cForm) 34 w (by decide +kernel), hi,
      endpoint_value (upper DForm) 24 w (by decide +kernel)]

/-- When both `c` and `B7` are in `Splus`, both pay fee `2^30`, so `c` is strictly cheaper. -/
theorem cheaper {L w : ℕ} (sc : Row314D7Kernel.Splus (c w)) (sb : Row314D7Kernel.Splus (B7 w)) :
    Row314D7Kernel.weight L (c w) < Row314D7Kernel.weight L (B7 w) := by
  change Row314ShieldFloorDiscount.weight Row314D7Kernel.Safe L (c w) <
    Row314ShieldFloorDiscount.weight Row314D7Kernel.Safe L (B7 w)
  rw [Row314ShieldFloorDiscount.one_weight L (c_phase w).1 sc,
    Row314ShieldFloorDiscount.one_weight L (c_phase w).2 sb]
  exact Nat.mul_lt_mul_of_pos_left (c_lt w) (by decide)

theorem source_gate (w : ℕ) : 9*b w-1 = shortcutStep^[15] (D w) := by
  have e : endpoint DForm 15 = upper bForm := by decide +kernel
  rw [b_val, D_val, endpoint_value DForm 15 w (by decide +kernel), e, upper_value bForm w (by decide)]

def hb (w : ℕ) : ℕ := 407500978+2448880128*w

theorem source_parent (w : ℕ) : b w = parent (hb w) := by
  show 117360281746+705277476864*w = 82+288*(407500978+2448880128*w)
  omega

theorem source_interior (w : ℕ) : Row314JointInterior.Interior (hb w) := by
  have r : hb w % 13824 = 10930 := by unfold hb; omega
  exact Or.inl (by unfold Row314JointInterior.Part0; omega)

#print axioms contacts
#print axioms cheaper
#print axioms source_gate
#print axioms source_interior
end CollatzConjecture.Row314D7StraightHelper
