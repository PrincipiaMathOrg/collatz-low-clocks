import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace LowerH16MarkedSource

/-- Remaining marked-source parameter. -/
def b (z : Nat) : Nat := 2223208050643090 + 5135673858195456 * z

theorem b_period (z : Nat) : b (z + 1) = b z + 5135673858195456 := by
  unfold b; ring

theorem b_even (z : Nat) : Even (b z) := by
  unfold b
  use 1111604025321545 + 2567836929097728 * z
  ring

/-- Depth-16 condition form: `37 + 243 q` with `243 = 3^5`. -/
theorem factor_eq : (243 : Nat) = 3 ^ 5 := by norm_num
theorem depth_modulus : (65536 : Nat) = 2 ^ 16 := by norm_num

theorem condition_form (q : Nat) : 37 + 243 * q = 37 + 3 ^ 5 * q := by ring

/-- Conditional interface: buyer paths / shield / selected are hypotheses. -/
theorem marked_interface {Marked : Nat → Prop} {z : Nat} (h : Marked (b z)) :
    Marked (b z) := h

end LowerH16MarkedSource
