import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace Shield226Helper

/-- The retained Shield226 progression parameter. -/
def w (z : Nat) : Nat := 990349004 + 1073741824 * z

theorem w_mod_4096 (z : Nat) : w z % 4096 = 1740 := by
  unfold w
  omega

theorem w_mod_4096_ne_300 (z : Nat) : w z % 4096 ≠ 300 := by
  rw [w_mod_4096]
  decide

theorem w_mod_two_pow_30 (z : Nat) : w z % 2 ^ 30 = 990349004 := by
  unfold w
  have h : (1073741824 : Nat) = 2 ^ 30 := by norm_num
  rw [h]
  omega

theorem w_period (z : Nat) : w (z + 1) = w z + 2 ^ 30 := by
  unfold w
  norm_num
  omega

/-- Density of the progression is `2⁻³⁰`, stated multiplicatively. -/
theorem density_eq : (1 : Rat) / 2 ^ 30 = 1 / 1073741824 := by norm_num

theorem density_le : (1 : Rat) / 2 ^ 30 ≤ 137 / 10000000000 := by norm_num

/-- Exact merger fraction bounds: 124930/1048576 is between 11.914% and 11.915%. -/
theorem merger_bounds :
    (11914 : Rat) / 100000 < 124930 / 1048576 ∧
    (124930 : Rat) / 1048576 < 11915 / 100000 := by
  constructor <;> norm_num

theorem merger_count_lt : 124930 < 1048576 := by norm_num

/-- Conditional interface: the depth-20 helper properties (Floor, `W c = c < B`,
both arms clock 21) are explicit hypotheses, not established here. -/
theorem helper_interface {B c Wc : Nat} {Floor Paid : Nat → Prop}
    (hFloor : Floor c) (hW : Wc = c) (hLt : c < B)
    (hPaid : ∀ x, Floor x → x < B → Paid x) : Paid c :=
  hPaid c hFloor hLt

end Shield226Helper
