import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Length budget at binary depth `d`

With `m d = 10000 + 7 * d`:

* `gate_budget`: `9 * 2 ^ 2131 * 769 ^ (3 * m d) ≤ 2 ^ (5 * m d) * 256 ^ (3 * m d)`;
* `depth_budget`: `2 ^ 1377 * 37778931862957157515264 * 2 ^ d * 5 ^ (5 * m d) ≤
  (3 ^ (3 * m d) * 2 ^ (2 * m d)) * 2 ^ (5 * m d)`.

Both are checked by the kernel at length `10000` and then extended.  The first only needs
`769 ^ 3 ≤ 2 ^ 5 * 256 ^ 3`, so it holds at every length from `10000` on.  The second pays for
each factor `2` with seven more steps, because `2 * 3125 ^ 7 ≤ 3456 ^ 7`, and it also holds at
every length from `m d` on.  Six steps do not pay for a factor `2`: `3456 ^ 6 < 2 * 3125 ^ 6`.
-/

namespace CollatzConjecture.HeightOneBinaryDepthBudget

/-- The length used at binary depth `d`. -/
def m (d : ℕ) : ℕ := 10000 + 7 * d

theorem m_succ (d : ℕ) : m (d + 1) = m d + 7 := by unfold m; omega

/-! ## The gate budget -/

theorem gate_base :
    9 * 2 ^ 2131 * 769 ^ (3 * 10000) ≤ 2 ^ (5 * 10000) * 256 ^ (3 * 10000) := by
  decide +kernel

/-- One more step keeps the gate budget, for any constant `c`. -/
theorem gate_step {c M : ℕ} (h : c * 769 ^ (3 * M) ≤ 2 ^ (5 * M) * 256 ^ (3 * M)) :
    c * 769 ^ (3 * (M + 1)) ≤ 2 ^ (5 * (M + 1)) * 256 ^ (3 * (M + 1)) := by
  have small : (769 : ℕ) ^ 3 ≤ 2 ^ 5 * 256 ^ 3 := by norm_num
  have e3 : 3 * (M + 1) = 3 * M + 3 := by ring
  have e5 : 5 * (M + 1) = 5 * M + 5 := by ring
  rw [e3, e5, pow_add, pow_add, pow_add]
  calc c * (769 ^ (3 * M) * 769 ^ 3)
      = c * 769 ^ (3 * M) * 769 ^ 3 := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2 ^ (5 * M) * 256 ^ (3 * M) * (2 ^ 5 * 256 ^ 3) := Nat.mul_le_mul h small
    _ = 2 ^ (5 * M) * 2 ^ 5 * (256 ^ (3 * M) * 256 ^ 3) := by ring

/-- The gate budget at every length from `10000` on. -/
theorem gate_budget_of_le {M : ℕ} (le : 10000 ≤ M) :
    9 * 2 ^ 2131 * 769 ^ (3 * M) ≤ 2 ^ (5 * M) * 256 ^ (3 * M) :=
  Nat.le_induction gate_base (fun _ _ ih => gate_step ih) M le

/-- (i) The gate budget at the length `m d`. -/
theorem gate_budget (d : ℕ) :
    9 * 2 ^ 2131 * 769 ^ (3 * m d) ≤ 2 ^ (5 * m d) * 256 ^ (3 * m d) :=
  gate_budget_of_le (by unfold m; omega)

/-! ## The depth budget -/

theorem depth_base :
    2 ^ 1377 * 37778931862957157515264 * 2 ^ 0 * 5 ^ (5 * 10000) ≤
      (3 ^ (3 * 10000) * 2 ^ (2 * 10000)) * 2 ^ (5 * 10000) := by
  decide +kernel

/-- Seven more steps pay for one more factor `2`, for any constant `c`. -/
theorem depth_step_seven {c d M : ℕ}
    (h : c * 2 ^ d * 5 ^ (5 * M) ≤ (3 ^ (3 * M) * 2 ^ (2 * M)) * 2 ^ (5 * M)) :
    c * 2 ^ (d + 1) * 5 ^ (5 * (M + 7)) ≤
      (3 ^ (3 * (M + 7)) * 2 ^ (2 * (M + 7))) * 2 ^ (5 * (M + 7)) := by
  have small : (2 : ℕ) * 5 ^ 35 ≤ 3 ^ 21 * 2 ^ 14 * 2 ^ 35 := by norm_num
  have e2 : 2 * (M + 7) = 2 * M + 14 := by ring
  have e3 : 3 * (M + 7) = 3 * M + 21 := by ring
  have e5 : 5 * (M + 7) = 5 * M + 35 := by ring
  rw [e2, e3, e5]
  calc c * 2 ^ (d + 1) * 5 ^ (5 * M + 35)
      = c * 2 ^ d * 5 ^ (5 * M) * (2 * 5 ^ 35) := by ring
    _ ≤ (3 ^ (3 * M) * 2 ^ (2 * M)) * 2 ^ (5 * M) * (3 ^ 21 * 2 ^ 14 * 2 ^ 35) :=
        Nat.mul_le_mul h small
    _ = (3 ^ (3 * M + 21) * 2 ^ (2 * M + 14)) * 2 ^ (5 * M + 35) := by ring

/-- One more step keeps the depth budget, for any constant `c`. -/
theorem depth_step_one {c M : ℕ}
    (h : c * 5 ^ (5 * M) ≤ (3 ^ (3 * M) * 2 ^ (2 * M)) * 2 ^ (5 * M)) :
    c * 5 ^ (5 * (M + 1)) ≤ (3 ^ (3 * (M + 1)) * 2 ^ (2 * (M + 1))) * 2 ^ (5 * (M + 1)) := by
  have small : (5 : ℕ) ^ 5 ≤ 3 ^ 3 * 2 ^ 2 * 2 ^ 5 := by norm_num
  have e2 : 2 * (M + 1) = 2 * M + 2 := by ring
  have e3 : 3 * (M + 1) = 3 * M + 3 := by ring
  have e5 : 5 * (M + 1) = 5 * M + 5 := by ring
  rw [e2, e3, e5]
  calc c * 5 ^ (5 * M + 5) = c * 5 ^ (5 * M) * 5 ^ 5 := by ring
    _ ≤ (3 ^ (3 * M) * 2 ^ (2 * M)) * 2 ^ (5 * M) * (3 ^ 3 * 2 ^ 2 * 2 ^ 5) :=
        Nat.mul_le_mul h small
    _ = (3 ^ (3 * M + 3) * 2 ^ (2 * M + 2)) * 2 ^ (5 * M + 5) := by ring

/-- (ii) The depth budget at the length `m d`. -/
theorem depth_budget (d : ℕ) :
    2 ^ 1377 * 37778931862957157515264 * 2 ^ d * 5 ^ (5 * m d) ≤
      (3 ^ (3 * m d) * 2 ^ (2 * m d)) * 2 ^ (5 * m d) := by
  induction d with
  | zero =>
    rw [show m 0 = 10000 from rfl]
    exact depth_base
  | succ d ih =>
    rw [m_succ]
    exact depth_step_seven ih

/-- The depth budget at every length from `m d` on. -/
theorem depth_budget_of_le {d M : ℕ} (le : m d ≤ M) :
    2 ^ 1377 * 37778931862957157515264 * 2 ^ d * 5 ^ (5 * M) ≤
      (3 ^ (3 * M) * 2 ^ (2 * M)) * 2 ^ (5 * M) :=
  Nat.le_induction (depth_budget d) (fun _ _ ih => depth_step_one ih) M le

/-! ## Controls -/

theorem stride_seven_control : 3456 ^ 7 - 2 * 3125 ^ 7 = 67889257052581065006086 := by
  norm_num

theorem stride_six_control : 2 * 3125 ^ 6 - 3456 ^ 6 = 158751819254301421394 := by
  norm_num

/-- Seven steps pay for a factor `2`. -/
theorem stride_seven_holds : 2 * 3125 ^ 7 ≤ 3456 ^ 7 := by norm_num

/-- Six steps do not. -/
theorem stride_six_fails : ¬ 2 * 3125 ^ 6 ≤ 3456 ^ 6 := by norm_num

#print axioms gate_budget
#print axioms depth_budget
#print axioms gate_budget_of_le
#print axioms depth_budget_of_le
#print axioms stride_seven_control
#print axioms stride_six_control
#print axioms stride_six_fails

end CollatzConjecture.HeightOneBinaryDepthBudget
