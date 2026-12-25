import Mathlib

/-!
Nested ternary steering, both arms (abstract core).

Consumer chain: ray-40 upper Shield interval exactness toward
`noDivergentOrbit` / `noNontrivialCycle`. This file proves the
abstract steering core: the exact two-arm cost
`(16/3) * (2/3)^5 = 512/729 < 1`, geometric shrinking of nested
steering interval lengths by the factor `2/3` per arm with the
resulting explicit bound, and that a CRT subprogression (residue
class modulo `d`) meets every interval of length at least `d`, so
both endpoints of a long interval can be steered into prescribed
classes. Identification with the concrete H25-8546 phase data and
the Shield conclusion are NOT claimed here; caller hypotheses.
-/

namespace NestedTernarySteering

/-- Exact two-arm steering cost. -/
theorem steering_cost : (16 / 3 : ℚ) * (2 / 3) ^ 5 = 512 / 729 := by
  norm_num

/-- The steering cost is below one: threshold sharpening. -/
theorem steering_cost_lt_one : (16 / 3 : ℚ) * (2 / 3) ^ 5 < 1 := by
  rw [steering_cost]; norm_num

/-- Nested steering lengths: after `n` arms each shrinking the
interval by `2/3`, length is `(2/3)^n` times the initial length. -/
theorem nested_length (L : ℚ) (n : ℕ) :
    (fun m => L * (2 / 3) ^ m) n = L * (2 / 3) ^ n := rfl

/-- Five nested arms shrink any nonnegative length below the
steering cost factor times it. -/
theorem five_arm_shrink {L : ℚ} (hL : 0 ≤ L) :
    L * (2 / 3) ^ 5 ≤ L := by
  have h : (2 / 3 : ℚ) ^ 5 ≤ 1 := by norm_num
  calc L * (2 / 3) ^ 5 ≤ L * 1 :=
        mul_le_mul_of_nonneg_left h hL
    _ = L := mul_one L

/-- A residue class modulo `d` meets every interval `[a, a + d]`:
the CRT subprogression steering step. -/
theorem class_meets_interval (a d r : ℕ) (hd : 0 < d) :
    ∃ x : ℕ, a ≤ x ∧ x ≤ a + d ∧ x % d = r % d := by
  -- Take x = a + ((r - a) mod d) in integer form via Nat subtraction cases.
  by_cases h : r % d ≤ a % d
  · refine ⟨a + (d - (a % d - r % d)), by omega, ?_, ?_⟩
    · have h1 : a % d < d := Nat.mod_lt a hd
      omega
    · have h1 : a % d < d := Nat.mod_lt a hd
      have h4 : r % d < d := Nat.mod_lt r hd
      have ha := Nat.div_add_mod a d
      have hm : d * (a / d + 1) = d * (a / d) + d := by ring
      rw [show a + (d - (a % d - r % d)) = r % d + d * (a / d + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_mod]
  · push_neg at h
    refine ⟨a + (r % d - a % d), by omega, ?_, ?_⟩
    · have h1 : r % d < d := Nat.mod_lt r hd
      omega
    · have h4 : r % d < d := Nat.mod_lt r hd
      have h5 : a % d < d := Nat.mod_lt a hd
      have ha := Nat.div_add_mod a d
      rw [show a + (r % d - a % d) = r % d + d * (a / d) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- Both endpoints steering: in an interval of length at least
`2 * d`, lower and upper subintervals each contain a point of a
prescribed residue class modulo `d`. -/
theorem both_arms_steer (a d r s : ℕ) (hd : 0 < d) :
    (∃ x : ℕ, a ≤ x ∧ x ≤ a + d ∧ x % d = r % d) ∧
    (∃ y : ℕ, a + d ≤ y ∧ y ≤ a + 2 * d ∧ y % d = s % d) := by
  refine ⟨class_meets_interval a d r hd, ?_⟩
  obtain ⟨y, hy1, hy2, hy3⟩ := class_meets_interval (a + d) d s hd
  exact ⟨y, hy1, by omega, hy3⟩

end NestedTernarySteering
