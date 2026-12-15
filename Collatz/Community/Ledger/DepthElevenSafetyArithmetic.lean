import Mathlib

/-! # Depth ≤ 11 safety arithmetic for `C(1,11)`

Source n-fd7f258f88. With `S ≥ 22/3`, `α < 1` and `S2 = 9 S + 3 − 3 α`, the safety condition
`S2 < 9 o / 4` forces `o ≥ 30` (`safety_forces_30`); in particular no depth `o ≤ 11` is safe
(`depth_le_11_unsafe`, ceiling `9 · 11 / 4 < 66`). The admissible `α = 2^a / 3^m < 1` have
largest exponent `a = 1, 3, 4, 6, 7, 9, 11, 12, 14, 15, 17` for `m = 1, …, 11` (`alpha_table`).
The catalogue/audit enumeration of the source is not part of this file. -/

namespace CollatzConjecture.DepthElevenSafetyArithmetic

/-- The jump size exceeds 66. -/
theorem s2_gt (S α S2 : ℚ) (hS : 22 / 3 ≤ S) (hα : α < 1) (hS2 : S2 = 9 * S + 3 - 3 * α) :
    66 < S2 := by
  rw [hS2]; linarith

/-- Safety forces depth at least 30. -/
theorem safety_forces_30 (S α S2 : ℚ) (o : ℕ) (hS : 22 / 3 ≤ S) (hα : α < 1)
    (hS2 : S2 = 9 * S + 3 - 3 * α) (safe : S2 < 9 * o / 4) : 30 ≤ o := by
  have h := s2_gt S α S2 hS hα hS2
  by_contra hlt
  have ho : (o : ℚ) ≤ 29 := by exact_mod_cast (by omega : o ≤ 29)
  linarith

/-- The depth-11 ceiling. -/
theorem ceiling_11 : (9 * 11 : ℚ) / 4 < 66 := by norm_num

/-- No depth `o ≤ 11` is safe. -/
theorem depth_le_11_unsafe (S α S2 : ℚ) (o : ℕ) (hS : 22 / 3 ≤ S) (hα : α < 1)
    (hS2 : S2 = 9 * S + 3 - 3 * α) (ho : o ≤ 11) : ¬ S2 < 9 * o / 4 := fun safe => by
  have := safety_forces_30 S α S2 o hS hα hS2 safe
  omega

/-- Largest `a` with `2^a < 3^m`, for `m = 1, …, 11`. -/
def alphaMax : List (ℕ × ℕ) :=
  [(1, 1), (2, 3), (3, 4), (4, 6), (5, 7), (6, 9), (7, 11), (8, 12), (9, 14), (10, 15), (11, 17)]

/-- `2^a < 3^m < 2^(a+1)` for each entry, so `a` is the largest exponent with `α = 2^a/3^m < 1`. -/
theorem alpha_table : alphaMax.all (fun p => decide (2 ^ p.2 < 3 ^ p.1 ∧ 3 ^ p.1 < 2 ^ (p.2 + 1))) = true := by
  decide

/-- The table entry is the largest admissible exponent. -/
theorem alpha_max (m a b : ℕ) (hp : (m, a) ∈ alphaMax) (hb : 2 ^ b < 3 ^ m) : b ≤ a := by
  have h := List.all_eq_true.mp alpha_table (m, a) hp
  simp only [decide_eq_true_eq] at h
  by_contra hlt
  have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

#print axioms safety_forces_30
#print axioms alpha_max

end CollatzConjecture.DepthElevenSafetyArithmetic
