import Mathlib

namespace CollatzConjecture.MergeDepthFiniteCap

/-- Exact finite-cap arithmetic core. The merge/Paid identification, joint EE
forcing and CRT/word lemma are explicit inputs, not proved here. -/
theorem cap_gt_of_M_bounds {M d k : Nat}
    (hMlo : 2 ^ 2130 ≤ M) (hcap : M * 3 ^ k < 2 ^ d) :
    2 ^ 2130 * 3 ^ k < 2 ^ d :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ hMlo) hcap

theorem depth_gt_2130 {M d k : Nat}
    (hMlo : 2 ^ 2130 ≤ M) (hcap : M * 3 ^ k < 2 ^ d) : 2130 < d := by
  have h1 : 2 ^ 2130 ≤ 2 ^ 2130 * 3 ^ k :=
    Nat.le_mul_of_pos_right _ (pow_pos (by norm_num : (0:Nat) < 3) k)
  have h2 : 2 ^ 2130 < 2 ^ d :=
    lt_of_le_of_lt h1 (cap_gt_of_M_bounds hMlo hcap)
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2

/-- H1 variant: deficit pair (6,8), finite cap `2^d > M * 3^(h-8)`. -/
theorem h1_depth_gt_2130 {M d h : Nat} (_hh : 8 ≤ h)
    (hMlo : 2 ^ 2130 ≤ M) (hcap : M * 3 ^ (h - 8) < 2 ^ d) : 2130 < d :=
  depth_gt_2130 hMlo hcap

/-- Hard variant: deficit pair (6,11), finite cap `2^d > M * 3^(h-11)`. -/
theorem hard_depth_gt_2130 {M d h : Nat} (_hh : 11 ≤ h)
    (hMlo : 2 ^ 2130 ≤ M) (hcap : M * 3 ^ (h - 11) < 2 ^ d) : 2130 < d :=
  depth_gt_2130 hMlo hcap

/-- Cap-dependent refinement: each extra factor of 3 in the cap forces the
depth past the corresponding power-of-two threshold when `3^k ≥ 2^j`. -/
theorem depth_gt_of_three_pow_ge {M d k j : Nat}
    (hMlo : 2 ^ 2130 ≤ M) (hcap : M * 3 ^ k < 2 ^ d)
    (hjk : 2 ^ j ≤ 3 ^ k) : 2130 + j < d := by
  have h1 : 2 ^ (2130 + j) = 2 ^ 2130 * 2 ^ j := by rw [pow_add]
  have h2 : 2 ^ 2130 * 2 ^ j ≤ 2 ^ 2130 * 3 ^ k :=
    Nat.mul_le_mul_left _ hjk
  have h3 : 2 ^ (2130 + j) < 2 ^ d :=
    lt_of_le_of_lt (h1.le.trans h2) (cap_gt_of_M_bounds hMlo hcap)
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3

end CollatzConjecture.MergeDepthFiniteCap
