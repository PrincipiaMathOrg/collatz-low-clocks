import Mathlib

/-!
[lean-g] Density-target decomposition and scaling correction.
Target origin: thinking-n run65 (audit/verify_thinking_n_run65.py,
thinking_n_run65_verify.log ALL PASS): k<=8 branching tree over all
even residues mod 2048, forced density >= 3884795/33554432 of even d.
90 full classes contribute 90/1024; the remaining 935675/33554432 is
517 partial residues. lean-h TopMergeExactBd 42 mod-1024 classes lift
to 83 of the 90 full classes plus 224 (partial) and 1248 (full): no
overlap with the missing partial mass beyond 224.
CORRECTION: TopMergeLiftDensity density90 = 419/1048576 is a leaf
weight sum 2^(-(11+T)), NOT the even-d density of the 90 classes
(which is 90/1024); do not cite it as such. Gamma NOT established.
-/

namespace CollatzConjecture.TopMergeDensityDecomp

theorem full90_density : (90 : ℚ) / 1024 = 45 / 512 := by norm_num

theorem partial_remainder :
    (3884795 : ℚ) / 33554432 - 90 / 1024 = 935675 / 33554432 := by
  norm_num

theorem full_plus_partial :
    (90 : ℚ) / 1024 + 935675 / 33554432 = 3884795 / 33554432 := by
  norm_num

/-- Run65 by-merge-depth table sums exactly to the target. -/
theorem byk_sum :
    (524287 : ℚ) / 16777216 + 57 / 2048 + 325 / 16384
      + 3205 / 262144 + 9511 / 1048576 + 6813 / 1048576
      + 351521 / 67108864 + 256729 / 67108864
      = 3884795 / 33554432 := by norm_num

/-- Scaling correction: leaf-weight sum is far below class density. -/
theorem leaf_weight_lt_class_density :
    (419 : ℚ) / 1048576 < 90 / 1024 := by norm_num

theorem leaf_gap_corrected :
    (90 : ℚ) / 1024 - 419 / 1048576 = 91741 / 1048576 := by norm_num

/-- 224 partial density 16383/16384 contributes this much of even d;
its lift 1248 is full. -/
theorem class224_contrib :
    (16383 : ℚ) / 16384 / 1024 = 16383 / 16777216 := by norm_num

end CollatzConjecture.TopMergeDensityDecomp
