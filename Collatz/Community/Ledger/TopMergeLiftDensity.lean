import Mathlib

/-!
[lean-g] Lift invariance + leaf-density enumeration for
the 83+7 top-merge classes. This is a PARTIAL density (leaf classes
only): 419/1048576, NOT the >=3884795/33554432 target, which must
include further classes. Gamma NOT established.
-/

namespace CollatzConjecture.TopMergeLiftDensity

/-- Lift invariance: shifting `bd` by a multiple of `2^T` preserves
the congruence hypothesis used by every forcing theorem in
TopMergeBatch1/2/3 and TopMergeNewClasses. -/
theorem congr_lift {bd c : ℤ} {T : ℕ} (t : ℤ)
    (hcong : bd ≡ c [ZMOD (2 : ℤ) ^ T]) :
    bd + (2 : ℤ) ^ T * t ≡ c [ZMOD (2 : ℤ) ^ T] := by
  have h0 : (2 : ℤ) ^ T * t ≡ 0 [ZMOD (2 : ℤ) ^ T] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  simpa using hcong.add h0

/-- Leaf-density enumeration, 83 classes: T-counts 31@6, 30@7, 16@8,
6@9 (audit/lean-g-1771-leaves83.json), each class contributing
`2^(-(11+T))`. -/
theorem density83 :
    31 * (1 : ℚ) / 2 ^ 17 + 30 / 2 ^ 18 + 16 / 2 ^ 19 + 6 / 2 ^ 20
      = 203 / 524288 := by norm_num

/-- Leaf-density enumeration, 7 new classes: T-counts 1@7, 3@8, 3@9
(audit/lean-g-1771-leaves.json). -/
theorem density7 :
    (1 : ℚ) / 2 ^ 18 + 3 / 2 ^ 19 + 3 / 2 ^ 20
      = 13 / 1048576 := by norm_num

/-- Combined 90-class leaf density. Partial only; see header. -/
theorem density90 :
    (203 : ℚ) / 524288 + 13 / 1048576 = 419 / 1048576 := by norm_num

/-- Exact shortfall of the 90-class leaf density below the
`3884795 / 33554432` forced-density target: the missing classes must
contribute exactly this much (at least) for the target to hold. -/
theorem density90_gap :
    (3884795 : ℚ) / 33554432 - 419 / 1048576 = 3871387 / 33554432 := by
  norm_num

/-- The 90-class leaf density alone does not reach the target. -/
theorem density90_lt_target :
    (419 : ℚ) / 1048576 < 3884795 / 33554432 := by norm_num

end CollatzConjecture.TopMergeLiftDensity
