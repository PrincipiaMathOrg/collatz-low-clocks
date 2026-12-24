import Mathlib

/-!
# Top-merge partial-density enumeration, stage 1

Abstract exact-rational core for the pinned top-merge forced-density
target: 90 full mod-2048 classes contribute `90/1024` of even `d`,
and 517 partial residues contribute `935675/33554432`, totalling
`3884795/33554432`. The six largest partials (residues 224, 1144,
764, 554, 758, 140 with within-class fractions `16383/16384`,
`65/128`, `531/1024`, `1/2`, `521/1024`, `509/2048`) are taken as
explicit subclass-density hypotheses with the `1/2048` class scaling;
their total and the remaining partial mass are computed exactly.

This is staged abstract enumeration arithmetic only. The concrete
heap-tree enumeration, lift invariance, Gamma, and the mu bounds are
not established here, and neither open step is discharged.
-/

namespace CollatzConjecture.TopMergePartialDensityStage1

theorem full_add_partial :
    (90 : ℚ) / 1024 + 935675 / 33554432 = 3884795 / 33554432 := by
  norm_num

theorem six_largest_partials
    (d224 d1144 d764 d554 d758 d140 : ℚ)
    (h224 : d224 = (16383 : ℚ) / 16384 / 2048)
    (h1144 : d1144 = (65 : ℚ) / 128 / 2048)
    (h764 : d764 = (531 : ℚ) / 1024 / 2048)
    (h554 : d554 = (1 : ℚ) / 2 / 2048)
    (h758 : d758 = (521 : ℚ) / 1024 / 2048)
    (h140 : d140 = (509 : ℚ) / 2048 / 2048) :
    d224 + d1144 + d764 + d554 + d758 + d140
      = 53799 / 33554432 := by
  rw [h224, h1144, h764, h554, h758, h140]
  norm_num

theorem remaining_partial_mass
    (d224 d1144 d764 d554 d758 d140 : ℚ)
    (h224 : d224 = (16383 : ℚ) / 16384 / 2048)
    (h1144 : d1144 = (65 : ℚ) / 128 / 2048)
    (h764 : d764 = (531 : ℚ) / 1024 / 2048)
    (h554 : d554 = (1 : ℚ) / 2 / 2048)
    (h758 : d758 = (521 : ℚ) / 1024 / 2048)
    (h140 : d140 = (509 : ℚ) / 2048 / 2048) :
    (935675 : ℚ) / 33554432
        - (d224 + d1144 + d764 + d554 + d758 + d140)
      = 220469 / 8388608 := by
  rw [six_largest_partials d224 d1144 d764 d554 d758 d140
    h224 h1144 h764 h554 h758 h140]
  norm_num

theorem target_gt_full :
    (90 : ℚ) / 1024 < 3884795 / 33554432 := by
  norm_num

end CollatzConjecture.TopMergePartialDensityStage1
