import Mathlib

/-!
# Heap top-merge leaves mod 2048, abstract core

Abstract exact-rational core for the heap-tree top-merge leaves:
90 full-proved mod-2048 classes contribute `90/1024` of even `d`
(each class has density `1/2048` among all `d`, i.e. `1/1024` among
even `d`), and the `r = 0` split classes contribute the remaining
`14492557/268435456`, for a forced density of
`38085517/268435456` of even `d`. The split contribution is taken as
an explicit hypothesis.

This is staged abstract enumeration arithmetic only. The concrete
heap-tree enumeration, lift invariance, and the mu bounds are not
established here, and neither open step is discharged.
-/

namespace CollatzConjecture.HeapLeavesMod2048Core

theorem full_classes_density :
    90 * ((1 : ℚ) / 1024) = 90 / 1024 := by
  norm_num

theorem full_add_split (split : ℚ)
    (hsplit : split = 14492557 / 268435456) :
    (90 : ℚ) / 1024 + split = 38085517 / 268435456 := by
  rw [hsplit]
  norm_num

theorem forced_density_lb (split : ℚ)
    (hsplit : split = 14492557 / 268435456) :
    (38085517 : ℚ) / 268435456 ≤ 90 / 1024 + split := by
  rw [full_add_split split hsplit]

theorem split_positive :
    (0 : ℚ) < 14492557 / 268435456 := by
  norm_num

theorem forced_gt_full :
    (90 : ℚ) / 1024 < 38085517 / 268435456 := by
  norm_num

end CollatzConjecture.HeapLeavesMod2048Core
