import Mathlib

/-!
# Heap top-merge leaves mod 4096, abstract core

Abstract exact-rational core for the heap-tree top-merge leaves at
modulus 4096: 194 full-proved classes (180 lifts of the 90 full
mod-2048 classes plus 14 new classes 224, 764, 1144, 1340, 1928,
2008, 2392, 2396, 2806, 3364, 3436, 3712, 3920, 3980) contribute
`194/2048 = 97/1024` of even `d`, and the remaining split classes
contribute `13431845/268435456` as an explicit hypothesis, for a
forced density of `38859813/268435456` of even `d`.

This is staged abstract enumeration arithmetic only. The concrete
heap-tree enumeration, lift invariance, and the mu bounds are not
established here, and neither open step is discharged.
-/

namespace CollatzConjecture.HeapLeavesMod4096Core

theorem full_classes_density :
    194 * ((1 : ℚ) / 2048) = 97 / 1024 := by
  norm_num

theorem lift_count : 180 + 14 = 194 := by
  norm_num

theorem full_add_split (split : ℚ)
    (hsplit : split = 13431845 / 268435456) :
    (97 : ℚ) / 1024 + split = 38859813 / 268435456 := by
  rw [hsplit]
  norm_num

theorem forced_density_lb (split : ℚ)
    (hsplit : split = 13431845 / 268435456) :
    (38859813 : ℚ) / 268435456 ≤ 97 / 1024 + split := by
  rw [full_add_split split hsplit]

theorem forced_gt_mod2048 :
    (38085517 : ℚ) / 268435456 < 38859813 / 268435456 := by
  norm_num

end CollatzConjecture.HeapLeavesMod4096Core
