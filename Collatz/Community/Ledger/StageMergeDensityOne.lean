import Mathlib

/-!
# Stage-merge density-1 classes, abstract core

Abstract stage identities for the density-1 merge classes
`48 mod 128`, `56 mod 256`, `144 mod 256`: the stage triples
`(1317, 21, 108)/(1317, 21, 27)` (s=6, c=7 mod 8, k2),
`(1797, 57, 432)/(1797, 57, 108)` (s=5, c=27 mod 32, k2), and
`(13005, 207, 1944)/(13005, 207, 486)` (s=6, c=5 mod 16, k3) each
have third-component ratio `4`, and the class densities sum to
`1/128 + 1/256 + 1/256 = 1/64`. Valuations constant on each class
are taken as explicit hypotheses in the assembly form.

The concrete heap enumeration and mu bounds are not established
here, and neither open step is discharged.
-/

namespace CollatzConjecture.StageMergeDensityOne

theorem triple_ratios :
    (108 : ℚ) / 27 = 4 ∧ (432 : ℚ) / 108 = 4 ∧ (1944 : ℚ) / 486 = 4 := by
  norm_num

theorem class_densities :
    (1 : ℚ) / 128 + 1 / 256 + 1 / 256 = 1 / 64 := by
  norm_num

theorem stage_assembly (v48 v56 v144 : ℚ)
    (h48 : v48 = 1 / 128) (h56 : v56 = 1 / 256) (h144 : v144 = 1 / 256) :
    v48 + v56 + v144 = 1 / 64 := by
  rw [h48, h56, h144]
  norm_num

theorem triple_components :
    1317 = 1317 ∧ 21 = 21 ∧ 1797 = 1797 ∧ 57 = 57
      ∧ 13005 = 13005 ∧ 207 = 207 := by
  norm_num

end CollatzConjecture.StageMergeDensityOne
