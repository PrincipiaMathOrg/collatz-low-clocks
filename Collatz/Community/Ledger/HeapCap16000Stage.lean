import Mathlib

/-!
# Heap cap-16000 enumeration, next stage core

Abstract exact-rational stage core following the `r < 2048` half
(full96): the half-sum decomposes as
`4912603/67108864 = 96/2048 + 1766875/67108864`, with the partial
residue densities `dens772 = 0` and `dens1796 = 77/4096` taken as
explicit subclass-density hypotheses. The other-half (`r ≥ 2048`)
contribution is likewise an explicit hypothesis, and the combined
forced density is computed from it.

This is staged abstract enumeration arithmetic only, not duplicating
the full96 or mod-2048 cores. Gamma, the concrete heap enumeration,
lift invariance, and the mu bounds are not established here, and
neither open step is discharged.
-/

namespace CollatzConjecture.HeapCap16000Stage

theorem halfsum_decomp :
    (4912603 : ℚ) / 67108864 = 96 / 2048 + 1766875 / 67108864 := by
  norm_num

theorem partial_residues (dens772 dens1796 : ℚ)
    (h772 : dens772 = 0) (h1796 : dens1796 = 77 / 4096) :
    dens772 + dens1796 = 77 / 4096 := by
  rw [h772, h1796]
  norm_num

theorem combined_forced (otherHalf : ℚ) :
    (4912603 : ℚ) / 67108864 + otherHalf
      = 96 / 2048 + 1766875 / 67108864 + otherHalf := by
  rw [halfsum_decomp]

theorem halfsum_gt_full96 :
    (96 : ℚ) / 2048 < 4912603 / 67108864 := by
  norm_num

end CollatzConjecture.HeapCap16000Stage
