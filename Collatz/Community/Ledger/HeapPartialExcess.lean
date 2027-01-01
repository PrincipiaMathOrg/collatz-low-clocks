import Mathlib

/-!
# Heap cap-16000 partial-excess decomposition

Abstract exact-rational decomposition of the heap cap-16000 partial
excess: `1766875/67108864 + 7332803/268435456
= 14400303/268435456`; the residue contributions
`dens772 + dens1796 + dens2820 + dens3844
= 0 + 77/8388608 + 7/2097152 + 407/8388608 = 1/16384` as explicit
hypotheses; and the total forced density
`97/1024 + 14400303/268435456 = 39828271/268435456`, with the
assembly lower bound stated under explicit hypotheses.

Concrete heap enumeration and Gamma are not established here, and
neither open step is discharged.
-/

namespace CollatzConjecture.HeapPartialExcess

theorem partial_excess :
    (1766875 : ℚ) / 67108864 + 7332803 / 268435456
      = 14400303 / 268435456 := by
  norm_num

theorem residue_contributions (d772 d1796 d2820 d3844 : ℚ)
    (h772 : d772 = 0) (h1796 : d1796 = 77 / 8388608)
    (h2820 : d2820 = 7 / 2097152) (h3844 : d3844 = 407 / 8388608) :
    d772 + d1796 + d2820 + d3844 = 1 / 16384 := by
  rw [h772, h1796, h2820, h3844]
  norm_num

theorem total_forced :
    (97 : ℚ) / 1024 + 14400303 / 268435456
      = 39828271 / 268435456 := by
  norm_num

theorem assembly_lb (full excess : ℚ)
    (hfull : full = 97 / 1024)
    (hexcess : excess = 14400303 / 268435456) :
    (39828271 : ℚ) / 268435456 ≤ full + excess := by
  rw [hfull, hexcess, total_forced]

end CollatzConjecture.HeapPartialExcess
