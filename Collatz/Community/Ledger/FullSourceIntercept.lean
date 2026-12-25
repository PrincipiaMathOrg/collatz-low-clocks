import Mathlib

/-!
# Exact full source intercept identity

For naturals `h d m s w beta n` with `27*n+35 = 2^(h+6)*w`,
`3^(h+2+d) < 2^(m+s)` and `w*(2^(m+s)-3^(h+2+d)) = 2^s+beta`, the
full source-word intercept satisfies
`35*3^(h+2+d) + 2^(h+6)*beta + n*3^(h+5+d) = 2^(h+6+s)*(2^m*w-1)`.
This feeds the noDivergentOrbit chain through StepOnS; it does not
itself prove StepOnS, and neither open step is discharged.
-/

namespace CollatzConjecture.FullSourceIntercept

theorem full_source_intercept {h d m s w beta n : ℕ}
    (h1 : 27 * n + 35 = 2 ^ (h + 6) * w)
    (hlt : 3 ^ (h + 2 + d) < 2 ^ (m + s))
    (h3 : w * (2 ^ (m + s) - 3 ^ (h + 2 + d)) = 2 ^ s + beta) :
    35 * 3 ^ (h + 2 + d) + 2 ^ (h + 6) * beta + n * 3 ^ (h + 5 + d)
      = 2 ^ (h + 6 + s) * (2 ^ m * w - 1) := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at h1
    · exact hpos
  have hDE : 1 ≤ 2 ^ m * w :=
    Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero m (by norm_num)) hw.ne')
  apply Nat.cast_injective (R := ℤ)
  zify [hlt.le, hDE] at h1 h3 ⊢
  have s1 : (3 : ℤ) ^ (h + 5 + d) = 27 * (3 : ℤ) ^ (h + 2 + d) := by
    rw [show h + 5 + d = (h + 2 + d) + 3 by omega, pow_add]
    norm_num
    ring
  have s2 : (2 : ℤ) ^ (h + 6 + s) = (2 : ℤ) ^ (h + 6) * (2 : ℤ) ^ s := by
    rw [pow_add]
  have s3 : (2 : ℤ) ^ (m + s) = (2 : ℤ) ^ m * (2 : ℤ) ^ s := by
    rw [pow_add]
  rw [s1, s2]
  rw [s3] at h3
  linear_combination -(2 : ℤ) ^ (h + 6) * h3 + (3 : ℤ) ^ (h + 2 + d) * h1

end CollatzConjecture.FullSourceIntercept
