import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage89

/-! Stage 90 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): scaled threshold bounds.  With zstar in (2,3]
and W = zstar * 2^(D+2), thr_D is the min of the two stage-65
terms.  Here the scaled threshold 2^D * thr_D is shown to lie
in (5/24, 9/32 + 2^(-D)) for every D >= 3 and zstar in (2,3],
the explicit finite-D window around the liminf 5/24 and
limsup 9/32 values.  The limsup/liminf themselves (which need
zstar approaching the endpoints along a subsequence) are NOT
established here. -/

namespace CollatzConjecture.ThrDExtremalityStage90

/-- Scaled threshold bounds: for D >= 3 and z in (2,3],
5/24 < 2^D * thr < 9/32 + 1/2^D, where thr is the min of
(2z+1/2)/(2W-z-9/4) and (5/2)/(W-9/4) with W = z*2^(D+2). -/
theorem scaled_thr_bounds (D : ℕ) (hD : 3 ≤ D) (z : ℝ)
    (hz2 : 2 < z) (hz3 : z ≤ 3) :
    5 / 24 < 2 ^ D * min ((2 * z + 1 / 2)
        / (2 * (z * 2 ^ (D + 2)) - z - 9 / 4))
      ((5 / 2) / ((z * 2 ^ (D + 2)) - 9 / 4))
    ∧ 2 ^ D * min ((2 * z + 1 / 2)
        / (2 * (z * 2 ^ (D + 2)) - z - 9 / 4))
      ((5 / 2) / ((z * 2 ^ (D + 2)) - 9 / 4))
      < 9 / 32 + 1 / 2 ^ D := by
  set P : ℝ := 2 ^ D with hPdef
  have hP8 : (8 : ℝ) ≤ P := by
    rw [hPdef]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ D := by
        apply pow_le_pow_right₀ (by norm_num) hD
  have hPpos : (0 : ℝ) < P := by linarith
  have hpow : (2 : ℝ) ^ (D + 2) = 4 * P := by
    rw [pow_add, hPdef]; norm_num; ring
  rw [hpow]
  have hden1 : (0 : ℝ) < 2 * (z * (4 * P)) - z - 9 / 4 := by
    nlinarith [mul_pos (sub_pos.mpr hz2) hPpos, hP8, hz2]
  have hden2 : (0 : ℝ) < z * (4 * P) - 9 / 4 := by
    nlinarith [mul_pos (sub_pos.mpr hz2) hPpos, hP8, hz2]
  have h1 : 5 / 24 < P * ((2 * z + 1 / 2)
      / (2 * (z * (4 * P)) - z - 9 / 4)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hden1]
    nlinarith [mul_pos (sub_pos.mpr hz2) hPpos, hP8, hz2, hz3,
      mul_le_mul_of_nonneg_left hz3 hPpos.le]
  have h2 : 5 / 24 < P * ((5 / 2) / (z * (4 * P) - 9 / 4)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hden2]
    nlinarith [mul_pos (sub_pos.mpr hz2) hPpos, hP8, hz2, hz3,
      mul_le_mul_of_nonneg_left hz3 hPpos.le]
  have hup : P * ((2 * z + 1 / 2)
      / (2 * (z * (4 * P)) - z - 9 / 4)) < 9 / 32 + 1 / P := by
    rw [← mul_div_assoc, div_lt_iff₀ hden1]
    have hPinv : (0 : ℝ) < 1 / P := by positivity
    have hmul : (1 / P) * (2 * (z * (4 * P)) - z - 9 / 4)
        = 8 * z - (z + 9 / 4) / P := by
      field_simp; ring
    have hfrac : (z + 9 / 4) / P < 1 := by
      rw [div_lt_one hPpos]; linarith
    nlinarith [mul_pos (sub_pos.mpr hz2) hPpos, hP8, hz2, hz3,
      hmul, hfrac, hPinv,
      mul_le_mul_of_nonneg_left hz3 hPpos.le]
  constructor
  · rcases le_total ((2 * z + 1 / 2) / (2 * (z * (4 * P)) - z - 9 / 4))
        ((5 / 2) / (z * (4 * P) - 9 / 4)) with hle | hle
    · rw [min_eq_left hle]; exact h1
    · rw [min_eq_right hle]; exact h2
  · have hle : P * min ((2 * z + 1 / 2) / (2 * (z * (4 * P)) - z - 9 / 4))
        ((5 / 2) / (z * (4 * P) - 9 / 4))
        ≤ P * ((2 * z + 1 / 2) / (2 * (z * (4 * P)) - z - 9 / 4)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hPpos.le
    exact lt_of_le_of_lt hle hup

#print axioms scaled_thr_bounds
end CollatzConjecture.ThrDExtremalityStage90
