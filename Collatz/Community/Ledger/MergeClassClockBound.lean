import Mathlib

namespace MergeClassClockBound

/-- Abstract merge-class clock lower bound, from the two caller lemmas
`C_b ≥ 2(3^(o_a+d) - 2^(o_a+d))` and `C_a < 2^L (3/2)^o_a` taken as
explicit hypotheses, together with `C_b - C_a = 3^o_a (3^d - 1)`.
No sequence/Step/S-membership identification is claimed. -/
theorem merge_clock_lower
    (d oa L : ℕ) (Ca Cb : ℝ)
    (hL : oa ≤ L)
    (hCb : 2 * ((3 : ℝ) ^ (oa + d) - 2 ^ (oa + d)) ≤ Cb)
    (hCa : Ca < 2 ^ L * (3 / 2) ^ oa)
    (heq : Cb - Ca = 3 ^ oa * (3 ^ d - 1)) :
    3 ^ oa + 3 ^ (oa + d) - 2 ^ (oa + d + 1) ≤ Ca ∧
    Ca < 2 ^ (L - oa) * 3 ^ oa ∧
    1 + (3 : ℝ) ^ d - (2 : ℝ) ^ (d + 1) * (2 / 3) ^ oa < (2 : ℝ) ^ (L - oa) := by
  have h3oa : (0 : ℝ) < 3 ^ oa := by positivity
  have h3d : (3 : ℝ) ^ (oa + d) = 3 ^ oa * 3 ^ d := by rw [pow_add]
  have h2d : (2 : ℝ) ^ (oa + d + 1) = 2 * 2 ^ (oa + d) := by
    rw [pow_succ]; ring
  have hlower : 3 ^ oa + 3 ^ (oa + d) - 2 ^ (oa + d + 1) ≤ Ca := by
    have h := hCb
    rw [h2d]
    linarith [h, heq, h3d]
  have hupper : Ca < 2 ^ (L - oa) * 3 ^ oa := by
    have hL' : L = oa + (L - oa) := by omega
    have h2L : (2 : ℝ) ^ L * (3 / 2) ^ oa = 2 ^ (L - oa) * 3 ^ oa := by
      conv_lhs => rw [hL', pow_add]
      rw [div_pow]
      field_simp
    rw [h2L] at hCa
    exact hCa
  refine ⟨hlower, hupper, ?_⟩
  have hlt : 3 ^ oa + 3 ^ (oa + d) - 2 ^ (oa + d + 1)
      < (2 : ℝ) ^ (L - oa) * 3 ^ oa := lt_of_le_of_lt hlower hupper
  have hdiv := (div_lt_iff₀ h3oa).mpr hlt
  have hform : ((3 : ℝ) ^ oa + 3 ^ (oa + d) - 2 ^ (oa + d + 1)) / (3 : ℝ) ^ oa
      = 1 + (3 : ℝ) ^ d - (2 : ℝ) ^ (d + 1) * (2 / 3) ^ oa := by
    rw [h3d, div_pow]
    have h2 : (2 : ℝ) ^ (oa + d + 1) = 2 ^ (d + 1) * 2 ^ oa := by
      rw [show oa + d + 1 = (d + 1) + oa by omega, pow_add]
    rw [h2]
    field_simp
  exact hform ▸ hdiv

/-- The stated form `2^(L-o_a) > 1 + 3^d - 2*3^d*(2/3)^(d+1)`,
valid for `o_a ≥ 1` (the `o_a = 0` case is the separate pruning part):
then `(2/3)^o_a ≤ 2/3`, so the exact subtracted term
`2^(d+1) (2/3)^o_a` is at most `2*3^d*(2/3)^(d+1) = 2^(d+2)/3`. -/
theorem merge_clock_stated
    (d oa L : ℕ) (Ca Cb : ℝ)
    (hoa : 1 ≤ oa) (hL : oa ≤ L)
    (hCb : 2 * ((3 : ℝ) ^ (oa + d) - 2 ^ (oa + d)) ≤ Cb)
    (hCa : Ca < 2 ^ L * (3 / 2) ^ oa)
    (heq : Cb - Ca = 3 ^ oa * (3 ^ d - 1)) :
    1 + (3 : ℝ) ^ d - 2 * (3 : ℝ) ^ d * (2 / 3) ^ (d + 1) < (2 : ℝ) ^ (L - oa) := by
  obtain ⟨-, -, h⟩ := merge_clock_lower d oa L Ca Cb hL hCb hCa heq
  have hle : (2 / 3 : ℝ) ^ oa ≤ 2 / 3 := by
    have h1 : (2 / 3 : ℝ) ^ oa ≤ (2 / 3) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hoa
    simpa using h1
  have hterm : (2 : ℝ) ^ (d + 1) * (2 / 3) ^ oa
      ≤ 2 * (3 : ℝ) ^ d * (2 / 3) ^ (d + 1) := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by positivity
    have h2 : (2 : ℝ) ^ (d + 1) * (2 / 3) ^ oa ≤ (2 : ℝ) ^ (d + 1) * (2 / 3) :=
      mul_le_mul_of_nonneg_left hle hpos
    have h3 : (2 : ℝ) ^ (d + 1) * (2 / 3)
        = 2 * (3 : ℝ) ^ d * (2 / 3) ^ (d + 1) := by
      rw [div_pow]
      field_simp
      rw [pow_succ]
      ring
    exact le_trans h2 h3.le
  linarith [h, hterm]

end MergeClassClockBound
