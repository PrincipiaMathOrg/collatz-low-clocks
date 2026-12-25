import Mathlib

/- Word-pair profile packaging (lean-ccb391e4363a stage 4).
Abstract exact arithmetic only, self-contained: combines the stage-1
profile identity shape, stage-2 consumer inequality and stage-3
positivity threshold as one implication. Hypotheses (explicit):
Cb - Ca = 3^oa * (3^d - 1), ob = oa + d, the two profile bounds
Ca / 3^oa <= 2^(L-oa) * (1 - (2/3)^oa) and
2 * (1 - (2/3)^ob) <= Cb / 3^ob, and 2 <= oa + d.
Conclusion: 0 < 2^(L-oa) * (1 - (2/3)^oa) - 1 and moreover
3^d * (1 - 2 * (2/3)^(oa+d)) <= 2^(L-oa) * (1 - (2/3)^oa) - 1.
NOT established: word/C definitions, derivation of the profile
bounds or of Cb - Ca, truncation, suffix v3, clock, mu/Gamma. -/

namespace WordPairStage4

theorem profile_packaging {Ca Cb : ℝ} {L oa d ob : ℕ}
    (hob : ob = oa + d)
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (hCa : Ca / 3 ^ oa ≤ 2 ^ (L - oa) * (1 - (2 / 3 : ℝ) ^ oa))
    (hCb : 2 * (1 - (2 / 3 : ℝ) ^ ob) ≤ Cb / 3 ^ ob)
    (hn : 2 ≤ oa + d) :
    3 ^ d * (1 - 2 * (2 / 3 : ℝ) ^ (oa + d))
        ≤ 2 ^ (L - oa) * (1 - (2 / 3 : ℝ) ^ oa) - 1
      ∧ 0 < 2 ^ (L - oa) * (1 - (2 / 3 : ℝ) ^ oa) - 1 := by
  subst hob
  have h3oa : (3 : ℝ) ^ oa ≠ 0 := pow_ne_zero oa (by norm_num)
  have h3dne : (3 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have hid : Ca / 3 ^ oa - 1 = 3 ^ d * (Cb / 3 ^ (oa + d) - 1) := by
    rw [pow_add]
    field_simp [h3oa, h3dne]
    linear_combination -hdiff
  have h3d : (0 : ℝ) ≤ 3 ^ d := by positivity
  have hstep : 3 ^ d * (1 - 2 * (2 / 3 : ℝ) ^ (oa + d))
      ≤ 3 ^ d * (Cb / 3 ^ (oa + d) - 1) := by
    apply mul_le_mul_of_nonneg_left _ h3d
    linarith
  have hle : (2 / 3 : ℝ) ^ (oa + d) ≤ (2 / 3 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hpos : 0 < 1 - 2 * (2 / 3 : ℝ) ^ (oa + d) := by
    norm_num at hle ⊢
    linarith
  have h3dpos : (0 : ℝ) < 3 ^ d := by positivity
  have hmul := mul_pos h3dpos hpos
  constructor <;> linarith

end WordPairStage4
