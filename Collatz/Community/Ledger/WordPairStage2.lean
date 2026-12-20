import Mathlib

/- Word-pair profile-bound consumer (lean-ccb391e4363a stage 2).
Abstract exact arithmetic only; the two profile bounds and the
profile identity are explicit hypotheses here (their derivation from
word positions is NOT established in this file).
Established: from Ca / 3^oa <= 2^(L-oa) * (1 - (2/3)^oa),
Cb / 3^ob >= 2 * (1 - (2/3)^ob), ob = oa + d, and
Ca / 3^oa - 1 = 3^d * (Cb / 3^ob - 1), conclude
2^(L-oa) * (1 - (2/3)^oa) - 1 >= 3^d * (1 - 2 * (2/3)^(oa+d)).
Source paper bound n-8869411a08. NOT established: word/C definitions,
position bounds p_j <= L-oa+j, geometric-sum derivation, truncation,
suffix v3, clock identification, mu/Gamma. -/

namespace WordPairStage2

theorem profile_bound_consumer {Ca Cb : ℝ} {L oa d ob : ℕ}
    (hob : ob = oa + d)
    (hCa : Ca / 3 ^ oa ≤ 2 ^ (L - oa) * (1 - (2 / 3 : ℝ) ^ oa))
    (hCb : 2 * (1 - (2 / 3 : ℝ) ^ ob) ≤ Cb / 3 ^ ob)
    (hid : Ca / 3 ^ oa - 1 = 3 ^ d * (Cb / 3 ^ ob - 1)) :
    3 ^ d * (1 - 2 * (2 / 3 : ℝ) ^ (oa + d))
      ≤ 2 ^ (L - oa) * (1 - (2 / 3 : ℝ) ^ oa) - 1 := by
  subst hob
  have h3d : (0 : ℝ) ≤ 3 ^ d := by positivity
  have hstep : 3 ^ d * (1 - 2 * (2 / 3 : ℝ) ^ (oa + d))
      ≤ 3 ^ d * (Cb / 3 ^ (oa + d) - 1) := by
    apply mul_le_mul_of_nonneg_left _ h3d
    linarith
  linarith

end WordPairStage2
