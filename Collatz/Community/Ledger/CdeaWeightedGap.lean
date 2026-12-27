import Mathlib.Tactic

namespace CollatzConjecture.CdeaWeightedGap

/- CDEA delta=0,1 stage: weighted identity consequence + exact gap
interval ordering. DA/DD/DM identification with Q(B) beta orders
and the finite-box checks are explicit hypotheses / not claimed. -/

/-- Weighted identity consequence: if
`X*DA/(1-X) + DD/(1-Y) = (c+2)*(1-X*U*V*Y)` with `X,Y ∈ (0,1)`,
`c+2 > 0` and `X*U*V*Y ≤ 1`, then `max DA DD ≥ 0`: CDEA cannot
strictly beat both partners in this regime. -/
theorem weighted_max_nonneg {X Y U V c DA DD : ℚ}
    (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (hc : 0 < c + 2) (hprod : X * U * V * Y ≤ 1)
    (hid : X * DA / (1 - X) + DD / (1 - Y) = (c + 2) * (1 - X * U * V * Y)) :
    0 ≤ max DA DD := by
  by_contra h
  push_neg at h
  have hDA : DA < 0 := lt_of_le_of_lt (le_max_left DA DD) h
  have hDD : DD < 0 := lt_of_le_of_lt (le_max_right DA DD) h
  have h1 : X * DA / (1 - X) < 0 := by
    apply div_neg_of_neg_of_pos _ (by linarith)
    exact mul_neg_of_pos_of_neg hX0 hDA
  have h2 : DD / (1 - Y) < 0 :=
    div_neg_of_neg_of_pos hDD (by linarith)
  have h3 : (0 : ℚ) ≤ (c + 2) * (1 - X * U * V * Y) :=
    mul_nonneg (le_of_lt hc) (by linarith)
  linarith

/-- Contrapositive form: a strict CDEA win over both partners
forces `X*U*V*Y > 1`. -/
theorem strict_win_forces_prod_gt_one {X Y U V c DA DD : ℚ}
    (hX0 : 0 < X) (hX1 : X < 1) (hY0 : 0 < Y) (hY1 : Y < 1)
    (hc : 0 < c + 2)
    (hid : X * DA / (1 - X) + DD / (1 - Y) = (c + 2) * (1 - X * U * V * Y))
    (hDA : DA < 0) (hDD : DD < 0) :
    1 < X * U * V * Y := by
  by_contra h
  push_neg at h
  have := weighted_max_nonneg hX0 hX1 hY0 hY1 hc h hid
  have hmax : max DA DD < 0 := by
    rcases le_total DA DD with h | h
    · rw [max_eq_right h]; exact hDD
    · rw [max_eq_left h]; exact hDA
  linarith

/-- Exact delta=0 component ordering: the three winning intervals
are disjoint and ordered, with positive gaps. -/
theorem delta0_intervals_ordered :
    (0 : ℚ) < 128 / 945 ∧ (128 : ℚ) / 945 < 2592 / 17875 ∧
    (2592 : ℚ) / 17875 < 18754 / 91503 ∧
    (18754 : ℚ) / 91503 < 432 / 1843 ∧ (432 : ℚ) / 1843 < 32 / 117 ∧
    (32 : ℚ) / 117 < 2 := by
  norm_num

/-- Exact delta=1 component ordering: the four winning intervals
are disjoint and ordered, with positive gaps. -/
theorem delta1_intervals_ordered :
    (0 : ℚ) < 9728 / 170235 ∧ (9728 : ℚ) / 170235 < 10368 / 169915 ∧
    (10368 : ℚ) / 169915 < 4864 / 55593 ∧
    (4864 : ℚ) / 55593 < 1728 / 18307 ∧
    (1728 : ℚ) / 18307 < 128 / 1197 ∧
    (128 : ℚ) / 1197 < 288 / 1915 ∧
    (288 : ℚ) / 1915 < 4886 / 30501 ∧ (4886 : ℚ) / 30501 < 2 := by
  norm_num

/-- DM tail packaging: a tail ratio bounded by `4/3` against a
positive scale gives the stated absolute bound. -/
theorem dm_tail_bound {DM scale : ℚ} (hs : 0 < scale)
    (h : DM / scale ≤ 4 / 3) : DM ≤ 4 / 3 * scale := by
  rw [div_le_iff₀ hs] at h
  linarith [h]

/-- Affine endpoint principle: a single affine diff nonnegative
at both endpoints of an interval is nonnegative throughout
(convex combination), which is what each finite-box endpoint
check uses once the attaining diff is identified. -/
theorem affine_nonneg_on_interval {a b lo hi c : ℚ}
    (hlo : lo ≤ c) (hhi : c ≤ hi)
    (h1 : 0 ≤ a * lo + b) (h2 : 0 ≤ a * hi + b) :
    0 ≤ a * c + b := by
  rcases le_total 0 a with ha | ha
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hlo)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg ha
      (sub_nonneg.mpr hhi)]

end CollatzConjecture.CdeaWeightedGap
