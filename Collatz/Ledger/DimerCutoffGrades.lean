import Collatz.Ledger.PositiveCycleTruncation

/-! The arithmetic constraints on grades across a common height cutoff. -/

namespace CollatzConjecture

/-- The two crossing endpoints lie in a band narrower than the ratio of
the two branch slopes. -/
theorem dimerCutoff_ratio_of_crossingBand {x y lo hi H c : ℝ}
    (hlo : 0 < lo) (horder : lo < hi) (hH : 0 < H) (hc : 0 < c)
    (hx₁ : lo * H + c < x) (hx₂ : x ≤ hi * H + c)
    (hy₁ : lo * H + c < y) (hy₂ : y ≤ hi * H + c) :
    lo / hi < y / x ∧ y / x < hi / lo := by
  have hhi := hlo.trans horder
  have hx : 0 < x := (add_pos (mul_pos hlo hH) hc).trans hx₁
  have hgap : lo * (hi * H + c) < hi * (lo * H + c) := by
    nlinarith only [mul_pos hc (sub_pos.mpr horder)]
  constructor
  · apply (div_lt_div_iff₀ hhi hx).mpr
    calc
      lo * x ≤ lo * (hi * H + c) := mul_le_mul_of_nonneg_left hx₂ hlo.le
      _ < hi * (lo * H + c) := hgap
      _ < y * hi := by simpa only [mul_comm] using mul_lt_mul_of_pos_left hy₁ hhi
  · apply (div_lt_div_iff₀ hx hlo).mpr
    calc
      y * lo ≤ lo * (hi * H + c) := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hy₂ hlo.le
      _ < hi * (lo * H + c) := hgap
      _ < hi * x := mul_lt_mul_of_pos_left hx₁ hhi

/-- A positive real displacement with correction smaller than the nonzero
homogeneous grade gap forces homogeneous expansion. -/
theorem dimerCutoff_positive_grade_of_small_correction {drift correction gap : ℝ}
    (hgap : gap ≤ |drift|) (hc : correction < gap) (hu : 0 < drift + correction) :
    0 < drift := by
  by_contra! h
  rw [abs_of_nonpos h] at hgap
  linarith only [hgap, hc, hu]

/-- A low passage with positive homogeneous drift and span below one grade
unit has its expanding count fixed by rounding up the critical count. -/
theorem dimerCutoff_low_count_eq_ceil {critical unit correction : ℝ} {v : ℤ}
    (hu : 0 < unit) (hc : 0 ≤ correction) (hpos : 0 < unit * ((v : ℝ) - critical))
    (hcap : unit * ((v : ℝ) - critical) + correction < unit) :
    v = ⌈critical⌉ := by
  have hlow : critical < (v : ℝ) := by
    by_contra! h
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr h))
  have hhigh : (v : ℝ) - 1 < critical := by
    by_contra! h
    have hgap : 1 ≤ (v : ℝ) - critical := by linarith only [h]
    have hm := mul_le_mul_of_nonneg_left hgap hu.le
    linarith only [hm, hc, hcap]
  exact (ceil_of_retainedAffineReturn hlow.le hhigh).symm

/-- The refined residue conditions force the first allowed positive
height drop to be five times the base step. -/
theorem dimerCutoff_minimum_slip {d : ℕ} (hd : 15552 ∣ d)
    (h₃ : (d / 15552) % 3 = 2) (h₄ : (d / 15552) % 4 ≠ 2) : 77760 ≤ d := by
  have hprod := Nat.div_mul_cancel hd
  omega

/-- A lower bound on the drop and the translation gives a rational upper
bound on the homogeneous multiplier using just the low cutoff. -/
theorem dimerCutoff_mul_add_le_of_slip {x y H r lower translation : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hy : y ≤ H) (hd : lower ≤ x - y)
    (htranslation : translation ≤ y - r * x) :
    r * (H + lower) ≤ H - translation := by
  have hdrop := mul_le_mul_of_nonneg_left hd hr
  have hcap := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hr')
  linarith only [hdrop, hcap, htranslation]

#print axioms dimerCutoff_ratio_of_crossingBand
#print axioms dimerCutoff_positive_grade_of_small_correction
#print axioms dimerCutoff_low_count_eq_ceil
#print axioms dimerCutoff_minimum_slip
#print axioms dimerCutoff_mul_add_le_of_slip

end CollatzConjecture
