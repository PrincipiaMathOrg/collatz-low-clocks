import Mathlib

namespace CollatzConjecture.Ray40CoverDepthObstruction

/-- Compression-depth obstruction, abstract core of the ray-40
1841 cover audit: if no helper matches at depth `≤ 6` (audit
input, explicit hypothesis), then any matching helper has
depth `≥ 7`.  The audit itself is not reproved here. -/
theorem match_depth_ge_seven
    (Match : ℕ → Prop)
    (hno : ∀ d : ℕ, d ≤ 6 → ¬ Match d)
    {d : ℕ} (h : Match d) :
    7 ≤ d := by
  by_contra hd
  push_neg at hd
  exact hno d (by omega) h

/-- Depth range from the audit: matching helpers occur only at
depths 7-38 (explicit hypothesis), so a uniform-depth cover
must allow depth up to 38; no uniform depth `≤ 37` covers a
depth-38 leaf, and the depth window has width 32. -/
theorem depth_window_width : 38 - 7 + 1 = 32 := by norm_num

/-- Coverage complements from the audit percentages, exact
rationals: depth-12 coverage 409/1000 leaves 591/1000 uncovered,
depth-16 coverage 774/1000 leaves 226/1000, depth-20 coverage
961/1000 leaves 39/1000.  Hence even depth 20 does not cover
the whole family (conditional on the audit percentages). -/
theorem coverage_complements :
    1 - (409 : ℚ) / 1000 = 591 / 1000 ∧
    1 - (774 : ℚ) / 1000 = 226 / 1000 ∧
    1 - (961 : ℚ) / 1000 = 39 / 1000 := by
  norm_num

theorem depth20_not_full : (961 : ℚ) / 1000 < 1 := by norm_num

/-- Mean depth 1359/100 lies strictly between 13 and 14, so no
single integer depth equals the mean; a uniform-depth scheme
at depth 13 is below the mean depth of the audit cover. -/
theorem mean_depth_between :
    13 < (1359 : ℚ) / 100 ∧ (1359 : ℚ) / 100 < 14 := by
  norm_num

/-- Helper/leaf counts from the audit: 435078 leaves over 1560
helpers is more than 278 leaves per helper on average
(1560 * 278 = 433680 < 435078), so the cover does not compress
to at most 278 leaves per helper. -/
theorem leaves_per_helper_gt :
    1560 * 278 < 435078 := by norm_num

/-- Empty intersection form: if the low and high helper sets are
disjoint (audit `L ∩ H = ∅`, explicit hypothesis), no helper is
in both, so a cover cannot reuse a low helper as a high helper. -/
theorem no_helper_both
    (L H : ℕ → Prop)
    (hdisj : ∀ x : ℕ, ¬ (L x ∧ H x))
    {x : ℕ} (hL : L x) :
    ¬ H x :=
  fun hH => hdisj x ⟨hL, hH⟩

end CollatzConjecture.Ray40CoverDepthObstruction
