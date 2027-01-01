import Mathlib

/- Five-per-grade amortized descent and 36d two-arm bound:
arithmetic core. Staged slice of lean-79c60a27f99a. The concrete
constructive merge on signed-offset states, weighted fifth-power
charge, exact nu_2 sum, cancellation on actual constant pairs,
and compulsory extra upper clocks are NOT established here. This
file proves the exact arithmetic layer stated in the part:
total depth 6d + 5*42156 + 11 = 6d + 210791; payment deadline
K + 2342 + 36d dominates 6d + 210791 exactly when
K + 30d >= 208449; the compulsory floor((d-326)/2) clock count
bounds; and the abstract merge-cost bound form
5g + (5/2) * logTerm + 3 with a nonnegative log term.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.FivePerGradeCore

/-- Exact total-depth constant: 5 * 42156 + 11 = 210791. -/
theorem depth_constant : 5 * 42156 + 11 = 210791 := by norm_num

/-- Total depth bound in closed form. -/
theorem total_depth_eq (d : ℕ) : 6 * d + 5 * 42156 + 11 = 6 * d + 210791 := by
  omega

/-- The payment deadline K + 2342 + 36d covers the total depth
6d + 210791 exactly under the stated size condition. -/
theorem pay_covers_depth {K d : ℕ} (h : 208449 ≤ K + 30 * d) :
    6 * d + 210791 ≤ K + 2342 + 36 * d := by omega

/-- Compulsory extra upper clocks: floor((d-326)/2) is at most
d/2 and, for d >= 328, at least (d-328)/2 in doubled form. -/
theorem extra_clocks_bounds (d : ℕ) :
    2 * ((d - 326) / 2) ≤ d ∧ (d - 326) / 2 ≤ d / 2 := by
  constructor <;> omega

/-- For d >= 326 the doubled extra-clock count is within 1 of
d - 326 (floor division exactness). -/
theorem extra_clocks_exact {d : ℕ} (hd : 326 ≤ d) :
    d - 326 ≤ 2 * ((d - 326) / 2) + 1 := by omega

/-- Abstract merge-cost bound form: five letters per grade plus
the (5/2) log term plus 3, monotone in the grade. -/
theorem merge_cost_mono {g₁ g₂ : ℕ} {logTerm : ℝ} (h : g₁ ≤ g₂) :
    5 * (g₁ : ℝ) + (5 / 2) * logTerm + 3 ≤
      5 * (g₂ : ℝ) + (5 / 2) * logTerm + 3 := by
  have : (g₁ : ℝ) ≤ g₂ := by exact_mod_cast h
  linarith

/-- The log term in the merge bound is nonnegative when its
argument is at least 1 (here max(3, .) >= 3 > 1). -/
theorem log_term_nonneg {x : ℝ} (hx : 3 ≤ x) : 0 ≤ Real.log x / Real.log 2 := by
  apply div_nonneg
  · exact Real.log_nonneg (by linarith)
  · exact le_of_lt (Real.log_pos (by norm_num))

/-- Abstract descent chain: a constructive merge within the cost
bound plus the depth and payment bounds gives payment by the
deadline. Concrete instantiation is the remaining work. -/
theorem pay_of_bounds {K d depth : ℕ}
    (hdepth : depth ≤ 6 * d + 210791) (hsize : 208449 ≤ K + 30 * d) :
    depth ≤ K + 2342 + 36 * d :=
  le_trans hdepth (pay_covers_depth hsize)

end CollatzConjecture.FivePerGradeCore
