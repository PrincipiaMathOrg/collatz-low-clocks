import Mathlib.Tactic

-- Q(B) scaled-measure CDF/density/quantile abstract algebra core.
-- M(theta) 6-piece formula and log-uniform theta law are explicit
-- hypotheses at the consumer interface; not established here.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.QBScaledQuantileCore

/-- Quantile closed form for a branch with parameters `k, a, b`. -/
noncomputable def quantile (k a b r : ℝ) : ℝ := (b * r + a * k) / (k + r)

/-- Branch ratio `R(y) = k * (y - a) / (b - y)`. -/
noncomputable def ratio (k a b y : ℝ) : ℝ := k * (y - a) / (b - y)

theorem quantile_sub_a {k a b r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    quantile k a b r - a = r * (b - a) / (k + r) := by
  unfold quantile
  field_simp
  ring

theorem b_sub_quantile {k a b r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    b - quantile k a b r = k * (b - a) / (k + r) := by
  unfold quantile
  field_simp
  ring

theorem quantile_mem {k a b r : ℝ} (hk : 0 < k) (hr : 0 < r) (hab : a < b) :
    a < quantile k a b r ∧ quantile k a b r < b := by
  constructor
  · have h : quantile k a b r - a = r * (b - a) / (k + r) := quantile_sub_a hk hr
    have hpos : 0 < r * (b - a) / (k + r) := by positivity
    linarith
  · have h : b - quantile k a b r = k * (b - a) / (k + r) := b_sub_quantile hk hr
    have hpos : 0 < k * (b - a) / (k + r) := by positivity
    linarith

/-- The quantile inverts the branch ratio: `ratio k a b (quantile k a b r) = r`. -/
theorem ratio_quantile {k a b r : ℝ} (hk : 0 < k) (hr : 0 < r) (hab : a < b) :
    ratio k a b (quantile k a b r) = r := by
  unfold ratio
  rw [quantile_sub_a hk hr, b_sub_quantile hk hr]
  field_simp

/-- Conversely, any `y` in `(a, b)` with `ratio k a b y = r` is the quantile. -/
theorem quantile_eq_of_ratio_eq {k a b r y : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hay : a < y) (hyb : y < b) (h : ratio k a b y = r) :
    y = quantile k a b r := by
  unfold ratio quantile at *
  have h1 : k * (y - a) = r * (b - y) := by
    field_simp at h
    linarith [h]
  field_simp
  linarith [h1]

/-- Density log-derivative algebra:
    `(b - a) / ((y - a) * (b - y)) = 1 / (y - a) + 1 / (b - y)`. -/
theorem density_algebra {a b y : ℝ} (hay : a < y) (hyb : y < b) :
    (b - a) / ((y - a) * (b - y)) = 1 / (y - a) + 1 / (b - y) := by
  field_simp
  ring

theorem density_pos {a b y : ℝ} (hay : a < y) (hyb : y < b) :
    0 < 1 / (y - a) + 1 / (b - y) := by positivity

/-- CDF interface: if `F y = Real.log (ratio k a b y) / Real.log (3/2)`
    and `ratio k a b y = (3/2)^p`, then `F y = p` (for `p` real, via
    `Real.log_rpow` form stated as hypothesis-free algebra below). -/
theorem cdf_of_ratio_eq {k a b y p : ℝ} (hk : 0 < k) (hay : a < y) (hyb : y < b)
    (h : ratio k a b y = (3 / 2 : ℝ) ^ p) :
    Real.log (ratio k a b y) = p * Real.log (3 / 2) := by
  rw [h, Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 2)]

/-- Breakpoints are strictly increasing. -/
theorem breakpoints_order :
    (245 : ℝ) / 1296 < 263 / 1368 ∧ (263 : ℝ) / 1368 < 81 / 416 ∧
    (81 : ℝ) / 416 < 1907 / 9280 ∧ (1907 : ℝ) / 9280 < 7229 / 34992 := by
  norm_num

/-- Branch parameters `(k, a, b)` all satisfy `0 < k` and `a < b`. -/
theorem branch_params :
    (0 : ℝ) < 79 / 83 ∧ (1 : ℝ) / 8 < 1 / 4 ∧
    (0 : ℝ) < 250 / 83 ∧ (1 : ℝ) / 8 < 3 / 8 ∧
    (0 : ℝ) < 1010 / 249 ∧ (1 : ℝ) / 8 < 7 / 16 ∧
    (0 : ℝ) < 3030 / 167 ∧ (3 : ℝ) / 16 < 7 / 16 := by
  norm_num

/-- Each branch quantile at `r > 0` lies in its `(a, b)` window. -/
theorem branch_quantiles_mem {r : ℝ} (hr : 0 < r) :
    (1 : ℝ) / 8 < quantile (79 / 83) (1 / 8) (1 / 4) r ∧
    quantile (79 / 83) (1 / 8) (1 / 4) r < 1 / 4 ∧
    (1 : ℝ) / 8 < quantile (250 / 83) (1 / 8) (3 / 8) r ∧
    quantile (250 / 83) (1 / 8) (3 / 8) r < 3 / 8 ∧
    (1 : ℝ) / 8 < quantile (1010 / 249) (1 / 8) (7 / 16) r ∧
    quantile (1010 / 249) (1 / 8) (7 / 16) r < 7 / 16 ∧
    (3 : ℝ) / 16 < quantile (3030 / 167) (3 / 16) (7 / 16) r ∧
    quantile (3030 / 167) (3 / 16) (7 / 16) r < 7 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact (quantile_mem (by norm_num) hr (by norm_num)).1
      | exact (quantile_mem (by norm_num) hr (by norm_num)).2

end CollatzConjecture.QBScaledQuantileCore
