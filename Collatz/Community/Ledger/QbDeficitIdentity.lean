import Mathlib

/- Q(B) deficit identity (lean-caf23168b5eb, thinking-k
n-ae786d53cd/n-f0213b782d). CORRECTION (coordinator n-efb43ed576,
thinking-k n-632cae886c): item (3) A1 formula as originally stated
is FALSE; corrected e(A1)-C_r = -(c+2)2^(r-1) + (c+2)2^(L-1)/3^k,
clearing iff 2^(L-r) >= 3^k. Only the corrected form is formalized
here; the stated form is shown strictly larger. Abstract exact
arithmetic only: the A_x closed form and candidate sum form enter
as explicit hypotheses, sequence/reachability identification and
Q(B)/ChartAsk conclusions are NOT established. -/

namespace QbDeficitIdentity

/-- Deficit d = 2c(3/2)^j - c - B at a step with j ones so far. -/
noncomputable def dval (c B : ℝ) (j : ℕ) : ℝ := 2 * c * (3 / 2) ^ j - c - B

theorem d_G1 (c B : ℝ) (j : ℕ) :
    dval c ((3 * B + c) / 2) (j + 1) = 3 * dval c B j / 2 := by
  unfold dval
  rw [pow_succ]
  ring

theorem d_G0 (c B : ℝ) (j : ℕ) :
    dval c ((B + c) / 2) j
      = dval c B j / 2 + c * ((3 / 2) ^ j - 1) := by
  unfold dval
  ring

theorem d_B1 (c B : ℝ) (j : ℕ) :
    dval c ((3 * B - 2) / 2) (j + 1)
      = 3 * dval c B j / 2 + (c + 2) / 2 := by
  unfold dval
  rw [pow_succ]
  ring

theorem d_B0 (c B : ℝ) (j : ℕ) :
    dval c ((B - 2) / 2) j
      = dval c B j / 2 + c * ((3 / 2) ^ j - 1) + (c + 2) / 2 := by
  unfold dval
  ring

/-- Item (2): crit identity with f(k) = 2c/2^k - (c+b)/3^k and
e = d_L / (3^k/2^L). -/
theorem crit_identity (c b BL : ℝ) (k L : ℕ) :
    (b - BL) / (3 ^ k / 2 ^ L)
      = -2 ^ L * (2 * c / 2 ^ k - (c + b) / 3 ^ k)
        + dval c BL k / (3 ^ k / 2 ^ L) := by
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h3k : (3 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2L : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  unfold dval
  rw [div_pow]
  field_simp
  ring

/-- Candidate closed form from its geometric sum form. -/
theorem candidate_e (c : ℝ) (r : ℕ) :
    c + (c + 2) * ∑ i ∈ Finset.range r, (2 : ℝ) ^ i
      = c + (c + 2) * (2 ^ r - 1) := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  ring

/-- Corrected A1 delta, from the general A_x closed form at x = 1
(explicit hypothesis hA, n-632cae886c), with r = r'+1, L = L'+1. -/
theorem a1_delta_corrected (c e : ℝ) (r' L' k : ℕ)
    (hA : e = c + (c + 2) * (2 ^ r' - 1)
      + ((c + 2) / 2) * (2 ^ (L' + 1) / 3 ^ k)) :
    e - (c + (c + 2) * (2 ^ (r' + 1) - 1))
      = -(c + 2) * 2 ^ r' + (c + 2) * 2 ^ L' / 3 ^ k := by
  have h3k : (3 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [hA, pow_succ, pow_succ]
  field_simp
  ring

/-- The originally stated A1 delta is strictly larger than the
corrected one (it double-counts the last term), for c > 0. -/
theorem a1_stated_strictly_larger (c : ℝ) (hc : 0 < c)
    (r' L' k : ℕ) :
    -(c + 2) * 2 ^ r' + (c + 2) * 2 ^ L' / 3 ^ k
      < -(c + 2) * 2 ^ r' + (c + 2) * 2 ^ (L' + 1) / 3 ^ k := by
  have hpos : 0 < (c + 2) * 2 ^ L' / 3 ^ k := by
    positivity
  rw [pow_succ]
  have : (c + 2) * (2 ^ L' * 2) / 3 ^ k
      = 2 * ((c + 2) * 2 ^ L' / 3 ^ k) := by ring
  rw [this]
  linarith

/-- Corrected clearing threshold: C_r <= e(A1) iff
2^(r-1) * 3^k <= 2^(L-1) (r = r'+1, L = L'+1), i.e. 2^(L-r) >= 3^k
when r <= L. -/
theorem a1_clears_iff (c e : ℝ) (hc : 0 < c) (r' L' k : ℕ)
    (hA : e = c + (c + 2) * (2 ^ r' - 1)
      + ((c + 2) / 2) * (2 ^ (L' + 1) / 3 ^ k)) :
    c + (c + 2) * (2 ^ (r' + 1) - 1) ≤ e
      ↔ (2 : ℝ) ^ r' * 3 ^ k ≤ 2 ^ L' := by
  have hdelta := a1_delta_corrected c e r' L' k hA
  have h3k : (0 : ℝ) < 3 ^ k := by positivity
  have hc2 : (0 : ℝ) < c + 2 := by linarith
  constructor
  · intro h
    have h0 : 0 ≤ -(c + 2) * 2 ^ r' + (c + 2) * 2 ^ L' / 3 ^ k := by
      rw [← hdelta]; linarith
    have h1 : (c + 2) * 2 ^ r' ≤ (c + 2) * 2 ^ L' / 3 ^ k := by
      linarith
    have h2 : (2 : ℝ) ^ r' ≤ 2 ^ L' / 3 ^ k := by
      have h3 : (c + 2) * 2 ^ r' ≤ (c + 2) * (2 ^ L' / 3 ^ k) := by
        rw [mul_div_assoc] at h1; exact h1
      exact le_of_mul_le_mul_left h3 hc2
    rw [le_div_iff₀ h3k] at h2
    linarith [h2]
  · intro h
    have h2 : (2 : ℝ) ^ r' ≤ 2 ^ L' / 3 ^ k := by
      rw [le_div_iff₀ h3k]; linarith [h]
    have h1 : (c + 2) * 2 ^ r' ≤ (c + 2) * 2 ^ L' / 3 ^ k := by
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hc2)
      rw [mul_div_assoc]; exact h3
    have h0 : 0 ≤ -(c + 2) * 2 ^ r' + (c + 2) * 2 ^ L' / 3 ^ k := by
      linarith
    rw [← hdelta] at h0
    linarith

/-- Exact counterexamples to the originally stated threshold:
2^(L-r) < 3^k <= 2^(L-r+1) at (k, L-r) = (1,1), (5,7), (7,11). -/
theorem stated_threshold_counterexamples :
    (2 : ℝ) ^ 1 < 3 ^ 1 ∧ (3 : ℝ) ^ 1 ≤ 2 ^ 2
      ∧ (2 : ℝ) ^ 7 < 3 ^ 5 ∧ (3 : ℝ) ^ 5 ≤ 2 ^ 8
      ∧ (2 : ℝ) ^ 11 < 3 ^ 7 ∧ (3 : ℝ) ^ 7 ≤ 2 ^ 12 := by
  norm_num

end QbDeficitIdentity
