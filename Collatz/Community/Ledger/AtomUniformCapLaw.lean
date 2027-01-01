import Mathlib

/-!
# Atom+uniform cap laws (abstract core)

Cap laws on `[3/100, 8/100]` with pinned mean `11/200`: lower law
`P(c = 3/100) = q`, else `Uniform[a q, 8/100]`; upper mirror
`P(c = 8/100) = q`, else `Uniform[3/100, b q]`. Endpoint formulas,
mean pinning, endpoint ranges for `q < 1/2`, exact variance identity
(same for both laws), and abstract mixture-envelope monotonicity.
No census identification is claimed.
-/

namespace AtomUniformCapLaw

/-- Lower-law uniform left endpoint. -/
def a (q : ℚ) : ℚ := (3 / 100 + 2 / 100 * q) / (1 - q)

/-- Upper-law uniform right endpoint. -/
def b (q : ℚ) : ℚ := (8 / 100 - 13 / 100 * q) / (1 - q)

/-- Lower law mean is pinned at `11/200`. -/
theorem lower_mean (q : ℚ) (hq : q ≠ 1) :
    q * (3 / 100) + (1 - q) * ((a q + 8 / 100) / 2) = 11 / 200 := by
  unfold a; field_simp; ring

/-- Upper law mean is pinned at `11/200`. -/
theorem upper_mean (q : ℚ) (hq : q ≠ 1) :
    q * (8 / 100) + (1 - q) * ((3 / 100 + b q) / 2) = 11 / 200 := by
  unfold b; field_simp; ring

/-- For `0 ≤ q < 1/2`, `a q ∈ [3/100, 8/100]`. -/
theorem a_mem (q : ℚ) (hq0 : 0 ≤ q) (hq : q < 1 / 2) :
    3 / 100 ≤ a q ∧ a q ≤ 8 / 100 := by
  unfold a
  constructor
  · rw [le_div_iff₀ (by linarith : (0 : ℚ) < 1 - q)]; linarith
  · rw [div_le_iff₀ (by linarith : (0 : ℚ) < 1 - q)]; linarith

/-- For `0 ≤ q < 1/2`, `b q ∈ [3/100, 8/100]`. -/
theorem b_mem (q : ℚ) (hq0 : 0 ≤ q) (hq : q < 1 / 2) :
    3 / 100 ≤ b q ∧ b q ≤ 8 / 100 := by
  unfold b
  constructor
  · rw [le_div_iff₀ (by linarith : (0 : ℚ) < 1 - q)]; linarith
  · rw [div_le_iff₀ (by linarith : (0 : ℚ) < 1 - q)]; linarith

/-- Exact lower-law variance: `(4q² - q + 1) / (4800 (1 - q))`. -/
theorem lower_var (q : ℚ) (hq : q ≠ 1) :
    q * (3 / 100) ^ 2
        + (1 - q) * ((a q) ^ 2 + a q * (8 / 100) + (8 / 100) ^ 2) / 3
        - (11 / 200) ^ 2
      = (4 * q ^ 2 - q + 1) / (4800 * (1 - q)) := by
  unfold a; field_simp; ring

/-- Exact upper-law variance: same identity. -/
theorem upper_var (q : ℚ) (hq : q ≠ 1) :
    q * (8 / 100) ^ 2
        + (1 - q) * ((3 / 100) ^ 2 + (3 / 100) * b q + (b q) ^ 2) / 3
        - (11 / 200) ^ 2
      = (4 * q ^ 2 - q + 1) / (4800 * (1 - q)) := by
  unfold b; field_simp; ring

/-- Variance is positive for `q < 1`. -/
theorem var_pos (q : ℚ) (hq : q < 1) :
    0 < (4 * q ^ 2 - q + 1) / (4800 * (1 - q)) := by
  apply div_pos _ (by linarith)
  nlinarith [sq_nonneg (q - 1 / 8)]

/-- Abstract VOI envelope: a mixture value `q * A + (1 - q) * B` with
`A ≤ B` is antitone in `q` (more atom mass at the low slice value
cannot raise the envelope). -/
theorem mixture_antitone (A B q₁ q₂ : ℚ) (hAB : A ≤ B) (hq : q₁ ≤ q₂) :
    q₂ * A + (1 - q₂) * B ≤ q₁ * A + (1 - q₁) * B := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hAB)]

/-- Envelope endpoints: `q = 0` gives `B`, `q = 1` gives `A`. -/
theorem mixture_endpoints (A B : ℚ) :
    (0 : ℚ) * A + (1 - 0) * B = B ∧ (1 : ℚ) * A + (1 - 1) * B = A := by
  constructor <;> ring

end AtomUniformCapLaw
