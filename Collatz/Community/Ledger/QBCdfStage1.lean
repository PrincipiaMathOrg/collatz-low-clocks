import Mathlib

/- [lean-b] lean-bc542e5fa252 stage1 abstract core.
   Branch function R(y) = k (y-a)/(b-y): quantile inversion,
   strict monotonicity on (a,b), exact breakpoint continuity
   values for the four Q(B) branches (n-ff7678b4eb).
   M-piece formula and log-uniform measure are caller hypotheses:
   CDF/density/quantiles of the actual measure NOT established. -/

namespace QBCdfStage1

/-- Quantile inversion: y = (b r + a k)/(k + r) gives R(y) = r
    whenever k + r and b - y are nonzero (caller: k,r > 0, a<y<b). -/
theorem quantile_inverts (k a b r : ℝ) (hkr : k + r ≠ 0)
    (hy : b - (b * r + a * k) / (k + r) ≠ 0) :
    k * ((b * r + a * k) / (k + r) - a)
        / (b - (b * r + a * k) / (k + r)) = r := by
  have hk : k ≠ 0 := by
    rintro rfl
    have hr : r ≠ 0 := by simpa using hkr
    simp [hr] at hy
  have hba : b - a ≠ 0 := by
    intro h
    have : b = a := by linarith [sub_eq_zero.mp h]
    subst this
    rw [show (b * r + b * k) / (k + r) = b by field_simp; ring] at hy
    simp at hy
  have hnum : (b * r + a * k) / (k + r) - a = r * (b - a) / (k + r) := by
    field_simp; ring
  have hden : b - (b * r + a * k) / (k + r) = k * (b - a) / (k + r) := by
    field_simp; ring
  rw [hnum, hden]
  field_simp [hk, hba, hkr]

/-- Quantile lies strictly inside (a,b) for k,r > 0 and a < b. -/
theorem quantile_mem (k a b r : ℝ) (hk : 0 < k) (hr : 0 < r)
    (hab : a < b) :
    a < (b * r + a * k) / (k + r) ∧ (b * r + a * k) / (k + r) < b := by
  have hpos : (0 : ℝ) < k + r := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- R is strictly monotone on (a,b) for k > 0, a < b:
    R(y) = k ((b-a)/(b-y) - 1) form via cross-multiplication. -/
theorem R_strictMono (k a b y₁ y₂ : ℝ) (hk : 0 < k) (hab : a < b)
    (h1 : a < y₁) (h1b : y₁ < b) (h2b : y₂ < b) (hy : y₁ < y₂) :
    k * (y₁ - a) / (b - y₁) < k * (y₂ - a) / (b - y₂) := by
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < b - y₂), div_mul_eq_mul_div,
    div_lt_iff₀ (by linarith : (0 : ℝ) < b - y₁)]
  nlinarith [mul_pos hk (sub_pos.mpr hab), mul_pos hk (sub_pos.mpr hy),
    mul_pos (sub_pos.mpr hy) (sub_pos.mpr hab)]

/-- Exact breakpoint values / continuity joins (rational arithmetic):
    branch R values at 245/1296, 263/1368, 81/416, 1907/9280,
    7229/34992 are 1, 92/83, 290/249, 3030/2153, 3/2, with the
    lower branch value equal to the next branch value at each
    interior join. -/
theorem breakpoint_values :
    (79/83 : ℚ) * (245/1296 - 1/8) / (1/4 - 245/1296) = 1 ∧
    (79/83 : ℚ) * (263/1368 - 1/8) / (1/4 - 263/1368) = 92/83 ∧
    (250/83 : ℚ) * (263/1368 - 1/8) / (3/8 - 263/1368) = 92/83 ∧
    (250/83 : ℚ) * (81/416 - 1/8) / (3/8 - 81/416) = 290/249 ∧
    (1010/249 : ℚ) * (81/416 - 1/8) / (7/16 - 81/416) = 290/249 ∧
    (1010/249 : ℚ) * (1907/9280 - 1/8) / (7/16 - 1907/9280)
      = 3030/2153 ∧
    (3030/167 : ℚ) * (1907/9280 - 3/16) / (7/16 - 1907/9280)
      = 3030/2153 ∧
    (3030/167 : ℚ) * (7229/34992 - 3/16) / (7/16 - 7229/34992)
      = 3/2 := by
  norm_num

/-- Breakpoints are strictly increasing. -/
theorem breakpoints_sorted :
    (245/1296 : ℚ) < 263/1368 ∧ (263/1368 : ℚ) < 81/416 ∧
    (81/416 : ℚ) < 1907/9280 ∧ (1907/9280 : ℚ) < 7229/34992 := by
  norm_num

end QBCdfStage1
