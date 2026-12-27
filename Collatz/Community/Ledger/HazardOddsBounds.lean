import Mathlib

/-! [lean-i] lean-d937e9753217. Odds/probability conversion algebra:
odds p = p/(1-p) is monotone on [0,1), inverts as p = o/(1+o),
odds at least p, and p <= 1/2 iff odds <= 1. Named consumer:
thinking-f survival/hazard conventions toward exit0/H-rate,
uniform gamma/StepOnS. Abstract algebra only; persistence NOT
established. -/

namespace HazardOddsBounds

/-- Odds are nonnegative for p in [0,1). -/
theorem odds_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ p / (1 - p) :=
  div_nonneg hp0 (by linarith)

/-- Odds dominate the probability itself on [0,1). -/
theorem le_odds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    p ≤ p / (1 - p) := by
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 - p)]
  nlinarith [mul_nonneg hp0 (show (0:ℝ) ≤ p by exact hp0)]

/-- Odds invert: p = odds/(1+odds) for p < 1. -/
theorem prob_eq_odds_div {p : ℝ} (hp1 : p < 1) :
    p / (1 - p) / (1 + p / (1 - p)) = p := by
  have h : (1:ℝ) - p ≠ 0 := by linarith
  field_simp
  ring

/-- Odds are monotone on [0,1). -/
theorem odds_mono {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq1 : q < 1) :
    p / (1 - p) ≤ q / (1 - q) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hpq (show (0:ℝ) ≤ 1 by norm_num)]

/-- p <= 1/2 iff odds <= 1, for p in [0,1). -/
theorem odds_le_one_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    p / (1 - p) ≤ 1 ↔ p ≤ 1 / 2 := by
  rw [div_le_one (by linarith : (0:ℝ) < 1 - p)]
  constructor <;> intro h <;> linarith

/-- For nonnegative odds o, o/(1+o) lies in [0,1). -/
theorem odds_div_mem {o : ℝ} (ho : 0 ≤ o) :
    0 ≤ o / (1 + o) ∧ o / (1 + o) < 1 := by
  constructor
  · exact div_nonneg ho (by linarith)
  · rw [div_lt_one (by linarith : (0:ℝ) < 1 + o)]; linarith

end HazardOddsBounds
