import Mathlib

/-! [lean-i] Hazard odds threshold algebra: for p < 1 and
t >= 0, odds p <= t iff p <= t/(1+t), and t <= odds p iff
t/(1+t) <= p; odds are injective on (-inf,1); 1 + odds p = 1/(1-p).
Named consumer: thinking-f survival/hazard conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence NOT established. -/

namespace HazardOddsCompanion

/-- Odds threshold: odds p ≤ t iff p ≤ t/(1+t), for p < 1, t ≥ 0. -/
theorem odds_le_iff {p t : ℝ} (hp1 : p < 1) (ht : 0 ≤ t) :
    p / (1 - p) ≤ t ↔ p ≤ t / (1 + t) := by
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - p),
    le_div_iff₀ (by linarith : (0:ℝ) < 1 + t)]
  constructor <;> intro h <;> nlinarith [h]

/-- Odds threshold, other side: t ≤ odds p iff t/(1+t) ≤ p. -/
theorem le_odds_iff {p t : ℝ} (hp1 : p < 1) (ht : 0 ≤ t) :
    t ≤ p / (1 - p) ↔ t / (1 + t) ≤ p := by
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 - p),
    div_le_iff₀ (by linarith : (0:ℝ) < 1 + t)]
  constructor <;> intro h <;> nlinarith [h]

/-- Odds are injective below 1. -/
theorem odds_inj {p q : ℝ} (hp1 : p < 1) (hq1 : q < 1)
    (h : p / (1 - p) = q / (1 - q)) : p = q := by
  have hp : (1:ℝ) - p ≠ 0 := by linarith
  have hq : (1:ℝ) - q ≠ 0 := by linarith
  field_simp at h
  nlinarith [h]

/-- One plus odds is the reciprocal survival factor. -/
theorem one_add_odds {p : ℝ} (hp1 : p < 1) :
    1 + p / (1 - p) = 1 / (1 - p) := by
  have hp : (1:ℝ) - p ≠ 0 := by linarith
  field_simp
  ring

/-- Survival factor from odds: 1 - o/(1+o) = 1/(1+o) for o ≥ 0. -/
theorem one_sub_prob_of_odds {o : ℝ} (ho : 0 ≤ o) :
    1 - o / (1 + o) = 1 / (1 + o) := by
  have h : (1:ℝ) + o ≠ 0 := by linarith
  field_simp
  ring

/-- Odds below 1 iff p below 1/2, for p < 1. -/
theorem odds_lt_one_iff {p : ℝ} (hp1 : p < 1) :
    p / (1 - p) < 1 ↔ p < 1 / 2 := by
  rw [div_lt_one (by linarith : (0:ℝ) < 1 - p)]
  constructor <;> intro h <;> linarith

end HazardOddsCompanion
