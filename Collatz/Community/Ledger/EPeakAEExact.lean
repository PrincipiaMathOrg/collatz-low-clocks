import Mathlib

/-!
Abstract packaging for E_peak aE>0 exactness. Concrete E/theta
identification, sharp eps input and numeric case checks are explicit
caller hypotheses, not established.
-/

namespace EPeakAEExact

/-- If theta is an affine decreasing function of E with slope -V<0,
E = min(Epair,Eae) gives theta = max(thetaPair,thetaAE). -/
theorem theta_max_of_E_min {E Epair Eae theta thetaPair thetaAE f V : ℝ}
    (hV : 0 < V) (hE : E = min Epair Eae)
    (ht : theta = f - V * E) (htp : thetaPair = f - V * Epair)
    (hta : thetaAE = f - V * Eae) :
    theta = max thetaPair thetaAE := by
  rw [ht, htp, hta, hE]
  rcases le_total Epair Eae with h | h
  · rw [min_eq_left h, max_eq_left]
    have : V * Epair ≤ V * Eae := mul_le_mul_of_nonneg_left h hV.le
    linarith
  · rw [min_eq_right h, max_eq_right]
    have : V * Eae ≤ V * Epair := mul_le_mul_of_nonneg_left h hV.le
    linarith

/-- Sandwich packaging from component bounds (explicit hypotheses). -/
theorem theta_sandwich {theta thetaPair thetaAE q w : ℝ}
    (ht : theta = max thetaPair thetaAE)
    (hp_lo : 14925 / 10000 < thetaPair) (ha_lo : 3 - 3 * q / 8 < thetaAE)
    (hp_hi : thetaPair ≤ 3 / 2 + 715 / (10000 * w))
    (ha_hi : thetaAE ≤ 3 - 3 * q / 8 + 699 / (10000 * w)) :
    max (14925 / 10000) (3 - 3 * q / 8) < theta ∧
    theta ≤ max (3 / 2 + 715 / (10000 * w)) (3 - 3 * q / 8 + 699 / (10000 * w)) := by
  constructor
  · rw [ht]
    exact max_lt_iff.mpr ⟨lt_of_lt_of_le hp_lo (le_max_left _ _),
      lt_of_lt_of_le ha_lo (le_max_right _ _)⟩
  · rw [ht]
    exact max_le_iff.mpr ⟨le_trans hp_hi (le_max_left _ _),
      le_trans ha_hi (le_max_right _ _)⟩

/-- Crossover criterion from an exact signed difference identity. -/
theorem crossover_iff {thetaPair thetaAE alpha cp G k : ℝ} (hk : 0 < k)
    (hdiff : thetaAE - thetaPair = k * ((cp + 2) * (1 + G) - alpha)) :
    thetaPair ≤ thetaAE ↔ alpha ≤ (cp + 2) * (1 + G) := by
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have : thetaAE - thetaPair < 0 := by
      rw [hdiff]; exact mul_neg_of_pos_of_neg hk (by linarith)
    linarith
  · intro h
    have : 0 ≤ thetaAE - thetaPair := by
      rw [hdiff]; exact mul_nonneg hk.le (by linarith)
    linarith

/-- q-threshold packaging: AE regime below, pair regime above,
from explicit crossover/monotonicity hypotheses. -/
theorem q_thresholds {q w alpha cp G : ℝ} (hw : 0 < w)
    (hAE : q ≤ 4 - 191 / (1000 * w) → alpha ≤ (cp + 2) * (1 + G))
    (hPair : 402 / 100 + 187 / (1000 * w) ≤ q → (cp + 2) * (1 + G) ≤ alpha) :
    (q ≤ 4 - 191 / (1000 * w) → alpha ≤ (cp + 2) * (1 + G)) ∧
    (402 / 100 + 187 / (1000 * w) ≤ q → (cp + 2) * (1 + G) ≤ alpha) :=
  ⟨hAE, hPair⟩

/-- Threshold gap is positive: AE threshold below pair threshold. -/
theorem threshold_gap {w : ℝ} (hw : 0 < w) :
    4 - 191 / (1000 * w) < 402 / 100 + 187 / (1000 * w) := by
  have h1 : (0:ℝ) < 191 / (1000 * w) := by positivity
  have h2 : (0:ℝ) < 187 / (1000 * w) := by positivity
  linarith

/-- Regime hypothesis packaging: i≥5 any t, or i=4 with t≥1, gives i≥4. -/
theorem regime_i_ge_four {i t : ℕ} (h : 5 ≤ i ∨ (i = 4 ∧ 1 ≤ t)) : 4 ≤ i := by
  rcases h with h | ⟨h, -⟩ <;> omega

end EPeakAEExact
