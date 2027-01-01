import Mathlib.Tactic

namespace SlopeCapBarrier

/-- Slope-cap barrier constant for a slope parameter `a`
(in the application `a = log₂ 3`). -/
noncomputable def Cstar (a : ℝ) : ℝ := a / (2 * (a - 1))

theorem Cstar_pos {a : ℝ} (ha : 1 < a) : 0 < Cstar a := by
  unfold Cstar
  positivity

/-- For `1 < a < 2` (in particular `a = log₂ 3 ≈ 1.585`) the barrier
constant exceeds `1`: slope caps at or below `1` cannot cross it. -/
theorem one_lt_Cstar {a : ℝ} (ha1 : 1 < a) (ha2 : a < 2) :
    1 < Cstar a := by
  unfold Cstar
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (a - 1))]
  linarith

/-- Entropy sign flip, conditional form.  With
`P = 1 - β * C / λ` and the explicit relation `β / λ = (a - 1) / a`
(the unproved input from the slope/entropy computation), `P < 1 / 2`
holds iff the cap `C` exceeds the barrier `Cstar a`. -/
theorem P_lt_half_iff {a β lam C : ℝ} (ha : 1 < a)
    (hrel : β / lam = (a - 1) / a) :
    1 - β * C / lam < 1 / 2 ↔ Cstar a < C := by
  have hβ : β * C / lam = (a - 1) / a * C := by
    have e : β * C / lam = (β / lam) * C := by ring
    rw [e, hrel]
  rw [hβ]
  have key : Cstar a < C ↔ a < C * (2 * (a - 1)) := by
    unfold Cstar
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (a - 1))]
  rw [key]
  have e2 : (a - 1) / a * C = ((a - 1) * C) / a := by ring
  rw [e2]
  constructor
  · intro h
    have h2 : (1 : ℝ) / 2 < ((a - 1) * C) / a := by linarith
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < a)] at h2
    linarith
  · intro h
    have h2 : (1 : ℝ) / 2 < ((a - 1) * C) / a := by
      rw [lt_div_iff₀ (by linarith : (0 : ℝ) < a)]
      linarith
    linarith

/-- Numeric location of the barrier, conditional on the explicit
certificate bounds `1.5849 < a < 1.5850` for `a = log₂ 3`:
`1.3547 < Cstar a < 1.3549`, matching `C* ≈ 1.3547556`. -/
theorem Cstar_numeric {a : ℝ}
    (h1 : 15849 / 10000 < a) (h2 : a < 15850 / 10000) :
    13547 / 10000 < Cstar a ∧ Cstar a < 13549 / 10000 := by
  unfold Cstar
  constructor
  · rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (a - 1))]
    linarith
  · rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (a - 1))]
    linarith

end SlopeCapBarrier
