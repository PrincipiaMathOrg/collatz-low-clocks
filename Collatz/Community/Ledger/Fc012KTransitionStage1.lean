import Mathlib

/-! Fc012KTransitionStage1 for lean-63beab3e1f1d: abstract pair algebra
for the E_peak K-transition (1 <= K <= 3). ACDE_{s+1} line
(aA, bA) and DEAC_istar line (aD, bD) in the closed forms of
lean-aa072c324606 (Uc = (3/2)^(t+2), V = (3/2)^s, Yc = 2^-(s+delta),
K = Yc * Uc, Y = 2^-(istar+delta), P = (3/2)^istar). Exact identities
only; the coefficient bound and ACDE/DEAC/EACD dominance are later
stages. Nothing here establishes E or Gamma. -/
namespace Fc012KTransitionStage1

/-- Slope of the ACDE_{s+1} gap line. -/
noncomputable def aA (Uc K : ℝ) : ℝ := -3 * Uc / 2 + 5 / 4 + K / 4

/-- Intercept of the ACDE_{s+1} gap line. -/
noncomputable def bA (K V : ℝ) : ℝ := 5 / 2 - 3 / V + K / 2

/-- Slope of the DEAC_istar gap line. -/
noncomputable def aD (Uc Yc Y P V : ℝ) : ℝ :=
  Uc * (1 - Yc) / 2 - 1 / 4 - (1 - Y) / V + Yc * P / (4 * V)

/-- Intercept of the DEAC_istar gap line. -/
noncomputable def bD (P Yc Y V : ℝ) : ℝ :=
  -1 / 2 - 1 / V + (P * Yc / 2 + 2 * Y - Yc) / V

/-- The istar defect Tstar = P * Yc / 2 + 2 * Y - Yc. -/
noncomputable def Tstar (P Yc Y : ℝ) : ℝ := P * Yc / 2 + 2 * Y - Yc

theorem bA_sub_bD {K V P Yc Y : ℝ} (hV : V ≠ 0) :
    bA K V - bD P Yc Y V = 3 + K / 2 - (2 + Tstar P Yc Y) / V := by
  unfold bA bD Tstar
  field_simp
  ring

theorem aD_sub_aA {Uc K Yc Y P V : ℝ} (hK : K = Yc * Uc) :
    aD Uc Yc Y P V - aA Uc K
      = 2 * Uc - 3 * K / 4 - 3 / 2 - (1 - Y) / V + Yc * P / (4 * V) := by
  unfold aD aA
  rw [hK]
  ring

/-- Witness parameter: intersection of the two pair lines. -/
noncomputable def cstar (Uc K Yc Y P V : ℝ) : ℝ :=
  (bA K V - bD P Yc Y V) / (aD Uc Yc Y P V - aA Uc K)

theorem pair_intersect {Uc K Yc Y P V : ℝ}
    (h : aD Uc Yc Y P V - aA Uc K ≠ 0) :
    aA Uc K * cstar Uc K Yc Y P V + bA K V
      = aD Uc Yc Y P V * cstar Uc K Yc Y P V + bD P Yc Y V := by
  unfold cstar
  field_simp
  ring

theorem pair_value {Uc K Yc Y P V : ℝ}
    (h : aD Uc Yc Y P V - aA Uc K ≠ 0) :
    aA Uc K * cstar Uc K Yc Y P V + bA K V
      = (aD Uc Yc Y P V * bA K V - aA Uc K * bD P Yc Y V)
        / (aD Uc Yc Y P V - aA Uc K) := by
  unfold cstar
  field_simp
  ring

end Fc012KTransitionStage1
