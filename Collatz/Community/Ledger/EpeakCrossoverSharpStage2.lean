import Mathlib
import Collatz.Community.Ledger.EpeakCrossoverSharpStage1

/-! EpeakCrossoverSharpStage2 for lean-b1b399ea888b: abstract scaled
assembly (2)+(3) from n-d99bff0169 and q* corollary, explicit
hypotheses only. E_peak/Gamma NOT established. -/
namespace EpeakCrossoverSharpStage2

theorem delta_c_le_of_comp {Uc delta_c deficit WnegB T extra x q WK : ℝ}
    (hUc : 0 < Uc)
    (heq : 1 - 4 * Uc * delta_c = deficit - 3 * Uc * T + WnegB - extra)
    (hcomp : 257 / 100 * x + (q + 2 * WK) / 4 ≤ deficit + WnegB)
    (hextra : extra ≤ T / 2)
    (hsuff : 3 * Uc * T + T / 2 ≤ 257 / 100 * x + (q + 2 * WK) / 4) :
    delta_c ≤ 1 / (4 * Uc) := by
  have hnonneg : (0 : ℝ) ≤ 1 - 4 * Uc * delta_c := by
    rw [heq]; linarith only [hcomp, hextra, hsuff]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Uc)]
  linarith only [hnonneg]

theorem qstar_le {Uc delta_c : ℝ} (hUc : 0 < Uc)
    (h : delta_c ≤ 1 / (4 * Uc)) :
    4 + 8 / 3 * delta_c ≤ 4 + 2 / (3 * Uc) := by
  have heq : (2 : ℝ) / (3 * Uc) = 8 / 3 * (1 / (4 * Uc)) := by
    field_simp; ring
  rw [heq]
  have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 8 / 3)
  linarith only [this]

end EpeakCrossoverSharpStage2
