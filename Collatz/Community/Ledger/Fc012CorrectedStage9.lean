import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage8

/-! Fc012CorrectedStage9 for lean-b5a0e173fb47: witness lower bound,
EACD order (o = 2), decomposition identity at delta = 2, t = 2s,
c0 = 1/V^2, V = (3/2)^s, U = (3/2)^(2s+2), W = U/2^(s+4),
Xi = 1/2^(s+2-i), Yi = 1/2^(i+2):
gap = 5/8 - 1/V - (9/4)(2-Yi)/(3/2)^i - (1/4+W)/V^2
  + (1-Xi)U/(2*3^i) + (2W - 2W/(3/2)^i) + 1/V^3.
Exact-verified against alpha/beta definitions. The bound
gap >= 5/8 - 4/V from this identity is stage10 (case i = s+2
vs i <= s+1). E sandwich/Gamma NOT established. -/
namespace Fc012CorrectedStage9

open Fc012CorrectedStage1

theorem gap_eacd_at_c0_eq {s i : ℕ} :
    gap s 2 (2 * s) i 2 (1 / ((3 / 2 : ℝ) ^ s) ^ 2)
      = 5 / 8 - 1 / (3 / 2 : ℝ) ^ s
        - (9 / 4) * (2 - 1 / 2 ^ (i + 2)) / (3 / 2 : ℝ) ^ i
        - (1 / 4 + (3 / 2 : ℝ) ^ (2 * s + 2) / 2 ^ (s + 4))
            / ((3 / 2 : ℝ) ^ s) ^ 2
        + (1 - 1 / 2 ^ (s + 2 - i)) * (3 / 2 : ℝ) ^ (2 * s + 2)
            / (2 * 3 ^ i)
        + (2 * ((3 / 2 : ℝ) ^ (2 * s + 2) / 2 ^ (s + 4))
            - 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) / 2 ^ (s + 4))
              / (3 / 2 : ℝ) ^ i)
        + 1 / ((3 / 2 : ℝ) ^ s) ^ 3 := by
  have hU : (3 / 2 : ℝ) ^ (2 * s + 2)
      = 9 / 4 * ((3 / 2 : ℝ) ^ s) ^ 2 := by
    rw [pow_add, show 2 * s = s * 2 from by ring, pow_mul]
    norm_num
    ring
  have h3 : (3 : ℝ) ^ i = 2 ^ i * (3 / 2 : ℝ) ^ i := by
    rw [← mul_pow]
    norm_num
  have hAlpha : gapAlpha s 2 (2 * s) i 2
      = (2 * (3 / 2 : ℝ) ^ (2 * s + 2) - 1
          - 4 * ((3 / 2 : ℝ) ^ (2 * s + 2) / 2 ^ (s + 4))) / 4
        - (2 - 1 / 2 ^ (i + 2)) * (3 / 2 : ℝ) ^ (2 * s + 2)
            / (3 / 2 : ℝ) ^ i
        + 1 / (3 / 2 : ℝ) ^ s := rfl
  have hBeta : gapBeta s 2 (2 * s) i 2
      = -1 / 2 - 1 / (3 / 2 : ℝ) ^ s
        - 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) / 2 ^ (s + 4))
            / (3 / 2 : ℝ) ^ i
        + 2 * ((3 / 2 : ℝ) ^ (2 * s + 2) / 2 ^ (s + 4))
        + 2 * (1 - 1 / 2 ^ (s + 2 - i)) * (1 / 2 ^ (i + 2))
            * (3 / 2 : ℝ) ^ (2 * s + 2) / (3 / 2 : ℝ) ^ i := rfl
  have hVne : ((3 / 2 : ℝ) ^ s) ≠ 0 := by positivity
  have hine : ((3 / 2 : ℝ) ^ i) ≠ 0 := by positivity
  unfold gap
  rw [hAlpha, hBeta, hU, h3]
  field_simp [hVne, hine]
  ring

end Fc012CorrectedStage9
