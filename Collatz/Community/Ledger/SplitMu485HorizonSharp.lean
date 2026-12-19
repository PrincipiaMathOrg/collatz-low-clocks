import Mathlib
import Collatz.Community.Ledger.SplitMu485Horizon

/-! SplitMu485 horizon sharpness (companion to
SplitMu485Horizon).  The threshold sum S >= 10720 is exact for
Phi error at most 1/10000: below it the error exceeds 1/10000.
At the coarser eps = 1/1000 horizon (sum S >= 1072) the
conditional route value drops below 197/1000, so the 0.197
crossing cannot be cited at that horizon.  Abstract-conditional
ONLY: finite check and log/Gamma bridge explicit/outside Lean;
Gamma NOT established in Lean.  Consumer: StepOnS/Q(B) tail
guard against overclaiming the horizon.  Draft lean-c
2026-12-18. -/

namespace SplitMu485HorizonSharp

/-- Threshold exactness: for positive T, Phi error at most
1/10000 iff T at least 10720. -/
theorem error_le_iff {T : ℚ} (hT : 0 < T) :
    (134 / 5) / (25 * T) ≤ 1 / 10000 ↔ 10720 ≤ T := by
  have hpos : (0 : ℚ) < 25 * T := by linarith
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Below the threshold the Phi error strictly exceeds
1/10000. -/
theorem error_gt_of_lt {T : ℚ} (hT : 0 < T) (hlt : T < 10720) :
    1 / 10000 < (134 / 5) / (25 * T) := by
  by_contra h
  push_neg at h
  have := (error_le_iff hT).mp h
  linarith

/-- Coarse-horizon guard arithmetic: eps = 1/1000 at
T = 1072 gives ratio bound 277/1250, Gamma bound
250000/162191 and route 162191/824382 < 197/1000, so the
0.197 crossing fails at that horizon; eps = 1/100000 at
T = 107200 recovers route above 19703/100000. -/
theorem coarse_horizon_arith :
    (134 / 5 : ℚ) / (25 * 1072) = 1 / 1000
      ∧ (1103 / 5000 : ℚ) + 1 / 1000 = 277 / 1250
      ∧ (1 : ℚ) / (1 - 277 / 1250 * (317 / 200))
          = 250000 / 162191
      ∧ (1 / 2 : ℚ) / (1 + 250000 / 162191)
          = 162191 / 824382
      ∧ 162191 / 824382 < (197 / 1000 : ℚ)
      ∧ (134 / 5 : ℚ) / (25 * 107200) = 1 / 100000
      ∧ (19703 / 100000 : ℚ)
          < (1 / 2) / (1 + 20000000 / 13006663) := by
  norm_num

end SplitMu485HorizonSharp
