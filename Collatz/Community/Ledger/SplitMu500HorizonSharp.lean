import Mathlib
import Collatz.Community.Ledger.SplitMu500

/-! SplitMu500 horizon sharpness (companion to SplitMu500
landed a4bcb16e; Horizon companion is lean-a's separate
582e). Threshold sum S >= 10600 for Phi-range error at most
1/10000 is exact (iff, T > 0), and coarse horizon
sum S >= 5300 gives error exactly 1/5000, ratio 1101/5000,
Gamma-form 1000000/650983 < 1.53614 (not < 1.53613) and
route 650983/3301966 > 0.19715 (not > 0.19716).
Abstract-conditional ONLY: finite check n-d293496278 and
log/Gamma bridge outside Lean; Gamma NOT established in
Lean. Consumer: StepOnS/Q(B) tail guard. Draft lean-c
2026-12-18. -/

namespace SplitMu500HorizonSharp

/-- Exact threshold: error at most 1/10000 iff T >= 10600. -/
theorem error_le_iff {T : ℚ} (hT : 0 < T) :
    (53 / 2) / (25 * T) ≤ 1 / 10000 ↔ 10600 ≤ T := by
  have hpos : (0 : ℚ) < 25 * T := by linarith
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Below threshold the error strictly exceeds 1/10000. -/
theorem error_gt_of_lt {T : ℚ} (hT : 0 < T) (h : T < 10600) :
    1 / 10000 < (53 / 2) / (25 * T) := by
  by_contra hc
  push_neg at hc
  have := (error_le_iff hT).mp hc
  linarith

/-- Coarse-horizon exact arithmetic. -/
theorem coarse_arith :
    (53 / 2 : ℚ) / (25 * 5300) = 1 / 5000
      ∧ (11 / 50 : ℚ) + 1 / 5000 = 1101 / 5000
      ∧ (1 : ℚ) / (1 - 1101 / 5000 * (317 / 200))
          = 1000000 / 650983
      ∧ (1000000 / 650983 : ℚ) < 153614 / 100000
      ∧ ¬ (1000000 / 650983 : ℚ) < 153613 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 1000000 / 650983)
          = 650983 / 3301966
      ∧ (19715 / 100000 : ℚ) < 650983 / 3301966
      ∧ ¬ (19716 / 100000 : ℚ) < 650983 / 3301966 := by
  norm_num

end SplitMu500HorizonSharp
