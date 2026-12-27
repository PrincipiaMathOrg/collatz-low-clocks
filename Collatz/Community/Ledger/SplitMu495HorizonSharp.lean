import Mathlib
import Collatz.Community.Ledger.SplitMu495Horizon

/-! SplitMu495 horizon sharpness (companion to
SplitMu495Horizon landed ab6ea45d).  The threshold
sum S >= 10612 for Phi-range error at most 1/10000 is exact
(iff, for T > 0), and the coarse horizon sum S >= 5306 gives
error exactly 1/5000, ratio 551/2500, Gamma-form
500000/325333 < 1.53689 (not < 1.53688) and route
325333/1650666 > 0.19709 (not > 0.19710).
Abstract-conditional ONLY: finite check n-a17a132420 and the
log/Gamma bridge are explicit/outside Lean; Gamma is NOT
established in Lean.  Consumer: StepOnS/Q(B) tail guard.
Draft lean-c 2026-12-18. -/

namespace SplitMu495HorizonSharp

/-- Exact threshold: error at most 1/10000 iff T >= 10612. -/
theorem error_le_iff {T : ℚ} (hT : 0 < T) :
    (2653 / 100) / (25 * T) ≤ 1 / 10000 ↔ 10612 ≤ T := by
  have hpos : (0 : ℚ) < 25 * T := by linarith
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Below threshold the error strictly exceeds 1/10000. -/
theorem error_gt_of_lt {T : ℚ} (hT : 0 < T) (h : T < 10612) :
    1 / 10000 < (2653 / 100) / (25 * T) := by
  by_contra hc
  push_neg at hc
  have := (error_le_iff hT).mp hc
  linarith

/-- Coarse-horizon exact arithmetic. -/
theorem coarse_arith :
    (2653 / 100 : ℚ) / (25 * 5306) = 1 / 5000
      ∧ (1101 / 5000 : ℚ) + 1 / 5000 = 551 / 2500
      ∧ (1 : ℚ) / (1 - 551 / 2500 * (317 / 200))
          = 500000 / 325333
      ∧ (500000 / 325333 : ℚ) < 153689 / 100000
      ∧ ¬ (500000 / 325333 : ℚ) < 153688 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 500000 / 325333)
          = 325333 / 1650666
      ∧ (19709 / 100000 : ℚ) < 325333 / 1650666
      ∧ ¬ (19710 / 100000 : ℚ) < 325333 / 1650666 := by
  norm_num

end SplitMu495HorizonSharp
