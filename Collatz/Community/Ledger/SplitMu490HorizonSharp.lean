import Mathlib
import Collatz.Community.Ledger.SplitMu490Horizon

/-! SplitMu490 horizon sharpness (companion to
SplitMu490Horizon).  The threshold sum S >= 5332/5 for
Phi-range error at most 1/100000 is exact (iff, for T > 0),
and the coarse horizon sum S >= 2666/25 gives error exactly
1/10000, ratio 441/2000, Gamma-form 400000/260203 and route
260203/1320406 > 0.19706, not > 0.19707.
Abstract-conditional ONLY: finite check n-f1661b2a5d and the
log/Gamma bridge are explicit/outside Lean; Gamma is NOT
established in Lean.  Consumer: StepOnS/Q(B) tail guard.
Delegate lean-1615f72bac32, draft lean-c 2026-12-18. -/

namespace SplitMu490HorizonSharp

/-- Exact threshold: error at most 1/100000 iff T >= 5332/5. -/
theorem error_le_iff {T : ℚ} (hT : 0 < T) :
    (1333 / 50) / (2500 * T) ≤ 1 / 100000 ↔ 5332 / 5 ≤ T := by
  have hpos : (0 : ℚ) < 2500 * T := by linarith
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Below threshold the error strictly exceeds 1/100000. -/
theorem error_gt_of_lt {T : ℚ} (hT : 0 < T) (h : T < 5332 / 5) :
    1 / 100000 < (1333 / 50) / (2500 * T) := by
  by_contra hc
  push_neg at hc
  have := (error_le_iff hT).mp hc
  linarith

/-- Coarse-horizon exact arithmetic. -/
theorem coarse_arith :
    (1333 / 50 : ℚ) / (2500 * (2666 / 25)) = 1 / 10000
      ∧ (551 / 2500 : ℚ) + 1 / 10000 = 441 / 2000
      ∧ (1 : ℚ) / (1 - 441 / 2000 * (317 / 200))
          = 400000 / 260203
      ∧ (400000 / 260203 : ℚ) < 153727 / 100000
      ∧ ¬ (400000 / 260203 : ℚ) < 153726 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 400000 / 260203)
          = 260203 / 1320406
      ∧ (19706 / 100000 : ℚ) < 260203 / 1320406
      ∧ ¬ (19707 / 100000 : ℚ) < 260203 / 1320406 := by
  norm_num

end SplitMu490HorizonSharp
