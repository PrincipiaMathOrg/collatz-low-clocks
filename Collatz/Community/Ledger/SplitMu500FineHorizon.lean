import Mathlib
import Collatz.Community.Ledger.SplitMu500HorizonSharp

/-! SplitMu500 fine horizon (companion to SplitMu500
a4bcb16e and SplitMu500HorizonSharp 081e5070). Error
(53/2)/(25*T) <= 1/100000 iff T >= 106000; at T = 106000
ratio 22001/100000, Gamma-form 20000000/13025683
< 1.53543 (not < 1.53542), route 13025683/66051366
> 0.19720 (not > 0.19721). Abstract-conditional ONLY:
finite check n-d293496278 and log/Gamma bridge outside
Lean; Gamma NOT established in Lean. Consumer:
StepOnS/Q(B) long-tail transfer. Draft lean-c 2026-12-18. -/

namespace SplitMu500FineHorizon

/-- Exact fine threshold. -/
theorem error_le_iff {T : ℚ} (hT : 0 < T) :
    (53 / 2) / (25 * T) ≤ 1 / 100000 ↔ 106000 ≤ T := by
  have hpos : (0 : ℚ) < 25 * T := by linarith
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Fine-horizon exact arithmetic. -/
theorem fine_arith :
    (53 / 2 : ℚ) / (25 * 106000) = 1 / 100000
      ∧ (11 / 50 : ℚ) + 1 / 100000 = 22001 / 100000
      ∧ (1 : ℚ) / (1 - 22001 / 100000 * (317 / 200))
          = 20000000 / 13025683
      ∧ (20000000 / 13025683 : ℚ) < 153543 / 100000
      ∧ ¬ (20000000 / 13025683 : ℚ) < 153542 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 20000000 / 13025683)
          = 13025683 / 66051366
      ∧ (19720 / 100000 : ℚ) < 13025683 / 66051366
      ∧ ¬ (19721 / 100000 : ℚ) < 13025683 / 66051366 := by
  norm_num

/-- Fine error is at most the coarse-horizon error bound
whenever the fine threshold holds. -/
theorem error_le_coarse {T : ℚ} (hT : 106000 ≤ T) :
    (53 / 2) / (25 * T) ≤ 1 / 10000 := by
  have h := (error_le_iff (show (0 : ℚ) < T by linarith)).mpr hT
  linarith

end SplitMu500FineHorizon
