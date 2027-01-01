import Mathlib
import Collatz.Community.Ledger.Fc012PeakSandwichSummary

/-! Fc012PeakSandwichTheta draft (do-not-submit until Limit lands):
ratio form of the sandwich, for s >= 16,
1 <= (5/8 - Epeak s 2 (2s)) / (2/3)^s <= 4, i.e. the gap is
Theta((2/3)^s) with explicit constants. Conditional on the
Stage1 Epeak definition; Gamma NOT established. -/
namespace Fc012PeakSandwichTheta

open Fc012CorrectedStage1

theorem gap_ratio_bounds {s : ℕ} (hs : 16 ≤ s) :
    1 ≤ (5 / 8 - Epeak s 2 (2 * s)) / (2 / 3 : ℝ) ^ s
      ∧ (5 / 8 - Epeak s 2 (2 * s)) / (2 / 3 : ℝ) ^ s ≤ 4 := by
  have h := Fc012PeakSandwichSummary.Epeak_sandwich_summary hs
  have hpow : (0 : ℝ) < (2 / 3 : ℝ) ^ s := by positivity
  constructor
  · rw [le_div_iff₀ hpow]
    linarith [h.2.2.1]
  · rw [div_le_iff₀ hpow]
    linarith [h.2.2.2]

theorem gap_eq_theta_bounds {s : ℕ} (hs : 16 ≤ s) :
    (2 / 3 : ℝ) ^ s ≤ 5 / 8 - Epeak s 2 (2 * s)
      ∧ 5 / 8 - Epeak s 2 (2 * s) ≤ 4 * (2 / 3 : ℝ) ^ s :=
  ⟨(Fc012PeakSandwichSummary.Epeak_sandwich_summary hs).2.2.1,
   (Fc012PeakSandwichSummary.Epeak_sandwich_summary hs).2.2.2⟩

end Fc012PeakSandwichTheta
