import Mathlib
import Collatz.Community.Ledger.EpeakCrossoverSharpStage3

/-! EpeakCrossoverSharpStage4 for lean-b1b399ea888b: abstract
deficit >= 3x/8 from numerator/denominator bounds (Lemma1 of
n-d99bff0169), explicit hypotheses only. E_peak/Gamma NOT established. -/
namespace EpeakCrossoverSharpStage4

theorem deficit_ge {x u v K e deficit : ℝ}
    (hdef : deficit = (x - u - v - 7 * K / 4 - 6 * e) / (1 - u - v))
    (hden0 : 0 < 1 - u - v) (hden1 : 1 - u - v ≤ 1)
    (hnum : 3 * x / 8 ≤ x - u - v - 7 * K / 4 - 6 * e)
    (hx : 0 ≤ x) :
    3 * x / 8 ≤ deficit := by
  rw [hdef, le_div_iff₀ hden0]
  nlinarith only [hnum, hden1, hx,
    mul_nonneg hx (show (0 : ℝ) ≤ 1 - (1 - u - v) by linarith only [hden1])]

end EpeakCrossoverSharpStage4
