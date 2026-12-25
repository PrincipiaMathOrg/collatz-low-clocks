import Mathlib
import Collatz.Community.Ledger.EpeakCrossoverSharpStage5

/-! EpeakCrossoverSharpStage6 for lean-b1b399ea888b: abstract
compensation assembly deficit + W*(-B) >= 257x/100 + (q+2WK)/4
from stage3 W_negB_ge (11x/5) and stage4 deficit_ge (3x/8);
11/5+3/8=103/40=2.575>=2.57. Explicit hypotheses only.
E_peak/Gamma NOT established. -/
namespace EpeakCrossoverSharpStage6

open EpeakCrossoverSharpStage3 EpeakCrossoverSharpStage4

theorem comp_ge {W x V r K e q negB u v deficit : ℝ}
    (hW : W = x * V) (hx : 0 ≤ x) (hV : 0 < V)
    (hWr : W * r = q) (hW0 : 0 ≤ W)
    (he : 37 / (100 * V) ≤ e)
    (hnegB : (r + 2 * K) / 4 + 381 * e / 64 ≤ negB)
    (hdef : deficit = (x - u - v - 7 * K / 4 - 6 * e) / (1 - u - v))
    (hden0 : 0 < 1 - u - v) (hden1 : 1 - u - v ≤ 1)
    (hnum : 3 * x / 8 ≤ x - u - v - 7 * K / 4 - 6 * e) :
    257 / 100 * x + (q + 2 * (W * K)) / 4 ≤ deficit + W * negB := by
  have h1 := W_negB_ge hW hx hV hWr hW0 he hnegB
  have h2 := deficit_ge hdef hden0 hden1 hnum hx
  linarith only [h1, h2, hx]

end EpeakCrossoverSharpStage6
