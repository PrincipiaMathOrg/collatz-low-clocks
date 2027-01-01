import Mathlib
import Collatz.Community.Ledger.EpeakCrossoverSharpStage6
import Collatz.Community.Ledger.EpeakCrossoverSharpStage2

/-! EpeakCrossoverSharpStage7 for lean-b1b399ea888b: abstract
final delta_c <= 1/(4Uc) and q* <= 4+2/(3Uc) from stage6
compensation + stage2 scaled assembly, explicit hypotheses
only (T/extra/sufficiency as hypotheses). E_peak/Gamma NOT
established. -/
namespace EpeakCrossoverSharpStage7

open EpeakCrossoverSharpStage2 EpeakCrossoverSharpStage6

theorem delta_c_le {Uc delta_c deficit W x V r K e q negB u v T extra : ℝ}
    (hUc : 0 < Uc)
    (heq : 1 - 4 * Uc * delta_c
      = deficit - 3 * Uc * T + W * negB - extra)
    (hW : W = x * V) (hx : 0 ≤ x) (hV : 0 < V)
    (hWr : W * r = q) (hW0 : 0 ≤ W)
    (he : 37 / (100 * V) ≤ e)
    (hnegB : (r + 2 * K) / 4 + 381 * e / 64 ≤ negB)
    (hdef : deficit = (x - u - v - 7 * K / 4 - 6 * e) / (1 - u - v))
    (hden0 : 0 < 1 - u - v) (hden1 : 1 - u - v ≤ 1)
    (hnum : 3 * x / 8 ≤ x - u - v - 7 * K / 4 - 6 * e)
    (hextra : extra ≤ T / 2)
    (hsuff : 3 * Uc * T + T / 2
      ≤ 257 / 100 * x + (q + 2 * (W * K)) / 4) :
    delta_c ≤ 1 / (4 * Uc)
      ∧ 4 + 8 / 3 * delta_c ≤ 4 + 2 / (3 * Uc) := by
  have hcomp := comp_ge hW hx hV hWr hW0 he hnegB hdef hden0 hden1 hnum
  have h := delta_c_le_of_comp hUc heq hcomp hextra hsuff
  exact ⟨h, qstar_le hUc h⟩

end EpeakCrossoverSharpStage7
