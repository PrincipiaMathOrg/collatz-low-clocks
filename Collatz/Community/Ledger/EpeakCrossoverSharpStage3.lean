import Mathlib
import Collatz.Community.Ledger.EpeakCrossoverSharpStage2

/-! EpeakCrossoverSharpStage3 for lean-b1b399ea888b: abstract
W(-B) compensation + Lemma3 e lower bound from n-d99bff0169,
explicit hypotheses only. E_peak/Gamma NOT established. -/
namespace EpeakCrossoverSharpStage3

theorem W_negB_ge {W x V r K e q negB : ℝ}
    (hW : W = x * V) (hx : 0 ≤ x) (hV : 0 < V)
    (hWr : W * r = q) (hW0 : 0 ≤ W)
    (he : 37 / (100 * V) ≤ e)
    (hnegB : (r + 2 * K) / 4 + 381 * e / 64 ≤ negB) :
    (q + 2 * W * K) / 4 + 11 / 5 * x ≤ W * negB := by
  have hmul := mul_le_mul_of_nonneg_left hnegB hW0
  have heW : 11 / 5 * x ≤ W * (381 * e / 64) := by
    rw [hW]
    have h1 : x * V * (381 * (37 / (100 * V)) / 64)
        ≤ x * V * (381 * e / 64) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (381 : ℝ) * (37 / (100 * V)) / 64 ≤ 381 * e / 64 := by
        have h2 : (37 : ℝ) / (100 * V) ≤ e := he
        nlinarith only [h2]
      exact this
    have heq : x * V * (381 * (37 / (100 * V)) / 64)
        = 14097 / 6400 * x := by
      field_simp; ring
    rw [heq] at h1
    nlinarith only [h1, hx]
  nlinarith only [hmul, heW, hWr]

theorem e_ge {V Ys YcPs e : ℝ} (hV : 0 < V)
    (he : e = ((1 - Ys) - YcPs / 4) / (2 * V))
    (hYs : Ys ≤ 1 / 4) (hYc : YcPs ≤ 1 / 100) :
    37 / (100 * V) ≤ e := by
  rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hYs, hYc, hV]

end EpeakCrossoverSharpStage3
