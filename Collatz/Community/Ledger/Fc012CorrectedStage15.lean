import Mathlib
import Collatz.Community.Ledger.Fc012CorrectedStage14

/-! Fc012CorrectedStage15 for lean-b5a0e173fb47 / consumer
lean-0f0d6887cae1: sandwich in (2/3)^s form. For s >= 16,
5/8 - 4*(2/3)^s <= Epeak s 2 (2s) <= 5/8 - (2/3)^s, i.e.
(2/3)^s <= 5/8 - Epeak s 2 (2s) <= 4*(2/3)^s. Conditional on
the Stage1 Epeak definition; Gamma NOT established. -/
namespace Fc012CorrectedStage15

open Fc012CorrectedStage1 Fc012CorrectedStage13

theorem Epeak_sandwich_two_thirds {s : ℕ} (hs : 16 ≤ s) :
    5 / 8 - 4 * (2 / 3 : ℝ) ^ s ≤ Epeak s 2 (2 * s)
      ∧ Epeak s 2 (2 * s) ≤ 5 / 8 - (2 / 3 : ℝ) ^ s
      ∧ (2 / 3 : ℝ) ^ s ≤ 5 / 8 - Epeak s 2 (2 * s)
      ∧ 5 / 8 - Epeak s 2 (2 * s) ≤ 4 * (2 / 3 : ℝ) ^ s := by
  have heq : (2 / 3 : ℝ) ^ s = 1 / (3 / 2 : ℝ) ^ s := by
    rw [div_pow, div_pow, one_div_div]
  have h := Epeak_sandwich hs
  rw [heq]
  have h4 : (4 : ℝ) / (3 / 2 : ℝ) ^ s = 4 * (1 / (3 / 2 : ℝ) ^ s) := by ring
  rw [h4] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2]

end Fc012CorrectedStage15
