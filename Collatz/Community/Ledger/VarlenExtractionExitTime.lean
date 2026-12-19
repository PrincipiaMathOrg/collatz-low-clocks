import Mathlib
import Collatz.Community.Ledger.VarlenExtractionExit

/- Variable-length lookahead block, extraction exit-time stage
(lean-f60de97913eb stage 8, companion to landed
VarlenExtractionExit 7a5807855ca04d638a1268807e0e0211). The first exit below the size
threshold 9000 * C occurs within 162/800 * log2 (m 0) blocks.
Abstract-conditional only; Gamma = 1.62 NOT established. -/

namespace VarlenExtractionExitTime

theorem exists_below_with_time_le {m A S : ℕ → ℕ} {c : ℕ → ℝ} {C : ℝ}
    (hS8 : ∀ i, 8 <= S i) (hS25 : ∀ i, S i <= 25)
    (h4 : ∀ i, 4 * A i + 1 <= S i)
    (hc : ∀ i, |c i| <= C) (hC0 : 0 <= C)
    (hm1 : ∀ i, 1 <= m i)
    (hstep : ∀ i, (m (i + 1) : ℝ)
      = |(3 : ℝ) ^ A i * (m i : ℝ) + c i| / (2 : ℝ) ^ S i) :
    ∃ i, (m i : ℝ) < 9000 * C
      ∧ (i : ℝ) <= 162 / 800 * Real.logb 2 (m 0 : ℝ) := by
  obtain ⟨i, hi⟩ := VarlenExtractionExit.exists_below_threshold
    hS8 hS25 h4 hc hC0 hm1 hstep
  classical
  have hex : ∃ i, (m i : ℝ) < 9000 * C := ⟨i, hi⟩
  set i0 := Nat.find hex with hi0
  have hbelow : (m i0 : ℝ) < 9000 * C := Nat.find_spec hex
  refine ⟨i0, hbelow, ?_⟩
  by_cases h0 : i0 = 0
  · rw [h0]
    simp only [Nat.cast_zero]
    have hm01 : (1 : ℝ) <= (m 0 : ℝ) := by exact_mod_cast hm1 0
    have hL : 0 <= Real.logb 2 (m 0 : ℝ) :=
      Real.logb_nonneg (by norm_num) hm01
    exact mul_nonneg (by norm_num) hL
  · have hmin : ∀ j < i0, 9000 * C <= (m j : ℝ) := by
      intro j hj
      have := Nat.find_min hex hj
      push_neg at this
      exact this
    exact VarlenExtractionInterface.block_count_le
      (n := i0) (fun j _ => hS8 j) (fun j _ => hS25 j)
      (fun j _ => h4 j) (fun j _ => hc j) hC0
      hmin (fun j _ => hm1 j) (fun j _ => hstep j)

end VarlenExtractionExitTime
