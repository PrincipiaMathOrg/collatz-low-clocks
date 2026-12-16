import Mathlib
import Collatz.Community.Ledger.BjDefinitions
import Collatz.Community.Ledger.BjUniqueEntrance

namespace BjEquivalence

open BjDefinitions

/-- Epsilon/subsequence form: `M_j = o(2^j)` along a subsequence iff
`B_j = o(4^j)` along a subsequence. -/
theorem M_small_iff_B_small :
    (∀ ε : ℝ, 0 < ε → ∃ j : ℕ, (M j : ℝ) < ε * 2 ^ j) ↔
      ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, (B j : ℝ) < ε * 4 ^ j := by
  constructor
  · intro h ε hε
    obtain ⟨j, hj⟩ := h (ε / 2) (by linarith)
    refine ⟨j, ?_⟩
    have hB : (B j : ℝ) ≤ 2 * 2 ^ j * M j := by
      exact_mod_cast BjUniqueEntrance.B_le_two_N_M_unconditional j
    have hN : (0 : ℝ) < 2 ^ j := by positivity
    have hM : (0 : ℝ) ≤ M j := by positivity
    have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
      rw [sq, ← mul_pow]; norm_num
    rw [h4]
    nlinarith [hj, hB, hN, hM, hε]
  · intro h ε hε
    obtain ⟨j, hj⟩ := h (ε ^ 2) (by positivity)
    refine ⟨j, ?_⟩
    rcases M_sq_le_B j with hsq | h0
    · have hN : (0 : ℝ) < 2 ^ j := by positivity
      have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
        rw [sq, ← mul_pow]; norm_num
      rw [h4] at hj
      have hsq' : ((M j : ℝ)) ^ 2 ≤ B j := by exact_mod_cast hsq
      by_contra hcon
      push_neg at hcon
      have hge : (ε * 2 ^ j) ^ 2 ≤ (M j : ℝ) ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self (by positivity) hcon
      nlinarith [hj, hsq', hge, hN, hε]
    · rw [h0]
      simp [hε]

end BjEquivalence
