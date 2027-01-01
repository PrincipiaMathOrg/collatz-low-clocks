import Mathlib.Tactic.Ring

namespace CollatzConjecture.HeightOneScaleWindows

/-- Round an arbitrary population length up to a power of 32. -/
theorem window (lo N : ℕ) (large : 2^(5*lo) ≤ N) :
    ∃ M : ℕ, lo ≤ M ∧ N ≤ 2^(5*M) ∧ 2^(5*M) ≤ 32*N := by
  refine Nat.le_induction ?_ ?_ N large
  · exact ⟨lo, le_rfl, le_rfl, Nat.le_mul_of_pos_left _ (by decide : 0 < 32)⟩
  · intro n _ ih
    obtain ⟨M, hM, low, high⟩ := ih
    by_cases h : n+1 ≤ 2^(5*M)
    · exact ⟨M, hM, h, high.trans (Nat.mul_le_mul_left 32 (Nat.le_succ n))⟩
    · have eq : n = 2^(5*M) := by omega
      have scale : 2^(5*(M+1)) = 32*2^(5*M) := by
        rw [show 5*(M+1) = 5+5*M by ring, pow_add]
        rfl
      refine ⟨M+1, hM.trans (Nat.le_succ _), ?_, ?_⟩
      · rw [scale, ← eq]
        have pos : 0 < n := by rw [eq]; exact Nat.pow_pos (by decide)
        omega
      · rw [scale, ← eq]
        exact Nat.mul_le_mul_left 32 (Nat.le_succ n)

#print axioms window
end CollatzConjecture.HeightOneScaleWindows
