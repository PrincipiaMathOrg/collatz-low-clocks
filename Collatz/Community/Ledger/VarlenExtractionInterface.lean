import Mathlib
import Collatz.Community.Ledger.VarlenChainDrop

/- Variable-length lookahead block, extraction interface stage
(lean-f60de97913eb stage 6, companion to landed VarlenChainDrop
1e4b614ebee0438db614f2c738d2edbe). This is the assembly gap between
the extraction table and the chain bound: IF a sequence of natural
inputs is linked by block steps (A i, S i, c i) with 8 <= S i <= 25,
4 * A i + 1 <= S i, |c i| <= C, every input at the size threshold
9000 * C <= m i, and every m i >= 1, THEN total block length is at
most 1.62 * log2 (m 0) and the block count at most
162/800 * log2 (m 0). Word existence per odd residue class, the
extraction table, and max |c| remain explicit hypotheses supplied
by the caller; Gamma = 1.62 is NOT established unconditionally. -/

namespace VarlenExtractionInterface

/-- Per-step potential drop along an extracted block sequence. -/
theorem step_drop {n : ℕ} {m A S : ℕ → ℕ} {c : ℕ → ℝ} {C : ℝ}
    (hS8 : ∀ i < n, 8 <= S i) (hS25 : ∀ i < n, S i <= 25)
    (h4 : ∀ i < n, 4 * A i + 1 <= S i)
    (hc : ∀ i < n, |c i| <= C) (hC0 : 0 <= C)
    (hmC : ∀ i < n, 9000 * C <= (m i : ℝ))
    (hm1 : ∀ i, i <= n → 1 <= m i)
    (hstep : ∀ i < n, (m (i + 1) : ℝ)
      = |(3 : ℝ) ^ A i * (m i : ℝ) + c i| / (2 : ℝ) ^ S i)
    {i : ℕ} (hi : i < n) :
    Real.logb 2 (m (i + 1) : ℝ)
      <= Real.logb 2 (m i : ℝ) - (S i : ℝ) / (162 / 100) := by
  have hmne : m i ≠ 0 := by
    have := hm1 i (le_of_lt hi)
    omega
  have hnum : (3 : ℝ) ^ A i * (m i : ℝ) + c i ≠ 0 := by
    intro hzero
    have h1 : (1 : ℝ) <= (m (i + 1) : ℝ) := by
      exact_mod_cast hm1 (i + 1) hi
    rw [hstep i hi, hzero] at h1
    simp at h1
    norm_num at h1
  rw [hstep i hi]
  exact VarlenChainDrop.block_logb_drop_nat (hS8 i hi) (hS25 i hi)
    (h4 i hi) (hc i hi) hC0 (hmC i hi) hmne hnum

/-- Total length bound for an extracted block sequence ending at
`m n >= 1`. -/
theorem total_length_le {n : ℕ} {m A S : ℕ → ℕ} {c : ℕ → ℝ} {C : ℝ}
    (hS8 : ∀ i < n, 8 <= S i) (hS25 : ∀ i < n, S i <= 25)
    (h4 : ∀ i < n, 4 * A i + 1 <= S i)
    (hc : ∀ i < n, |c i| <= C) (hC0 : 0 <= C)
    (hmC : ∀ i < n, 9000 * C <= (m i : ℝ))
    (hm1 : ∀ i, i <= n → 1 <= m i)
    (hstep : ∀ i < n, (m (i + 1) : ℝ)
      = |(3 : ℝ) ^ A i * (m i : ℝ) + c i| / (2 : ℝ) ^ S i) :
    ∑ i ∈ Finset.range n, (S i : ℝ)
      <= 162 / 100 * Real.logb 2 (m 0 : ℝ) := by
  apply VarlenChainDrop.chain_total_length_le
    (x := fun i => Real.logb 2 (m i : ℝ)) (m := m 0)
  · intro i hi
    exact step_drop hS8 hS25 h4 hc hC0 hmC hm1 hstep hi
  · rfl
  · have h1 : (1 : ℝ) <= (m n : ℝ) := by
      exact_mod_cast hm1 n le_rfl
    rw [← Real.logb_one]
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h1)).mpr h1

/-- Block-count bound for the same extracted sequence. -/
theorem block_count_le {n : ℕ} {m A S : ℕ → ℕ} {c : ℕ → ℝ} {C : ℝ}
    (hS8 : ∀ i < n, 8 <= S i) (hS25 : ∀ i < n, S i <= 25)
    (h4 : ∀ i < n, 4 * A i + 1 <= S i)
    (hc : ∀ i < n, |c i| <= C) (hC0 : 0 <= C)
    (hmC : ∀ i < n, 9000 * C <= (m i : ℝ))
    (hm1 : ∀ i, i <= n → 1 <= m i)
    (hstep : ∀ i < n, (m (i + 1) : ℝ)
      = |(3 : ℝ) ^ A i * (m i : ℝ) + c i| / (2 : ℝ) ^ S i) :
    (n : ℝ) <= 162 / 800 * Real.logb 2 (m 0 : ℝ) := by
  apply VarlenChainDrop.chain_block_count_le hS8
    (x := fun i => Real.logb 2 (m i : ℝ)) (m := m 0)
  · intro i hi
    exact step_drop hS8 hS25 h4 hc hC0 hmC hm1 hstep hi
  · rfl
  · have h1 : (1 : ℝ) <= (m n : ℝ) := by
      exact_mod_cast hm1 n le_rfl
    rw [← Real.logb_one]
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h1)).mpr h1

end VarlenExtractionInterface
