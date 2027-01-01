import Mathlib
import Collatz.Community.Ledger.VarlenLogDrop

/- Variable-length lookahead block, chain assembly stage
(lean-f60de97913eb stage 5, companion to landed VarlenLogDrop
0636974bfd5749aea40916525c418259). Integer-input form of the
threshold log drop, plus chain consequences: a sequence of block
steps each satisfying the size threshold drops log2 potential by
S_i/1.62 per step, so total length is at most 1.62 * log2 m_0 and,
since each S_i >= 8, the number of blocks is at most
(162/800) * log2 m_0 when the end potential is nonnegative.
Word existence/extraction/max|c| remain explicit hypotheses;
Gamma = 1.62 is NOT established unconditionally. -/

namespace VarlenChainDrop

/-- Integer form: for input `m : ℕ` with `9000 * C <= m`, one block
step drops log2 potential by `S / 1.62`. -/
theorem block_logb_drop_nat {A S : ℕ} (hS8 : 8 <= S) (hS25 : S <= 25)
    (h4 : 4 * A + 1 <= S) {m : ℕ} {c C : ℝ} (hc : |c| <= C)
    (hC0 : 0 <= C) (hmC : 9000 * C <= (m : ℝ)) (hm : m ≠ 0)
    (hm' : (3 : ℝ) ^ A * (m : ℝ) + c ≠ 0) :
    Real.logb 2 (|(3 : ℝ) ^ A * (m : ℝ) + c| / (2 : ℝ) ^ S)
      <= Real.logb 2 (m : ℝ) - (S : ℝ) / (162 / 100) := by
  have hthr := VarlenLogDrop.threshold_of_large hS25 hC0
    (m := (m : ℝ)) (by rwa [abs_of_nonneg (by positivity : (0 : ℝ) <= m)])
  have h := VarlenLogDrop.block_logb_drop hS8 hS25 h4 hc hthr
    (by exact_mod_cast hm) hm'
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) <= m)] at h

/-- Integer contraction form: under the same size threshold the
block output is at most `2^(-(S/1.62)) * m`. -/
theorem block_abs_le_nat {A S : ℕ} (hS8 : 8 <= S) (hS25 : S <= 25)
    (h4 : 4 * A + 1 <= S) {m : ℕ} {c C : ℝ} (hc : |c| <= C)
    (hC0 : 0 <= C) (hmC : 9000 * C <= (m : ℝ)) :
    |(3 : ℝ) ^ A * (m : ℝ) + c| / (2 : ℝ) ^ S
      <= (2 : ℝ) ^ (-((S : ℝ) / (162 / 100))) * (m : ℝ) := by
  have hthr := VarlenLogDrop.threshold_of_large hS25 hC0
    (m := (m : ℝ)) (by rwa [abs_of_nonneg (by positivity : (0 : ℝ) <= m)])
  have h := VarlenLogDrop.block_abs_le_rpow hS8 hS25 h4 hc hthr
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) <= m)] at h

/-- Chain length bound with natural block lengths: potentials
dropping by `S i / 1.62` per step and ending nonnegative have
total length at most `1.62 * log2 m`. -/
theorem chain_total_length_le {n : ℕ} {x : ℕ → ℝ} {S : ℕ → ℕ}
    {m : ℕ}
    (hdrop : ∀ i < n, x (i + 1) <= x i - (S i : ℝ) / (162 / 100))
    (hx0 : x 0 = Real.logb 2 (m : ℝ)) (hxn : 0 <= x n) :
    ∑ i ∈ Finset.range n, (S i : ℝ)
      <= 162 / 100 * Real.logb 2 (m : ℝ) := by
  have h := VarlenLogDrop.total_length_le_of_drops
    (S := fun i => (S i : ℝ)) (m := (m : ℝ)) hdrop
    (by rw [hx0, abs_of_nonneg (by positivity : (0 : ℝ) <= m)]) hxn
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) <= m)] at h

/-- Block-count bound: if additionally every block length is at
least 8, the number of blocks is at most `(162/800) * log2 m`. -/
theorem chain_block_count_le {n : ℕ} {x : ℕ → ℝ} {S : ℕ → ℕ}
    {m : ℕ} (hS8 : ∀ i < n, 8 <= S i)
    (hdrop : ∀ i < n, x (i + 1) <= x i - (S i : ℝ) / (162 / 100))
    (hx0 : x 0 = Real.logb 2 (m : ℝ)) (hxn : 0 <= x n) :
    (n : ℝ) <= 162 / 800 * Real.logb 2 (m : ℝ) := by
  have htotal := chain_total_length_le hdrop hx0 hxn
  have hsum : 8 * (n : ℝ) <= ∑ i ∈ Finset.range n, (S i : ℝ) := by
    have hle : ∑ _i ∈ Finset.range n, (8 : ℝ)
        <= ∑ i ∈ Finset.range n, (S i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      exact_mod_cast hS8 i hi'
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    linarith [hle]
  linarith [htotal, hsum]

/-- Contrapositive scale form: a chain whose total length exceeds
`1.62 * log2 m` cannot have every step drop by `S i / 1.62` while
ending at nonnegative potential. -/
theorem exists_step_not_drop_of_total_gt {n : ℕ} {x : ℕ → ℝ}
    {S : ℕ → ℕ} {m : ℕ}
    (hx0 : x 0 = Real.logb 2 (m : ℝ)) (hxn : 0 <= x n)
    (hgt : 162 / 100 * Real.logb 2 (m : ℝ)
      < ∑ i ∈ Finset.range n, (S i : ℝ)) :
    ∃ i < n, x i - (S i : ℝ) / (162 / 100) < x (i + 1) := by
  by_contra h
  push_neg at h
  have hle := chain_total_length_le h hx0 hxn
  linarith [hle, hgt]

end VarlenChainDrop
