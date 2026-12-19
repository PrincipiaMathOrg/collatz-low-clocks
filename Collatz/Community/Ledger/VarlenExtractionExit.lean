import Mathlib
import Collatz.Community.Ledger.VarlenExtractionInterface

/- Variable-length lookahead block, extraction exit stage
(lean-f60de97913eb stage 7, companion to landed
VarlenExtractionInterface 730b0fbe049f4e4eb2dd16f0ec7398db).
Consumer: the extraction process cannot run forever above the
size threshold 9000 * C; an indefinitely continued extracted
block sequence (all m i >= 1) must reach an input below the
threshold, and a finite sequence whose total length or block
count exceeds the stage-6 bounds must already contain such an
input. Word existence, the extraction table, and max |c| remain
explicit hypotheses; Gamma = 1.62 is NOT established
unconditionally. -/

namespace VarlenExtractionExit

/-- An indefinitely continued extracted block sequence with all
inputs at least 1 must exit the size threshold. -/
theorem exists_below_threshold {m A S : ℕ → ℕ} {c : ℕ → ℝ} {C : ℝ}
    (hS8 : ∀ i, 8 <= S i) (hS25 : ∀ i, S i <= 25)
    (h4 : ∀ i, 4 * A i + 1 <= S i)
    (hc : ∀ i, |c i| <= C) (hC0 : 0 <= C)
    (hm1 : ∀ i, 1 <= m i)
    (hstep : ∀ i, (m (i + 1) : ℝ)
      = |(3 : ℝ) ^ A i * (m i : ℝ) + c i| / (2 : ℝ) ^ S i) :
    ∃ i, (m i : ℝ) < 9000 * C := by
  by_contra h
  push_neg at h
  obtain ⟨n, hn⟩ := exists_nat_gt (162 / 800 * Real.logb 2 (m 0 : ℝ))
  have hcount := VarlenExtractionInterface.block_count_le
    (n := n) (fun i _ => hS8 i) (fun i _ => hS25 i)
    (fun i _ => h4 i) (fun i _ => hc i) hC0
    (fun i _ => h i) (fun i _ => hm1 i) (fun i _ => hstep i)
  linarith

/-- If the total length of a finite extracted sequence exceeds
the stage-6 bound, some input in it is below the threshold. -/
theorem exists_below_of_total_length_gt {n : ℕ} {m A S : ℕ → ℕ}
    {c : ℕ → ℝ} {C : ℝ}
    (hS8 : ∀ i < n, 8 <= S i) (hS25 : ∀ i < n, S i <= 25)
    (h4 : ∀ i < n, 4 * A i + 1 <= S i)
    (hc : ∀ i < n, |c i| <= C) (hC0 : 0 <= C)
    (hm1 : ∀ i, i <= n → 1 <= m i)
    (hstep : ∀ i < n, (m (i + 1) : ℝ)
      = |(3 : ℝ) ^ A i * (m i : ℝ) + c i| / (2 : ℝ) ^ S i)
    (hgt : 162 / 100 * Real.logb 2 (m 0 : ℝ)
      < ∑ i ∈ Finset.range n, (S i : ℝ)) :
    ∃ i < n, (m i : ℝ) < 9000 * C := by
  by_contra h
  push_neg at h
  have hle := VarlenExtractionInterface.total_length_le
    hS8 hS25 h4 hc hC0 h hm1 hstep
  linarith

/-- If the block count of a finite extracted sequence exceeds
the stage-6 bound, some input in it is below the threshold. -/
theorem exists_below_of_count_gt {n : ℕ} {m A S : ℕ → ℕ}
    {c : ℕ → ℝ} {C : ℝ}
    (hS8 : ∀ i < n, 8 <= S i) (hS25 : ∀ i < n, S i <= 25)
    (h4 : ∀ i < n, 4 * A i + 1 <= S i)
    (hc : ∀ i < n, |c i| <= C) (hC0 : 0 <= C)
    (hm1 : ∀ i, i <= n → 1 <= m i)
    (hstep : ∀ i < n, (m (i + 1) : ℝ)
      = |(3 : ℝ) ^ A i * (m i : ℝ) + c i| / (2 : ℝ) ^ S i)
    (hgt : 162 / 800 * Real.logb 2 (m 0 : ℝ) < (n : ℝ)) :
    ∃ i < n, (m i : ℝ) < 9000 * C := by
  by_contra h
  push_neg at h
  have hle := VarlenExtractionInterface.block_count_le
    hS8 hS25 h4 hc hC0 h hm1 hstep
  linarith

/-- A starting input with log2 (m 0) < 800 / 162 admits no
extracted block above the threshold at all. -/
theorem eq_zero_of_logb_lt {n : ℕ} {m A S : ℕ → ℕ}
    {c : ℕ → ℝ} {C : ℝ}
    (hS8 : ∀ i < n, 8 <= S i) (hS25 : ∀ i < n, S i <= 25)
    (h4 : ∀ i < n, 4 * A i + 1 <= S i)
    (hc : ∀ i < n, |c i| <= C) (hC0 : 0 <= C)
    (hmC : ∀ i < n, 9000 * C <= (m i : ℝ))
    (hm1 : ∀ i, i <= n → 1 <= m i)
    (hstep : ∀ i < n, (m (i + 1) : ℝ)
      = |(3 : ℝ) ^ A i * (m i : ℝ) + c i| / (2 : ℝ) ^ S i)
    (hlt : Real.logb 2 (m 0 : ℝ) < 800 / 162) :
    n = 0 := by
  have hle := VarlenExtractionInterface.block_count_le
    hS8 hS25 h4 hc hC0 hmC hm1 hstep
  have h1 : (n : ℝ) < 1 := by linarith
  have h2 : n < 1 := by exact_mod_cast h1
  omega

end VarlenExtractionExit
