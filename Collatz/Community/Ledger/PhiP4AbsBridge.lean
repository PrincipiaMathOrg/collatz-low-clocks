import Mathlib
import Collatz.Community.Ledger.PhiP4Reduction
import Collatz.Community.Ledger.PhiP4Samples
import Collatz.Community.Ledger.PhiP4PairBridge

/-! Absolute-value bridge for the Phi P4 pair expansions (part
lean-e20611497402, source note n-a2ae299392).

Explicit-hypothesis assembly only: the concrete identification
Phi_k(beta) = inc_k(-log_2 beta), the sample-class derivation, and the
bounds Q_k <= 23/20, a_2 <= 1/4, a_5 <= 11/20, a_0 <= 21/50 are NOT
proved here. What is proved: absolute-value forms of every
PhiP4PairBridge pair expansion (residues {1,2,4,5,7,8} mod 9), the
uniform-sup corollaries with exact coefficient sums
(9/8, 21/16, 27/32, 81/128), and the absolute-value plain iteration.
These are the forms consumed by the Q_k / a_c sample-bound arguments:
a bound on |Phi| at the multiplied argument and at the carry argument
transfers to beta with the stated exact coefficients. Note the sums
for residues 1, 4, 2, 8 exceed 1, so no contraction is claimed. -/

namespace PhiP4AbsBridge

open PhiP4Reduction

/-- Generic absolute-value form of a two-term expansion with
nonnegative coefficients. -/
theorem abs_le_of_expansion {x y z c d : ℝ}
    (h : x = c * y + d * z) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    |x| ≤ c * |y| + d * |z| := by
  rw [h]
  calc |c * y + d * z| ≤ |c * y| + |d * z| := abs_add_le _ _
    _ = c * |y| + d * |z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]

theorem beta1_pair_abs_le {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 1) (h : PhiRecursion Phi) :
    |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
      + (9 / 16 : ℝ) * |Phi k ((4 * β - 1) / 3)| :=
  abs_le_of_expansion (PhiP4PairBridge.beta1_pair_expansion hβ h)
    (by norm_num) (by norm_num)

theorem beta4_pair_abs_le {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 4) (h : PhiRecursion Phi) :
    |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
      + (9 / 16 : ℝ) * |Phi k ((4 * β - 1) / 3)| :=
  abs_le_of_expansion
    (PhiP4PairBridge.beta4_pair_expansion_of_recursion hβ h)
    (by norm_num) (by norm_num)

theorem beta2_pair_abs_le {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 2) (h : PhiRecursion Phi) :
    |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
      + (3 / 4 : ℝ) * |Phi k ((2 * β - 1) / 3)| :=
  abs_le_of_expansion (PhiP4PairBridge.beta2_pair_expansion hβ h)
    (by norm_num) (by norm_num)

theorem beta8_pair_abs_le {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 8) (h : PhiRecursion Phi) :
    |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
      + (3 / 4 : ℝ) * |Phi k ((2 * β - 1) / 3)| :=
  abs_le_of_expansion (PhiP4PairBridge.beta8_pair_expansion hβ h)
    (by norm_num) (by norm_num)

theorem beta5_pair_abs_le {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 5) (h : PhiRecursion Phi) :
    |Phi (k + 1) β| ≤ (27 / 64 : ℝ) * |Phi (k + 1) (8 * β)|
      + (27 / 64 : ℝ) * |Phi k ((8 * β - 1) / 3)| :=
  abs_le_of_expansion (PhiP4PairBridge.beta5_pair_expansion hβ h)
    (by norm_num) (by norm_num)

theorem beta7_pair_abs_le {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 7) (h : PhiRecursion Phi) :
    |Phi (k + 1) β| ≤ (81 / 256 : ℝ) * |Phi (k + 1) (16 * β)|
      + (81 / 256 : ℝ) * |Phi k ((16 * β - 1) / 3)| :=
  abs_le_of_expansion (PhiP4PairBridge.beta7_pair_expansion hβ h)
    (by norm_num) (by norm_num)

/-- Uniform-sup corollary, residues 1 and 4: coefficient sum 9/8. -/
theorem beta14_abs_le_of_sup {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M : ℝ} (hβ : β % 9 = 1 ∨ β % 9 = 4) (h : PhiRecursion Phi)
    (hmul : |Phi (k + 1) (4 * β)| ≤ M)
    (hcarry : |Phi k ((4 * β - 1) / 3)| ≤ M) :
    |Phi (k + 1) β| ≤ (9 / 8 : ℝ) * M := by
  have habs : |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
      + (9 / 16 : ℝ) * |Phi k ((4 * β - 1) / 3)| := by
    rcases hβ with h1 | h4
    · exact beta1_pair_abs_le h1 h
    · exact beta4_pair_abs_le h4 h
  have hM : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) hmul
  linarith [habs, hmul, hcarry, hM]

/-- Uniform-sup corollary, residues 2 and 8: coefficient sum 21/16. -/
theorem beta28_abs_le_of_sup {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M : ℝ} (hβ : β % 9 = 2 ∨ β % 9 = 8) (h : PhiRecursion Phi)
    (hmul : |Phi (k + 1) (4 * β)| ≤ M)
    (hcarry : |Phi k ((2 * β - 1) / 3)| ≤ M) :
    |Phi (k + 1) β| ≤ (21 / 16 : ℝ) * M := by
  have habs : |Phi (k + 1) β| ≤ (9 / 16 : ℝ) * |Phi (k + 1) (4 * β)|
      + (3 / 4 : ℝ) * |Phi k ((2 * β - 1) / 3)| := by
    rcases hβ with h2 | h8
    · exact beta2_pair_abs_le h2 h
    · exact beta8_pair_abs_le h8 h
  have hM : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) hmul
  linarith [habs, hmul, hcarry, hM]

/-- Uniform-sup corollary, residue 5: coefficient sum 27/32. -/
theorem beta5_abs_le_of_sup {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M : ℝ} (hβ : β % 9 = 5) (h : PhiRecursion Phi)
    (hmul : |Phi (k + 1) (8 * β)| ≤ M)
    (hcarry : |Phi k ((8 * β - 1) / 3)| ≤ M) :
    |Phi (k + 1) β| ≤ (27 / 32 : ℝ) * M := by
  have habs : |Phi (k + 1) β| ≤ (27 / 64 : ℝ) * |Phi (k + 1) (8 * β)|
      + (27 / 64 : ℝ) * |Phi k ((8 * β - 1) / 3)| :=
    beta5_pair_abs_le hβ h
  have hM : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) hmul
  linarith [habs, hmul, hcarry, hM]

/-- Uniform-sup corollary, residue 7: coefficient sum 81/128. -/
theorem beta7_abs_le_of_sup {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    {M : ℝ} (hβ : β % 9 = 7) (h : PhiRecursion Phi)
    (hmul : |Phi (k + 1) (16 * β)| ≤ M)
    (hcarry : |Phi k ((16 * β - 1) / 3)| ≤ M) :
    |Phi (k + 1) β| ≤ (81 / 128 : ℝ) * M := by
  have habs : |Phi (k + 1) β| ≤ (81 / 256 : ℝ) * |Phi (k + 1) (16 * β)|
      + (81 / 256 : ℝ) * |Phi k ((16 * β - 1) / 3)| :=
    beta7_pair_abs_le hβ h
  have hM : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) hmul
  linarith [habs, hmul, hcarry, hM]

/-- Absolute-value plain iteration, from PhiP4Samples.plain_iter. -/
theorem plain_abs_iter {Phi : ℕ → ℤ → ℝ} {k : ℕ}
    (h : PhiRecursion Phi) (n : ℕ) (β : ℤ)
    (hres : ∀ i : ℕ, i < n → (2 ^ i * β) % 9 = 1
      ∨ (2 ^ i * β) % 9 = 4 ∨ (2 ^ i * β) % 9 = 5
      ∨ (2 ^ i * β) % 9 = 7) :
    |Phi k β| = (3 / 4 : ℝ) ^ n * |Phi k (2 ^ n * β)| := by
  rw [PhiP4Samples.plain_iter h.step_plain n β hres, abs_mul]
  congr 1
  rw [abs_pow]
  norm_num

end PhiP4AbsBridge
