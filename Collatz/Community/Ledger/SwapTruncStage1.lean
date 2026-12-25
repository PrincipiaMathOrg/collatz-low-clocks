import Mathlib

/- Swap truncation stage 1 (lean-b48af2fb3259): C-bounds core, item (4).
Abstract exact arithmetic only. For a word with k odd positions
p_0 < ... < p_{k-1} in a length-L word with first letter 0, the
position bounds j+1 <= p_j and p_j + k <= L + j hold; here they are
explicit hypotheses (derivation from strict monotonicity is a later
stage). C = sum_j 3^(k-1-j) * 2^(p_j). Conclusion:
2*(3^k - 2^k) <= C <= 2^(L-k) * (3^k - 2^k).
NOT established: last letters differ, swap0/swap1 truncation,
cluster equation, mu/Gamma. Abstract-conditional only. -/

namespace SwapTruncStage1

theorem geom_sum (k : ℕ) :
    ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) * 2 ^ j = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hterm : ∀ j ∈ Finset.range k,
        (3 : ℤ) ^ (k + 1 - 1 - j) * 2 ^ j
          = 3 * ((3 : ℤ) ^ (k - 1 - j) * 2 ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih]
    have hlast : (3 : ℤ) ^ (k + 1 - 1 - k) * 2 ^ k = 2 ^ k := by
      have : k + 1 - 1 - k = 0 := by omega
      rw [this]
      simp
    rw [hlast]
    ring

theorem c_bounds {k L : ℕ} {p : ℕ → ℕ} (hkL : k ≤ L)
    (hlo : ∀ j < k, j + 1 ≤ p j)
    (hhi : ∀ j < k, p j + k ≤ L + j) :
    2 * (3 ^ k - 2 ^ k : ℤ)
        ≤ ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) * 2 ^ (p j)
      ∧ ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) * 2 ^ (p j)
        ≤ 2 ^ (L - k) * (3 ^ k - 2 ^ k : ℤ) := by
  constructor
  · have hsum : ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) * 2 ^ (j + 1)
        = 2 * (3 ^ k - 2 ^ k : ℤ) := by
      have hterm : ∀ j ∈ Finset.range k,
          (3 : ℤ) ^ (k - 1 - j) * 2 ^ (j + 1)
            = 2 * ((3 : ℤ) ^ (k - 1 - j) * 2 ^ j) := by
        intro j _
        rw [pow_succ]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum]
    rw [← hsum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (hlo j hj)
  · have hsum : ∑ j ∈ Finset.range k, (2 : ℤ) ^ (L - k)
          * ((3 : ℤ) ^ (k - 1 - j) * 2 ^ j)
        = 2 ^ (L - k) * (3 ^ k - 2 ^ k : ℤ) := by
      rw [← Finset.mul_sum, geom_sum]
    rw [← hsum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    have hple : p j ≤ L - k + j := by
      have h := hhi j hj
      omega
    have hpow : (2 : ℤ) ^ (p j) ≤ 2 ^ (L - k) * 2 ^ j := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hple
    calc (3 : ℤ) ^ (k - 1 - j) * 2 ^ (p j)
        ≤ (3 : ℤ) ^ (k - 1 - j) * (2 ^ (L - k) * 2 ^ j) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 ^ (L - k) * ((3 : ℤ) ^ (k - 1 - j) * 2 ^ j) := by ring

end SwapTruncStage1
