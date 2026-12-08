import Collatz.Community.Ledger.DescentDensityOne

/-! # A uniform rate for the starts without a smaller-start merger

For every `m ≥ 1` and every cutoff `N ≥ 32^m`, the proportion of starts `1 ≤ n ≤ N`
without a smaller-start merger is at most `10·(3125/3456)^m`. With `m = ⌊log₃₂ N⌋`
this is a power saving `O(N^(-0.029))`; the exponent is not optimized.
-/

namespace CollatzConjecture
namespace DescentDensity

theorem notMeetsSmaller_fraction_le_pow {m N : ℕ} (hm : 1 ≤ m) (hN : 32 ^ m ≤ N) :
    positiveStartsFraction (fun n => ¬MeetsSmaller n) N ≤ 10 * (3125 / 3456 : ℝ) ^ m := by
  have hNr : (32 : ℝ) ^ m ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNr
  have hρ : 0 ≤ (3125 / 3456 : ℝ) ^ m := by positivity
  have h27 : (27 : ℝ) ^ m ≤ (32 : ℝ) ^ m * (3125 / 3456 : ℝ) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have h2 : (2 : ℝ) ^ (5 * m) = 32 ^ m := by
    rw [pow_mul]
    norm_num
  have h1 := notMeetsSmaller_fraction_mul_le hm N
  rw [h2] at h1
  have a1 : (27 : ℝ) ^ m ≤ N * (3125 / 3456 : ℝ) ^ m :=
    h27.trans (mul_le_mul_of_nonneg_right hNr hρ)
  have hone : (1 : ℝ) ≤ 32 ^ m := one_le_pow₀ (by norm_num)
  have a2 : ((N : ℝ) + 1 + 32 ^ m) * (3125 / 3456 : ℝ) ^ m ≤
      (3 * N) * (3125 / 3456 : ℝ) ^ m :=
    mul_le_mul_of_nonneg_right (by linarith) hρ
  have h3 : positiveStartsFraction (fun n => ¬MeetsSmaller n) N * N ≤
      10 * (3125 / 3456 : ℝ) ^ m * N := by
    have e : (3 * (N : ℝ)) * (3125 / 3456 : ℝ) ^ m = 3 * (N * (3125 / 3456 : ℝ) ^ m) := by ring
    have e' : 10 * (3125 / 3456 : ℝ) ^ m * N = 10 * (N * (3125 / 3456 : ℝ) ^ m) := by ring
    rw [e] at a2
    rw [e']
    linarith
  exact le_of_mul_le_mul_right h3 hNpos

/-- The same rate for the starts of the remaining residue family that have no
smaller-start merger. -/
theorem candidate_notMeetsSmaller_fraction_le_pow {m N : ℕ} (hm : 1 ≤ m) (hN : 32 ^ m ≤ N) :
    positiveStartsFraction (fun n => MixedShortcutCandidate n ∧ ¬MeetsSmaller n) N ≤
      10 * (3125 / 3456 : ℝ) ^ m :=
  (positiveStartsFraction_mono (fun _ h => h.2) N).trans
    (notMeetsSmaller_fraction_le_pow hm hN)

end DescentDensity
end CollatzConjecture
