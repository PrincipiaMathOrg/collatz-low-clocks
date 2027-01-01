import Mathlib

/-! [lean-c] Stage 59 DRAFT do-not-submit seq-gated after stage
58 for lean-18a4a177c455: elementary hypothesis discharge
helpers for the counts assembly: (1/2)^a < 1 and <= 1/2 for
a >= 1, and positivity of the c_A denominator
2W - z - V (W = (3/2)^s (3/2)^d, z = W (1/2)^g, V = (3/2)^s)
for g >= 1.  Extremality NOT established. -/

namespace CollatzConjecture.ThrDCountsHyps

theorem half_pow_le_half {a : ℕ} (ha : 1 ≤ a) :
    (1 / 2 : ℝ) ^ a ≤ 1 / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ]
  have h : (1 / 2 : ℝ) ^ k ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) k]

theorem half_pow_lt_one {a : ℕ} (ha : 1 ≤ a) :
    (1 / 2 : ℝ) ^ a < 1 :=
  lt_of_le_of_lt (half_pow_le_half ha) (by norm_num)

theorem denA_pos {s d g : ℕ} (hg : 1 ≤ g) :
    0 < 2 * ((3 / 2 : ℝ) ^ s * (3 / 2) ^ d)
      - (3 / 2) ^ s * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ s := by
  have hV : (1 : ℝ) ≤ (3 / 2) ^ s :=
    one_le_pow₀ (by norm_num)
  have hU : (1 : ℝ) ≤ (3 / 2) ^ d :=
    one_le_pow₀ (by norm_num)
  have hVpos : (0 : ℝ) < (3 / 2) ^ s := by positivity
  have hWge : (3 / 2 : ℝ) ^ s ≤ (3 / 2) ^ s * (3 / 2) ^ d := by
    nlinarith [mul_le_mul_of_nonneg_left hU (le_of_lt hVpos)]
  have hWpos : (0 : ℝ) < (3 / 2) ^ s * (3 / 2) ^ d := by positivity
  have hT : (3 / 2 : ℝ) ^ s * (3 / 2) ^ d * (1 / 2) ^ g
      ≤ ((3 / 2) ^ s * (3 / 2) ^ d) / 2 := by
    have h := mul_le_mul_of_nonneg_left (half_pow_le_half hg)
      (le_of_lt hWpos)
    nlinarith [h]
  nlinarith [hWge, hT, hWpos]

end CollatzConjecture.ThrDCountsHyps
