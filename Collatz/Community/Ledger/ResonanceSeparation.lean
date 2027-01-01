import Mathlib

/-!
# Resonance separation for dyadic and ternary frequencies

For `M = 2^m` with `m ≥ 1`, `Q = 3^7`, an odd numerator `k` and any integer `ξ`:
`|k/M − ξ/Q| ≥ 1/(M·Q)` (`separation`). The reason is that `kQ − ξM` is odd, hence a nonzero
integer. The bound is attained for every `m ≥ 1` (`attained`): Bezout gives
`u·2^m + v·3^7 = 1`, and then `k = v` is odd and `ξ = −u`.
-/

namespace CollatzConjecture.ResonanceSeparation

theorem separation (k ξ : ℤ) (m : ℕ) (hm : 1 ≤ m) (hk : Odd k) :
    1 / ((2 : ℚ) ^ m * 3 ^ 7) ≤ |(k : ℚ) / 2 ^ m - ξ / 3 ^ 7| := by
  have hodd : Odd (k * 3 ^ 7 - ξ * 2 ^ m) :=
    (hk.mul (Odd.pow ⟨1, by norm_num⟩)).sub_even
      ((Int.even_pow.mpr ⟨even_two, by omega⟩).mul_left ξ)
  have key : k * 3 ^ 7 - ξ * 2 ^ m ≠ 0 := by
    intro h; rw [h] at hodd; exact absurd (Int.odd_iff.mp hodd) (by norm_num)
  have h1 : (1 : ℚ) ≤ |((k * 3 ^ 7 - ξ * 2 ^ m : ℤ) : ℚ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs key
  have hpos : (0 : ℚ) < 2 ^ m * 3 ^ 7 := by positivity
  have h2 : (2 : ℚ) ^ m ≠ 0 := by positivity
  have e : (k : ℚ) / 2 ^ m - ξ / 3 ^ 7 =
      ((k * 3 ^ 7 - ξ * 2 ^ m : ℤ) : ℚ) / (2 ^ m * 3 ^ 7) := by
    rw [eq_div_iff hpos.ne']
    push_cast
    calc ((k : ℚ) / 2 ^ m - ξ / 3 ^ 7) * (2 ^ m * 3 ^ 7)
        = (k : ℚ) * 3 ^ 7 * (2 ^ m / 2 ^ m) - (ξ : ℚ) * 2 ^ m := by ring
      _ = (k : ℚ) * 2187 - (ξ : ℚ) * 2 ^ m := by rw [div_self h2]; ring
  rw [e, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right h1 hpos.le

theorem attained (m : ℕ) (hm : 1 ≤ m) :
    ∃ k ξ : ℤ, Odd k ∧ |(k : ℚ) / 2 ^ m - ξ / 3 ^ 7| = 1 / (2 ^ m * 3 ^ 7) := by
  obtain ⟨u, v, huv⟩ : IsCoprime ((2 : ℤ) ^ m) (3 ^ 7) := IsCoprime.pow ⟨-1, 1, by norm_num⟩
  have hv : Odd v := by
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h' := huv
    rw [hn, pow_succ, show u * (2 ^ n * 2) = 2 * (u * 2 ^ n) by ring,
      show (3 : ℤ) ^ 7 = 2187 by norm_num] at h'
    generalize u * 2 ^ n = W at h'
    rw [Int.odd_iff]; omega
  refine ⟨v, -u, hv, ?_⟩
  have hq := congrArg (Int.cast : ℤ → ℚ) huv
  push_cast at hq
  have h2 : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hpos : (0 : ℚ) < 2 ^ m * 3 ^ 7 := by positivity
  rw [Int.cast_neg]
  have e : (v : ℚ) / 2 ^ m - -(u : ℚ) / 3 ^ 7 = 1 / (2 ^ m * 3 ^ 7) := by
    rw [eq_div_iff hpos.ne']
    calc ((v : ℚ) / 2 ^ m - -u / 3 ^ 7) * (2 ^ m * 3 ^ 7)
        = (v : ℚ) * 3 ^ 7 * (2 ^ m / 2 ^ m) + (u : ℚ) * 2 ^ m := by ring
      _ = 1 := by rw [div_self h2, mul_one]; linear_combination hq
  rw [e, abs_of_pos (by positivity)]

end CollatzConjecture.ResonanceSeparation
