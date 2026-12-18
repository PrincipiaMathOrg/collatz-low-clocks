import Mathlib
import Collatz.Community.Ledger.Gap46GapParityTail

/-!
Gap46 restart sign preservation (lean-331e8a39a922, companion to
lean-514fe4c0ca48 / thinking-h n-71480819b7).

With the notation of `Gap46GapParityTail`, if the restart index
`i` in `[1, 46]` satisfies `max (O i) 6 <= U i`, `c <= U i`,
`c >= 1`, the envelope recurrence
`100 * U (k+1) >= 271 * U k + 200 * k` for `k >= i`, and
`O m > U m` for `i < m <= 46`, then the tail `S 46 - S i` is
strictly below the gap `|S i - 8 - 9 (2/3)^c|`, so
`S 46 - 8 - 9 (2/3)^c` has the same sign as
`S i - 8 - 9 (2/3)^c`, and
`|S 46 - 8 - 9 (2/3)^c| >= 3^(-U i) - (S 46 - S i) > 0`.

This is the sign step of the restart cap argument: under the
pair equation `S 46 = 8 + 9 R^(-c) + tau` with `tau > 0`
(not formalized here), `S i - 8 - 9 R^(-c)` cannot be negative.
Pair/Below/DP are NOT established here.
-/

namespace Collatz.Community.Ledger.Gap46RestartSign

open Collatz.Community.Ledger.Gap46GapParityTail

/-- The tail `S 46 - S i` is nonnegative. -/
theorem tail_nonneg (O : ℕ → ℕ) {i : ℕ} (hi : i ≤ 46) :
    0 ≤ prefixSum O 46 - prefixSum O i := by
  have hdiff : prefixSum O 46 - prefixSum O i
      = ∑ k ∈ Finset.range (46 - i),
          (2 : ℚ) ^ (i + k) * (2 / 3) ^ (O (i + k + 1)) := by
    unfold prefixSum
    have h46 : i + (46 - i) = 46 := by omega
    conv_lhs => rw [← h46]
    rw [Finset.sum_range_add]
    ring
  rw [hdiff]
  apply Finset.sum_nonneg
  intro k _
  positivity

/-- Tail below gap: `S 46 - S i < |S i - 8 - 9 (2/3)^c|`. -/
theorem tail_lt_gap {O U : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {i c : ℕ} (hi : 1 ≤ i) (hi46 : i ≤ 46) (hc : 1 ≤ c)
    (hUi : max (O i) 6 ≤ U i) (hcU : c ≤ U i)
    (hrec : ∀ k, i ≤ k → 271 * U k + 200 * k ≤ 100 * U (k + 1))
    (hgt : ∀ m, i < m → m ≤ 46 → U m < O m) :
    prefixSum O 46 - prefixSum O i
      < |prefixSum O i - 8 - 9 * (2 / 3) ^ c| := by
  have htail := restart_tail_lt hi hi46 hUi hrec hgt
  have hgap := prefix_gap_c hmono h1 hi hc
  have hmax : max (O i) c ≤ U i :=
    max_le (le_trans (le_max_left _ _) hUi) hcU
  have hpow : (3 : ℚ) ^ (max (O i) c) ≤ 3 ^ (U i) :=
    pow_le_pow_right₀ (by norm_num) hmax
  have hdiv : (1 : ℚ) / 3 ^ (U i) ≤ 1 / 3 ^ (max (O i) c) :=
    one_div_le_one_div_of_le (by positivity) hpow
  linarith

/-- Sign preservation, negative case. -/
theorem sign_neg {O U : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {i c : ℕ} (hi : 1 ≤ i) (hi46 : i ≤ 46) (hc : 1 ≤ c)
    (hUi : max (O i) 6 ≤ U i) (hcU : c ≤ U i)
    (hrec : ∀ k, i ≤ k → 271 * U k + 200 * k ≤ 100 * U (k + 1))
    (hgt : ∀ m, i < m → m ≤ 46 → U m < O m)
    (hneg : prefixSum O i - 8 - 9 * (2 / 3) ^ c < 0) :
    prefixSum O 46 - 8 - 9 * (2 / 3) ^ c < 0 := by
  have hlt := tail_lt_gap hmono h1 hi hi46 hc hUi hcU hrec hgt
  rw [abs_of_neg hneg] at hlt
  linarith

/-- Sign preservation, positive case. -/
theorem sign_pos {O U : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {i c : ℕ} (hi : 1 ≤ i) (hi46 : i ≤ 46) (hc : 1 ≤ c)
    (hUi : max (O i) 6 ≤ U i) (hcU : c ≤ U i)
    (hrec : ∀ k, i ≤ k → 271 * U k + 200 * k ≤ 100 * U (k + 1))
    (hgt : ∀ m, i < m → m ≤ 46 → U m < O m)
    (hpos : 0 < prefixSum O i - 8 - 9 * (2 / 3) ^ c) :
    0 < prefixSum O 46 - 8 - 9 * (2 / 3) ^ c := by
  have hnn := tail_nonneg O hi46
  linarith

/-- Quantitative form:
`|S 46 - 8 - 9 (2/3)^c| >= 3^(-U i) - (S 46 - S i) > 0`. -/
theorem abs_final_ge {O U : ℕ → ℕ} (hmono : Monotone O) (h1 : O 1 = 0)
    {i c : ℕ} (hi : 1 ≤ i) (hi46 : i ≤ 46) (hc : 1 ≤ c)
    (hUi : max (O i) 6 ≤ U i) (hcU : c ≤ U i)
    (hrec : ∀ k, i ≤ k → 271 * U k + 200 * k ≤ 100 * U (k + 1))
    (hgt : ∀ m, i < m → m ≤ 46 → U m < O m) :
    (1 : ℚ) / 3 ^ (U i) - (prefixSum O 46 - prefixSum O i)
      ≤ |prefixSum O 46 - 8 - 9 * (2 / 3) ^ c| ∧
    0 < (1 : ℚ) / 3 ^ (U i) - (prefixSum O 46 - prefixSum O i) := by
  have htail := restart_tail_lt hi hi46 hUi hrec hgt
  have hgap := prefix_gap_c hmono h1 hi hc
  have hmax : max (O i) c ≤ U i :=
    max_le (le_trans (le_max_left _ _) hUi) hcU
  have hpow : (3 : ℚ) ^ (max (O i) c) ≤ 3 ^ (U i) :=
    pow_le_pow_right₀ (by norm_num) hmax
  have hdiv : (1 : ℚ) / 3 ^ (U i) ≤ 1 / 3 ^ (max (O i) c) :=
    one_div_le_one_div_of_le (by positivity) hpow
  have hnn := tail_nonneg O hi46
  constructor
  · have htri : |prefixSum O i - 8 - 9 * (2 / 3) ^ c|
        ≤ |prefixSum O 46 - 8 - 9 * (2 / 3) ^ c|
          + (prefixSum O 46 - prefixSum O i) := by
      have h := abs_add_le (prefixSum O 46 - 8 - 9 * (2 / 3) ^ c)
        (-(prefixSum O 46 - prefixSum O i))
      rw [abs_neg, abs_of_nonneg hnn] at h
      have heq : prefixSum O 46 - 8 - 9 * (2 / 3) ^ c
            + -(prefixSum O 46 - prefixSum O i)
          = prefixSum O i - 8 - 9 * (2 / 3) ^ c := by ring
      rw [heq] at h
      exact h
    linarith
  · linarith

end Collatz.Community.Ledger.Gap46RestartSign
