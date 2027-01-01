import Mathlib
import Collatz.Community.Ledger.SignedPrefixGate
import Collatz.Community.Ledger.TenHalvingMerger

/-!
# The signed expansion of the block cost (assignment B of n-a9bd8a5d1a)

`T = shortcutStep`, `X_i(x) = 2·(T^i x mod 2) - 1 ∈ {±1}`. Then
* `oddCount_eq_sum`: `oddCount ℓ x = ∑_{i<ℓ} (T^i x mod 2)`;
* `disc_eq_sum`: `2·oddCount ℓ x - ℓ = ∑_{i<ℓ} X_i(x)`;
* `cost_expansion`: `(2·oddCount ℓ x - ℓ)^2 - 2ℓ = -ℓ + 2 ∑_{i<j<ℓ} X_i X_j`;
  for `ℓ = 64` (`cost_64`) this is `F(x) = W^2 - 128 = -64 + 2 ∑_{i<j<64} X_i X_j`.
-/

namespace CollatzConjecture.BlockCostExpansion

open Finset Function CollatzConjecture.SignedPrefixGate

/-- The sign of date `i`: `+1` odd, `-1` even. -/
def X (x i : ℕ) : ℤ := 2 * ((shortcutStep^[i] x % 2 : ℕ) : ℤ) - 1

theorem X_sq (x i : ℕ) : X x i ^ 2 = 1 := by
  unfold X
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i] x) with h | h <;> rw [h] <;> norm_num

theorem oddCount_eq_sum : ∀ (ℓ x : ℕ),
    oddCount ℓ x = ∑ i ∈ range ℓ, shortcutStep^[i] x % 2
  | 0, x => by simp [oddCount]
  | ℓ + 1, x => by
    rw [sum_range_succ']
    simp only [iterate_succ_apply, iterate_zero_apply]
    rw [← oddCount_eq_sum ℓ (shortcutStep x)]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [oddCount, if_pos (Nat.even_iff.mpr h), h]; omega
    · have ne : ¬ Even x := by rw [Nat.even_iff]; omega
      rw [oddCount, if_neg ne, h]; omega

theorem disc_eq_sum (ℓ x : ℕ) :
    2 * (oddCount ℓ x : ℤ) - ℓ = ∑ i ∈ range ℓ, X x i := by
  rw [oddCount_eq_sum]
  push_cast
  unfold X
  rw [sum_sub_distrib, ← mul_sum]
  simp

/-- Square of a sum of signs: `(∑ f)^2 = ℓ + 2 ∑_{i<j<ℓ} f_i f_j`. -/
theorem sq_sum_signs (f : ℕ → ℤ) (hf : ∀ i, f i ^ 2 = 1) : ∀ ℓ : ℕ,
    (∑ i ∈ range ℓ, f i) ^ 2 =
      ℓ + 2 * ∑ j ∈ range ℓ, ∑ i ∈ range j, f i * f j
  | 0 => by simp
  | ℓ + 1 => by
    rw [sum_range_succ, sum_range_succ (fun j => ∑ i ∈ range j, f i * f j), add_sq,
      sq_sum_signs f hf ℓ, hf, ← sum_mul]
    push_cast; ring

/-- **Signed expansion.** `(2·oddCount ℓ x - ℓ)^2 - 2ℓ = -ℓ + 2 ∑_{i<j<ℓ} X_i X_j`. -/
theorem cost_expansion (ℓ x : ℕ) :
    (2 * (oddCount ℓ x : ℤ) - ℓ) ^ 2 - 2 * ℓ =
      -ℓ + 2 * ∑ j ∈ range ℓ, ∑ i ∈ range j, X x i * X x j := by
  rw [disc_eq_sum, sq_sum_signs _ (X_sq x)]; ring

/-- The brief's block cost: `F(x) = W^2 - 128 = -64 + 2 ∑_{i<j<64} X_i X_j`. -/
theorem cost_64 (x : ℕ) :
    (2 * (oddCount 64 x : ℤ) - 64) ^ 2 - 128 =
      -64 + 2 * ∑ j ∈ range 64, ∑ i ∈ range j, X x i * X x j := by
  have := cost_expansion 64 x
  push_cast at this
  linarith

end CollatzConjecture.BlockCostExpansion
