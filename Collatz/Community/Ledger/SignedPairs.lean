import Mathlib
import Collatz.Community.Ledger.TerrasRounds

/-!
# The signed-pair form of the block score (brief §5 B)

With `X_i = 2·[T^i x odd] - 1`, the score of a block of length `ℓ` is
`F_ℓ(x) = -ℓ + 2 ∑_{i<j<ℓ} X_i X_j`. `signed_form` shows
`F_ℓ(x) = (2 J_ℓ(x) - ℓ)^2 - 2ℓ`, `J_ℓ = oddCount ℓ x`: the signed correlations of a block are
exactly the squared odd-count excess. For `ℓ = 64`: `F(x) = (2J - 64)^2 - 128`, so
`P_k = ∑_a w_k(a) F(a) = ∑_a w_k(a) (2 J_64(a) - 64)^2 - 128 ∑_a w_k(a)`.
-/

namespace CollatzConjecture.SignedPairs


open Finset CollatzConjecture.SignedPrefixGate

theorem sq_sum_pm (X : ℕ → ℤ) (h : ∀ i, X i ^ 2 = 1) : ∀ n : ℕ,
    (∑ i ∈ range n, X i) ^ 2 = n + 2 * ∑ j ∈ range n, ∑ i ∈ range j, X i * X j
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, sum_range_succ (fun j => ∑ i ∈ range j, X i * X j), add_sq,
      sq_sum_pm X h n, h, ← sum_mul]
    push_cast
    ring

theorem oddCount_eq_sum : ∀ ℓ z : ℕ, oddCount ℓ z = ∑ i ∈ range ℓ, shortcutStep^[i] z % 2
  | 0, z => by simp [oddCount]
  | ℓ + 1, z => by
    rw [oddCount, sum_range_succ', oddCount_eq_sum ℓ (shortcutStep z)]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    by_cases hz : Even z
    · rw [if_pos hz, Nat.even_iff.mp hz]; ring
    · rw [if_neg hz, Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hz)]; ring

theorem signed_form (ℓ x : ℕ) :
    -(ℓ : ℤ) + 2 * ∑ j ∈ range ℓ, ∑ i ∈ range j,
        (2 * ((shortcutStep^[i] x % 2 : ℕ) : ℤ) - 1) * (2 * ((shortcutStep^[j] x % 2 : ℕ) : ℤ) - 1) =
      (2 * (oddCount ℓ x : ℤ) - ℓ) ^ 2 - 2 * ℓ := by
  set X : ℕ → ℤ := fun i => 2 * ((shortcutStep^[i] x % 2 : ℕ) : ℤ) - 1 with hX
  have h : ∀ i, X i ^ 2 = 1 := by
    intro i
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[i] x) with h0 | h1
    · show (2 * ((shortcutStep^[i] x % 2 : ℕ) : ℤ) - 1) ^ 2 = 1
      rw [h0]; norm_num
    · show (2 * ((shortcutStep^[i] x % 2 : ℕ) : ℤ) - 1) ^ 2 = 1
      rw [h1]; norm_num
  have hs := sq_sum_pm X h ℓ
  have hsum : ∑ i ∈ range ℓ, X i = 2 * (oddCount ℓ x : ℤ) - ℓ := by
    rw [oddCount_eq_sum, hX]
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [hsum] at hs
  show -(ℓ : ℤ) + 2 * ∑ j ∈ range ℓ, ∑ i ∈ range j, X i * X j = _
  linarith

end CollatzConjecture.SignedPairs
