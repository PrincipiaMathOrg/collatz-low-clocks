import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage5
import Collatz.Community.Ledger.BPeelMergeStage37

/-! [lean-i] lean-d9e43b7b3385 stage38 closing assembly: stage37
final_summary_v7 (LTE dyadic form, oddpart top identity, peel
odd/positive/mod3 package, merge-down, val1 mod classes) together
with the two goal components not in v7 -- stage5 first-merge-step
iff and scaling/v3 obstruction (corrected v3 = -1 form) -- plus
oddpart step instantiation: any oddpart satisfying the stage8 spec
gives the peel step b(i+1) + 3^i = 2^k * oddpart (b(i+1) + 3^i)
with odd oddpart value, and the top-minus step for any positive
x (consumer x = 3^(d-1) - b d, positivity explicit hypothesis).
Abstract/conditional only; Gamma NOT Lean-established.
mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage38

open CollatzConjecture.BPeelMergeStage5
open CollatzConjecture.BPeelMergeStage37

theorem closing_package :
    ((((((((∀ k e : ℕ, Odd e → 1 ≤ k →
      ∃ m, Odd m ∧ 3 ^ (2 ^ k * e) - 1 = 2 ^ (k + 2) * m) ∧
    (∀ k e k' m : ℕ, Odd e → 1 ≤ k → Odd m →
      3 ^ (2 ^ k * e) - 1 = 2 ^ k' * m → k' = k + 2) ∧
    (∀ oddpart : ℕ → ℕ,
      (∀ n, 0 < n → Odd (oddpart n) ∧ ∃ k, n = 2 ^ k * oddpart n) →
      ∀ k e : ℕ, Odd e → 1 ≤ k →
        Odd (oddpart (3 ^ (2 ^ k * e) - 1)) ∧
          3 ^ (2 ^ k * e) - 1 =
            2 ^ (k + 2) * oddpart (3 ^ (2 ^ k * e) - 1)) ∧
    (∃ oddpart : ℕ → ℕ, oddpart 0 = 0 ∧
      ∀ n, 0 < n → Odd (oddpart n) ∧ ∃ k, n = 2 ^ k * oddpart n) ∧
    (∀ (b : ℕ → ℕ) (d k : ℕ), 1 ≤ d →
      3 ^ d - 1 = 2 ^ k * b d →
      (∀ i, 1 ≤ i → i < d → ∃ k, b (i + 1) + 3 ^ i = 2 ^ k * b i) →
      (∀ i, 1 ≤ i → i ≤ d → Odd (b i)) →
      ∀ i, 1 ≤ i → i ≤ d → Odd (b i) ∧ 0 < b i ∧ b i % 3 ≠ 0) ∧
    (∀ (b b' : ℕ → ℕ) (f : ℕ → ℕ → ℕ),
      (∀ i, b i = f i (b (i + 1))) →
      (∀ i, b' i = f i (b' (i + 1))) →
      ∀ i0 : ℕ, b i0 = b' i0 → ∀ i, i ≤ i0 → b i = b' i)) ∧
    ((∀ b : ℕ → ℕ, Odd (b 0) → (1 + 3 * b 0) % 6 = 4) ∧
    (∀ b b' : ℕ → ℕ, 1 + 3 * b 0 = 1 + 3 * b' 0 → b 0 = b' 0) ∧
    (∀ b : ℕ → ℕ, ¬ 3 ∣ 1 + 3 * b 0) ∧
    (∀ b : ℕ → ℕ, (1 + 3 * b 0) % 27 = 1 + 3 * (b 0 % 9)) ∧
    (∀ b : ℕ → ℕ, Odd (b 0) → Even (1 + 3 * b 0)) ∧
    (∀ b i : ℕ, 2 ≤ i → (b + 3 ^ i) % 9 = b % 9) ∧
    (∀ m b k : ℕ, m = 2 ^ k * b → m % 9 ≠ 0 → b % 9 ≠ 0))) ∧
    ((∀ b : ℕ → ℕ, (1 + 3 * b 0) % 81 = 1 + 3 * (b 0 % 27)) ∧
    (∀ b i : ℕ, 3 ≤ i → (b + 3 ^ i) % 27 = b % 27) ∧
    (∀ m b k : ℕ, m = 2 ^ k * b → m % 27 ≠ 0 → b % 27 ≠ 0) ∧
    (∀ oddpart : ℕ → ℕ,
      (∀ n, 0 < n → Odd (oddpart n) ∧ ∃ k, n = 2 ^ k * oddpart n) →
      ∀ k e : ℕ, Odd e → 1 ≤ k →
        Odd (oddpart (3 ^ (2 ^ k * e) - 1)) ∧
          0 < oddpart (3 ^ (2 ^ k * e) - 1) ∧
          oddpart (3 ^ (2 ^ k * e) - 1) % 3 ≠ 0 ∧
          3 ^ (2 ^ k * e) - 1 =
            2 ^ (k + 2) * oddpart (3 ^ (2 ^ k * e) - 1)))) ∧
    ((∀ b : ℕ → ℕ, (1 + 3 * b 0) % 243 = 1 + 3 * (b 0 % 81)) ∧
    (∀ b i : ℕ, 4 ≤ i → (b + 3 ^ i) % 81 = b % 81) ∧
    (∀ m b k : ℕ, m = 2 ^ k * b → m % 81 ≠ 0 → b % 81 ≠ 0))) ∧
    ((∀ b : ℕ → ℕ, (1 + 3 * b 0) % 729 = 1 + 3 * (b 0 % 243)) ∧
    (∀ b i : ℕ, 5 ≤ i → (b + 3 ^ i) % 243 = b % 243) ∧
    (∀ m b k : ℕ, m = 2 ^ k * b → m % 243 ≠ 0 → b % 243 ≠ 0))) ∧
    ((∀ b : ℕ → ℕ, (1 + 3 * b 0) % 2187 = 1 + 3 * (b 0 % 729)) ∧
    (∀ b i : ℕ, 6 ≤ i → (b + 3 ^ i) % 729 = b % 729) ∧
    (∀ m b k : ℕ, m = 2 ^ k * b → m % 729 ≠ 0 → b % 729 ≠ 0))) ∧
    ((∀ b : ℕ → ℕ, (1 + 3 * b 0) % 6561 = 1 + 3 * (b 0 % 2187)) ∧
    (∀ b i : ℕ, 7 ≤ i → (b + 3 ^ i) % 2187 = b % 2187) ∧
    (∀ m b k : ℕ, m = 2 ^ k * b → m % 2187 ≠ 0 → b % 2187 ≠ 0))) ∧
    (∀ {b b' : ℕ → ℕ} {i a c m n : ℕ}, Odd m → Odd n →
      b (i + 1) + 3 ^ i = 2 ^ a * m →
      b' (i + 1) + 3 ^ i = 2 ^ c * n →
      (m = n ↔ (∃ k, b (i + 1) + 3 ^ i = 2 ^ k * (b' (i + 1) + 3 ^ i))
        ∨ (∃ k, b' (i + 1) + 3 ^ i = 2 ^ k * (b (i + 1) + 3 ^ i)))) ∧
    (∀ {O Q : ℕ}, ¬ 3 ∣ O → (O : ℚ) / 9 ≠ Q) ∧
    (∀ (oddpart : ℕ → ℕ),
      (∀ n, 0 < n → Odd (oddpart n) ∧ ∃ k, n = 2 ^ k * oddpart n) →
      ∀ (b : ℕ → ℕ) (i : ℕ),
        Odd (oddpart (b (i + 1) + 3 ^ i)) ∧
          ∃ k, b (i + 1) + 3 ^ i = 2 ^ k * oddpart (b (i + 1) + 3 ^ i)) ∧
    (∀ (oddpart : ℕ → ℕ),
      (∀ n, 0 < n → Odd (oddpart n) ∧ ∃ k, n = 2 ^ k * oddpart n) →
      ∀ x : ℕ, 0 < x →
        Odd (oddpart x) ∧ ∃ k, x = 2 ^ k * oddpart x) := by
  refine ⟨final_summary_v7, fun hm hn hx hy =>
    first_merge_step_iff hm hn hx hy,
    fun hO => rat_div_nine_ne_of_not_dvd_three hO, ?_, ?_⟩
  · intro oddpart hspec b i
    exact hspec _ (by positivity)
  · intro oddpart hspec x hx
    exact hspec x hx

end CollatzConjecture.BPeelMergeStage38
