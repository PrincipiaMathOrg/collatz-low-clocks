import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage28
import Collatz.Community.Ledger.BPeelMergeStage29
import Collatz.Community.Ledger.BPeelMergeStage30

/-! [lean-i] lean-d9e43b7b3385 stage31 BACKUP do-not-submit until
stages28-30 landed: final assembly v5 for part_done / the
run-boundary consumer: stage28 final_summary_v4 together with
val1 mod729 and mod243 peel preservation. Corrected form only:
v3 = -1, guarded merge; unguarded merge and any Gamma
conclusion are NOT established. mu0.525 paper+finite NOT Lean. -/

namespace CollatzConjecture.BPeelMergeStage31

open CollatzConjecture.BPeelMergeStage28
open CollatzConjecture.BPeelMergeStage29
open CollatzConjecture.BPeelMergeStage30


theorem final_summary_v5 :
    (((((∀ k e : ℕ, Odd e → 1 ≤ k →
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
    (∀ m b k : ℕ, m = 2 ^ k * b → m % 243 ≠ 0 → b % 243 ≠ 0)) :=
  ⟨final_summary_v4, ⟨val1_mod729,
      fun b i hi => peel_sum_mod243 hi,
      fun m b k h hm => mod243_ne_zero_of_dyadic h hm⟩⟩

end CollatzConjecture.BPeelMergeStage31
