import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage15
import Collatz.Community.Ledger.BPeelMergeStage16
import Collatz.Community.Ledger.BPeelMergeStage17
import Collatz.Community.Ledger.BPeelMergeStage18
import Collatz.Community.Ledger.BPeelMergeStage19
import Collatz.Community.Ledger.BPeelMergeStage20

/-! [lean-i] lean-d9e43b7b3385 stage21 BACKUP do-not-submit until
stages15-20 landed: final assembly v2 for part_done / the
run-boundary consumer: stage15 final_summary (LTE dyadic form,
oddpart top-of-peel, oddpart existence, peel package) together
with val1 mod6/mod9/mod27 classification, val1 injectivity and
parity, and mod9 peel preservation. Corrected form only:
v3 = -1, guarded merge; unguarded merge and any Gamma
conclusion are NOT established. mu0.52 paper+finite NOT Lean;
mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage21

open CollatzConjecture.BPeelMergeStage15
open CollatzConjecture.BPeelMergeStage16
open CollatzConjecture.BPeelMergeStage17
open CollatzConjecture.BPeelMergeStage18
open CollatzConjecture.BPeelMergeStage19
open CollatzConjecture.BPeelMergeStage20


theorem final_summary_v2 :
    ((∀ k e : ℕ, Odd e → 1 ≤ k →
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
    (∀ m b k : ℕ, m = 2 ^ k * b → m % 9 ≠ 0 → b % 9 ≠ 0)) :=
  ⟨final_summary, ⟨fun b h => val1_mod6_of_b0_odd h,
      fun b b' h => b0_eq_of_val1_eq h,
      val1_not_dvd_three,
      val1_mod27,
      fun b h => val1_even_of_b0_odd h,
      fun b i hi => peel_sum_mod9 hi,
      fun m b k h hm => mod9_ne_zero_of_dyadic h hm⟩⟩

end CollatzConjecture.BPeelMergeStage21
