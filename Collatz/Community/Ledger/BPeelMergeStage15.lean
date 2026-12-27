import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage7
import Collatz.Community.Ledger.BPeelMergeStage8
import Collatz.Community.Ledger.BPeelMergeStage13
import Collatz.Community.Ledger.BPeelMergeStage14

/-! [lean-i] lean-d9e43b7b3385 stage15 BACKUP do-not-submit until
stages7,8,13,14 landed: final summary package for part_done /
run-boundary consumer: LTE dyadic form (stage13), oddpart
top-of-peel identity (stage14), oddpart existence (stage8),
peel odd/pos/mod3 package (stage7). Corrected form only:
v3 = -1, guarded merge; the unguarded merge and any Gamma
conclusion are NOT established. mu0.52 paper+finite NOT Lean;
mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage15

open CollatzConjecture.BPeelMergeStage7
open CollatzConjecture.BPeelMergeStage8
open CollatzConjecture.BPeelMergeStage13
open CollatzConjecture.BPeelMergeStage14


theorem final_summary :
    (∀ k e : ℕ, Odd e → 1 ≤ k →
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
      ∀ i0 : ℕ, b i0 = b' i0 → ∀ i, i ≤ i0 → b i = b' i) :=
  ⟨fun k e he hk => lte_package he hk,
    fun k e k' m he hk hm h => lte_dyadic_exp_eq he hk hm h,
    fun oddpart hspec k e he hk =>
      oddpart_three_pow_sub_one hspec he hk,
    exists_oddpart,
    fun b d k hd htop hstep hodd => peel_package hd htop hstep hodd,
    fun b b' f hb hb' i0 h0 => peel_merge_down hb hb' h0⟩

end CollatzConjecture.BPeelMergeStage15
