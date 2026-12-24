import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage1
import Collatz.Community.Ledger.BPeelMergeStage2

/-! [lean-i] lean-d9e43b7b3385 stage3 BACKUP do-not-submit until
stages1,2 landed: mod-3 nonvanishing down the peel and the
first-merge-step iff. Consumer hypotheses: `b d % 3 != 0`
(from `3^d - 1 = 2 mod 3` and dyadic division) and the peel
step `b (i+1) + 3^i = 2^k * b i` for `1 <= i < d` (i.e.
`b i = oddpart (b (i+1) + 3^i)`), giving `b i % 3 != 0` for
all `1 <= i <= d`. Merge iff: two positive integers with
dyadic decompositions have the same odd part iff one is a
dyadic multiple of the other. Abstract only; oddpart/LTE
instantiation and Gamma NOT established by this file. -/

namespace CollatzConjecture.BPeelMergeStage3

open CollatzConjecture.BPeelMergeStage1
open CollatzConjecture.BPeelMergeStage2

theorem mod3_ne_zero_down {b : ℕ → ℕ} {d : ℕ}
    (hd : b d % 3 ≠ 0)
    (hstep : ∀ i, 1 ≤ i → i < d → ∃ k, b (i + 1) + 3 ^ i = 2 ^ k * b i) :
    ∀ i, 1 ≤ i → i ≤ d → b i % 3 ≠ 0 := by
  have key : ∀ k i, i + k = d → 1 ≤ i → b i % 3 ≠ 0 := by
    intro k
    induction k with
    | zero =>
        intro i hi _
        simp at hi
        rw [hi]; exact hd
    | succ k ih =>
        intro i hi hi1
        have hnext : b (i + 1) % 3 ≠ 0 := ih (i + 1) (by omega) (by omega)
        obtain ⟨k', hk'⟩ := hstep i hi1 (by omega)
        have hsum : (b (i + 1) + 3 ^ i) % 3 ≠ 0 := by
          rw [peel_sum_mod3 hi1]; exact hnext
        exact mod3_ne_zero_of_dyadic hk' hsum
  intro i hi1 hid
  exact key (d - i) i (by omega) hi1

theorem merge_iff {x y a b m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hx : x = 2 ^ a * m) (hy : y = 2 ^ b * n) :
    m = n ↔ (∃ k, x = 2 ^ k * y) ∨ (∃ k, y = 2 ^ k * x) := by
  constructor
  · intro hmn
    subst hmn
    rcases le_total b a with hba | hab
    · exact Or.inl ⟨a - b, (dyadic_same_oddpart hx hy).1 hba⟩
    · exact Or.inr ⟨b - a, (dyadic_same_oddpart hx hy).2 hab⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · have h : 2 ^ a * m = 2 ^ (k + b) * n := by
        rw [← hx, hk, hy, ← mul_assoc, ← pow_add]
      exact (dyadic_unique hm hn h).2
    · have h : 2 ^ b * n = 2 ^ (k + a) * m := by
        rw [← hy, hk, hx, ← mul_assoc, ← pow_add]
      exact ((dyadic_unique hn hm h).2).symm

end CollatzConjecture.BPeelMergeStage3
