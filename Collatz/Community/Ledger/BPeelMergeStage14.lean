import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage8
import Collatz.Community.Ledger.BPeelMergeStage13

/-! [lean-i] lean-d9e43b7b3385 stage14 BACKUP do-not-submit until
stages8,13 landed: oddpart instantiation at `3^d - 1`. For any
`oddpart` satisfying the stage8 spec and even `d = 2^k * e`
(`e` odd, `k ≥ 1`), LTE (stage13) plus stage8 uniqueness give
`3^d - 1 = 2^(k+2) * oddpart (3^d - 1)` with the oddpart odd:
the top-of-peel identity `3^d - 1 = 2^(k+2) * b_d` for
`b_d := oddpart (3^d - 1)`, feeding the stage7 peel package.
Abstract only; Gamma NOT established by this file.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage14

open CollatzConjecture.BPeelMergeStage8
open CollatzConjecture.BPeelMergeStage13

theorem oddpart_three_pow_sub_one {oddpart : ℕ → ℕ}
    (hspec : ∀ n, 0 < n → Odd (oddpart n) ∧
      ∃ k, n = 2 ^ k * oddpart n)
    {k e : ℕ} (he : Odd e) (hk : 1 ≤ k) :
    Odd (oddpart (3 ^ (2 ^ k * e) - 1)) ∧
      3 ^ (2 ^ k * e) - 1 = 2 ^ (k + 2) * oddpart (3 ^ (2 ^ k * e) - 1) := by
  obtain ⟨m, hm, h⟩ := lte_package he hk
  have hpos : 0 < 3 ^ (2 ^ k * e) - 1 := by
    have hepos : 1 ≤ e := by
      obtain ⟨u, hu⟩ := he
      omega
    have h3 : 3 ≤ 3 ^ (2 ^ k * e) := by
      calc (3 : ℕ) = 3 ^ 1 := by ring
        _ ≤ 3 ^ (2 ^ k * e) :=
            Nat.pow_le_pow_right (by norm_num)
              (Nat.one_le_iff_ne_zero.mpr
                (Nat.mul_ne_zero (by positivity) (by omega)))
    omega
  obtain ⟨hodd, -, -⟩ := hspec _ hpos
  have hEq : oddpart (3 ^ (2 ^ k * e) - 1) = m := by
    rw [h]
    exact oddpart_dyadic_mul hspec hm
  refine ⟨hodd, ?_⟩
  rw [hEq]
  exact h

end CollatzConjecture.BPeelMergeStage14
