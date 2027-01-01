import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage2
import Collatz.Community.Ledger.BPeelMergeStage6
import Collatz.Community.Ledger.BPeelMergeStage12

/-! [lean-i] lean-d9e43b7b3385 stage13 BACKUP do-not-submit until
stages2,6,12 landed: final LTE package. For `d = 2^k * e` with
`e` odd and `k ≥ 1`, `3^d - 1 = 2^(k+2) * odd` (stage12 with
`k = j + 1`), and by stage2 uniqueness any dyadic decomposition
of `3^d - 1` has exponent exactly `k + 2`; together with stage6
(odd `d`: exponent exactly 1) this is the full
`v2 (3^d - 1) = 2 + v2 d` for even `d`, in dyadic form, with
odd part `b_d` the odd factor. Abstract only; Gamma NOT
established by this file. mu0.52 paper+finite NOT Lean;
mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage13

open CollatzConjecture.BPeelMergeStage2
open CollatzConjecture.BPeelMergeStage12

theorem lte_package {k e : ℕ} (he : Odd e) (hk : 1 ≤ k) :
    ∃ m, Odd m ∧ 3 ^ (2 ^ k * e) - 1 = 2 ^ (k + 2) * m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm, h⟩ := lte_dyadic_form j e he
  refine ⟨m, hm, ?_⟩
  have hexp : j + 3 = j + 1 + 2 := by ring
  rwa [hexp] at h

theorem lte_dyadic_exp_eq {k e k' m : ℕ} (he : Odd e) (hk : 1 ≤ k)
    (hm : Odd m) (h : 3 ^ (2 ^ k * e) - 1 = 2 ^ k' * m) :
    k' = k + 2 := by
  obtain ⟨m', hm', h'⟩ := lte_package he hk
  have hEq : 2 ^ k' * m = 2 ^ (k + 2) * m' := by rw [← h, h']
  exact (dyadic_unique hm hm' hEq).1

/-- Any positive even `d` in dyadic form `d = 2^k * e`, `e` odd
(stage2), has `k ≥ 1` and the LTE exponent `k + 2`. -/
theorem lte_of_even {d : ℕ} (hd : 0 < d) (heven : Even d) :
    ∃ k e m, 1 ≤ k ∧ Odd e ∧ d = 2 ^ k * e ∧
      Odd m ∧ 3 ^ d - 1 = 2 ^ (k + 2) * m := by
  obtain ⟨k, e, he, rfl⟩ := dyadic_exists d hd
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · obtain ⟨u, hu⟩ := he
      obtain ⟨v, hv⟩ := heven
      simp only [pow_zero, one_mul] at hv
      omega
    · exact hpos
  obtain ⟨m, hm, h⟩ := lte_package he hk
  exact ⟨k, e, m, hk, he, rfl, hm, h⟩

end CollatzConjecture.BPeelMergeStage13
