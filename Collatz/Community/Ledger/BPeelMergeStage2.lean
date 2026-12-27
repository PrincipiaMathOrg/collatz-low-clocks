import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage1

/-! [lean-i] lean-d9e43b7b3385 stage2 BACKUP do-not-submit until
stage1 landed: dyadic decomposition existence and uniqueness,
the oddpart foundation for the b-peel. Every positive `n` is
`2^k * m` with `m` odd, and the pair `(k, m)` is unique; so
`oddpart n := m` and `v2 n := k` are well-defined for the
consumer instantiation `b_d = oddpart (3^d - 1)`,
`v2 (3^d - 1) = 2 + v2 d` (LTE, still a later-stage input).
Abstract only; b-peel/Gamma NOT established by this file. -/

namespace CollatzConjecture.BPeelMergeStage2

theorem dyadic_exists : ∀ n, 0 < n → ∃ k m, Odd m ∧ n = 2 ^ k * m := by
  have bounded : ∀ N n, n ≤ N → 0 < n → ∃ k m, Odd m ∧ n = 2 ^ k * m := by
    intro N
    induction N with
    | zero =>
        intro n hn hpos
        omega
    | succ N ih =>
        intro n hn hpos
        rcases Nat.even_or_odd n with heven | hodd
        · obtain ⟨q, hq⟩ := heven
          have hqpos : 0 < q := by omega
          have hqle : q ≤ N := by omega
          obtain ⟨k, m, hm, hqm⟩ := ih q hqle hqpos
          refine ⟨k + 1, m, hm, ?_⟩
          calc n = 2 * q := by omega
            _ = 2 * (2 ^ k * m) := by rw [hqm]
            _ = 2 ^ (k + 1) * m := by rw [pow_succ']; ring
        · exact ⟨0, n, hodd, by simp⟩
  intro n hpos
  exact bounded n n le_rfl hpos

theorem dyadic_unique {a b m n : ℕ} (hm : Odd m) (hn : Odd n)
    (h : 2 ^ a * m = 2 ^ b * n) : a = b ∧ m = n := by
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hn
  rcases le_total a b with hab | hba
  · have hmn : m = 2 ^ (b - a) * n := by
      have h2 : 2 ^ a * m = 2 ^ a * (2 ^ (b - a) * n) := by
        rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hab]
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
    by_cases hba' : a = b
    · exact ⟨hba', by rw [hmn, hba']; simp⟩
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, b - a = j + 1 := ⟨b - a - 1, by omega⟩
      rw [hj, pow_succ'] at hmn
      have hmeven : m = 2 * (2 ^ j * n) := by rw [hmn]; ring
      omega
  · have hnm : n = 2 ^ (a - b) * m := by
      have h2 : 2 ^ b * n = 2 ^ b * (2 ^ (a - b) * m) := by
        rw [← h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hba]
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
    by_cases hab' : a = b
    · exact ⟨hab', by rw [hnm, hab']; simp⟩
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, a - b = j + 1 := ⟨a - b - 1, by omega⟩
      rw [hj, pow_succ'] at hnm
      have hneven : n = 2 * (2 ^ j * m) := by rw [hnm]; ring
      omega

end CollatzConjecture.BPeelMergeStage2
