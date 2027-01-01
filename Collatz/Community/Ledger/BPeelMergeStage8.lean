import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage2
import Collatz.Community.Ledger.BPeelMergeStage3

/-! [lean-i] lean-d9e43b7b3385 stage8 BACKUP do-not-submit until
stages2,3 landed: oddpart choice bridge. From stage2 dyadic
existence/uniqueness, there is a function `oddpart : ℕ → ℕ`
with `oddpart 0 = 0` and, for `n > 0`, `Odd (oddpart n)` and
`n = 2^k * oddpart n` for some `k`. Corollaries for any such
function: `oddpart (2^k * m) = m` for odd `m`, and the merge
criterion `oddpart x = oddpart y` iff one of `x, y` is a dyadic
multiple of the other (positive `x, y`). This is the
instantiation bridge for `b_d = oddpart (3^d - 1)` and the peel
recurrence; LTE `v2 (3^d - 1) = 2 + v2 d` is still a separate
input. Abstract only; Gamma NOT established by this file.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage8

open CollatzConjecture.BPeelMergeStage2
open CollatzConjecture.BPeelMergeStage3

theorem exists_oddpart :
    ∃ oddpart : ℕ → ℕ, oddpart 0 = 0 ∧
      ∀ n, 0 < n → Odd (oddpart n) ∧ ∃ k, n = 2 ^ k * oddpart n := by
  have key : ∀ n, ∃ m, (n = 0 ∧ m = 0) ∨
      (Odd m ∧ ∃ k, n = 2 ^ k * m) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨k, m, hm, hnm⟩ := dyadic_exists n hpos
      exact ⟨m, Or.inr ⟨hm, k, hnm⟩⟩
  choose f hf using key
  refine ⟨f, ?_, ?_⟩
  · rcases hf 0 with ⟨-, h0⟩ | ⟨hodd, k, hk⟩
    · exact h0
    · obtain ⟨u, hu⟩ := hodd
      rw [hu] at hk
      have hpos : 0 < 2 ^ k * (2 * u + 1) := by positivity
      omega
  · intro n hpos
    rcases hf n with ⟨hn, -⟩ | h
    · omega
    · exact h

theorem oddpart_dyadic_mul {oddpart : ℕ → ℕ}
    (hspec : ∀ n, 0 < n → Odd (oddpart n) ∧ ∃ k, n = 2 ^ k * oddpart n)
    {k m : ℕ} (hm : Odd m) : oddpart (2 ^ k * m) = m := by
  have hmpos : 0 < m := by obtain ⟨u, hu⟩ := hm; omega
  have hpos : 0 < 2 ^ k * m := by positivity
  obtain ⟨hodd, j, hj⟩ := hspec (2 ^ k * m) hpos
  have hEq : 2 ^ j * oddpart (2 ^ k * m) = 2 ^ k * m := hj.symm
  exact (dyadic_unique hodd hm hEq).2

theorem oddpart_eq_iff {oddpart : ℕ → ℕ}
    (hspec : ∀ n, 0 < n → Odd (oddpart n) ∧ ∃ k, n = 2 ^ k * oddpart n)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    oddpart x = oddpart y ↔
      (∃ k, x = 2 ^ k * y) ∨ (∃ k, y = 2 ^ k * x) := by
  obtain ⟨hoddx, a, ha⟩ := hspec x hx
  obtain ⟨hoddy, b, hb⟩ := hspec y hy
  exact merge_iff hoddx hoddy ha hb

end CollatzConjecture.BPeelMergeStage8
