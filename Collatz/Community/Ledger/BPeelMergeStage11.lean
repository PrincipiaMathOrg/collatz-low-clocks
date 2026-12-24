import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage2
import Collatz.Community.Ledger.BPeelMergeStage6

/-! [lean-i] lean-d9e43b7b3385 stage11 BACKUP do-not-submit until
stages2,6 landed: dyadic-exponent doubling step toward LTE.
For even `d > 0`, `3^d ≡ 1 mod 8` (stage6), so
`3^d + 1 = 2 * odd`; hence if `3^d - 1 = 2^k * m` with `m` odd
then `3^(2d) - 1 = (3^d - 1) * (3^d + 1) = 2^(k+1) * odd`:
doubling an even exponent raises the dyadic exponent by
exactly 1. Abstract only; Gamma NOT established by this file.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage11

open CollatzConjecture.BPeelMergeStage2
open CollatzConjecture.BPeelMergeStage6

theorem three_pow_even_add_one {e : ℕ} (he : 1 ≤ e) :
    ∃ m, Odd m ∧ 3 ^ (2 * e) + 1 = 2 * m := by
  have hmod := three_pow_even_mod8 he
  obtain ⟨q, hq⟩ : ∃ q, 3 ^ (2 * e) = 8 * q + 1 :=
    ⟨3 ^ (2 * e) / 8, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, 3 ^ (2 * e) + 1 = 2 * (2 * a + 1) :=
    ⟨2 * q, by omega⟩
  exact ⟨2 * a + 1, ⟨a, rfl⟩, ha⟩

theorem dyadic_exp_double {e k m : ℕ} (he : 1 ≤ e)
    (hm : Odd m) (h : 3 ^ (2 * e) - 1 = 2 ^ k * m) :
    ∃ m', Odd m' ∧ 3 ^ (2 * (2 * e)) - 1 = 2 ^ (k + 1) * m' := by
  obtain ⟨m₂, hm₂, h₂⟩ := three_pow_even_add_one he
  refine ⟨m * m₂, Odd.mul hm hm₂, ?_⟩
  have hfact : (3 ^ (2 * e) - 1) * (3 ^ (2 * e) + 1) =
      3 ^ (2 * (2 * e)) - 1 := by
    obtain ⟨y, hy⟩ : ∃ y, 3 ^ (2 * e) = y + 1 := by
      refine ⟨3 ^ (2 * e) - 1, ?_⟩
      have hpos : 0 < 3 ^ (2 * e) := by positivity
      omega
    rw [hy]
    have hsq : (y + 1) ^ 2 = 3 ^ (2 * (2 * e)) := by
      rw [← hy, ← pow_mul, mul_comm]
    have hexp : (y + 1) ^ 2 = y * (y + 2) + 1 := by ring
    have hL : (y + 1 - 1) * (y + 1 + 1) = y * (y + 2) := by
      rw [Nat.add_sub_cancel]
    omega
  rw [← hfact, h, h₂, pow_succ]
  ring

end CollatzConjecture.BPeelMergeStage11
