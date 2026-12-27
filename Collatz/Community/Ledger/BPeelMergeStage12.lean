import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage9
import Collatz.Community.Ledger.BPeelMergeStage11

/-! [lean-i] lean-d9e43b7b3385 stage12 BACKUP do-not-submit until
stages9,11 landed: LTE dyadic form by induction on the dyadic
valuation. For odd `e` and any `j`, `3^(2^(j+1) * e) - 1 =
2^(j+3) * odd`: base `j = 0` is stage9 (exponent exactly 3 for
`d = 2e`, `e` odd), and each doubling of the (even) exponent
raises the dyadic exponent by exactly 1 (stage11). In LTE terms
`v2 (3^d - 1) = 2 + v2 d` for even `d`. Abstract only; Gamma NOT
established by this file. mu0.52 paper+finite NOT Lean;
mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage12

open CollatzConjecture.BPeelMergeStage9
open CollatzConjecture.BPeelMergeStage11

theorem lte_dyadic_form : ∀ (j e : ℕ), Odd e →
    ∃ m, Odd m ∧ 3 ^ (2 ^ (j + 1) * e) - 1 = 2 ^ (j + 3) * m := by
  intro j
  induction j with
  | zero =>
      intro e he
      have h := three_pow_two_mul_odd_sub_one he
      simpa using h
  | succ j ih =>
      intro e he
      obtain ⟨m, hm, h⟩ := ih e he
      have hepos : 1 ≤ e := by
        obtain ⟨u, hu⟩ := he
        omega
      have hform : 2 ^ (j + 1) * e = 2 * (2 ^ j * e) := by
        rw [pow_succ]
        ring
      rw [hform] at h
      obtain ⟨m', hm', h'⟩ :=
        dyadic_exp_double (e := 2 ^ j * e)
          (Nat.mul_pos (by positivity) hepos) hm h
      refine ⟨m', hm', ?_⟩
      have hform2 : 2 ^ (j + 1 + 1) * e = 2 * (2 * (2 ^ j * e)) := by
        rw [pow_succ, pow_succ]
        ring
      rw [hform2]
      have hexp : j + 3 + 1 = j + 1 + 3 := by ring
      rw [← hexp]
      exact h'

end CollatzConjecture.BPeelMergeStage12
