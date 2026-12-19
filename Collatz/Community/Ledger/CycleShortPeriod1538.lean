import Mathlib
import Collatz.Community.Ledger.CycleShortPeriodThousand

/-! # No nontrivial cycle of period at most 1538

Same descent bound `99780` as `CycleShortPeriodThousand`, carried further: the product test
`(3 · 99781 + 1)^e < 2^k · 99781^e` at `e = ⌊k log 2 / log 3⌋` holds for every `k ≤ 1538`
(it first fails at `k = 1539`, `e = 971`). So every positive shortcut cycle of period
`0 < k ≤ 1538` passes through `1`, and every positive `collatzStep` periodic point of period
`0 < p ≤ 1538` is `1`, `2` or `4`. -/

namespace CollatzConjecture.CycleShortPeriod1538


open CollatzConjecture CycleShortPeriodHundred CycleShortPeriodThousand Finset

set_option maxRecDepth 1000000 in
theorem numeric : ∀ k ∈ Icc 1001 1538, 3 ^ E k < 2 ^ k ∧ 2 ^ k ≤ 3 ^ (E k + 1) ∧
    (3 * (99780 + 1) + 1) ^ E k < 2 ^ k * (99780 + 1) ^ E k := by
  decide

theorem contains_one {k n : ℕ} (hk : 0 < k) (hkK : k ≤ 1538) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n = 1 := by
  rcases Nat.lt_or_ge k 1001 with h | h
  · exact CycleShortPeriodThousand.contains_one hk (by omega) hn hc
  refine contains_one_of_descent CycleShortPeriodThousand.descent_small (fun e h3 => ?_) hk hn hc
  obtain ⟨-, hup, hnum⟩ := numeric k (mem_Icc.2 ⟨h, hkK⟩)
  have he : e ≤ E k := by
    have := lt_of_lt_of_le h3 hup
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)
  exact pow_mono he hnum

/-- **Bounded `NoNontrivialCycle`** for periods up to `1538`. -/
theorem periodic_point (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ 1538)
    (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  periodic_point_of (fun _ _ hk hkK hn hc => contains_one hk hkK hn hc) n p hn hp0 hp hc

end CollatzConjecture.CycleShortPeriod1538
