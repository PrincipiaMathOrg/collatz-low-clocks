import Mathlib
import Collatz.Community.Ledger.CycleShortPeriodHundred

/-! # Every positive cycle of period at most 300 contains `1`

`CycleShortPeriodHundred.contains_one_of_descent` with the cut `6725`: every `2 ≤ x ≤ 6724`
falls below `x` within `100` shortcut steps (`descent_check`; the worst start needs `81`), and
`(3·6725+1)^e < 2^k 6725^e` whenever `3^e < 2^k ≤ 2^300` (`numeric`). -/

namespace CollatzConjecture.CycleShortPeriodThreeHundred


open CollatzConjecture CycleShortPeriodHundred Finset

set_option maxRecDepth 100000 in
theorem descent_check : ∀ x ∈ Icc 2 6724, descends x 100 (shortcutStep x) = true := by
  decide

theorem descent_small (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 6724) : ∃ j, shortcutStep^[j] x < x := by
  obtain ⟨j, hj⟩ := descends_spec x 100 _ (descent_check x (mem_Icc.2 ⟨h2, hx⟩))
  exact ⟨j + 1, by rwa [Function.iterate_succ_apply]⟩

set_option maxRecDepth 100000 in
theorem numeric : ∀ k < 301, ∀ e < k, 3 ^ e < 2 ^ k →
    (3 * (6724 + 1) + 1) ^ e < 2 ^ k * (6724 + 1) ^ e := by
  decide

/-- **Short cycles.** Every positive cycle `T^k n = n` with `0 < k ≤ 300` passes through `1`. -/
theorem contains_one {k n : ℕ} (hk : 0 < k) (hk300 : k ≤ 300) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n = 1 := by
  refine contains_one_of_descent descent_small (fun e h3 => ?_) hk hn hc
  have he : e < k := by
    by_contra hge
    push_neg at hge
    have a : 3 ^ k ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) hge
    have b : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  exact numeric k (by omega) e he h3

end CollatzConjecture.CycleShortPeriodThreeHundred
