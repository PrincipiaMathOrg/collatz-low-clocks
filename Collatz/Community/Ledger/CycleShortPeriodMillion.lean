import Mathlib
import Collatz.Community.Ledger.CycleShortPeriod1538
import Collatz.Community.Ledger.CycleFrontierMillion

/-! # No nontrivial cycle of period at most 4700, for `collatzStep`

Uses `FiniteConvergenceMillion.reachesOne_le_million` (every `0 < n ≤ 10^6` reaches `1`) as the
descent bound in `CycleShortPeriodHundred.contains_one_of_descent`. The product test
`(3 · 1000001 + 1)^e < 2^k · 1000001^e` at `e = ⌊k log 2 / log 3⌋` holds for every `k ≤ 4700`
(it first fails at `k = 4701`, `e = 2966`, matching `CycleFrontierMillion`). So every positive
`collatzStep` periodic point of period `0 < p ≤ 4700` is `1`, `2` or `4` (`periodic_point`). -/

namespace CollatzConjecture.CycleShortPeriodMillion


open CollatzConjecture CycleShortPeriodHundred CycleShortPeriodThousand Finset

theorem descent (x : ℕ) (hx2 : 2 ≤ x) (hx : x ≤ 1000000) : ∃ j, shortcutStep^[j] x < x := by
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut x).mp
    (FiniteConvergenceMillion.reachesOne_le_million x (by omega) hx)
  exact ⟨j, by omega⟩

/-- The arithmetic facts needed at period `k`. -/
abbrev P (k : ℕ) : Prop := 3 ^ E k < 2 ^ k ∧ 2 ^ k ≤ 3 ^ (E k + 1) ∧
    (3 * (1000000 + 1) + 1) ^ E k < 2 ^ k * (1000000 + 1) ^ E k

set_option maxRecDepth 1000000 in
theorem numeric0 : ∀ k < 462, P (1539 + k) := by
  decide

set_option maxRecDepth 1000000 in
theorem numeric1 : ∀ k < 400, P (2001 + k) := by
  decide

set_option maxRecDepth 1000000 in
theorem numeric2 : ∀ k < 400, P (2401 + k) := by
  decide

set_option maxRecDepth 1000000 in
theorem numeric3 : ∀ k < 400, P (2801 + k) := by
  decide

set_option maxRecDepth 1000000 in
theorem numeric4 : ∀ k < 400, P (3201 + k) := by
  decide

set_option maxRecDepth 1000000 in
theorem numeric5 : ∀ k < 400, P (3601 + k) := by
  decide

set_option maxRecDepth 1000000 in
theorem numeric6 : ∀ k < 400, P (4001 + k) := by
  decide

set_option maxRecDepth 1000000 in
theorem numeric7 : ∀ k < 300, P (4401 + k) := by
  decide

theorem numeric (k : ℕ) (h1 : 1539 ≤ k) (h2 : k ≤ 4700) : P k := by
  have e : ∀ a, a ≤ k → a + (k - a) = k := fun a h => by omega
  rcases Nat.lt_or_ge k 2001 with _ | _
  · have h := numeric0 (k - 1539) (by omega)
    rwa [e 1539 (by omega)] at h
  rcases Nat.lt_or_ge k 2401 with _ | _
  · have h := numeric1 (k - 2001) (by omega)
    rwa [e 2001 (by omega)] at h
  rcases Nat.lt_or_ge k 2801 with _ | _
  · have h := numeric2 (k - 2401) (by omega)
    rwa [e 2401 (by omega)] at h
  rcases Nat.lt_or_ge k 3201 with _ | _
  · have h := numeric3 (k - 2801) (by omega)
    rwa [e 2801 (by omega)] at h
  rcases Nat.lt_or_ge k 3601 with _ | _
  · have h := numeric4 (k - 3201) (by omega)
    rwa [e 3201 (by omega)] at h
  rcases Nat.lt_or_ge k 4001 with _ | _
  · have h := numeric5 (k - 3601) (by omega)
    rwa [e 3601 (by omega)] at h
  rcases Nat.lt_or_ge k 4401 with _ | _
  · have h := numeric6 (k - 4001) (by omega)
    rwa [e 4001 (by omega)] at h
  · have h := numeric7 (k - 4401) (by omega)
    rwa [e 4401 (by omega)] at h

theorem contains_one {k n : ℕ} (hk : 0 < k) (hkK : k ≤ 4700) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n = 1 := by
  rcases Nat.lt_or_ge k 1539 with h | h
  · exact CycleShortPeriod1538.contains_one hk (by omega) hn hc
  refine contains_one_of_descent descent (fun e h3 => ?_) hk hn hc
  obtain ⟨-, hup, hnum⟩ := numeric k h hkK
  have he : e ≤ E k := by
    have := lt_of_lt_of_le h3 hup
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)
  exact pow_mono he hnum

/-- **Bounded `NoNontrivialCycle`** for periods up to `4700`. -/
theorem periodic_point (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ 4700)
    (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 :=
  periodic_point_of (fun _ _ hk hkK hn hc => contains_one hk hkK hn hc) n p hn hp0 hp hc

end CollatzConjecture.CycleShortPeriodMillion
