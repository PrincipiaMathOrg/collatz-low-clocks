import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.StoppingTimeDensity

/-! # The shape of a stopping time

`T = shortcutStep`, `c i = shortcutOddCount i n`. Terras' coefficient test compares `2^i` with
`3^(c i)`. If the test holds at time `j` (`2^j < 3^(c j)`) and fails at time `j + 1`
(`3^(c (j+1)) < 2^(j+1)`), then

* `last_step_even`: step `j` is even, so `c (j + 1) = c j` (`count_eq_of_stop`);
* `window`: `2^j < 3^e < 2^(j+1)` for `e = c (j + 1)`;
* `eq_of_window`: this window determines `j` from `e`, so `j + 1 = ⌈e log₂ 3⌉`.

For starts `n ≥ 3^(j+1)` the test is the orbit itself (`StoppingTimeDensity.le_iterate_iff`):
whenever `n ≤ T^j n` and `T^(j+1) n < n`, the crossing step is even and the number `e` of odd
steps satisfies `2^j < 3^e < 2^(j+1)` (`crossing`); two such crossings with the same number of
odd steps happen at the same time (`crossing_time_unique`). In particular the stopping time of a
large start is determined by its number of odd steps. -/

namespace CollatzConjecture.StoppingTimeShape

open CollatzConjecture

/-- The step at which the coefficient test first fails is even. -/
theorem last_step_even {n j : ℕ} (hprev : 2 ^ j < 3 ^ shortcutOddCount j n)
    (hstop : 3 ^ shortcutOddCount (j + 1) n < 2 ^ (j + 1)) :
    shortcutStep^[j] n % 2 = 0 := by
  have hc := shortcutOddCount_succ_last j n
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[j] n) with h | h
  · exact h
  · exfalso
    rw [hc, h, pow_succ, pow_succ] at hstop
    omega

/-- The odd count does not change at that step. -/
theorem count_eq_of_stop {n j : ℕ} (hprev : 2 ^ j < 3 ^ shortcutOddCount j n)
    (hstop : 3 ^ shortcutOddCount (j + 1) n < 2 ^ (j + 1)) :
    shortcutOddCount (j + 1) n = shortcutOddCount j n := by
  have hc := shortcutOddCount_succ_last j n
  have h := last_step_even hprev hstop
  omega

/-- The window `2^j < 3^e < 2^(j+1)` for the odd count `e` at the stopping time `j + 1`. -/
theorem window {n j : ℕ} (hprev : 2 ^ j < 3 ^ shortcutOddCount j n)
    (hstop : 3 ^ shortcutOddCount (j + 1) n < 2 ^ (j + 1)) :
    2 ^ j < 3 ^ shortcutOddCount (j + 1) n ∧ 3 ^ shortcutOddCount (j + 1) n < 2 ^ (j + 1) := by
  refine ⟨?_, hstop⟩
  rw [count_eq_of_stop hprev hstop]
  exact hprev

/-- The window determines the time. -/
theorem eq_of_window {e j j' : ℕ} (h1 : 2 ^ j ≤ 3 ^ e) (h2 : 3 ^ e < 2 ^ (j + 1))
    (h1' : 2 ^ j' ≤ 3 ^ e) (h2' : 3 ^ e < 2 ^ (j' + 1)) : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show j + 1 ≤ j' by omega)
    exact absurd (lt_of_lt_of_le h2 (le_trans h h1')) (lt_irrefl _)
  · have h := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show j' + 1 ≤ j by omega)
    exact absurd (lt_of_lt_of_le h2' (le_trans h h1)) (lt_irrefl _)

/-- **Crossing below the start.** For `n ≥ 3^(j+1)` with `n ≤ T^j n` and `T^(j+1) n < n`, step
`j` is even and the number `e` of odd steps among the first `j + 1` has `2^j < 3^e < 2^(j+1)`. -/
theorem crossing {n j : ℕ} (hj : 1 ≤ j) (hn : 3 ^ (j + 1) ≤ n) (hge : n ≤ shortcutStep^[j] n)
    (hlt : shortcutStep^[j + 1] n < n) :
    shortcutStep^[j] n % 2 = 0 ∧ 2 ^ j < 3 ^ shortcutOddCount (j + 1) n ∧
      3 ^ shortcutOddCount (j + 1) n < 2 ^ (j + 1) := by
  have hn' : 3 ^ j ≤ n :=
    le_trans (Nat.pow_le_pow_right (show 0 < 3 by norm_num) (Nat.le_succ j)) hn
  have hprev := (StoppingTimeDensity.le_iterate_iff hj hn').1 hge
  have hj1 : 1 ≤ j + 1 := by omega
  have hnot : ¬2 ^ (j + 1) < 3 ^ shortcutOddCount (j + 1) n := by
    intro h
    have h1 := (StoppingTimeDensity.le_iterate_iff hj1 hn).2 h
    omega
  have hne : 3 ^ shortcutOddCount (j + 1) n ≠ 2 ^ (j + 1) := by
    intro h
    have h1 : 3 ^ shortcutOddCount (j + 1) n % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
    have h2 : 2 ^ (j + 1) % 2 = 0 := by
      rw [pow_succ]
      omega
    omega
  have hstop : 3 ^ shortcutOddCount (j + 1) n < 2 ^ (j + 1) := by omega
  exact ⟨last_step_even hprev hstop, window hprev hstop⟩

/-- Two crossings with the same number of odd steps happen at the same time. -/
theorem crossing_time_unique {n n' j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hn : 3 ^ (j + 1) ≤ n) (hn' : 3 ^ (j' + 1) ≤ n')
    (hge : n ≤ shortcutStep^[j] n) (hlt : shortcutStep^[j + 1] n < n)
    (hge' : n' ≤ shortcutStep^[j'] n') (hlt' : shortcutStep^[j' + 1] n' < n')
    (he : shortcutOddCount (j + 1) n = shortcutOddCount (j' + 1) n') : j = j' := by
  obtain ⟨-, h1, h2⟩ := crossing hj hn hge hlt
  obtain ⟨-, h1', h2'⟩ := crossing hj' hn' hge' hlt'
  rw [← he] at h1' h2'
  exact eq_of_window h1.le h2 h1'.le h2'

end CollatzConjecture.StoppingTimeShape
