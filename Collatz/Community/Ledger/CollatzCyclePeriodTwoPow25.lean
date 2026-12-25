import Mathlib
import Collatz.Community.Ledger.CollatzCyclePeriodTwoPow24
import Collatz.Community.Ledger.CycleProductTwoPow25
import Collatz.Community.Ledger.DescentTwoPow25

/-! # No nontrivial cycle of shortcut period `≤ 22618` or `collatzStep` period `≤ 36889`

As `CollatzCyclePeriodTwoPow24`, one level up: with `DescentTwoPow25` every point of a nontrivial
cycle exceeds `2^25` (`collatz_gt`), the certificates at `m = 2^24 + 1` transfer to `m = 2^25 + 1`
for `k ≤ 19456` (`CollatzCyclePeriodTwoPow24.mono`), and `CycleProductTwoPow25.numeric` covers
`19457 ≤ k ≤ 22618`.
* `contains_one`: a positive shortcut cycle of period `k ≤ 22618` contains `1`.
* `periodic_point`: a positive `collatzStep` periodic point of period `0 < p ≤ 36889` is `1`, `2`
  or `4` (the test first allows `p = 36890`: `k = 22619`, `o = 14271`).
* `noNontrivialCycle_of_large`: `NoNontrivialCycle` follows from excluding cycles of period
  `p > 36889` with every point above `2^25`. -/

namespace CollatzConjecture.CollatzCyclePeriodTwoPow25


open CollatzConjecture Finset CollatzCyclePeriod

theorem numeric_all {k e : ℕ} (hk : 0 < k) (hkK : k ≤ 22618) (h3 : 3 ^ e < 2 ^ k) :
    (3 * (33554432 + 1) + 1) ^ e < 2 ^ k * (33554432 + 1) ^ e := by
  rcases Nat.lt_or_ge k 19457 with h | h
  · exact CollatzCyclePeriodTwoPow24.mono (by norm_num) (by norm_num)
      (CollatzCyclePeriodTwoPow24.numeric_all hk (by omega) h3)
  · obtain ⟨-, hup, hnum⟩ := CycleProductTwoPow25.numeric k h hkK
    exact CycleShortPeriodThousand.pow_mono (e_le h3 hup) hnum

theorem contains_one {k n : ℕ} (hk : 0 < k) (hkK : k ≤ 22618) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n = 1 :=
  CycleShortPeriodHundred.contains_one_of_descent DescentTwoPow25.descent
    (fun _ h3 => numeric_all hk hkK h3) hk hn hc

theorem collatz_gt {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    33554432 < collatzStep^[i] n := by
  by_contra h
  push_neg at h
  have h7 := CollatzCyclePeriodTwoPow24.collatz_gt hn hbad i
  exact hbad ((reachesOne_iff_iterate i n).1 (DescentTwoPow25.reachesOne_le _ (by omega) h))

/-- **Bounded `NoNontrivialCycle`** for periods up to `36889`. -/
theorem periodic_point (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ 36889)
    (hc : collatzStep^[p] n = n) : n = 1 ∨ n = 2 ∨ n = 4 := by
  by_contra hne
  have hbad : ¬ReachesOne n := fun hr => by
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
    obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
    exact hne (CollatzCycleAboveMillion.of_reaches hp0 hc (hi ▸ hj))
  have hgt := collatz_gt hn hbad
  have hper : Function.IsPeriodicPt collatzStep p n := hc
  set M := (range p).sup fun i => collatzStep^[i] n
  have hM : ∀ i, collatzStep^[i] n ≤ M := fun i => by
    rw [← hper.iterate_mod_apply i]
    exact le_sup (f := fun i => collatzStep^[i] n) (mem_range.mpr (Nat.mod_lt _ hp0))
  have hM0 : 0 < M := lt_of_lt_of_le hn (hM 0)
  have hlow := cycle_pow_le (m := 33554433) hn hc fun i => hgt i
  have hup := pow_le_cycle hn hc hM
  have hsum := evens_add_odds n p
  generalize evens n p = k at hlow hup hsum
  generalize odds n p = o at hlow hup hsum
  have h3 : 3 ^ o < 2 ^ k := by
    rcases Nat.eq_zero_or_pos o with rfl | ho
    · simpa using Nat.one_lt_two_pow (by omega : k ≠ 0)
    have hlt : (3 * M) ^ o < (3 * M + 1) ^ o := Nat.pow_lt_pow_left (by omega) (by omega)
    rw [mul_pow] at hlt
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hup)
  rcases Nat.lt_or_ge k 22619 with hk | hk
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at h3
      · exact h
    exact absurd hlow (not_le.2 (numeric_all hk0 (by omega) h3))
  · have h1 := CycleShortPeriodThousand.pow_mono (by omega : o ≤ 14270)
      CycleProductTwoPow25.numeric_odd
    have h2 : 2 ^ 22619 * 33554433 ^ o ≤ 2 ^ k * 33554433 ^ o :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
    exact absurd hlow (not_le.2 (lt_of_lt_of_le h1 h2))

theorem noNontrivialCycle_of_large
    (H : ∀ n p, 0 < n → 36889 < p → (∀ i, 33554432 < collatzStep^[i] n) →
      collatzStep^[p] n = n → False) : NoNontrivialCycle := by
  intro n p hn hp hc
  by_contra hne
  have hbad : ¬ReachesOne n := fun hr => by
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp hr
    obtain ⟨i, hi⟩ := NoShortCollatzCycle.shortcut_in_orbit n j
    exact hne (CollatzCycleAboveMillion.of_reaches hp hc (hi ▸ hj))
  rcases Nat.lt_or_ge 36889 p with h | h
  · exact H n p hn h (collatz_gt hn hbad) hc
  · exact hne (periodic_point n p hn hp h hc)

end CollatzConjecture.CollatzCyclePeriodTwoPow25
