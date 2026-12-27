import Mathlib
import Collatz.Community.Ledger.CollatzCyclePeriod
import Collatz.Community.Ledger.CycleProductTwoPow24
import Collatz.Community.Ledger.DescentTwoPow24

/-! # No nontrivial cycle of shortcut period `≤ 19456` or `collatzStep` period `≤ 31732`

With `DescentTwoPow24` every point of a nontrivial cycle exceeds `2^24` (`collatz_gt`), so the
product test runs at `m = 2^24 + 1`: the certificates at `m = 10^7 + 1` transfer to `m = 2^24 + 1`
(`mono`) for `k ≤ 17348`, and `CycleProductTwoPow24.numeric` covers `17349 ≤ k ≤ 19456`.
* `contains_one`: a positive shortcut cycle of period `k ≤ 19456` contains `1`.
* `periodic_point`: a positive `collatzStep` periodic point of period `0 < p ≤ 31732` is `1`, `2`
  or `4` (the test first allows `p = 31733`: `k = 19457`, `o = 12276`). -/

namespace CollatzConjecture.CollatzCyclePeriodTwoPow24


open CollatzConjecture Finset CollatzCyclePeriod

/-- The product test is monotone in the lower bound `m`. -/
theorem mono {k e a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (h : (3 * a + 1) ^ e < 2 ^ k * a ^ e) :
    (3 * b + 1) ^ e < 2 ^ k * b ^ e := by
  have h1 : (3 * b + 1) ^ e * a ^ e ≤ (3 * a + 1) ^ e * b ^ e := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) e
  refine Nat.lt_of_mul_lt_mul_right (a := a ^ e) ?_
  calc (3 * b + 1) ^ e * a ^ e ≤ (3 * a + 1) ^ e * b ^ e := h1
    _ < 2 ^ k * a ^ e * b ^ e := Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega) e)
    _ = 2 ^ k * b ^ e * a ^ e := by ring

theorem numeric_all {k e : ℕ} (hk : 0 < k) (hkK : k ≤ 19456) (h3 : 3 ^ e < 2 ^ k) :
    (3 * (16777216 + 1) + 1) ^ e < 2 ^ k * (16777216 + 1) ^ e := by
  rcases Nat.lt_or_ge k 17349 with h | h
  · exact mono (by norm_num) (by norm_num) (CollatzCyclePeriod.numeric_all hk (by omega) h3)
  · obtain ⟨-, hup, hnum⟩ := CycleProductTwoPow24.numeric k h hkK
    exact CycleShortPeriodThousand.pow_mono (e_le h3 hup) hnum

theorem contains_one {k n : ℕ} (hk : 0 < k) (hkK : k ≤ 19456) (hn : 0 < n)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n = 1 :=
  CycleShortPeriodHundred.contains_one_of_descent DescentTwoPow24.descent
    (fun _ h3 => numeric_all hk hkK h3) hk hn hc

theorem collatz_gt {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (i : ℕ) :
    16777216 < collatzStep^[i] n := by
  by_contra h
  push_neg at h
  have h7 := OpenStepsAboveTenMillion.collatz_gt hn hbad i
  exact hbad ((reachesOne_iff_iterate i n).1 (DescentTwoPow24.reachesOne_le _ (by omega) h))

/-- **Bounded `NoNontrivialCycle`** for periods up to `31732`. -/
theorem periodic_point (n p : ℕ) (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ 31732)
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
  have hlow := cycle_pow_le (m := 16777217) hn hc fun i => hgt i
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
  rcases Nat.lt_or_ge k 19457 with hk | hk
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at h3
      · exact h
    exact absurd hlow (not_le.2 (numeric_all hk0 (by omega) h3))
  · have h1 := CycleShortPeriodThousand.pow_mono (by omega : o ≤ 12275)
      CycleProductTwoPow24.numeric_odd
    have h2 : 2 ^ 19457 * 16777217 ^ o ≤ 2 ^ k * 16777217 ^ o :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
    exact absurd hlow (not_le.2 (lt_of_lt_of_le h1 h2))

end CollatzConjecture.CollatzCyclePeriodTwoPow24
