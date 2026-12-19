import Mathlib
import Collatz.Community.Ledger.FareyPairTable
import Collatz.Community.Ledger.OddStepCertificate
import Collatz.Community.Ledger.CollatzCyclePeriod

/-! # Eliahou's theorem: a short cycle has a small point

Unconditional form of the cycle-length bound. Let `FareyPair m p q p' q'` hold
(`FareyPairTable`). Then
* a shortcut cycle with fewer than `q + q'` odd steps has a point below `m`
  (`exists_lt_of_odd_steps_lt`);
* a shortcut cycle of period `k < p + p'` has a point below `m` (`exists_lt_of_period_lt`);
* a positive `collatzStep` cycle of period `P < p + p' + q + q'` has a point below `m`
  (`collatz_exists_lt`).

No verification hypothesis enters: the trivial cycle is covered because it contains `1 < m`.
With `pair68`: every cycle of shortcut period below `114208327604`, or `collatzStep` period below
`186265759595`, has a point below `2^68` (`exists_lt_two_pow_68`, `collatz_exists_lt_two_pow_68`).
Verification of all starts up to `2^68` then excludes such cycles (`EliahouTable.level68`). -/

namespace CollatzConjecture.CycleMinimumBelow

open CollatzConjecture Finset FareyPairTable CollatzCyclePeriod

variable {m p q p' q' : ℕ}

/-- A shortcut cycle with fewer than `q + q'` odd steps has a point below `m`. -/
theorem exists_lt_of_odd_steps_lt (h : FareyPair m p q p' q') (hm : 1 ≤ m) {k n : ℕ}
    (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (he : ∑ i ∈ range k, shortcutStep^[i] n % 2 < q + q') :
    ∃ i < k, shortcutStep^[i] n < m := by
  by_contra hno
  push Not at hno
  have hprod := CycleProductBound.cycle_pow_le hm hc fun i hi => hno i (by simpa using hi)
  have h3 := SlopeGrowthBound.three_pow_lt_of_cycle hk hc
    (ParityVectorBijection.slope_eq_three_pow_sum k n)
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at hprod h3 he
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · have h2 : 2 ^ k ≤ 1 := by simpa using hprod
    have := Nat.one_lt_two_pow (n := k) (by omega)
    omega
  · exact absurd hprod (not_le.2 (h.excludes he0 he h3))

/-- A shortcut cycle of period `k < p + p'` has a point below `m`. -/
theorem exists_lt_of_period_lt (h : FareyPair m p q p' q') (hm : 1 ≤ m) {k n : ℕ}
    (hk : 0 < k) (hc : shortcutStep^[k] n = n) (hkp : k < p + p') :
    ∃ i < k, shortcutStep^[i] n < m := by
  refine exists_lt_of_odd_steps_lt h hm hk hc ?_
  by_contra hge
  push Not at hge
  have := h.period_ge hge (SlopeGrowthBound.three_pow_lt_of_cycle hk hc
    (ParityVectorBijection.slope_eq_three_pow_sum k n))
  omega

/-- A positive `collatzStep` cycle of period `P < p + p' + q + q'` has a point below `m`. -/
theorem collatz_exists_lt (h : FareyPair m p q p' q') {n P : ℕ} (hn : 0 < n) (hP0 : 0 < P)
    (hc : collatzStep^[P] n = n) (hP : P < p + p' + q + q') :
    ∃ i < P, collatzStep^[i] n < m := by
  by_contra hno
  push Not at hno
  have hper : Function.IsPeriodicPt collatzStep P n := hc
  have hgt : ∀ i, m ≤ collatzStep^[i] n := fun i => by
    rw [← hper.iterate_mod_apply i]
    exact hno _ (Nat.mod_lt _ hP0)
  set M := (range P).sup fun i => collatzStep^[i] n
  have hM : ∀ i, collatzStep^[i] n ≤ M := fun i => by
    rw [← hper.iterate_mod_apply i]
    exact le_sup (f := fun i => collatzStep^[i] n) (mem_range.mpr (Nat.mod_lt _ hP0))
  have hM0 : 0 < M := lt_of_lt_of_le hn (hM 0)
  have hlow := cycle_pow_le hn hc hgt
  have hup := pow_le_cycle hn hc hM
  have hsum := evens_add_odds n P
  generalize evens n P = k at hlow hup hsum
  generalize odds n P = o at hlow hup hsum
  have h3 : 3 ^ o < 2 ^ k := by
    rcases Nat.eq_zero_or_pos o with rfl | ho
    · simpa using Nat.one_lt_two_pow (by omega : k ≠ 0)
    have hlt : (3 * M) ^ o < (3 * M + 1) ^ o := Nat.pow_lt_pow_left (by omega) (by omega)
    rw [mul_pow] at hlt
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hup)
  rcases Nat.lt_or_ge o (q + q') with ho | ho
  · rcases Nat.eq_zero_or_pos o with rfl | ho0
    · have h1 : 2 ^ k ≤ 1 := by simpa using hlow
      have := Nat.one_lt_two_pow (n := k) (by omega)
      omega
    · exact absurd hlow (not_le.2 (h.excludes ho0 ho h3))
  · have := h.period_ge ho h3
    omega

/-- Every shortcut cycle of period below `114208327604` has a point below `2^68`. -/
theorem exists_lt_two_pow_68 {k n : ℕ} (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (hkp : k < 114208327604) : ∃ i < k, shortcutStep^[i] n < 2 ^ 68 :=
  exists_lt_of_period_lt pair68 Nat.one_le_two_pow hk hc (by omega)

/-- Every positive `collatzStep` cycle of period below `186265759595` has a point below
`2^68`. -/
theorem collatz_exists_lt_two_pow_68 {n P : ℕ} (hn : 0 < n) (hP0 : 0 < P)
    (hc : collatzStep^[P] n = n) (hP : P < 186265759595) :
    ∃ i < P, collatzStep^[i] n < 2 ^ 68 :=
  collatz_exists_lt pair68 hn hP0 hc (by omega)

end CollatzConjecture.CycleMinimumBelow
