import Mathlib
import Collatz.Community.Ledger.FareyDropHorizon
import Collatz.Community.Ledger.NonConvergentTailMinima
import Collatz.Community.Ledger.CycleCertificate

/-! # Every counterexample has points with a long non-contracting parity prefix

Cycles and divergent orbits treated together. Let every `0 < x ≤ B` reach `1` (hypothesis `hB`)
and let `FareyPair m p q p' q'` hold with `1 ≤ m ≤ B + 1`. If `n > 0` does not reach `1`, then
beyond any time `N` its shortcut orbit has a point `x = T^i n` such that
* `x > B`,
* `x` is a minimum of its own forward orbit, and
* no parity prefix of `x` shorter than `p + p'` contracts: `2^h ≤ shortcutSlope h x`
  (that is `2^h ≤ 3^o` with `o` the number of odd steps among the first `h`) for all `h < p + p'`

(`prefix_of_not_reachesOne`). Tail minima exist (`NonConvergentTailMinima.tail_min`), exceed `B`
by `hB`, and a contracting prefix below the horizon would force a drop
(`FareyDropHorizon.drop_of_pair`).

`stopping_of_cross`: under the same hypotheses every `n ≥ 2` with a contracting parity prefix
shorter than `p + p'` has a finite stopping time.

`prefix_two_pow_68`: conditional on verification up to `2^68`, the horizon is `114208327604`.
For a cycle this recovers the period bound; for a divergent orbit it says that infinitely many of
its points start with `114208327603` steps none of whose prefixes contracts. The odd-step density
of such prefixes is the subject of `NonConvergentOddDensitySharp` and `DivergentOddDensity`. -/

namespace CollatzConjecture.CounterexamplePrefix

open CollatzConjecture FareyPairTable

theorem prefix_of_not_reachesOne {B m p q p' q' : ℕ}
    (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x) (hp : FareyPair m p q p' q') (hm1 : 1 ≤ m)
    (hmB : m ≤ B + 1) {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ B < shortcutStep^[i] n ∧
      (∀ j, shortcutStep^[i] n ≤ shortcutStep^[j] (shortcutStep^[i] n)) ∧
      ∀ h < p + p', 2 ^ h ≤ shortcutSlope h (shortcutStep^[i] n) := by
  obtain ⟨i, hi, hmin⟩ := NonConvergentTailMinima.tail_min shortcutStep n N
  have hgt : B < shortcutStep^[i] n := by
    by_contra hle
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp
      (hB _ (CycleOddFraction.iterate_pos hn i) (by omega))
    rw [← Function.iterate_add_apply] at hj
    exact hbad ((reachesOne_iff_shortcut n).mpr ⟨_, hj⟩)
  refine ⟨i, hi, hgt, hmin, fun h hh => ?_⟩
  by_contra hcross
  obtain ⟨j, -, hj⟩ := FareyDropHorizon.drop_of_pair hp hm1 (by omega) hh (not_le.mp hcross)
  exact absurd hj (not_lt.2 (hmin j))

/-- For every `n ≥ 2`, a contracting parity prefix shorter than `p + p'` gives a finite
stopping time: starts `≤ B` reach `1`, larger ones drop by `FareyDropHorizon.drop_of_pair`. -/
theorem stopping_of_cross {B m p q p' q' : ℕ} (hB : ∀ x, 0 < x → x ≤ B → ReachesOne x)
    (hp : FareyPair m p q p' q') (hm1 : 1 ≤ m) (hmB : m ≤ B + 1) {n h : ℕ} (hn : 2 ≤ n)
    (hh : h < p + p') (cross : shortcutSlope h n < 2 ^ h) : ∃ i, shortcutStep^[i] n < n := by
  rcases Nat.lt_or_ge B n with hgt | hle
  · obtain ⟨i, -, hi⟩ := FareyDropHorizon.drop_of_pair hp hm1 (by omega) hh cross
    exact ⟨i, hi⟩
  · obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut n).mp (hB n (by omega) hle)
    exact ⟨j, by omega⟩

/-- Conditional on verification up to `2^68`: a start that does not reach `1` has, beyond any
time, orbit points above `2^68` none of whose parity prefixes shorter than `114208327604`
contracts. -/
theorem prefix_two_pow_68 (hB : ∀ x, 0 < x → x ≤ 2 ^ 68 → ReachesOne x) {n : ℕ} (hn : 0 < n)
    (hbad : ¬ReachesOne n) (N : ℕ) :
    ∃ i, N ≤ i ∧ 2 ^ 68 < shortcutStep^[i] n ∧
      (∀ j, shortcutStep^[i] n ≤ shortcutStep^[j] (shortcutStep^[i] n)) ∧
      ∀ h < 114208327604, 2 ^ h ≤ shortcutSlope h (shortcutStep^[i] n) := by
  obtain ⟨i, hi, hgt, hmin, hpre⟩ := prefix_of_not_reachesOne hB pair68 Nat.one_le_two_pow
    (Nat.le_succ _) hn hbad N
  exact ⟨i, hi, hgt, hmin, fun h hh => hpre h (by omega)⟩

end CollatzConjecture.CounterexamplePrefix
