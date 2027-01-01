import Mathlib
import Collatz.Community.Ledger.LogTwoThreeEnclosure
import Collatz.Community.Ledger.CycleMinimumBelow
import Collatz.Community.Ledger.CycleCertificate

/-! # The Farey pair of `log₂ 3` at `2^120`

The convergents `630118245525664765/397560349370386783` (above) and
`6724555128221608268/4242721909926539673` (below) of `log₂ 3` form a `FareyPair` at `m = 2^120`
(`pair120`); the two power comparisons are `PowerCompare` checks. Sums:
`q + q' = 4640282259296926456` and `p + p' = 7354673373747273033`.

With `CycleMinimumBelow`, and no hypothesis on Collatz orbits:
* a shortcut cycle with fewer than `4640282259296926456` odd steps has a point below `2^120`
  (`exists_lt_of_odd_steps_lt`);
* a shortcut cycle of period below `7354673373747273033` has a point below `2^120`
  (`exists_lt_of_period_lt`);
* a positive `collatzStep` cycle of period below `11994955633044199489` has a point below `2^120`
  (`collatz_exists_lt`).

`level120` is the matching row of `EliahouTable`. -/

namespace CollatzConjecture.FareyPairTwoPow120

open CollatzConjecture Finset FareyPairTable

/-- A `FareyPair` at `2^J` from a proved lower comparison and one `PowerCompare` check. -/
theorem pair_of {J p q p' q' f : ℕ} (hdet : p * q' = p' * q + 1) (hlow : 2 ^ p' < 3 ^ q')
    (hnum : PowerCompare.check (3 * 2 ^ J + 1) q 2 (p + J * q) f = true) :
    FareyPair (2 ^ J) p q p' q' :=
  And.intro hdet (And.intro hlow
    (by rw [← pow_mul, ← pow_add]; exact PowerCompare.pow_lt_pow_of_check hnum))

theorem pair120 : FareyPair (2 ^ 120) 630118245525664765 397560349370386783
    6724555128221608268 4242721909926539673 :=
  pair_of (f := 72) (by norm_num) LogTwoThreeEnclosure.pow_lower (by decide +kernel)

/-- A shortcut cycle with fewer than `4640282259296926456` odd steps has a point below `2^120`. -/
theorem exists_lt_of_odd_steps_lt {k n : ℕ} (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (he : ∑ i ∈ range k, shortcutStep^[i] n % 2 < 4640282259296926456) :
    ∃ i < k, shortcutStep^[i] n < 2 ^ 120 :=
  CycleMinimumBelow.exists_lt_of_odd_steps_lt pair120 Nat.one_le_two_pow hk hc (by omega)

/-- A shortcut cycle of period below `7354673373747273033` has a point below `2^120`. -/
theorem exists_lt_of_period_lt {k n : ℕ} (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (hkp : k < 7354673373747273033) : ∃ i < k, shortcutStep^[i] n < 2 ^ 120 :=
  CycleMinimumBelow.exists_lt_of_period_lt pair120 Nat.one_le_two_pow hk hc (by omega)

/-- A positive `collatzStep` cycle of period below `11994955633044199489` has a point below
`2^120`. -/
theorem collatz_exists_lt {n P : ℕ} (hn : 0 < n) (hP0 : 0 < P) (hc : collatzStep^[P] n = n)
    (hP : P < 11994955633044199489) : ∃ i < P, collatzStep^[i] n < 2 ^ 120 :=
  CycleMinimumBelow.collatz_exists_lt pair120 hn hP0 hc (by omega)

/-- If every start up to `2^120` reaches `1`, a nontrivial cycle has at least
`4640282259296926456` odd steps and shortcut period at least `7354673373747273033`. -/
theorem level120 (hB : ∀ x, 0 < x → x ≤ 2 ^ 120 → ReachesOne x) :
    CycleCertificate.Certificate (2 ^ 120) 4640282259296926456 7354673373747273032 :=
  CycleCertificate.Certificate.of_farey hB (Nat.le_succ _) pair120.det pair120.low pair120.num
    (by norm_num) (by norm_num)

end CollatzConjecture.FareyPairTwoPow120
