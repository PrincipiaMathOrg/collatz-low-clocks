import Mathlib
import Collatz.Community.Ledger.FastSieve
import Collatz.Community.Ledger.FastPeriod18

/-!
# No nontrivial cycle of period ≤ 19

Sieved certificate (`FastSieve.no_cycle` with `B = 1024`): the cycle test runs over the
`14990` leaves of `surv 1024 19` instead of `2^19` residues.
-/

namespace CollatzConjecture.FastSieve19

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastPeriodChunk
  CollatzConjecture.FastSieve

theorem check_19 : (surv 1024 19).all (body 19) = true := by decide +kernel

theorem no_cycle_le_19 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 19) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 19 with h | h
  · exact FastPeriod18.no_cycle_le_18 hp1 (by omega) hx0 hx
  · have : p = 19 := by omega
    subst this
    exact no_cycle hp1 small_1024 check_19 hx0 hx

end CollatzConjecture.FastSieve19
