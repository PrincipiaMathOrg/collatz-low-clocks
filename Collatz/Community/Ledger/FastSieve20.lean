import Mathlib
import Collatz.Community.Ledger.FastSieve
import Collatz.Community.Ledger.FastSieve19

/-!
# No nontrivial cycle of period ≤ 20

Sieved certificate (`FastSieve.no_cycle` with `B = 1024`): the cycle test runs over the
`27328` leaves of `surv 1024 20` instead of `2^20` residues.
-/

namespace CollatzConjecture.FastSieve20

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastPeriodChunk
  CollatzConjecture.FastSieve

theorem check_20 : (surv 1024 20).all (body 20) = true := by decide +kernel

theorem no_cycle_le_20 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 20) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 20 with h | h
  · exact FastSieve19.no_cycle_le_19 hp1 (by omega) hx0 hx
  · have : p = 20 := by omega
    subst this
    exact no_cycle hp1 small_1024 check_20 hx0 hx

end CollatzConjecture.FastSieve20
