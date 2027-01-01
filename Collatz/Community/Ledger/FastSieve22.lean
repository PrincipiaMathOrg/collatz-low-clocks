import Mathlib
import Collatz.Community.Ledger.FastSieve21
import Collatz.Community.Ledger.FastSieve22a
import Collatz.Community.Ledger.FastSieve22b
import Collatz.Community.Ledger.FastSieve22c

/-!
# No nontrivial cycle of period ≤ 22

Sieved certificate over `surv 1024 22` (`93222` leaves), split by level-10 root `r % 7`.
-/

namespace CollatzConjecture.FastSieve22

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastPeriodChunk
  CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
  CollatzConjecture.FastSieve22a CollatzConjecture.FastSieve22b
  CollatzConjecture.FastSieve22c

theorem c22_6 : ((surv 1024 10).filter fun r => r % 7 = 6).all
    (fun r => (grow 1024 10 [r] 12).all (body 22)) = true := by decide +kernel

theorem check_22 : (surv 1024 22).all (body 22) = true := by
  show (surv 1024 (10 + 12)).all (body 22) = true
  rw [sieve_all]
  apply all_of_mod _ _ (fun r => r) 7 (by norm_num)
  intro j hj
  interval_cases j
  exacts [c22_0, c22_1, c22_2, c22_3, c22_4, c22_5, c22_6]

theorem no_cycle_le_22 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 22) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 22 with h | h
  · exact FastSieve21.no_cycle_le_21 hp1 (by omega) hx0 hx
  · have : p = 22 := by omega
    subst this
    exact no_cycle hp1 small_1024 check_22 hx0 hx

end CollatzConjecture.FastSieve22
