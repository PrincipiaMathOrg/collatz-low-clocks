import Mathlib
import Collatz.Community.Ledger.FastSieve22
import Collatz.Community.Ledger.FastSieve23a
import Collatz.Community.Ledger.FastSieve23b
import Collatz.Community.Ledger.FastSieve23c
import Collatz.Community.Ledger.FastSieve23d
import Collatz.Community.Ledger.FastSieve23e
import Collatz.Community.Ledger.FastSieve23f
import Collatz.Community.Ledger.FastSieve23g

/-!
# No nontrivial cycle of period ≤ 23

Sieved certificate over `surv 1024 23` (`168807` leaves), split by level-10 root `r % 21`.
-/

namespace CollatzConjecture.FastSieve23

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastPeriodChunk
  CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
open CollatzConjecture.FastSieve23a CollatzConjecture.FastSieve23b CollatzConjecture.FastSieve23c CollatzConjecture.FastSieve23d CollatzConjecture.FastSieve23e CollatzConjecture.FastSieve23f CollatzConjecture.FastSieve23g

theorem c23_19 : ((surv 1024 10).filter fun r => r % 21 = 19).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem c23_20 : ((surv 1024 10).filter fun r => r % 21 = 20).all
    (fun r => (grow 1024 10 [r] 13).all (body 23)) = true := by decide +kernel

theorem check_23 : (surv 1024 23).all (body 23) = true := by
  show (surv 1024 (10 + 13)).all (body 23) = true
  rw [sieve_all]
  apply all_of_mod _ _ (fun r => r) 21 (by norm_num)
  intro j hj
  interval_cases j
  exacts [c23_0, c23_1, c23_2, c23_3, c23_4, c23_5, c23_6, c23_7, c23_8, c23_9, c23_10, c23_11, c23_12, c23_13, c23_14, c23_15, c23_16, c23_17, c23_18, c23_19, c23_20]

theorem no_cycle_le_23 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 23) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 23 with h | h
  · exact FastSieve22.no_cycle_le_22 hp1 (by omega) hx0 hx
  · have : p = 23 := by omega
    subst this
    exact no_cycle hp1 small_1024 check_23 hx0 hx

end CollatzConjecture.FastSieve23
