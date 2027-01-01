import Mathlib
import Collatz.Community.Ledger.FastSieve21a
import Collatz.Community.Ledger.FastSieve21b

/-!
# No nontrivial cycle of period ≤ 21

Sieved certificate over `surv 1024 21` (`46611` leaves), split by level-10 root `r % 7`.
-/

namespace CollatzConjecture.FastSieve21

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastPeriodChunk
  CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
  CollatzConjecture.FastSieve21a CollatzConjecture.FastSieve21b

theorem c21_5 : ((surv 1024 10).filter fun r => r % 7 = 5).all
    (fun r => (grow 1024 10 [r] 11).all (body 21)) = true := by decide +kernel

theorem c21_6 : ((surv 1024 10).filter fun r => r % 7 = 6).all
    (fun r => (grow 1024 10 [r] 11).all (body 21)) = true := by decide +kernel

theorem check_21 : (surv 1024 21).all (body 21) = true := by
  show (surv 1024 (10 + 11)).all (body 21) = true
  rw [sieve_all]
  apply all_of_mod _ _ (fun r => r) 7 (by norm_num)
  intro j hj
  interval_cases j
  exacts [c21_0, c21_1, c21_2, c21_3, c21_4, c21_5, c21_6]

theorem no_cycle_le_21 {p x : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ 21) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  rcases Nat.lt_or_ge p 21 with h | h
  · exact FastSieve20.no_cycle_le_20 hp1 (by omega) hx0 hx
  · have : p = 21 := by omega
    subst this
    exact no_cycle hp1 small_1024 check_21 hx0 hx

end CollatzConjecture.FastSieve21
