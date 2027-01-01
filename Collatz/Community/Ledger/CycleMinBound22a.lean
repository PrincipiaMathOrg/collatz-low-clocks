import Mathlib
import Collatz.Community.Ledger.CycleMinBound

/-!
# Cycle minima are at least `2^22`: certificate chunks

Chunk files `CycleMinBound22a`–`k` check `okMin22` on `surv 1024 22`, split by level-10 root `r % 17`.
-/

namespace CollatzConjecture.CycleMinBound22

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve CollatzConjecture.FastSieveChunk
  CollatzConjecture.CycleMinBound

/-- `y < 1024`, `y ≥ 2^22`, or `y` drops below itself within 260 steps. -/
def okMin22 (y : ℕ) : Bool :=
  decide (y < 1024 ∨ 2 ^ 22 ≤ y) || dropBy 260 y (shortcutStep y)

theorem k3 : ((surv 1024 10).filter fun r => r % 17 = 3).all
    (fun r => (grow 1024 10 [r] 12).all okMin22) = true := by decide +kernel


end CollatzConjecture.CycleMinBound22
