import Mathlib
import Collatz.Community.Ledger.FastSieveChunk

/-!
# Cycle minima are at least `2^20` (part 1)

`dropBy L y z`: some `T^n z < y` with `n < L` (`dropBy_spec`). `okMin y`: `y < 1024`, `y ≥ 2^20`, or
`y` drops below itself within `200` steps. The certificate checks `okMin` on the residue tree
`surv 1024 20` (the only candidates for a cycle minimum in `[1024, 2^20)`), split by `r % 3`.
-/

namespace CollatzConjecture.CycleMinBound

open CollatzConjecture.SignedPrefixGate CollatzConjecture.FastSieve

def dropBy : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | L + 1, y, z => decide (z < y) || dropBy L y (shortcutStep z)

theorem dropBy_spec : ∀ L y z, dropBy L y z = true → ∃ n, shortcutStep^[n] z < y
  | 0, y, z, h => by simp [dropBy] at h
  | L + 1, y, z, h => by
    simp only [dropBy, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨n, hn⟩ := dropBy_spec L y _ h
      exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

def okMin (y : ℕ) : Bool :=
  decide (y < 1024 ∨ 2 ^ 20 ≤ y) || dropBy 200 y (shortcutStep y)

theorem m0 : ((surv 1024 20).filter fun r => r % 3 = 0).all okMin = true := by decide +kernel

end CollatzConjecture.CycleMinBound
