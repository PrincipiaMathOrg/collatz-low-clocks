import Collatz.Community.Ledger.DescentCoefficientCriterion

/-! # The remaining mergers reduce to orbit-minimal candidates with critical prefixes

A start `n > 1` that has an ordinary iterate below itself, or a depth `k` with
`6^k < n` and `3^(odd count of the first k shortcut steps) < 2^k`, already meets the
orbit of a smaller start. So the open step `MixedDescent.remaining_mergers` is only
needed for candidates that are the minimum of their own orbit and whose parity
prefixes are critical at every depth `k` with `6^k < n`. This is a reduction of the
hypothesis, not progress on those candidates.
-/

namespace CollatzConjecture
namespace DescentDensity

open Function

/-- An ordinary iterate below the start is a smaller start on the same orbit. -/
theorem meetsSmaller_of_iterate_lt {n i : ℕ} (hn : 0 < n) (h : collatzStep^[i] n < n) :
    MeetsSmaller n :=
  ⟨collatzStep^[i] n, i, 0, iterate_collatzStep_pos hn i, h, rfl⟩

/-- A start without a smaller-start merger is the minimum of its orbit and has critical
parity prefixes at every depth `k` with `6^k < n`. -/
theorem critical_of_not_meetsSmaller {n : ℕ} (hn : 0 < n) (h : ¬MeetsSmaller n) :
    (∀ i, n ≤ collatzStep^[i] n) ∧
      ∀ k, 6 ^ k < n → 2 ^ k ≤ 3 ^ shortcutOddCount k n := by
  constructor
  · intro i
    by_contra hlt
    exact h (meetsSmaller_of_iterate_lt hn (not_le.mp hlt))
  · intro k hk
    by_contra hlt
    exact h (meetsSmaller_of_oddCount_pow_lt (not_le.mp hlt) hk)

/-- It suffices to find smaller-start mergers for the orbit-minimal candidates with
critical prefixes. -/
theorem collatz_of_critical_candidates
    (h : ∀ n : ℕ, 1 < n → MixedShortcutCandidate n → (∀ i, n ≤ collatzStep^[i] n) →
      (∀ k, 6 ^ k < n → 2 ^ k ≤ 3 ^ shortcutOddCount k n) → MeetsSmaller n)
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 :=
  collatz_of_mixedShortcutCandidates (fun a ha hc => by
    by_contra hno
    obtain ⟨hmin, hcrit⟩ := critical_of_not_meetsSmaller (by omega : 0 < a) hno
    exact hno (h a ha hc hmin hcrit)) n hn

end DescentDensity
end CollatzConjecture
