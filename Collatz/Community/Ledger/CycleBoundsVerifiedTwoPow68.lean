import Mathlib
import Collatz.Community.Ledger.EliahouTable

/-! # Eliahou's cycle bound from verification up to `2^68`

The `2^68` row of `EliahouTable`, spelled out. Conditional on the hypothesis `hB` that every
`0 < x ≤ 2^68` reaches `1` (the range of the published exhaustive verification; it is a hypothesis
here, not a ledger fact), a nontrivial cycle has at least `72057431991` odd steps and shortcut
period at least `114208327604`, a positive `collatzStep` periodic point of period
`p ≤ 186265759594` is `1`, `2` or `4`, and `NoNontrivialCycle` reduces to longer cycles above
`2^68`. -/

namespace CollatzConjecture.CycleBoundsVerifiedTwoPow68

open CollatzConjecture Finset

/-- A nontrivial shortcut cycle has at least `72057431991` odd steps. -/
theorem odd_steps_ge (hB : ∀ x, 0 < x → x ≤ 2 ^ 68 → ReachesOne x) {k n : ℕ} (hk : 0 < k)
    (hn : 0 < n) (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    72057431991 ≤ ∑ i ∈ range k, shortcutStep^[i] n % 2 :=
  CycleCertificate.odd_steps_ge (EliahouTable.level68 hB) hk hn hc h1

/-- A nontrivial shortcut cycle has period at least `114208327604`. -/
theorem period_ge (hB : ∀ x, 0 < x → x ≤ 2 ^ 68 → ReachesOne x) {k n : ℕ} (hk : 0 < k)
    (hn : 0 < n) (hc : shortcutStep^[k] n = n) (h1 : ∀ a < k, shortcutStep^[a] n ≠ 1) :
    114208327604 ≤ k :=
  CycleCertificate.period_gt (EliahouTable.level68 hB) hk hn hc h1

/-- **Bounded `NoNontrivialCycle`** for periods up to `186265759594`. -/
theorem periodic_point (hB : ∀ x, 0 < x → x ≤ 2 ^ 68 → ReachesOne x) (n p : ℕ) (hn : 0 < n)
    (hp0 : 0 < p) (hp : p ≤ 186265759594) (hc : collatzStep^[p] n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 :=
  CycleCertificate.periodic_point (EliahouTable.level68 hB) n p hn hp0 (by omega) hc

/-- With verification to `2^68`, `NoNontrivialCycle` reduces to excluding cycles above `2^68`
with at least `72057431991` odd and `114208327604` even points per lap. -/
theorem noNontrivialCycle_of_large (hB : ∀ x, 0 < x → x ≤ 2 ^ 68 → ReachesOne x)
    (H : ∀ n p, 0 < n → collatzStep^[p] n = n → (∀ i, 2 ^ 68 < collatzStep^[i] n) →
      72057431991 ≤ CollatzCyclePeriod.odds n p → 114208327603 < CollatzCyclePeriod.evens n p →
      False) : NoNontrivialCycle :=
  CycleCertificate.noNontrivialCycle_of_large (EliahouTable.level68 hB) H

end CollatzConjecture.CycleBoundsVerifiedTwoPow68
