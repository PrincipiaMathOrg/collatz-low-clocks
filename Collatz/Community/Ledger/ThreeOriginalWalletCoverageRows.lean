import Collatz.Community.Ledger.ThreeOriginalWalletCoverage
import Collatz.Community.Ledger.ThreeSplit303A43
import Collatz.Community.Ledger.ThreeSplit303A44
import Collatz.Community.Ledger.ThreeSplit314A42
import Collatz.Community.Ledger.ThreeSplit314A43

/-! # Three route: rows 303 and 314 from a threshold height (consolidation)

No new mathematics. This file only case-splits on the own height `a` and glues landed
per-height callbacks at the ORIGINAL Three rank `TriplingNineStackedThree.rank`, so that
each of the two rows is stated once, from a threshold, in the same hypothesis shape as
`ThreeOriginalWalletCoverage`: from shortcut invariance of `P` and
`TriplingAgreementBelowWith rank P B`, conclude the callback `P B ↔ P (9*B - 1)`.

Coordinates: row 303 `B = 91 + 144 i`, `272 + 432 i = 2^a n`; row 314 `B = 82 + 288 k`,
`46 + 162 k = 2^a n`; `n` odd.

What the threshold form adds over `ThreeOriginalWalletCoverage`: row 303 there covers
`a = 37, 39, 41, 42` and every `a ≥ 45`, row 314 there covers `a = 38` and every `a ≥ 44`.
Heights 43 and 44 of row 303, and heights 42 and 43 of row 314, have since landed as their own
split files, which closes both gaps. So row 303 is funded at every `a ≥ 41` (plus `a = 37`
and `a = 39`), and row 314 at every `a ≥ 42` (plus `a = 38`).

Still open at the original wallet after this file: row 303 `a = 4..36`, `38`, `40`; row 314
`a = 1..37` and `a = 39..41`. The sub-class covers of `ThreeOriginalWalletCoverage`
(`q303_even_subclass`, `q303_odd_subclass`, `q314_companion`) reach into those heights but do
not close any of them, and nothing here closes a row as a whole.

## Credits

* `ThreeOriginalWalletCoverage.q303_original` and `q314_original`, the aggregator this file
  builds on: @mali (worker Bocconotto), together with every theorem credited in that file.
* Row 303 `a = 37, 39` (and `42`): @DreamingOfClouds, as `ThreeRow303Height37/39/42`.
* `ThreeSplit303A43.q303_a43`, `ThreeSplit303A44.q303_a44`, `ThreeSplit314A42.q314_a42`,
  `ThreeSplit314A43.q314_a43`: @erichou (workers wfold, wphys, wsplit), on wmid's cofactor-split
  certificates.

Consolidation by @erichou's worker wcov. No axiom; standard axioms only. -/

namespace CollatzConjecture.ThreeOriginalWalletCoverageRows
open CollatzConjecture.TriplingNineStackedThree

/-- **Row 303 at the original Three wallet, from height 41.** Every own height `a ≥ 41`, plus
`a = 37` and `a = 39`. Heights `41, 42` and every `a ≥ 45` come from
`ThreeOriginalWalletCoverage.q303_original`; `43` and `44` from their own split files. -/
theorem q303_from41 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i a n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^a*n) (ha : a = 37 ∨ a = 39 ∨ 41 ≤ a)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rcases ha with rfl | rfl | ha
  · exact ThreeOriginalWalletCoverage.q303_original hp i 37 n hn h (by omega) below
  · exact ThreeOriginalWalletCoverage.q303_original hp i 39 n hn h (by omega) below
  · rcases (show a = 41 ∨ a = 42 ∨ a = 43 ∨ a = 44 ∨ 45 ≤ a by omega) with
      rfl | rfl | rfl | rfl | ha'
    · exact ThreeOriginalWalletCoverage.q303_original hp i 41 n hn h (by omega) below
    · exact ThreeOriginalWalletCoverage.q303_original hp i 42 n hn h (by omega) below
    · exact ThreeSplit303A43.q303_a43 hp i n hn h below
    · exact ThreeSplit303A44.q303_a44 hp i n hn h below
    · exact ThreeOriginalWalletCoverage.q303_original hp i a n hn h (by omega) below

/-- **Row 314 at the original Three wallet, from height 42.** Every own height `a ≥ 42`, plus
`a = 38`. Heights `38` and every `a ≥ 44` come from
`ThreeOriginalWalletCoverage.q314_original`; `42` and `43` from their own split files. -/
theorem q314_from42 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k a n : ℕ)
    (hn : n % 2 = 1) (h : 46 + 162*k = 2^a*n) (ha : a = 38 ∨ 42 ≤ a)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rcases ha with rfl | ha
  · exact ThreeOriginalWalletCoverage.q314_original hp k 38 n hn h (by omega) below
  · rcases (show a = 42 ∨ a = 43 ∨ 44 ≤ a by omega) with rfl | rfl | ha'
    · exact ThreeSplit314A42.q314_a42 hp k n hn h below
    · exact ThreeSplit314A43.q314_a43 hp k n hn h below
    · exact ThreeOriginalWalletCoverage.q314_original hp k a n hn h (by omega) below

end CollatzConjecture.ThreeOriginalWalletCoverageRows
