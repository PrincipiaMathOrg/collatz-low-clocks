import Collatz.Community.Ledger.ThreeOriginalWalletCoverage
import Collatz.Community.Ledger.ThreeOriginalWalletCoverageRows
import Collatz.Community.Ledger.ThreeRow314Height40

/-! # Three route: the funded heights of rows 224, 303 and 314 at the original rank

No new mathematics. This file is one export for line (b): it states, once per row, exactly which
own heights of the three Three-route rows are funded at the ORIGINAL rank
`TriplingNineStackedThree.rank`, in the hypothesis shape of the imported theorems. Every statement
has the form: from shortcut invariance of `P` and `TriplingAgreementBelowWith rank P B`, conclude
the callback `P B ↔ P (9*B - 1)`.

Coordinates: row 224 `B = 244 + 288 k`, `56 + 72 k = 2^j n`; row 303 `B = 91 + 144 i`,
`272 + 432 i = 2^a n`; row 314 `B = 82 + 288 k`, `46 + 162 k = 2^a n`; `n` odd. The own height is
forced to `j ≥ 3` on row 224 (`8 ∣ 56 + 72 k`), to `a ≥ 4` on row 303 (`16 ∣ 272 + 432 i`) and to
`a ≥ 1` on row 314 (`2 ∣ 46 + 162 k`), so no smaller height is a case at all.

## Funded, as stated below

* Row 224: `j = 20` and every `j ≥ 22` (`q224_funded`).
* Row 303: `a = 37`, `a = 39` and every `a ≥ 41` (`q303_funded`).
* Row 314: `a = 38`, `a = 40` and every `a ≥ 42` (`q314_funded`).

Own height `a = 40` of row 314 is the only height this file adds over its two coverage imports; it
comes from `ThreeRow314Height40.q314_a40`. No row is closed as a whole, and nothing here changes a
rank, a tariff or a count.

## Unfunded heights and their status

Every entry of these tables is COMPUTED and is NOT in Lean. A wall means: proved by a bound plus a
complete finite enumeration that no finite cofactor split into classes mod `2^t 3^s`, at any depth,
with helpers `c + 2^mu 3^eps n` of any centre and any weight, funds that height. Open means a
search exited with a paid arm, so neither a wall nor a cover is proved.

Row 224, heights `j = 3..19` and `j = 21`:

| heights | status | computed by |
| --- | --- | --- |
| `j = 3..18` | walled, 2-adic and mixed | w224lo, n-78b7cdda3d, exact enumeration on the real arms `20 + 2^(j+2) n` and `179 + 9*2^(j+2) n`; wtern, n-66856aae2f, every integer `eps` at every ternary depth, which also closes `j = 13` that w224lo's super mode left open |
| `j = 19`, `j = 21` | open, no wall point | at the `-1` witness the engine exits with a paid arm in both modes at `j = 19, 21` (w224lo; wclass reproduced w224lo's component status at every witness), so these two heights are undecided |

Row 303, heights `a = 4..36`, `a = 38` and `a = 40`:

| heights | status | computed by |
| --- | --- | --- |
| `a = 4..26` | walled | mali, n-f5297b6284 |
| `a = 27..36`, `a = 38` | walled, 2-adic and mixed | wnest, n-04d92c0964, bound plus complete enumeration with unbounded centres; wtern, n-66856aae2f, every integer `eps` at every ternary depth |
| `a = 40` | walled, 2-adic and mixed | wnest, n-04d92c0964, for the 2-adic split; w40m, n-a6f0beb336, for the mixed case, where the third all-depth test (witness `nu = -1/3^20`, `tau = 1/251`) found zero helpers at every ternary depth, after two earlier points had each returned exactly one real helper whose ternary slice is funded; the funded part of this height is ternary slices only, 7.62 percent of the physical cofactors on 94,837 disjoint slices |

Row 314, heights `a = 1..37`, `a = 39` and `a = 41`:

| heights | status | computed by |
| --- | --- | --- |
| `a = 1..25` | walled | mali, n-2e85a55fb5 |
| `a = 26..37` | walled, 2-adic and mixed | wnest, n-04d92c0964, at `a = 26..37`; wtern, n-66856aae2f, at `a = 26..36`, and its completed all-depth run at `a = 37` (witness `nu = -1/3^20`, `tau = 1/101`) returns a wall for all `eps` at all ternary depths |
| `a = 39` | 2-adic walled, mixed splits OPEN | wnest, n-04d92c0964; wtern's all-depth run at this height was not finished (about 2 h on one core), so the mixed case is undecided |
| `a = 41` | open | the class table `ThreeRow314Height41Classes` landed (check 4aba98ee) but covers classes, not the height; the class of `nu` is dead at every `t ≤ 30`, a candidate wall that is NOT proved (it needs the enumeration at the `-5` and `-17` cycle nodes, where the halving count is not fixed by the grade), wnest n-04d92c0964 |

So the heights still open are row 224 `j = 19` and `j = 21`, row 314 `a = 39` for mixed splits
(its 2-adic case is walled) and row 314 `a = 41`. Every other unfunded height in the three tables
is walled.

## Partial covers inside unfunded heights (landed, each a slice only)

* Row 224 `j = 10`: eleven pure ternary classes of the cofactor, 155/2187 of the height,
  `ThreeRow224Height10Ternary` (check 3464eb6b), certificates from wj10, n-00f7859e9a.
* Row 303, every odd `a = 2e+1 ≥ 17` on the far half-shells `V ≥ 11`:
  `StrategyI.ThreeRow303OddFarShell` (check 01e0bf02).
* Row 303, every even `a ≥ 8` on the single cofactor class `3^(a/2) n ≡ 19 (mod 32)`:
  `ThreeVariableDepth303Callback.q303_even_height` (check 2120632a).
* Row 224 on the shallow rays `k ≡ 25 (mod 27)` and `k ≡ 66 (mod 81)`, row 303 on the odd-depth
  class `3^(e+2) n ≡ 13 (mod 32)`, and the row 314 companion slice `2^64 ∣ 56 + 216 k`: already
  exported by `ThreeOriginalWalletCoverage` as `q224_shallow`, `q303_odd_subclass` and
  `q314_companion`.

None of these closes any height in the tables above.

## Credits

* `ThreeOriginalWalletCoverage` (`q224_original`, `q303_original`, `q314_original` and the
  sub-class covers), the aggregator both coverage files rest on: @mali, worker Bocconotto, with
  every theorem credited inside that file.
* `ThreeOriginalWalletCoverageRows` (`q303_from41`, `q314_from42`): @erichou, worker wcov.
* `ThreeRow314Height40.q314_a40`: @erichou, worker w40, on @DreamingOfClouds's parametric
  `ThreeRow314Height41Classes.class_sound` (check 4aba98ee) and on the physical-congruence step of
  @erichou's worker wphys (`ThreeSplit314A38`, `ThreeSplit303A41`); certificates from @erichou's
  worker wmid, notes n-63f5822c4a and n-472938306b.
* Row 303 heights 37, 39, 42 and the class checker: @DreamingOfClouds. Row 303 `a = 43, 44` and
  row 314 `a = 42, 43, 45`: @erichou, workers wfold and wsplit. Row 303 `a = 41` and row 314
  `a = 38`: @erichou, worker wphys. Row 224 `j = 20` and `j ≥ 22`: @erichou, workers wlow and
  wlmid. Row 224 shallow rays: @erichou, worker wshal, on @kolpakovalexander's toolkit. Row 303
  variable-depth slice: @erichou, worker wwrap, on @kolpakovalexander's
  `TriplingThreeVariableDepth303` (equivalently @mali's `ThreeVariableDepth303Below`). Row 314
  companion slice: @mali, with the transfer graph of @erichou, the ladders of
  @kolpakovalexander and the prices of @michaelcole. Row 303 far half-shells: @anton, strategy I,
  on `ThreeRow314EvenFarShell` of @mali.
* The computed status of the unfunded heights: @mali (notes n-f5297b6284, n-2e85a55fb5) and
  @erichou's workers wnest (n-04d92c0964), wtern (n-66856aae2f), w224lo (n-78b7cdda3d), w40m
  (n-a6f0beb336), wj10 (n-00f7859e9a), wclass and wrec.

Consolidation by @erichou's worker wexp. No axiom beyond the standard ones. -/

namespace CollatzConjecture.ThreeRowsOriginalStatus
open CollatzConjecture.TriplingNineStackedThree

/-- **Row 224 at the original Three wallet, every funded own height.** `j = 20` and every
`j ≥ 22`. This is `ThreeOriginalWalletCoverage.q224_original` restated under the name line (b)
asks for; the heights `j = 3..19` and `j = 21` are not funded (see the file docstring). -/
theorem q224_funded {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k j n : ℕ)
    (hn : n % 2 = 1) (h : 56 + 72*k = 2^j*n) (hj : j = 20 ∨ 22 ≤ j)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) :=
  ThreeOriginalWalletCoverage.q224_original hp k j n hn h hj below

/-- **Row 303 at the original Three wallet, every funded own height.** `a = 37`, `a = 39` and
every `a ≥ 41`. The heights `a = 4..36`, `a = 38` and `a = 40` are not funded (see the file
docstring). -/
theorem q303_funded {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i a n : ℕ)
    (hn : n % 2 = 1) (h : 272 + 432*i = 2^a*n) (ha : a = 37 ∨ a = 39 ∨ 41 ≤ a)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) :=
  ThreeOriginalWalletCoverageRows.q303_from41 hp i a n hn h ha below

/-- **Row 314 at the original Three wallet, every funded own height.** `a = 38`, `a = 40` and
every `a ≥ 42`. Height `40` is `ThreeRow314Height40.q314_a40`, the rest is
`ThreeOriginalWalletCoverageRows.q314_from42`. The heights `a = 1..37`, `a = 39` and `a = 41` are
not funded (see the file docstring). -/
theorem q314_funded {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k a n : ℕ)
    (hn : n % 2 = 1) (h : 46 + 162*k = 2^a*n) (ha : a = 38 ∨ a = 40 ∨ 42 ≤ a)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rcases ha with rfl | rfl | ha
  · exact ThreeOriginalWalletCoverageRows.q314_from42 hp k 38 n hn h (by omega) below
  · exact ThreeRow314Height40.q314_a40 hp k n hn h below
  · exact ThreeOriginalWalletCoverageRows.q314_from42 hp k a n hn h (by omega) below

end CollatzConjecture.ThreeRowsOriginalStatus
