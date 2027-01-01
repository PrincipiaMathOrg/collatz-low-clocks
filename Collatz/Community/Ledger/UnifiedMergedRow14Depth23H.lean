import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 H: 2279 of 34173 merged classes

Row (2,14) is `B = 1863442 + 9437184 n` (mali's V J map n-70e7a5cbda).
Depth <= 22 merged classes were formalized separately
(through UnifiedMergedRow14Depth22 n-03dff6de46 and earlier batches);
these are the minimal equal-clock merged classes at depth 23,
excluding largest subclasses:
n mod 8388608: 96, 107, 274, 308, ... (full list in summary.json).
Arms `B` and `9B-1` meet at equal clock 43, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 34173/8388608 of row parameter,
pairwise disjoint, disjoint from depth <= 22 classes and from mali's
largest paid row-14 class `n = 5 (mod 16)` (excluded largest
subclasses: 2571 residues, full list in summary.json). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow14Depth23H
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 3920510 (mod 8388608): B = 36998576107282 (mod 79164837199872), clock 43, endpoint 395989851179 + 847288609443 z. -/
def route0 : Chain :=
  ⟨⟨36998576107282, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36998576107282 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 3920567 (mod 8388608): B = 36999114026770 (mod 79164837199872), clock 43, endpoint 43999512050 + 94143178827 z. -/
def route1 : Chain :=
  ⟨⟨36999114026770, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36999114026770 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 3920873 (mod 8388608): B = 37002001805074 (mod 79164837199872), clock 43, endpoint 1629738749 + 3486784401 z. -/
def route2 : Chain :=
  ⟨⟨37002001805074, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37002001805074 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 3920930 (mod 8388608): B = 37002539724562 (mod 79164837199872), clock 43, endpoint 1188096819428 + 2541865828329 z. -/
def route3 : Chain :=
  ⟨⟨37002539724562, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37002539724562 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 3920938 (mod 8388608): B = 37002615222034 (mod 79164837199872), clock 43, endpoint 14667891896 + 31381059609 z. -/
def route4 : Chain :=
  ⟨⟨37002615222034, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37002615222034 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3920942 (mod 8388608): B = 37002652970770 (mod 79164837199872), clock 43, endpoint 132011161733 + 282429536481 z. -/
def route5 : Chain :=
  ⟨⟨37002652970770, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37002652970770 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3921161 (mod 8388608): B = 37004719714066 (mod 79164837199872), clock 43, endpoint 44006178359 + 94143178827 z. -/
def route6 : Chain :=
  ⟨⟨37004719714066, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37004719714066 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3921194 (mod 8388608): B = 37005031141138 (mod 79164837199872), clock 43, endpoint 44006548709 + 94143178827 z. -/
def route7 : Chain :=
  ⟨⟨37005031141138, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37005031141138 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3921360 (mod 8388608): B = 37006597713682 (mod 79164837199872), clock 43, endpoint 132025235051 + 282429536481 z. -/
def route8 : Chain :=
  ⟨⟨37006597713682, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37006597713682 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3922238 (mod 8388608): B = 37014883561234 (mod 79164837199872), clock 43, endpoint 44018265251 + 94143178827 z. -/
def route9 : Chain :=
  ⟨⟨37014883561234, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37014883561234 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3922752 (mod 8388608): B = 37019734273810 (mod 79164837199872), clock 43, endpoint 132072101219 + 282429536481 z. -/
def route10 : Chain :=
  ⟨⟨37019734273810, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37019734273810 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3923054 (mod 8388608): B = 37022584303378 (mod 79164837199872), clock 43, endpoint 132082269023 + 282429536481 z. -/
def route11 : Chain :=
  ⟨⟨37022584303378, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37022584303378 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3923073 (mod 8388608): B = 37022763609874 (mod 79164837199872), clock 43, endpoint 14675878748 + 31381059609 z. -/
def route12 : Chain :=
  ⟨⟨37022763609874, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37022763609874 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3923979 (mod 8388608): B = 37031313698578 (mod 79164837199872), clock 43, endpoint 44037804044 + 94143178827 z. -/
def route13 : Chain :=
  ⟨⟨37031313698578, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37031313698578 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3924449 (mod 8388608): B = 37035749175058 (mod 79164837199872), clock 43, endpoint 132129236198 + 282429536481 z. -/
def route14 : Chain :=
  ⟨⟨37035749175058, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37035749175058 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3924823 (mod 8388608): B = 37039278681874 (mod 79164837199872), clock 43, endpoint 396425484335 + 847288609443 z. -/
def route15 : Chain :=
  ⟨⟨37039278681874, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37039278681874 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3925095 (mod 8388608): B = 37041845595922 (mod 79164837199872), clock 43, endpoint 44050328624 + 94143178827 z. -/
def route16 : Chain :=
  ⟨⟨37041845595922, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37041845595922 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3925213 (mod 8388608): B = 37042959183634 (mod 79164837199872), clock 43, endpoint 1189394628482 + 2541865828329 z. -/
def route17 : Chain :=
  ⟨⟨37042959183634, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37042959183634 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3925334 (mod 8388608): B = 37044101082898 (mod 79164837199872), clock 43, endpoint 396477097724 + 847288609443 z. -/
def route18 : Chain :=
  ⟨⟨37044101082898, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37044101082898 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3925422 (mod 8388608): B = 37044931555090 (mod 79164837199872), clock 43, endpoint 132161995379 + 282429536481 z. -/
def route19 : Chain :=
  ⟨⟨37044931555090, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37044931555090 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3925630 (mod 8388608): B = 37046894489362 (mod 79164837199872), clock 43, endpoint 132168998369 + 282429536481 z. -/
def route20 : Chain :=
  ⟨⟨37046894489362, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37046894489362 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3925746 (mod 8388608): B = 37047989202706 (mod 79164837199872), clock 43, endpoint 132172903883 + 282429536481 z. -/
def route21 : Chain :=
  ⟨⟨37047989202706, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37047989202706 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3925920 (mod 8388608): B = 37049631272722 (mod 79164837199872), clock 43, endpoint 132178762154 + 282429536481 z. -/
def route22 : Chain :=
  ⟨⟨37049631272722, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37049631272722 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3925986 (mod 8388608): B = 37050254126866 (mod 79164837199872), clock 43, endpoint 14686776029 + 31381059609 z. -/
def route23 : Chain :=
  ⟨⟨37050254126866, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37050254126866 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3926234 (mod 8388608): B = 37052594548498 (mod 79164837199872), clock 43, endpoint 14687703776 + 31381059609 z. -/
def route24 : Chain :=
  ⟨⟨37052594548498, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37052594548498 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3926580 (mod 8388608): B = 37055859814162 (mod 79164837199872), clock 43, endpoint 396602949545 + 847288609443 z. -/
def route25 : Chain :=
  ⟨⟨37055859814162, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37055859814162 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3926779 (mod 8388608): B = 37057737813778 (mod 79164837199872), clock 43, endpoint 132207683159 + 282429536481 z. -/
def route26 : Chain :=
  ⟨⟨37057737813778, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37057737813778 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3926784 (mod 8388608): B = 37057784999698 (mod 79164837199872), clock 43, endpoint 396623554499 + 847288609443 z. -/
def route27 : Chain :=
  ⟨⟨37057784999698, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37057784999698 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3927113 (mod 8388608): B = 37060889833234 (mod 79164837199872), clock 43, endpoint 44072976116 + 94143178827 z. -/
def route28 : Chain :=
  ⟨⟨37060889833234, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37060889833234 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3927278 (mod 8388608): B = 37062446968594 (mod 79164837199872), clock 43, endpoint 132224483603 + 282429536481 z. -/
def route29 : Chain :=
  ⟨⟨37062446968594, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37062446968594 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3927382 (mod 8388608): B = 37063428435730 (mod 79164837199872), clock 43, endpoint 132227985098 + 282429536481 z. -/
def route30 : Chain :=
  ⟨⟨37063428435730, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37063428435730 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3927791 (mod 8388608): B = 37067288243986 (mod 79164837199872), clock 43, endpoint 132241755404 + 282429536481 z. -/
def route31 : Chain :=
  ⟨⟨37067288243986, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37067288243986 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3927963 (mod 8388608): B = 37068911439634 (mod 79164837199872), clock 43, endpoint 132247546337 + 282429536481 z. -/
def route32 : Chain :=
  ⟨⟨37068911439634, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37068911439634 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3928264 (mod 8388608): B = 37071752032018 (mod 79164837199872), clock 43, endpoint 132257680472 + 282429536481 z. -/
def route33 : Chain :=
  ⟨⟨37071752032018, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37071752032018 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3928532 (mod 8388608): B = 37074281197330 (mod 79164837199872), clock 43, endpoint 396800110667 + 847288609443 z. -/
def route34 : Chain :=
  ⟨⟨37074281197330, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37074281197330 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3928676 (mod 8388608): B = 37075640151826 (mod 79164837199872), clock 43, endpoint 396814655342 + 847288609443 z. -/
def route35 : Chain :=
  ⟨⟨37075640151826, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37075640151826 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3928946 (mod 8388608): B = 37078188191506 (mod 79164837199872), clock 43, endpoint 14697849134 + 31381059609 z. -/
def route36 : Chain :=
  ⟨⟨37078188191506, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37078188191506 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 3929216 (mod 8388608): B = 37080736231186 (mod 79164837199872), clock 43, endpoint 132289732622 + 282429536481 z. -/
def route37 : Chain :=
  ⟨⟨37080736231186, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37080736231186 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3929479 (mod 8388608): B = 37083218210578 (mod 79164837199872), clock 43, endpoint 44099529122 + 94143178827 z. -/
def route38 : Chain :=
  ⟨⟨37083218210578, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37083218210578 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 3929539 (mod 8388608): B = 37083784441618 (mod 79164837199872), clock 43, endpoint 396901822373 + 847288609443 z. -/
def route39 : Chain :=
  ⟨⟨37083784441618, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37083784441618 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 3930096 (mod 8388608): B = 37089040953106 (mod 79164837199872), clock 43, endpoint 396958081976 + 847288609443 z. -/
def route40 : Chain :=
  ⟨⟨37089040953106, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37089040953106 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 3930132 (mod 8388608): B = 37089380691730 (mod 79164837199872), clock 43, endpoint 132320572715 + 282429536481 z. -/
def route41 : Chain :=
  ⟨⟨37089380691730, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37089380691730 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 3930233 (mod 8388608): B = 37090333847314 (mod 79164837199872), clock 43, endpoint 14702663690 + 31381059609 z. -/
def route42 : Chain :=
  ⟨⟨37090333847314, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37090333847314 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 3930270 (mod 8388608): B = 37090683023122 (mod 79164837199872), clock 43, endpoint 396975656789 + 847288609443 z. -/
def route43 : Chain :=
  ⟨⟨37090683023122, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37090683023122 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 3930283 (mod 8388608): B = 37090805706514 (mod 79164837199872), clock 43, endpoint 44108552207 + 94143178827 z. -/
def route44 : Chain :=
  ⟨⟨37090805706514, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37090805706514 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 3930539 (mod 8388608): B = 37093221625618 (mod 79164837199872), clock 43, endpoint 132334275683 + 282429536481 z. -/
def route45 : Chain :=
  ⟨⟨37093221625618, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37093221625618 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 3930593 (mod 8388608): B = 37093731233554 (mod 79164837199872), clock 43, endpoint 44112031256 + 94143178827 z. -/
def route46 : Chain :=
  ⟨⟨37093731233554, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37093731233554 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 3930952 (mod 8388608): B = 37097119182610 (mod 79164837199872), clock 43, endpoint 44116060220 + 94143178827 z. -/
def route47 : Chain :=
  ⟨⟨37097119182610, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37097119182610 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 3931069 (mod 8388608): B = 37098223333138 (mod 79164837199872), clock 43, endpoint 14705791094 + 31381059609 z. -/
def route48 : Chain :=
  ⟨⟨37098223333138, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37098223333138 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 3931362 (mod 8388608): B = 37100988428050 (mod 79164837199872), clock 43, endpoint 44120661545 + 94143178827 z. -/
def route49 : Chain :=
  ⟨⟨37100988428050, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37100988428050 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 3931549 (mod 8388608): B = 37102753181458 (mod 79164837199872), clock 43, endpoint 132368280590 + 282429536481 z. -/
def route50 : Chain :=
  ⟨⟨37102753181458, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37102753181458 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 3931871 (mod 8388608): B = 37105791954706 (mod 79164837199872), clock 43, endpoint 14708791307 + 31381059609 z. -/
def route51 : Chain :=
  ⟨⟨37105791954706, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37105791954706 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 3932056 (mod 8388608): B = 37107537833746 (mod 79164837199872), clock 43, endpoint 44128450127 + 94143178827 z. -/
def route52 : Chain :=
  ⟨⟨37107537833746, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37107537833746 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 3932253 (mod 8388608): B = 37109396958994 (mod 79164837199872), clock 43, endpoint 14710220336 + 31381059609 z. -/
def route53 : Chain :=
  ⟨⟨37109396958994, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37109396958994 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 3932334 (mod 8388608): B = 37110161370898 (mod 79164837199872), clock 43, endpoint 44131570049 + 94143178827 z. -/
def route54 : Chain :=
  ⟨⟨37110161370898, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37110161370898 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 3932747 (mod 8388608): B = 37114058927890 (mod 79164837199872), clock 43, endpoint 132408615122 + 282429536481 z. -/
def route55 : Chain :=
  ⟨⟨37114058927890, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37114058927890 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 3932825 (mod 8388608): B = 37114795028242 (mod 79164837199872), clock 43, endpoint 132411241244 + 282429536481 z. -/
def route56 : Chain :=
  ⟨⟨37114795028242, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37114795028242 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 3933031 (mod 8388608): B = 37116739088146 (mod 79164837199872), clock 43, endpoint 4904376923 + 10460353203 z. -/
def route57 : Chain :=
  ⟨⟨37116739088146, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37116739088146 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 3933126 (mod 8388608): B = 37117635620626 (mod 79164837199872), clock 43, endpoint 132421375379 + 282429536481 z. -/
def route58 : Chain :=
  ⟨⟨37117635620626, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37117635620626 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 3933300 (mod 8388608): B = 37119277690642 (mod 79164837199872), clock 43, endpoint 132427233650 + 282429536481 z. -/
def route59 : Chain :=
  ⟨⟨37119277690642, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37119277690642 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 3933568 (mod 8388608): B = 37121806855954 (mod 79164837199872), clock 43, endpoint 132436256735 + 282429536481 z. -/
def route60 : Chain :=
  ⟨⟨37121806855954, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37121806855954 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 3933883 (mod 8388608): B = 37124779568914 (mod 79164837199872), clock 43, endpoint 132446862227 + 282429536481 z. -/
def route61 : Chain :=
  ⟨⟨37124779568914, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37124779568914 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 3934007 (mod 8388608): B = 37125949779730 (mod 79164837199872), clock 43, endpoint 44150345696 + 94143178827 z. -/
def route62 : Chain :=
  ⟨⟨37125949779730, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37125949779730 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 3934422 (mod 8388608): B = 37129866211090 (mod 79164837199872), clock 43, endpoint 44155003133 + 94143178827 z. -/
def route63 : Chain :=
  ⟨⟨37129866211090, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37129866211090 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 3934927 (mod 8388608): B = 37134631989010 (mod 79164837199872), clock 43, endpoint 132482011853 + 282429536481 z. -/
def route64 : Chain :=
  ⟨⟨37134631989010, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37134631989010 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 3934962 (mod 8388608): B = 37134962290450 (mod 79164837199872), clock 43, endpoint 132483190241 + 282429536481 z. -/
def route65 : Chain :=
  ⟨⟨37134962290450, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37134962290450 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 3934971 (mod 8388608): B = 37135047225106 (mod 79164837199872), clock 43, endpoint 132483493253 + 282429536481 z. -/
def route66 : Chain :=
  ⟨⟨37135047225106, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37135047225106 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 3935319 (mod 8388608): B = 37138331365138 (mod 79164837199872), clock 43, endpoint 132495209795 + 282429536481 z. -/
def route67 : Chain :=
  ⟨⟨37138331365138, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37138331365138 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 3935839 (mod 8388608): B = 37143238700818 (mod 79164837199872), clock 43, endpoint 4907878418 + 10460353203 z. -/
def route68 : Chain :=
  ⟨⟨37143238700818, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37143238700818 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 3936049 (mod 8388608): B = 37145220509458 (mod 79164837199872), clock 43, endpoint 4908140282 + 10460353203 z. -/
def route69 : Chain :=
  ⟨⟨37145220509458, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37145220509458 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 3936269 (mod 8388608): B = 37147296689938 (mod 79164837199872), clock 43, endpoint 44175731537 + 94143178827 z. -/
def route70 : Chain :=
  ⟨⟨37147296689938, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37147296689938 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 3936746 (mod 8388608): B = 37151798226706 (mod 79164837199872), clock 43, endpoint 4909009421 + 10460353203 z. -/
def route71 : Chain :=
  ⟨⟨37151798226706, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37151798226706 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 3936803 (mod 8388608): B = 37152336146194 (mod 79164837199872), clock 43, endpoint 397635520319 + 847288609443 z. -/
def route72 : Chain :=
  ⟨⟨37152336146194, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37152336146194 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 3936875 (mod 8388608): B = 37153015623442 (mod 79164837199872), clock 43, endpoint 132547597553 + 282429536481 z. -/
def route73 : Chain :=
  ⟨⟨37153015623442, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37153015623442 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 3936957 (mod 8388608): B = 37153789472530 (mod 79164837199872), clock 43, endpoint 14727817595 + 31381059609 z. -/
def route74 : Chain :=
  ⟨⟨37153789472530, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37153789472530 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 3937152 (mod 8388608): B = 37155629723410 (mod 79164837199872), clock 43, endpoint 1193012312852 + 2541865828329 z. -/
def route75 : Chain :=
  ⟨⟨37155629723410, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37155629723410 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 3937582 (mod 8388608): B = 37159687712530 (mod 79164837199872), clock 43, endpoint 132571400987 + 282429536481 z. -/
def route76 : Chain :=
  ⟨⟨37159687712530, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37159687712530 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 3937693 (mod 8388608): B = 37160735239954 (mod 79164837199872), clock 43, endpoint 397725414482 + 847288609443 z. -/
def route77 : Chain :=
  ⟨⟨37160735239954, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37160735239954 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 3937698 (mod 8388608): B = 37160782425874 (mod 79164837199872), clock 43, endpoint 132575306501 + 282429536481 z. -/
def route78 : Chain :=
  ⟨⟨37160782425874, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37160782425874 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 3937908 (mod 8388608): B = 37162764234514 (mod 79164837199872), clock 43, endpoint 397747130483 + 847288609443 z. -/
def route79 : Chain :=
  ⟨⟨37162764234514, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37162764234514 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 3938247 (mod 8388608): B = 37165963439890 (mod 79164837199872), clock 43, endpoint 132593790356 + 282429536481 z. -/
def route80 : Chain :=
  ⟨⟨37165963439890, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37165963439890 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 3938843 (mod 8388608): B = 37171588001554 (mod 79164837199872), clock 43, endpoint 44204618873 + 94143178827 z. -/
def route81 : Chain :=
  ⟨⟨37171588001554, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37171588001554 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 3938963 (mod 8388608): B = 37172720463634 (mod 79164837199872), clock 43, endpoint 132617896805 + 282429536481 z. -/
def route82 : Chain :=
  ⟨⟨37172720463634, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37172720463634 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 3939335 (mod 8388608): B = 37176231096082 (mod 79164837199872), clock 43, endpoint 44210140463 + 94143178827 z. -/
def route83 : Chain :=
  ⟨⟨37176231096082, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37176231096082 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 3939435 (mod 8388608): B = 37177174814482 (mod 79164837199872), clock 43, endpoint 44211262736 + 94143178827 z. -/
def route84 : Chain :=
  ⟨⟨37177174814482, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37177174814482 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 3939602 (mod 8388608): B = 37178750824210 (mod 79164837199872), clock 43, endpoint 14737712312 + 31381059609 z. -/
def route85 : Chain :=
  ⟨⟨37178750824210, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37178750824210 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 3939645 (mod 8388608): B = 37179156623122 (mod 79164837199872), clock 43, endpoint 44213619512 + 94143178827 z. -/
def route86 : Chain :=
  ⟨⟨37179156623122, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37179156623122 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 3939679 (mod 8388608): B = 37179477487378 (mod 79164837199872), clock 43, endpoint 397926009767 + 847288609443 z. -/
def route87 : Chain :=
  ⟨⟨37179477487378, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37179477487378 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 3940251 (mod 8388608): B = 37184875556626 (mod 79164837199872), clock 43, endpoint 132661261478 + 282429536481 z. -/
def route88 : Chain :=
  ⟨⟨37184875556626, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37184875556626 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 3940604 (mod 8388608): B = 37188206882578 (mod 79164837199872), clock 43, endpoint 398019439082 + 847288609443 z. -/
def route89 : Chain :=
  ⟨⟨37188206882578, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37188206882578 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 3940854 (mod 8388608): B = 37190566178578 (mod 79164837199872), clock 43, endpoint 132681563417 + 282429536481 z. -/
def route90 : Chain :=
  ⟨⟨37190566178578, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37190566178578 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 3941095 (mod 8388608): B = 37192840539922 (mod 79164837199872), clock 43, endpoint 14743297496 + 31381059609 z. -/
def route91 : Chain :=
  ⟨⟨37192840539922, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37192840539922 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 3941106 (mod 8388608): B = 37192944348946 (mod 79164837199872), clock 43, endpoint 44230015937 + 94143178827 z. -/
def route92 : Chain :=
  ⟨⟨37192944348946, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37192944348946 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 3941331 (mod 8388608): B = 37195067715346 (mod 79164837199872), clock 43, endpoint 132697623161 + 282429536481 z. -/
def route93 : Chain :=
  ⟨⟨37195067715346, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37195067715346 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 3941811 (mod 8388608): B = 37199597563666 (mod 79164837199872), clock 43, endpoint 398141351723 + 847288609443 z. -/
def route94 : Chain :=
  ⟨⟨37199597563666, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37199597563666 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 3942066 (mod 8388608): B = 37202004045586 (mod 79164837199872), clock 43, endpoint 132722369309 + 282429536481 z. -/
def route95 : Chain :=
  ⟨⟨37202004045586, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37202004045586 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 3942185 (mod 8388608): B = 37203127070482 (mod 79164837199872), clock 43, endpoint 44242125275 + 94143178827 z. -/
def route96 : Chain :=
  ⟨⟨37203127070482, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37203127070482 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 3942275 (mod 8388608): B = 37203976417042 (mod 79164837199872), clock 43, endpoint 398188217891 + 847288609443 z. -/
def route97 : Chain :=
  ⟨⟨37203976417042, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37203976417042 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 3942531 (mod 8388608): B = 37206392336146 (mod 79164837199872), clock 43, endpoint 398214075089 + 847288609443 z. -/
def route98 : Chain :=
  ⟨⟨37206392336146, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37206392336146 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 3942591 (mod 8388608): B = 37206958567186 (mod 79164837199872), clock 43, endpoint 14748893903 + 31381059609 z. -/
def route99 : Chain :=
  ⟨⟨37206958567186, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37206958567186 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 3942742 (mod 8388608): B = 37208383581970 (mod 79164837199872), clock 43, endpoint 44248376342 + 94143178827 z. -/
def route100 : Chain :=
  ⟨⟨37208383581970, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37208383581970 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 3943088 (mod 8388608): B = 37211648847634 (mod 79164837199872), clock 43, endpoint 398270334692 + 847288609443 z. -/
def route101 : Chain :=
  ⟨⟨37211648847634, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37211648847634 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 3943431 (mod 8388608): B = 37214885801746 (mod 79164837199872), clock 43, endpoint 14752036271 + 31381059609 z. -/
def route102 : Chain :=
  ⟨⟨37214885801746, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37214885801746 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 3943438 (mod 8388608): B = 37214951862034 (mod 79164837199872), clock 43, endpoint 44256187370 + 94143178827 z. -/
def route103 : Chain :=
  ⟨⟨37214951862034, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37214951862034 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 3943775 (mod 8388608): B = 37218132193042 (mod 79164837199872), clock 43, endpoint 14753323145 + 31381059609 z. -/
def route104 : Chain :=
  ⟨⟨37218132193042, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37218132193042 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 3943858 (mod 8388608): B = 37218915479314 (mod 79164837199872), clock 43, endpoint 44260900922 + 94143178827 z. -/
def route105 : Chain :=
  ⟨⟨37218915479314, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37218915479314 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 3944022 (mod 8388608): B = 37220463177490 (mod 79164837199872), clock 43, endpoint 132788224352 + 282429536481 z. -/
def route106 : Chain :=
  ⟨⟨37220463177490, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37220463177490 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 3944338 (mod 8388608): B = 37223445327634 (mod 79164837199872), clock 43, endpoint 14755429280 + 31381059609 z. -/
def route107 : Chain :=
  ⟨⟨37223445327634, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37223445327634 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 3944777 (mod 8388608): B = 37227588251410 (mod 79164837199872), clock 43, endpoint 132813643862 + 282429536481 z. -/
def route108 : Chain :=
  ⟨⟨37227588251410, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37227588251410 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 3945001 (mod 8388608): B = 37229702180626 (mod 79164837199872), clock 43, endpoint 132821185544 + 282429536481 z. -/
def route109 : Chain :=
  ⟨⟨37229702180626, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37229702180626 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 3945007 (mod 8388608): B = 37229758803730 (mod 79164837199872), clock 43, endpoint 398464162670 + 847288609443 z. -/
def route110 : Chain :=
  ⟨⟨37229758803730, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37229758803730 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 3945134 (mod 8388608): B = 37230957326098 (mod 79164837199872), clock 43, endpoint 14758407047 + 31381059609 z. -/
def route111 : Chain :=
  ⟨⟨37230957326098, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37230957326098 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 3945136 (mod 8388608): B = 37230976200466 (mod 79164837199872), clock 43, endpoint 132825730754 + 282429536481 z. -/
def route112 : Chain :=
  ⟨⟨37230976200466, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37230976200466 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 3945856 (mod 8388608): B = 37237770972946 (mod 79164837199872), clock 43, endpoint 132849971876 + 282429536481 z. -/
def route113 : Chain :=
  ⟨⟨37237770972946, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37237770972946 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 3946038 (mod 8388608): B = 37239488540434 (mod 79164837199872), clock 43, endpoint 14761788833 + 31381059609 z. -/
def route114 : Chain :=
  ⟨⟨37239488540434, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37239488540434 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 3946049 (mod 8388608): B = 37239592349458 (mod 79164837199872), clock 43, endpoint 44285489948 + 94143178827 z. -/
def route115 : Chain :=
  ⟨⟨37239592349458, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37239592349458 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 3946116 (mod 8388608): B = 37240224640786 (mod 79164837199872), clock 43, endpoint 398576176841 + 847288609443 z. -/
def route116 : Chain :=
  ⟨⟨37240224640786, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37240224640786 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 3946153 (mod 8388608): B = 37240573816594 (mod 79164837199872), clock 43, endpoint 398579914019 + 847288609443 z. -/
def route117 : Chain :=
  ⟨⟨37240573816594, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37240573816594 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 3946414 (mod 8388608): B = 37243036921618 (mod 79164837199872), clock 43, endpoint 132868758746 + 282429536481 z. -/
def route118 : Chain :=
  ⟨⟨37243036921618, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37243036921618 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 3946633 (mod 8388608): B = 37245103664914 (mod 79164837199872), clock 43, endpoint 132876132086 + 282429536481 z. -/
def route119 : Chain :=
  ⟨⟨37245103664914, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37245103664914 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 3946900 (mod 8388608): B = 37247623393042 (mod 79164837199872), clock 43, endpoint 132885121502 + 282429536481 z. -/
def route120 : Chain :=
  ⟨⟨37247623393042, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37247623393042 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 3947082 (mod 8388608): B = 37249340960530 (mod 79164837199872), clock 43, endpoint 14765694347 + 31381059609 z. -/
def route121 : Chain :=
  ⟨⟨37249340960530, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37249340960530 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 3947155 (mod 8388608): B = 37250029874962 (mod 79164837199872), clock 43, endpoint 132893706899 + 282429536481 z. -/
def route122 : Chain :=
  ⟨⟨37250029874962, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37250029874962 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 3947230 (mod 8388608): B = 37250737663762 (mod 79164837199872), clock 43, endpoint 398688696047 + 847288609443 z. -/
def route123 : Chain :=
  ⟨⟨37250737663762, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37250737663762 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 3947303 (mod 8388608): B = 37251426578194 (mod 79164837199872), clock 43, endpoint 44299563266 + 94143178827 z. -/
def route124 : Chain :=
  ⟨⟨37251426578194, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37251426578194 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 3947338 (mod 8388608): B = 37251756879634 (mod 79164837199872), clock 43, endpoint 44299956062 + 94143178827 z. -/
def route125 : Chain :=
  ⟨⟨37251756879634, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37251756879634 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 3947508 (mod 8388608): B = 37253361200914 (mod 79164837199872), clock 43, endpoint 3588450978107 + 7625597484987 z. -/
def route126 : Chain :=
  ⟨⟨37253361200914, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37253361200914 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 3947636 (mod 8388608): B = 37254569160466 (mod 79164837199872), clock 43, endpoint 398729703944 + 847288609443 z. -/
def route127 : Chain :=
  ⟨⟨37254569160466, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37254569160466 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 3947822 (mod 8388608): B = 37256324476690 (mod 79164837199872), clock 43, endpoint 398748490814 + 847288609443 z. -/
def route128 : Chain :=
  ⟨⟨37256324476690, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37256324476690 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 3947967 (mod 8388608): B = 37257692868370 (mod 79164837199872), clock 43, endpoint 44307015167 + 94143178827 z. -/
def route129 : Chain :=
  ⟨⟨37257692868370, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37257692868370 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 3948066 (mod 8388608): B = 37258627149586 (mod 79164837199872), clock 43, endpoint 398773135955 + 847288609443 z. -/
def route130 : Chain :=
  ⟨⟨37258627149586, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37258627149586 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 3948330 (mod 8388608): B = 37261118566162 (mod 79164837199872), clock 43, endpoint 132933267065 + 282429536481 z. -/
def route131 : Chain :=
  ⟨⟨37261118566162, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37261118566162 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 3948443 (mod 8388608): B = 37262184967954 (mod 79164837199872), clock 43, endpoint 132937071572 + 282429536481 z. -/
def route132 : Chain :=
  ⟨⟨37262184967954, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37262184967954 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 3949240 (mod 8388608): B = 37269706403602 (mod 79164837199872), clock 43, endpoint 14773767239 + 31381059609 z. -/
def route133 : Chain :=
  ⟨⟨37269706403602, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37269706403602 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 3949279 (mod 8388608): B = 37270074453778 (mod 79164837199872), clock 43, endpoint 132965218208 + 282429536481 z. -/
def route134 : Chain :=
  ⟨⟨37270074453778, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37270074453778 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 3949390 (mod 8388608): B = 37271121981202 (mod 79164837199872), clock 43, endpoint 398906866145 + 847288609443 z. -/
def route135 : Chain :=
  ⟨⟨37271121981202, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37271121981202 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 3949544 (mod 8388608): B = 37272575307538 (mod 79164837199872), clock 43, endpoint 398922420860 + 847288609443 z. -/
def route136 : Chain :=
  ⟨⟨37272575307538, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37272575307538 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 3949720 (mod 8388608): B = 37274236251922 (mod 79164837199872), clock 43, endpoint 132980065895 + 282429536481 z. -/
def route137 : Chain :=
  ⟨⟨37274236251922, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37274236251922 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 3949755 (mod 8388608): B = 37274566553362 (mod 79164837199872), clock 43, endpoint 132981244283 + 282429536481 z. -/
def route138 : Chain :=
  ⟨⟨37274566553362, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37274566553362 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 3949762 (mod 8388608): B = 37274632613650 (mod 79164837199872), clock 43, endpoint 14775719996 + 31381059609 z. -/
def route139 : Chain :=
  ⟨⟨37274632613650, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37274632613650 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 3949791 (mod 8388608): B = 37274906291986 (mod 79164837199872), clock 43, endpoint 132982456340 + 282429536481 z. -/
def route140 : Chain :=
  ⟨⟨37274906291986, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37274906291986 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 3949981 (mod 8388608): B = 37276699356946 (mod 79164837199872), clock 43, endpoint 398966559905 + 847288609443 z. -/
def route141 : Chain :=
  ⟨⟨37276699356946, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37276699356946 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 3950288 (mod 8388608): B = 37279596572434 (mod 79164837199872), clock 43, endpoint 132999189446 + 282429536481 z. -/
def route142 : Chain :=
  ⟨⟨37279596572434, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37279596572434 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 3950979 (mod 8388608): B = 37286117666578 (mod 79164837199872), clock 43, endpoint 399067362566 + 847288609443 z. -/
def route143 : Chain :=
  ⟨⟨37286117666578, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37286117666578 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 3951155 (mod 8388608): B = 37287778610962 (mod 79164837199872), clock 43, endpoint 4926977030 + 10460353203 z. -/
def route144 : Chain :=
  ⟨⟨37287778610962, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37287778610962 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 3951201 (mod 8388608): B = 37288212721426 (mod 79164837199872), clock 43, endpoint 44343309512 + 94143178827 z. -/
def route145 : Chain :=
  ⟨⟨37288212721426, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37288212721426 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 3951514 (mod 8388608): B = 37291166560018 (mod 79164837199872), clock 43, endpoint 44346822230 + 94143178827 z. -/
def route146 : Chain :=
  ⟨⟨37291166560018, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37291166560018 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 3952145 (mod 8388608): B = 37297121423122 (mod 79164837199872), clock 43, endpoint 133061711339 + 282429536481 z. -/
def route147 : Chain :=
  ⟨⟨37297121423122, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37297121423122 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 3952367 (mod 8388608): B = 37299216477970 (mod 79164837199872), clock 43, endpoint 133069185686 + 282429536481 z. -/
def route148 : Chain :=
  ⟨⟨37299216477970, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37299216477970 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 3952626 (mod 8388608): B = 37301660708626 (mod 79164837199872), clock 43, endpoint 399233717264 + 847288609443 z. -/
def route149 : Chain :=
  ⟨⟨37301660708626, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37301660708626 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 3952768 (mod 8388608): B = 37303000788754 (mod 79164837199872), clock 43, endpoint 44360895548 + 94143178827 z. -/
def route150 : Chain :=
  ⟨⟨37303000788754, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37303000788754 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 3952850 (mod 8388608): B = 37303774637842 (mod 79164837199872), clock 43, endpoint 399256342310 + 847288609443 z. -/
def route151 : Chain :=
  ⟨⟨37303774637842, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37303774637842 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 3952969 (mod 8388608): B = 37304897662738 (mod 79164837199872), clock 43, endpoint 133089453956 + 282429536481 z. -/
def route152 : Chain :=
  ⟨⟨37304897662738, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37304897662738 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 3953467 (mod 8388608): B = 37309597380370 (mod 79164837199872), clock 43, endpoint 44368740245 + 94143178827 z. -/
def route153 : Chain :=
  ⟨⟨37309597380370, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37309597380370 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 3953473 (mod 8388608): B = 37309654003474 (mod 79164837199872), clock 43, endpoint 399319268222 + 847288609443 z. -/
def route154 : Chain :=
  ⟨⟨37309654003474, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37309654003474 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 3953595 (mod 8388608): B = 37310805339922 (mod 79164837199872), clock 43, endpoint 133110530264 + 282429536481 z. -/
def route155 : Chain :=
  ⟨⟨37310805339922, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37310805339922 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 3954176 (mod 8388608): B = 37316288343826 (mod 79164837199872), clock 43, endpoint 133130091503 + 282429536481 z. -/
def route156 : Chain :=
  ⟨⟨37316288343826, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37316288343826 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 3954288 (mod 8388608): B = 37317345308434 (mod 79164837199872), clock 43, endpoint 14792651372 + 31381059609 z. -/
def route157 : Chain :=
  ⟨⟨37317345308434, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37317345308434 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 3954891 (mod 8388608): B = 37323035930386 (mod 79164837199872), clock 43, endpoint 44384721428 + 94143178827 z. -/
def route158 : Chain :=
  ⟨⟨37323035930386, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37323035930386 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 3955160 (mod 8388608): B = 37325574532882 (mod 79164837199872), clock 43, endpoint 14795913449 + 31381059609 z. -/
def route159 : Chain :=
  ⟨⟨37325574532882, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37325574532882 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 3955186 (mod 8388608): B = 37325819899666 (mod 79164837199872), clock 43, endpoint 133164096410 + 282429536481 z. -/
def route160 : Chain :=
  ⟨⟨37325819899666, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37325819899666 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 3956258 (mod 8388608): B = 37335936560914 (mod 79164837199872), clock 43, endpoint 399600566237 + 847288609443 z. -/
def route161 : Chain :=
  ⟨⟨37335936560914, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37335936560914 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 3957639 (mod 8388608): B = 37348969312018 (mod 79164837199872), clock 43, endpoint 399740053691 + 847288609443 z. -/
def route162 : Chain :=
  ⟨⟨37348969312018, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37348969312018 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 3959382 (mod 8388608): B = 37365418323730 (mod 79164837199872), clock 43, endpoint 44435122760 + 94143178827 z. -/
def route163 : Chain :=
  ⟨⟨37365418323730, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37365418323730 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 3959767 (mod 8388608): B = 37369051639570 (mod 79164837199872), clock 43, endpoint 399954991634 + 847288609443 z. -/
def route164 : Chain :=
  ⟨⟨37369051639570, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37369051639570 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 3960006 (mod 8388608): B = 37371307126546 (mod 79164837199872), clock 43, endpoint 399979131752 + 847288609443 z. -/
def route165 : Chain :=
  ⟨⟨37371307126546, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37371307126546 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 3960253 (mod 8388608): B = 37373638110994 (mod 79164837199872), clock 43, endpoint 44444897768 + 94143178827 z. -/
def route166 : Chain :=
  ⟨⟨37373638110994, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37373638110994 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 3960279 (mod 8388608): B = 37373883477778 (mod 79164837199872), clock 43, endpoint 133335568676 + 282429536481 z. -/
def route167 : Chain :=
  ⟨⟨37373883477778, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37373883477778 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 3960361 (mod 8388608): B = 37374657326866 (mod 79164837199872), clock 43, endpoint 44446109825 + 94143178827 z. -/
def route168 : Chain :=
  ⟨⟨37374657326866, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37374657326866 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 3960592 (mod 8388608): B = 37376837316370 (mod 79164837199872), clock 43, endpoint 133346106830 + 282429536481 z. -/
def route169 : Chain :=
  ⟨⟨37376837316370, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37376837316370 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 3960733 (mod 8388608): B = 37378167959314 (mod 79164837199872), clock 43, endpoint 14816761562 + 31381059609 z. -/
def route170 : Chain :=
  ⟨⟨37378167959314, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37378167959314 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 3960790 (mod 8388608): B = 37378705878802 (mod 79164837199872), clock 43, endpoint 133352773139 + 282429536481 z. -/
def route171 : Chain :=
  ⟨⟨37378705878802, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37378705878802 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 3961312 (mod 8388608): B = 37383632088850 (mod 79164837199872), clock 43, endpoint 133370347952 + 282429536481 z. -/
def route172 : Chain :=
  ⟨⟨37383632088850, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37383632088850 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 3961542 (mod 8388608): B = 37385802641170 (mod 79164837199872), clock 43, endpoint 44459363882 + 94143178827 z. -/
def route173 : Chain :=
  ⟨⟨37385802641170, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37385802641170 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 3961870 (mod 8388608): B = 37388898037522 (mod 79164837199872), clock 43, endpoint 133389134822 + 282429536481 z. -/
def route174 : Chain :=
  ⟨⟨37388898037522, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37388898037522 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 3962226 (mod 8388608): B = 37392257675026 (mod 79164837199872), clock 43, endpoint 14822346746 + 31381059609 z. -/
def route175 : Chain :=
  ⟨⟨37392257675026, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37392257675026 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 3962276 (mod 8388608): B = 37392729534226 (mod 79164837199872), clock 43, endpoint 400208412359 + 847288609443 z. -/
def route176 : Chain :=
  ⟨⟨37392729534226, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37392729534226 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 3962365 (mod 8388608): B = 37393569443602 (mod 79164837199872), clock 43, endpoint 4940955578 + 10460353203 z. -/
def route177 : Chain :=
  ⟨⟨37393569443602, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37393569443602 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 3963575 (mod 8388608): B = 37404988436242 (mod 79164837199872), clock 43, endpoint 133446539144 + 282429536481 z. -/
def route178 : Chain :=
  ⟨⟨37404988436242, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37404988436242 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 3963722 (mod 8388608): B = 37406375702290 (mod 79164837199872), clock 43, endpoint 14827943153 + 31381059609 z. -/
def route179 : Chain :=
  ⟨⟨37406375702290, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37406375702290 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 3963760 (mod 8388608): B = 37406734315282 (mod 79164837199872), clock 43, endpoint 133452767765 + 282429536481 z. -/
def route180 : Chain :=
  ⟨⟨37406734315282, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37406734315282 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 3963795 (mod 8388608): B = 37407064616722 (mod 79164837199872), clock 43, endpoint 133453946153 + 282429536481 z. -/
def route181 : Chain :=
  ⟨⟨37407064616722, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37407064616722 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 3963803 (mod 8388608): B = 37407140114194 (mod 79164837199872), clock 43, endpoint 44484738500 + 94143178827 z. -/
def route182 : Chain :=
  ⟨⟨37407140114194, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37407140114194 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 3963837 (mod 8388608): B = 37407460978450 (mod 79164837199872), clock 43, endpoint 400366080659 + 847288609443 z. -/
def route183 : Chain :=
  ⟨⟨37407460978450, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37407460978450 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 3963870 (mod 8388608): B = 37407772405522 (mod 79164837199872), clock 43, endpoint 400369413809 + 847288609443 z. -/
def route184 : Chain :=
  ⟨⟨37407772405522, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37407772405522 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 3963888 (mod 8388608): B = 37407942274834 (mod 79164837199872), clock 43, endpoint 133457077298 + 282429536481 z. -/
def route185 : Chain :=
  ⟨⟨37407942274834, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37407942274834 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 3963934 (mod 8388608): B = 37408376385298 (mod 79164837199872), clock 43, endpoint 133458626036 + 282429536481 z. -/
def route186 : Chain :=
  ⟨⟨37408376385298, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37408376385298 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 3964074 (mod 8388608): B = 37409697591058 (mod 79164837199872), clock 43, endpoint 4943086652 + 10460353203 z. -/
def route187 : Chain :=
  ⟨⟨37409697591058, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37409697591058 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 3964132 (mod 8388608): B = 37410244947730 (mod 79164837199872), clock 43, endpoint 133465292345 + 282429536481 z. -/
def route188 : Chain :=
  ⟨⟨37410244947730, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37410244947730 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 3964270 (mod 8388608): B = 37411547279122 (mod 79164837199872), clock 43, endpoint 1201229447033 + 2541865828329 z. -/
def route189 : Chain :=
  ⟨⟨37411547279122, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37411547279122 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 3964340 (mod 8388608): B = 37412207882002 (mod 79164837199872), clock 43, endpoint 133472295335 + 282429536481 z. -/
def route190 : Chain :=
  ⟨⟨37412207882002, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37412207882002 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 3964392 (mod 8388608): B = 37412698615570 (mod 79164837199872), clock 43, endpoint 400422138248 + 847288609443 z. -/
def route191 : Chain :=
  ⟨⟨37412698615570, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37412698615570 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 3964489 (mod 8388608): B = 37413614022418 (mod 79164837199872), clock 43, endpoint 400431935702 + 847288609443 z. -/
def route192 : Chain :=
  ⟨⟨37413614022418, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37413614022418 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 3965257 (mod 8388608): B = 37420861779730 (mod 79164837199872), clock 43, endpoint 133503169097 + 282429536481 z. -/
def route193 : Chain :=
  ⟨⟨37420861779730, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37420861779730 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 3965371 (mod 8388608): B = 37421937618706 (mod 79164837199872), clock 43, endpoint 44502335759 + 94143178827 z. -/
def route194 : Chain :=
  ⟨⟨37421937618706, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37421937618706 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 3965814 (mod 8388608): B = 37426118291218 (mod 79164837199872), clock 43, endpoint 133521922298 + 282429536481 z. -/
def route195 : Chain :=
  ⟨⟨37426118291218, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37426118291218 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 3965963 (mod 8388608): B = 37427524431634 (mod 79164837199872), clock 43, endpoint 44508979622 + 94143178827 z. -/
def route196 : Chain :=
  ⟨⟨37427524431634, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37427524431634 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 3966260 (mod 8388608): B = 37430327275282 (mod 79164837199872), clock 43, endpoint 400610814977 + 847288609443 z. -/
def route197 : Chain :=
  ⟨⟨37430327275282, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37430327275282 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 3966864 (mod 8388608): B = 37436027334418 (mod 79164837199872), clock 43, endpoint 400671821801 + 847288609443 z. -/
def route198 : Chain :=
  ⟨⟨37436027334418, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37436027334418 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 3966973 (mod 8388608): B = 37437055987474 (mod 79164837199872), clock 43, endpoint 44520314591 + 94143178827 z. -/
def route199 : Chain :=
  ⟨⟨37437055987474, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37437055987474 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 3966987 (mod 8388608): B = 37437188108050 (mod 79164837199872), clock 43, endpoint 133561415126 + 282429536481 z. -/
def route200 : Chain :=
  ⟨⟨37437188108050, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37437188108050 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 3967147 (mod 8388608): B = 37438698057490 (mod 79164837199872), clock 43, endpoint 44522267348 + 94143178827 z. -/
def route201 : Chain :=
  ⟨⟨37438698057490, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37438698057490 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 3967309 (mod 8388608): B = 37440226881298 (mod 79164837199872), clock 43, endpoint 14841361811 + 31381059609 z. -/
def route202 : Chain :=
  ⟨⟨37440226881298, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37440226881298 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 3967561 (mod 8388608): B = 37442605051666 (mod 79164837199872), clock 43, endpoint 400742222060 + 847288609443 z. -/
def route203 : Chain :=
  ⟨⟨37442605051666, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37442605051666 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 3967966 (mod 8388608): B = 37446427111186 (mod 79164837199872), clock 43, endpoint 400783128950 + 847288609443 z. -/
def route204 : Chain :=
  ⟨⟨37446427111186, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37446427111186 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 3968216 (mod 8388608): B = 37448786407186 (mod 79164837199872), clock 43, endpoint 133602793373 + 282429536481 z. -/
def route205 : Chain :=
  ⟨⟨37448786407186, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37448786407186 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 3968366 (mod 8388608): B = 37450201984786 (mod 79164837199872), clock 43, endpoint 1202470592456 + 2541865828329 z. -/
def route206 : Chain :=
  ⟨⟨37450201984786, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37450201984786 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 3968403 (mod 8388608): B = 37450551160594 (mod 79164837199872), clock 43, endpoint 400827267992 + 847288609443 z. -/
def route207 : Chain :=
  ⟨⟨37450551160594, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37450551160594 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 3968659 (mod 8388608): B = 37452967079698 (mod 79164837199872), clock 43, endpoint 133617708398 + 282429536481 z. -/
def route208 : Chain :=
  ⟨⟨37452967079698, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37452967079698 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 3968711 (mod 8388608): B = 37453457813266 (mod 79164837199872), clock 43, endpoint 44539819715 + 94143178827 z. -/
def route209 : Chain :=
  ⟨⟨37453457813266, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37453457813266 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 3968735 (mod 8388608): B = 37453684305682 (mod 79164837199872), clock 43, endpoint 14846696354 + 31381059609 z. -/
def route210 : Chain :=
  ⟨⟨37453684305682, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37453684305682 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 3968848 (mod 8388608): B = 37454750707474 (mod 79164837199872), clock 43, endpoint 400872215072 + 847288609443 z. -/
def route211 : Chain :=
  ⟨⟨37454750707474, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37454750707474 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 3969110 (mod 8388608): B = 37457223249682 (mod 79164837199872), clock 43, endpoint 133632892766 + 282429536481 z. -/
def route212 : Chain :=
  ⟨⟨37457223249682, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37457223249682 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 3969219 (mod 8388608): B = 37458251902738 (mod 79164837199872), clock 43, endpoint 400909687805 + 847288609443 z. -/
def route213 : Chain :=
  ⟨⟨37458251902738, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37458251902738 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 3969330 (mod 8388608): B = 37459299430162 (mod 79164837199872), clock 43, endpoint 133640299775 + 282429536481 z. -/
def route214 : Chain :=
  ⟨⟨37459299430162, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37459299430162 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 3969373 (mod 8388608): B = 37459705229074 (mod 79164837199872), clock 43, endpoint 44547249170 + 94143178827 z. -/
def route215 : Chain :=
  ⟨⟨37459705229074, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37459705229074 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 3969884 (mod 8388608): B = 37464527630098 (mod 79164837199872), clock 43, endpoint 14850994664 + 31381059609 z. -/
def route216 : Chain :=
  ⟨⟨37464527630098, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37464527630098 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 3970224 (mod 8388608): B = 37467736272658 (mod 79164837199872), clock 43, endpoint 133670399168 + 282429536481 z. -/
def route217 : Chain :=
  ⟨⟨37467736272658, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37467736272658 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 3970542 (mod 8388608): B = 37470737297170 (mod 79164837199872), clock 43, endpoint 401043316988 + 847288609443 z. -/
def route218 : Chain :=
  ⟨⟨37470737297170, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37470737297170 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 3970871 (mod 8388608): B = 37473842130706 (mod 79164837199872), clock 43, endpoint 44564060837 + 94143178827 z. -/
def route219 : Chain :=
  ⟨⟨37473842130706, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37473842130706 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 3970920 (mod 8388608): B = 37474304552722 (mod 79164837199872), clock 43, endpoint 133693832252 + 282429536481 z. -/
def route220 : Chain :=
  ⟨⟨37474304552722, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37474304552722 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 3971088 (mod 8388608): B = 37475889999634 (mod 79164837199872), clock 43, endpoint 1203295396616 + 2541865828329 z. -/
def route221 : Chain :=
  ⟨⟨37475889999634, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37475889999634 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 3971113 (mod 8388608): B = 37476125929234 (mod 79164837199872), clock 43, endpoint 44566776740 + 94143178827 z. -/
def route222 : Chain :=
  ⟨⟨37476125929234, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37476125929234 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 3971198 (mod 8388608): B = 37476928089874 (mod 79164837199872), clock 43, endpoint 133703192018 + 282429536481 z. -/
def route223 : Chain :=
  ⟨⟨37476928089874, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37476928089874 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 3971207 (mod 8388608): B = 37477013024530 (mod 79164837199872), clock 43, endpoint 4951981298 + 10460353203 z. -/
def route224 : Chain :=
  ⟨⟨37477013024530, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37477013024530 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 3971252 (mod 8388608): B = 37477437697810 (mod 79164837199872), clock 43, endpoint 44568336701 + 94143178827 z. -/
def route225 : Chain :=
  ⟨⟨37477437697810, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37477437697810 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 3971390 (mod 8388608): B = 37478740029202 (mod 79164837199872), clock 43, endpoint 401128968953 + 847288609443 z. -/
def route226 : Chain :=
  ⟨⟨37478740029202, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37478740029202 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 3971598 (mod 8388608): B = 37480702963474 (mod 79164837199872), clock 43, endpoint 401149977923 + 847288609443 z. -/
def route227 : Chain :=
  ⟨⟨37480702963474, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37480702963474 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 3972009 (mod 8388608): B = 37484581646098 (mod 79164837199872), clock 43, endpoint 4952981369 + 10460353203 z. -/
def route228 : Chain :=
  ⟨⟨37484581646098, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37484581646098 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 3972080 (mod 8388608): B = 37485251686162 (mod 79164837199872), clock 43, endpoint 133732887392 + 282429536481 z. -/
def route229 : Chain :=
  ⟨⟨37485251686162, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37485251686162 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 3972115 (mod 8388608): B = 37485581987602 (mod 79164837199872), clock 43, endpoint 133734065780 + 282429536481 z. -/
def route230 : Chain :=
  ⟨⟨37485581987602, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37485581987602 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 3972418 (mod 8388608): B = 37488441454354 (mod 79164837199872), clock 43, endpoint 133744267253 + 282429536481 z. -/
def route231 : Chain :=
  ⟨⟨37488441454354, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37488441454354 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 3972590 (mod 8388608): B = 37490064650002 (mod 79164837199872), clock 43, endpoint 1203750523676 + 2541865828329 z. -/
def route232 : Chain :=
  ⟨⟨37490064650002, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37490064650002 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 3973060 (mod 8388608): B = 37494500126482 (mod 79164837199872), clock 43, endpoint 401297646755 + 847288609443 z. -/
def route233 : Chain :=
  ⟨⟨37494500126482, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37494500126482 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 3973204 (mod 8388608): B = 37495859080978 (mod 79164837199872), clock 43, endpoint 401312191427 + 847288609443 z. -/
def route234 : Chain :=
  ⟨⟨37495859080978, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37495859080978 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 3973471 (mod 8388608): B = 37498378809106 (mod 79164837199872), clock 43, endpoint 14864413322 + 31381059609 z. -/
def route235 : Chain :=
  ⟨⟨37498378809106, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37498378809106 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 3973519 (mod 8388608): B = 37498831793938 (mod 79164837199872), clock 43, endpoint 44593778657 + 94143178827 z. -/
def route236 : Chain :=
  ⟨⟨37498831793938, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37498831793938 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 3973555 (mod 8388608): B = 37499171532562 (mod 79164837199872), clock 43, endpoint 401347644068 + 847288609443 z. -/
def route237 : Chain :=
  ⟨⟨37499171532562, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37499171532562 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 3973724 (mod 8388608): B = 37500766416658 (mod 79164837199872), clock 43, endpoint 44596079318 + 94143178827 z. -/
def route238 : Chain :=
  ⟨⟨37500766416658, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37500766416658 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 3973948 (mod 8388608): B = 37502880345874 (mod 79164837199872), clock 43, endpoint 133795779635 + 282429536481 z. -/
def route239 : Chain :=
  ⟨⟨37502880345874, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37502880345874 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 3974000 (mod 8388608): B = 37503371079442 (mod 79164837199872), clock 43, endpoint 401392591148 + 847288609443 z. -/
def route240 : Chain :=
  ⟨⟨37503371079442, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37503371079442 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 3974019 (mod 8388608): B = 37503550385938 (mod 79164837199872), clock 43, endpoint 401394510236 + 847288609443 z. -/
def route241 : Chain :=
  ⟨⟨37503550385938, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37503550385938 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 3974803 (mod 8388608): B = 37510949138194 (mod 79164837199872), clock 43, endpoint 44608188656 + 94143178827 z. -/
def route242 : Chain :=
  ⟨⟨37510949138194, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37510949138194 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 3974978 (mod 8388608): B = 37512600645394 (mod 79164837199872), clock 43, endpoint 44610152636 + 94143178827 z. -/
def route243 : Chain :=
  ⟨⟨37512600645394, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37512600645394 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 3975167 (mod 8388608): B = 37514384273170 (mod 79164837199872), clock 43, endpoint 133836821201 + 282429536481 z. -/
def route244 : Chain :=
  ⟨⟨37514384273170, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37514384273170 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 3975410 (mod 8388608): B = 37516677508882 (mod 79164837199872), clock 43, endpoint 1204605023213 + 2541865828329 z. -/
def route245 : Chain :=
  ⟨⟨37516677508882, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37516677508882 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 3975658 (mod 8388608): B = 37519017930514 (mod 79164837199872), clock 43, endpoint 133853352302 + 282429536481 z. -/
def route246 : Chain :=
  ⟨⟨37519017930514, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37519017930514 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 3975868 (mod 8388608): B = 37520999739154 (mod 79164837199872), clock 43, endpoint 401581267877 + 847288609443 z. -/
def route247 : Chain :=
  ⟨⟨37520999739154, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37520999739154 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 3975887 (mod 8388608): B = 37521179045650 (mod 79164837199872), clock 43, endpoint 44620354109 + 94143178827 z. -/
def route248 : Chain :=
  ⟨⟨37521179045650, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37521179045650 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 3976393 (mod 8388608): B = 37525954260754 (mod 79164837199872), clock 43, endpoint 14875344272 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨37525954260754, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37525954260754 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 3976452 (mod 8388608): B = 37526511054610 (mod 79164837199872), clock 43, endpoint 401640254606 + 847288609443 z. -/
def route250 : Chain :=
  ⟨⟨37526511054610, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37526511054610 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 3976624 (mod 8388608): B = 37528134250258 (mod 79164837199872), clock 43, endpoint 1204972882229 + 2541865828329 z. -/
def route251 : Chain :=
  ⟨⟨37528134250258, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37528134250258 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 3976686 (mod 8388608): B = 37528719355666 (mod 79164837199872), clock 43, endpoint 1204991669099 + 2541865828329 z. -/
def route252 : Chain :=
  ⟨⟨37528719355666, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37528719355666 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 3977055 (mod 8388608): B = 37532201676562 (mod 79164837199872), clock 43, endpoint 14877820757 + 31381059609 z. -/
def route253 : Chain :=
  ⟨⟨37532201676562, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37532201676562 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 3977233 (mod 8388608): B = 37533881495314 (mod 79164837199872), clock 43, endpoint 14878486640 + 31381059609 z. -/
def route254 : Chain :=
  ⟨⟨37533881495314, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37533881495314 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 3977264 (mod 8388608): B = 37534174048018 (mod 79164837199872), clock 43, endpoint 3615500433602 + 7625597484987 z. -/
def route255 : Chain :=
  ⟨⟨37534174048018, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37534174048018 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 3977501 (mod 8388608): B = 37536410660626 (mod 79164837199872), clock 43, endpoint 133915402838 + 282429536481 z. -/
def route256 : Chain :=
  ⟨⟨37536410660626, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37536410660626 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 3977762 (mod 8388608): B = 37538873765650 (mod 79164837199872), clock 43, endpoint 44641396748 + 94143178827 z. -/
def route257 : Chain :=
  ⟨⟨37538873765650, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37538873765650 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 3978096 (mod 8388608): B = 37542025785106 (mod 79164837199872), clock 43, endpoint 401806306289 + 847288609443 z. -/
def route258 : Chain :=
  ⟨⟨37542025785106, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37542025785106 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 3978145 (mod 8388608): B = 37542488207122 (mod 79164837199872), clock 43, endpoint 44645695058 + 94143178827 z. -/
def route259 : Chain :=
  ⟨⟨37542488207122, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37542488207122 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 3978685 (mod 8388608): B = 37547584286482 (mod 79164837199872), clock 43, endpoint 133955266016 + 282429536481 z. -/
def route260 : Chain :=
  ⟨⟨37547584286482, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37547584286482 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 3979434 (mod 8388608): B = 37554652737298 (mod 79164837199872), clock 43, endpoint 44660161172 + 94143178827 z. -/
def route261 : Chain :=
  ⟨⟨37554652737298, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37554652737298 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 3980222 (mod 8388608): B = 37562089238290 (mod 79164837199872), clock 43, endpoint 14889668231 + 31381059609 z. -/
def route262 : Chain :=
  ⟨⟨37562089238290, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37562089238290 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 3980270 (mod 8388608): B = 37562542223122 (mod 79164837199872), clock 43, endpoint 44669543384 + 94143178827 z. -/
def route263 : Chain :=
  ⟨⟨37562542223122, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37562542223122 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 3980445 (mod 8388608): B = 37564193730322 (mod 79164837199872), clock 43, endpoint 44671507364 + 94143178827 z. -/
def route264 : Chain :=
  ⟨⟨37564193730322, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37564193730322 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 3980539 (mod 8388608): B = 37565080825618 (mod 79164837199872), clock 43, endpoint 134017686902 + 282429536481 z. -/
def route265 : Chain :=
  ⟨⟨37565080825618, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37565080825618 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 3980897 (mod 8388608): B = 37568459337490 (mod 79164837199872), clock 43, endpoint 44676580043 + 94143178827 z. -/
def route266 : Chain :=
  ⟨⟨37568459337490, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37568459337490 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 3981314 (mod 8388608): B = 37572394643218 (mod 79164837199872), clock 43, endpoint 44681259926 + 94143178827 z. -/
def route267 : Chain :=
  ⟨⟨37572394643218, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37572394643218 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 3981782 (mod 8388608): B = 37576811245330 (mod 79164837199872), clock 43, endpoint 134059536506 + 282429536481 z. -/
def route268 : Chain :=
  ⟨⟨37576811245330, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37576811245330 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 3981998 (mod 8388608): B = 37578849677074 (mod 79164837199872), clock 43, endpoint 14896312094 + 31381059609 z. -/
def route269 : Chain :=
  ⟨⟨37578849677074, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37578849677074 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 3982045 (mod 8388608): B = 37579293224722 (mod 79164837199872), clock 43, endpoint 14896487918 + 31381059609 z. -/
def route270 : Chain :=
  ⟨⟨37579293224722, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37579293224722 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 3982079 (mod 8388608): B = 37579614088978 (mod 79164837199872), clock 43, endpoint 44689845323 + 94143178827 z. -/
def route271 : Chain :=
  ⟨⟨37579614088978, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37579614088978 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 3982943 (mod 8388608): B = 37587767815954 (mod 79164837199872), clock 43, endpoint 14899847258 + 31381059609 z. -/
def route272 : Chain :=
  ⟨⟨37587767815954, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37587767815954 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 3983147 (mod 8388608): B = 37589693001490 (mod 79164837199872), clock 43, endpoint 14900610404 + 31381059609 z. -/
def route273 : Chain :=
  ⟨⟨37589693001490, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37589693001490 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 3983574 (mod 8388608): B = 37593722679058 (mod 79164837199872), clock 43, endpoint 402359609891 + 847288609443 z. -/
def route274 : Chain :=
  ⟨⟨37593722679058, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37593722679058 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 3983666 (mod 8388608): B = 37594590899986 (mod 79164837199872), clock 43, endpoint 402368902319 + 847288609443 z. -/
def route275 : Chain :=
  ⟨⟨37594590899986, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37594590899986 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 3984290 (mod 8388608): B = 37600479702802 (mod 79164837199872), clock 43, endpoint 134143976414 + 282429536481 z. -/
def route276 : Chain :=
  ⟨⟨37600479702802, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37600479702802 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 3984345 (mod 8388608): B = 37600998747922 (mod 79164837199872), clock 43, endpoint 4968364007 + 10460353203 z. -/
def route277 : Chain :=
  ⟨⟨37600998747922, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37600998747922 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 3984455 (mod 8388608): B = 37602036838162 (mod 79164837199872), clock 43, endpoint 402448595006 + 847288609443 z. -/
def route278 : Chain :=
  ⟨⟨37602036838162, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37602036838162 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 3984519 (mod 8388608): B = 37602640817938 (mod 79164837199872), clock 43, endpoint 44717228813 + 94143178827 z. -/
def route279 : Chain :=
  ⟨⟨37602640817938, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37602640817938 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 3984531 (mod 8388608): B = 37602754064146 (mod 79164837199872), clock 43, endpoint 134152090454 + 282429536481 z. -/
def route280 : Chain :=
  ⟨⟨37602754064146, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37602754064146 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 3984600 (mod 8388608): B = 37603405229842 (mod 79164837199872), clock 43, endpoint 1207389722051 + 2541865828329 z. -/
def route281 : Chain :=
  ⟨⟨37603405229842, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37603405229842 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 3984612 (mod 8388608): B = 37603518476050 (mod 79164837199872), clock 43, endpoint 134154817580 + 282429536481 z. -/
def route282 : Chain :=
  ⟨⟨37603518476050, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37603518476050 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 3984719 (mod 8388608): B = 37604528254738 (mod 79164837199872), clock 43, endpoint 14906491121 + 31381059609 z. -/
def route283 : Chain :=
  ⟨⟨37604528254738, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37604528254738 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 3984829 (mod 8388608): B = 37605566344978 (mod 79164837199872), clock 43, endpoint 44720707862 + 94143178827 z. -/
def route284 : Chain :=
  ⟨⟨37605566344978, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37605566344978 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 3985149 (mod 8388608): B = 37608586243858 (mod 79164837199872), clock 43, endpoint 44724299141 + 94143178827 z. -/
def route285 : Chain :=
  ⟨⟨37608586243858, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37608586243858 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 3985181 (mod 8388608): B = 37608888233746 (mod 79164837199872), clock 43, endpoint 134173974800 + 282429536481 z. -/
def route286 : Chain :=
  ⟨⟨37608888233746, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37608888233746 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 3985193 (mod 8388608): B = 37609001479954 (mod 79164837199872), clock 43, endpoint 134174378819 + 282429536481 z. -/
def route287 : Chain :=
  ⟨⟨37609001479954, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37609001479954 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 3985483 (mod 8388608): B = 37611738263314 (mod 79164837199872), clock 43, endpoint 14909349179 + 31381059609 z. -/
def route288 : Chain :=
  ⟨⟨37611738263314, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37611738263314 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 3985490 (mod 8388608): B = 37611804323602 (mod 79164837199872), clock 43, endpoint 44728126094 + 94143178827 z. -/
def route289 : Chain :=
  ⟨⟨37611804323602, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37611804323602 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 3985534 (mod 8388608): B = 37612219559698 (mod 79164837199872), clock 43, endpoint 402557579048 + 847288609443 z. -/
def route290 : Chain :=
  ⟨⟨37612219559698, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37612219559698 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 3985539 (mod 8388608): B = 37612266745618 (mod 79164837199872), clock 43, endpoint 402558084071 + 847288609443 z. -/
def route291 : Chain :=
  ⟨⟨37612266745618, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37612266745618 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 3985792 (mod 8388608): B = 37614654353170 (mod 79164837199872), clock 43, endpoint 14910505121 + 31381059609 z. -/
def route292 : Chain :=
  ⟨⟨37614654353170, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37614654353170 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 3986291 (mod 8388608): B = 37619363507986 (mod 79164837199872), clock 43, endpoint 44737115510 + 94143178827 z. -/
def route293 : Chain :=
  ⟨⟨37619363507986, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37619363507986 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 3986359 (mod 8388608): B = 37620005236498 (mod 79164837199872), clock 43, endpoint 402640907906 + 847288609443 z. -/
def route294 : Chain :=
  ⟨⟨37620005236498, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37620005236498 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 3986594 (mod 8388608): B = 37622222974738 (mod 79164837199872), clock 43, endpoint 402664644002 + 847288609443 z. -/
def route295 : Chain :=
  ⟨⟨37622222974738, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37622222974738 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 3986674 (mod 8388608): B = 37622977949458 (mod 79164837199872), clock 43, endpoint 44741413820 + 94143178827 z. -/
def route296 : Chain :=
  ⟨⟨37622977949458, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37622977949458 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 3987010 (mod 8388608): B = 37626148843282 (mod 79164837199872), clock 43, endpoint 4971687185 + 10460353203 z. -/
def route297 : Chain :=
  ⟨⟨37626148843282, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37626148843282 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 3987054 (mod 8388608): B = 37626564079378 (mod 79164837199872), clock 43, endpoint 402711106151 + 847288609443 z. -/
def route298 : Chain :=
  ⟨⟨37626564079378, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37626564079378 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 3987057 (mod 8388608): B = 37626592390930 (mod 79164837199872), clock 43, endpoint 44745712130 + 94143178827 z. -/
def route299 : Chain :=
  ⟨⟨37626592390930, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37626592390930 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 3987305 (mod 8388608): B = 37628932812562 (mod 79164837199872), clock 43, endpoint 4972055042 + 10460353203 z. -/
def route300 : Chain :=
  ⟨⟨37628932812562, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37628932812562 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 3987374 (mod 8388608): B = 37629583978258 (mod 79164837199872), clock 43, endpoint 44749269740 + 94143178827 z. -/
def route301 : Chain :=
  ⟨⟨37629583978258, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37629583978258 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 3987673 (mod 8388608): B = 37632405696274 (mod 79164837199872), clock 43, endpoint 14917541780 + 31381059609 z. -/
def route302 : Chain :=
  ⟨⟨37632405696274, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37632405696274 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 3987985 (mod 8388608): B = 37635350097682 (mod 79164837199872), clock 43, endpoint 14918708945 + 31381059609 z. -/
def route303 : Chain :=
  ⟨⟨37635350097682, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37635350097682 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 3988068 (mod 8388608): B = 37636133383954 (mod 79164837199872), clock 43, endpoint 44757058322 + 94143178827 z. -/
def route304 : Chain :=
  ⟨⟨37636133383954, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37636133383954 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 3988173 (mod 8388608): B = 37637124288274 (mod 79164837199872), clock 43, endpoint 44758236710 + 94143178827 z. -/
def route305 : Chain :=
  ⟨⟨37637124288274, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37637124288274 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 3988284 (mod 8388608): B = 37638171815698 (mod 79164837199872), clock 43, endpoint 402835341899 + 847288609443 z. -/
def route306 : Chain :=
  ⟨⟨37638171815698, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37638171815698 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 3988310 (mod 8388608): B = 37638417182482 (mod 79164837199872), clock 43, endpoint 44759774225 + 94143178827 z. -/
def route307 : Chain :=
  ⟨⟨37638417182482, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37638417182482 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 3988587 (mod 8388608): B = 37641031282450 (mod 79164837199872), clock 43, endpoint 402865946318 + 847288609443 z. -/
def route308 : Chain :=
  ⟨⟨37641031282450, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37641031282450 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 3988802 (mod 8388608): B = 37643060277010 (mod 79164837199872), clock 43, endpoint 134295887441 + 282429536481 z. -/
def route309 : Chain :=
  ⟨⟨37643060277010, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37643060277010 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 3988804 (mod 8388608): B = 37643079151378 (mod 79164837199872), clock 43, endpoint 1208663592986 + 2541865828329 z. -/
def route310 : Chain :=
  ⟨⟨37643079151378, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37643079151378 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 3988987 (mod 8388608): B = 37644806156050 (mod 79164837199872), clock 43, endpoint 134302116062 + 282429536481 z. -/
def route311 : Chain :=
  ⟨⟨37644806156050, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37644806156050 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 3989035 (mod 8388608): B = 37645259140882 (mod 79164837199872), clock 43, endpoint 14922636905 + 31381059609 z. -/
def route312 : Chain :=
  ⟨⟨37645259140882, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37645259140882 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 3989300 (mod 8388608): B = 37647759994642 (mod 79164837199872), clock 43, endpoint 134312654216 + 282429536481 z. -/
def route313 : Chain :=
  ⟨⟨37647759994642, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37647759994642 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 3989545 (mod 8388608): B = 37650072104722 (mod 79164837199872), clock 43, endpoint 134320902932 + 282429536481 z. -/
def route314 : Chain :=
  ⟨⟨37650072104722, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37650072104722 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 3989570 (mod 8388608): B = 37650308034322 (mod 79164837199872), clock 43, endpoint 44773914881 + 94143178827 z. -/
def route315 : Chain :=
  ⟨⟨37650308034322, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37650308034322 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 3989634 (mod 8388608): B = 37650912014098 (mod 79164837199872), clock 43, endpoint 44774633135 + 94143178827 z. -/
def route316 : Chain :=
  ⟨⟨37650912014098, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37650912014098 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 3989739 (mod 8388608): B = 37651902918418 (mod 79164837199872), clock 43, endpoint 44775811523 + 94143178827 z. -/
def route317 : Chain :=
  ⟨⟨37651902918418, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37651902918418 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 3989871 (mod 8388608): B = 37653148626706 (mod 79164837199872), clock 43, endpoint 1658418257 + 3486784401 z. -/
def route318 : Chain :=
  ⟨⟨37653148626706, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37653148626706 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 3989911 (mod 8388608): B = 37653526114066 (mod 79164837199872), clock 43, endpoint 44777741834 + 94143178827 z. -/
def route319 : Chain :=
  ⟨⟨37653526114066, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37653526114066 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 3989924 (mod 8388608): B = 37653648797458 (mod 79164837199872), clock 43, endpoint 403000989563 + 847288609443 z. -/
def route320 : Chain :=
  ⟨⟨37653648797458, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37653648797458 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 3990258 (mod 8388608): B = 37656800816914 (mod 79164837199872), clock 43, endpoint 403034725127 + 847288609443 z. -/
def route321 : Chain :=
  ⟨⟨37656800816914, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37656800816914 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 3990673 (mod 8388608): B = 37660717248274 (mod 79164837199872), clock 43, endpoint 134358880688 + 282429536481 z. -/
def route322 : Chain :=
  ⟨⟨37660717248274, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37660717248274 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 3990697 (mod 8388608): B = 37660943740690 (mod 79164837199872), clock 43, endpoint 134359688729 + 282429536481 z. -/
def route323 : Chain :=
  ⟨⟨37660943740690, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37660943740690 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 3990704 (mod 8388608): B = 37661009800978 (mod 79164837199872), clock 43, endpoint 134359924403 + 282429536481 z. -/
def route324 : Chain :=
  ⟨⟨37661009800978, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37661009800978 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 3990783 (mod 8388608): B = 37661755338514 (mod 79164837199872), clock 43, endpoint 44787528065 + 94143178827 z. -/
def route325 : Chain :=
  ⟨⟨37661755338514, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37661755338514 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 3991199 (mod 8388608): B = 37665681207058 (mod 79164837199872), clock 43, endpoint 44792196725 + 94143178827 z. -/
def route326 : Chain :=
  ⟨⟨37665681207058, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37665681207058 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 3991504 (mod 8388608): B = 37668559548178 (mod 79164837199872), clock 43, endpoint 1209481730840 + 2541865828329 z. -/
def route327 : Chain :=
  ⟨⟨37668559548178, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37668559548178 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 3991714 (mod 8388608): B = 37670541356818 (mod 79164837199872), clock 43, endpoint 134393929310 + 282429536481 z. -/
def route328 : Chain :=
  ⟨⟨37670541356818, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37670541356818 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 3991785 (mod 8388608): B = 37671211396882 (mod 79164837199872), clock 43, endpoint 14932924418 + 31381059609 z. -/
def route329 : Chain :=
  ⟨⟨37671211396882, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37671211396882 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 3991897 (mod 8388608): B = 37672268361490 (mod 79164837199872), clock 43, endpoint 44800030199 + 94143178827 z. -/
def route330 : Chain :=
  ⟨⟨37672268361490, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37672268361490 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 3992436 (mod 8388608): B = 37677355003666 (mod 79164837199872), clock 43, endpoint 1209764139905 + 2541865828329 z. -/
def route331 : Chain :=
  ⟨⟨37677355003666, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37677355003666 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 3992489 (mod 8388608): B = 37677855174418 (mod 79164837199872), clock 43, endpoint 44806674062 + 94143178827 z. -/
def route332 : Chain :=
  ⟨⟨37677855174418, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37677855174418 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 3992592 (mod 8388608): B = 37678827204370 (mod 79164837199872), clock 43, endpoint 44807830004 + 94143178827 z. -/
def route333 : Chain :=
  ⟨⟨37678827204370, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37678827204370 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 3992624 (mod 8388608): B = 37679129194258 (mod 79164837199872), clock 43, endpoint 403273702181 + 847288609443 z. -/
def route334 : Chain :=
  ⟨⟨37679129194258, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37679129194258 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 3992723 (mod 8388608): B = 37680063475474 (mod 79164837199872), clock 43, endpoint 134427900548 + 282429536481 z. -/
def route335 : Chain :=
  ⟨⟨37680063475474, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37680063475474 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 3992886 (mod 8388608): B = 37681601736466 (mod 79164837199872), clock 43, endpoint 134433388469 + 282429536481 z. -/
def route336 : Chain :=
  ⟨⟨37681601736466, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37681601736466 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 3992976 (mod 8388608): B = 37682451083026 (mod 79164837199872), clock 43, endpoint 44812139537 + 94143178827 z. -/
def route337 : Chain :=
  ⟨⟨37682451083026, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37682451083026 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 3993903 (mod 8388608): B = 37691199352594 (mod 79164837199872), clock 43, endpoint 14940847673 + 31381059609 z. -/
def route338 : Chain :=
  ⟨⟨37691199352594, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37691199352594 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 3993940 (mod 8388608): B = 37691548528402 (mod 79164837199872), clock 43, endpoint 403406624330 + 847288609443 z. -/
def route339 : Chain :=
  ⟨⟨37691548528402, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37691548528402 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 3994209 (mod 8388608): B = 37694087130898 (mod 79164837199872), clock 43, endpoint 134477931530 + 282429536481 z. -/
def route340 : Chain :=
  ⟨⟨37694087130898, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37694087130898 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 3994711 (mod 8388608): B = 37698824597266 (mod 79164837199872), clock 43, endpoint 134494832978 + 282429536481 z. -/
def route341 : Chain :=
  ⟨⟨37698824597266, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37698824597266 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 3994736 (mod 8388608): B = 37699060526866 (mod 79164837199872), clock 43, endpoint 403487024051 + 847288609443 z. -/
def route342 : Chain :=
  ⟨⟨37699060526866, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37699060526866 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 3994852 (mod 8388608): B = 37700155240210 (mod 79164837199872), clock 43, endpoint 403498740593 + 847288609443 z. -/
def route343 : Chain :=
  ⟨⟨37700155240210, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37700155240210 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 3995032 (mod 8388608): B = 37701853933330 (mod 79164837199872), clock 43, endpoint 44835213494 + 94143178827 z. -/
def route344 : Chain :=
  ⟨⟨37701853933330, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37701853933330 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 3995288 (mod 8388608): B = 37704269852434 (mod 79164837199872), clock 43, endpoint 134514259544 + 282429536481 z. -/
def route345 : Chain :=
  ⟨⟨37704269852434, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37704269852434 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 3996109 (mod 8388608): B = 37712017780498 (mod 79164837199872), clock 43, endpoint 4983033377 + 10460353203 z. -/
def route346 : Chain :=
  ⟨⟨37712017780498, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37712017780498 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 3996284 (mod 8388608): B = 37713669287698 (mod 79164837199872), clock 43, endpoint 403643379284 + 847288609443 z. -/
def route347 : Chain :=
  ⟨⟨37713669287698, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37713669287698 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 3996495 (mod 8388608): B = 37715660533522 (mod 79164837199872), clock 43, endpoint 134554897091 + 282429536481 z. -/
def route348 : Chain :=
  ⟨⟨37715660533522, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37715660533522 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 3996691 (mod 8388608): B = 37717510221586 (mod 79164837199872), clock 43, endpoint 1211053464560 + 2541865828329 z. -/
def route349 : Chain :=
  ⟨⟨37717510221586, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37717510221586 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 3997184 (mod 8388608): B = 37722162753298 (mod 79164837199872), clock 43, endpoint 3633608551412 + 7625597484987 z. -/
def route350 : Chain :=
  ⟨⟨37722162753298, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37722162753298 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 3997384 (mod 8388608): B = 37724050190098 (mod 79164837199872), clock 43, endpoint 14953869794 + 31381059609 z. -/
def route351 : Chain :=
  ⟨⟨37724050190098, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37724050190098 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 3997543 (mod 8388608): B = 37725550702354 (mod 79164837199872), clock 43, endpoint 44863393799 + 94143178827 z. -/
def route352 : Chain :=
  ⟨⟨37725550702354, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37725550702354 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 3997934 (mod 8388608): B = 37729240641298 (mod 79164837199872), clock 43, endpoint 134603345666 + 282429536481 z. -/
def route353 : Chain :=
  ⟨⟨37729240641298, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37729240641298 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 3998107 (mod 8388608): B = 37730873274130 (mod 79164837199872), clock 43, endpoint 1211482532414 + 2541865828329 z. -/
def route354 : Chain :=
  ⟨⟨37730873274130, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37730873274130 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 3998162 (mod 8388608): B = 37731392319250 (mod 79164837199872), clock 43, endpoint 44870340674 + 94143178827 z. -/
def route355 : Chain :=
  ⟨⟨37731392319250, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37731392319250 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 3998297 (mod 8388608): B = 37732666339090 (mod 79164837199872), clock 43, endpoint 14957285249 + 31381059609 z. -/
def route356 : Chain :=
  ⟨⟨37732666339090, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37732666339090 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 3998467 (mod 8388608): B = 37734270660370 (mod 79164837199872), clock 43, endpoint 134621290829 + 282429536481 z. -/
def route357 : Chain :=
  ⟨⟨37734270660370, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37734270660370 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 3998813 (mod 8388608): B = 37737535926034 (mod 79164837199872), clock 43, endpoint 14959215560 + 31381059609 z. -/
def route358 : Chain :=
  ⟨⟨37737535926034, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37737535926034 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 3998909 (mod 8388608): B = 37738441895698 (mod 79164837199872), clock 43, endpoint 1211725549667 + 2541865828329 z. -/
def route359 : Chain :=
  ⟨⟨37738441895698, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37738441895698 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 3999136 (mod 8388608): B = 37740584136466 (mod 79164837199872), clock 43, endpoint 44881271624 + 94143178827 z. -/
def route360 : Chain :=
  ⟨⟨37740584136466, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37740584136466 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 3999326 (mod 8388608): B = 37742377201426 (mod 79164837199872), clock 43, endpoint 134650211834 + 282429536481 z. -/
def route361 : Chain :=
  ⟨⟨37742377201426, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37742377201426 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 3999442 (mod 8388608): B = 37743471914770 (mod 79164837199872), clock 43, endpoint 134654117348 + 282429536481 z. -/
def route362 : Chain :=
  ⟨⟨37743471914770, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37743471914770 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 3999786 (mod 8388608): B = 37746718306066 (mod 79164837199872), clock 43, endpoint 4987618490 + 10460353203 z. -/
def route363 : Chain :=
  ⟨⟨37746718306066, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37746718306066 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 3999949 (mod 8388608): B = 37748256567058 (mod 79164837199872), clock 43, endpoint 44890395716 + 94143178827 z. -/
def route364 : Chain :=
  ⟨⟨37748256567058, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37748256567058 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 4000162 (mod 8388608): B = 37750266687250 (mod 79164837199872), clock 43, endpoint 134678358470 + 282429536481 z. -/
def route365 : Chain :=
  ⟨⟨37750266687250, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37750266687250 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 4000246 (mod 8388608): B = 37751059410706 (mod 79164837199872), clock 43, endpoint 134681186600 + 282429536481 z. -/
def route366 : Chain :=
  ⟨⟨37751059410706, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37751059410706 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 4001188 (mod 8388608): B = 37759949238034 (mod 79164837199872), clock 43, endpoint 404138706203 + 847288609443 z. -/
def route367 : Chain :=
  ⟨⟨37759949238034, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37759949238034 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 4001524 (mod 8388608): B = 37763120131858 (mod 79164837199872), clock 43, endpoint 404172643772 + 847288609443 z. -/
def route368 : Chain :=
  ⟨⟨37763120131858, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37763120131858 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 4001643 (mod 8388608): B = 37764243156754 (mod 79164837199872), clock 43, endpoint 44909407037 + 94143178827 z. -/
def route369 : Chain :=
  ⟨⟨37764243156754, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37764243156754 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 4002513 (mod 8388608): B = 37772453506834 (mod 79164837199872), clock 43, endpoint 44919170822 + 94143178827 z. -/
def route370 : Chain :=
  ⟨⟨37772453506834, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37772453506834 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 4002642 (mod 8388608): B = 37773670903570 (mod 79164837199872), clock 43, endpoint 14973539519 + 31381059609 z. -/
def route371 : Chain :=
  ⟨⟨37773670903570, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37773670903570 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 4002894 (mod 8388608): B = 37776049073938 (mod 79164837199872), clock 43, endpoint 404311020176 + 847288609443 z. -/
def route372 : Chain :=
  ⟨⟨37776049073938, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37776049073938 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 4003005 (mod 8388608): B = 37777096601362 (mod 79164837199872), clock 43, endpoint 44924692412 + 94143178827 z. -/
def route373 : Chain :=
  ⟨⟨37777096601362, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37777096601362 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 4003070 (mod 8388608): B = 37777710018322 (mod 79164837199872), clock 43, endpoint 44925421889 + 94143178827 z. -/
def route374 : Chain :=
  ⟨⟨37777710018322, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37777710018322 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 4003105 (mod 8388608): B = 37778040319762 (mod 79164837199872), clock 43, endpoint 44925814685 + 94143178827 z. -/
def route375 : Chain :=
  ⟨⟨37778040319762, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37778040319762 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 4003236 (mod 8388608): B = 37779276590866 (mod 79164837199872), clock 43, endpoint 134781854591 + 282429536481 z. -/
def route376 : Chain :=
  ⟨⟨37779276590866, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37779276590866 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 4004081 (mod 8388608): B = 37787251011346 (mod 79164837199872), clock 43, endpoint 44936768081 + 94143178827 z. -/
def route377 : Chain :=
  ⟨⟨37787251011346, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37787251011346 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 4004184 (mod 8388608): B = 37788223041298 (mod 79164837199872), clock 43, endpoint 44937924023 + 94143178827 z. -/
def route378 : Chain :=
  ⟨⟨37788223041298, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37788223041298 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 4004374 (mod 8388608): B = 37790016106258 (mod 79164837199872), clock 43, endpoint 134820169031 + 282429536481 z. -/
def route379 : Chain :=
  ⟨⟨37790016106258, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37790016106258 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 4004765 (mod 8388608): B = 37793706045202 (mod 79164837199872), clock 43, endpoint 14981481479 + 31381059609 z. -/
def route380 : Chain :=
  ⟨⟨37793706045202, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37793706045202 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 4004846 (mod 8388608): B = 37794470457106 (mod 79164837199872), clock 43, endpoint 44945353478 + 94143178827 z. -/
def route381 : Chain :=
  ⟨⟨37794470457106, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37794470457106 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 4005058 (mod 8388608): B = 37796471140114 (mod 79164837199872), clock 43, endpoint 44947732700 + 94143178827 z. -/
def route382 : Chain :=
  ⟨⟨37796471140114, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37796471140114 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 4005543 (mod 8388608): B = 37801048174354 (mod 79164837199872), clock 43, endpoint 4994797304 + 10460353203 z. -/
def route383 : Chain :=
  ⟨⟨37801048174354, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37801048174354 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 4005706 (mod 8388608): B = 37802586435346 (mod 79164837199872), clock 43, endpoint 4995000560 + 10460353203 z. -/
def route384 : Chain :=
  ⟨⟨37802586435346, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37802586435346 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 4005741 (mod 8388608): B = 37802916736786 (mod 79164837199872), clock 43, endpoint 1665014735 + 3486784401 z. -/
def route385 : Chain :=
  ⟨⟨37802916736786, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37802916736786 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 4005847 (mod 8388608): B = 37803917078290 (mod 79164837199872), clock 43, endpoint 134869762325 + 282429536481 z. -/
def route386 : Chain :=
  ⟨⟨37803917078290, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37803917078290 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 4005855 (mod 8388608): B = 37803992575762 (mod 79164837199872), clock 43, endpoint 44956677224 + 94143178827 z. -/
def route387 : Chain :=
  ⟨⟨37803992575762, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37803992575762 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 4006342 (mod 8388608): B = 37808588484370 (mod 79164837199872), clock 43, endpoint 44962142699 + 94143178827 z. -/
def route388 : Chain :=
  ⟨⟨37808588484370, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37808588484370 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 4006676 (mod 8388608): B = 37811740503826 (mod 79164837199872), clock 43, endpoint 404693019848 + 847288609443 z. -/
def route389 : Chain :=
  ⟨⟨37811740503826, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37811740503826 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 4007036 (mod 8388608): B = 37815137890066 (mod 79164837199872), clock 43, endpoint 404729381531 + 847288609443 z. -/
def route390 : Chain :=
  ⟨⟨37815137890066, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37815137890066 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 4007180 (mod 8388608): B = 37816496844562 (mod 79164837199872), clock 43, endpoint 404743926203 + 847288609443 z. -/
def route391 : Chain :=
  ⟨⟨37816496844562, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37816496844562 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 4007474 (mod 8388608): B = 37819271376658 (mod 79164837199872), clock 43, endpoint 134924540528 + 282429536481 z. -/
def route392 : Chain :=
  ⟨⟨37819271376658, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37819271376658 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 4007518 (mod 8388608): B = 37819686612754 (mod 79164837199872), clock 43, endpoint 134926021928 + 282429536481 z. -/
def route393 : Chain :=
  ⟨⟨37819686612754, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37819686612754 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 4008098 (mod 8388608): B = 37825160179474 (mod 79164837199872), clock 43, endpoint 1214509945484 + 2541865828329 z. -/
def route394 : Chain :=
  ⟨⟨37825160179474, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37825160179474 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 4008447 (mod 8388608): B = 37828453756690 (mod 79164837199872), clock 43, endpoint 134957299709 + 282429536481 z. -/
def route395 : Chain :=
  ⟨⟨37828453756690, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37828453756690 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 4008671 (mod 8388608): B = 37830567685906 (mod 79164837199872), clock 43, endpoint 134964841391 + 282429536481 z. -/
def route396 : Chain :=
  ⟨⟨37830567685906, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37830567685906 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 4008951 (mod 8388608): B = 37833210097426 (mod 79164837199872), clock 43, endpoint 404922805481 + 847288609443 z. -/
def route397 : Chain :=
  ⟨⟨37833210097426, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37833210097426 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 4009131 (mod 8388608): B = 37834908790546 (mod 79164837199872), clock 43, endpoint 134980328774 + 282429536481 z. -/
def route398 : Chain :=
  ⟨⟨37834908790546, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37834908790546 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 4009186 (mod 8388608): B = 37835427835666 (mod 79164837199872), clock 43, endpoint 14998020059 + 31381059609 z. -/
def route399 : Chain :=
  ⟨⟨37835427835666, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37835427835666 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 4009376 (mod 8388608): B = 37837220900626 (mod 79164837199872), clock 43, endpoint 404965732466 + 847288609443 z. -/
def route400 : Chain :=
  ⟨⟨37837220900626, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37837220900626 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 4009502 (mod 8388608): B = 37838409985810 (mod 79164837199872), clock 43, endpoint 134992819685 + 282429536481 z. -/
def route401 : Chain :=
  ⟨⟨37838409985810, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37838409985810 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 4009565 (mod 8388608): B = 37839004528402 (mod 79164837199872), clock 43, endpoint 134994940787 + 282429536481 z. -/
def route402 : Chain :=
  ⟨⟨37839004528402, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37839004528402 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 4009823 (mod 8388608): B = 37841439321874 (mod 79164837199872), clock 43, endpoint 405010881560 + 847288609443 z. -/
def route403 : Chain :=
  ⟨⟨37841439321874, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37841439321874 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 4010338 (mod 8388608): B = 37846299471634 (mod 79164837199872), clock 43, endpoint 15002329592 + 31381059609 z. -/
def route404 : Chain :=
  ⟨⟨37846299471634, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37846299471634 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 4010973 (mod 8388608): B = 37852292083474 (mod 79164837199872), clock 43, endpoint 45014115215 + 94143178827 z. -/
def route405 : Chain :=
  ⟨⟨37852292083474, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37852292083474 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 4011086 (mod 8388608): B = 37853358485266 (mod 79164837199872), clock 43, endpoint 405138450458 + 847288609443 z. -/
def route406 : Chain :=
  ⟨⟨37853358485266, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37853358485266 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 4011245 (mod 8388608): B = 37854858997522 (mod 79164837199872), clock 43, endpoint 15005722601 + 31381059609 z. -/
def route407 : Chain :=
  ⟨⟨37854858997522, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37854858997522 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 4011394 (mod 8388608): B = 37856265137938 (mod 79164837199872), clock 43, endpoint 135056519966 + 282429536481 z. -/
def route408 : Chain :=
  ⟨⟨37856265137938, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37856265137938 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 4011736 (mod 8388608): B = 37859492654866 (mod 79164837199872), clock 43, endpoint 405204103496 + 847288609443 z. -/
def route409 : Chain :=
  ⟨⟨37859492654866, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37859492654866 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 4011755 (mod 8388608): B = 37859671961362 (mod 79164837199872), clock 43, endpoint 135068674196 + 282429536481 z. -/
def route410 : Chain :=
  ⟨⟨37859671961362, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37859671961362 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 4012075 (mod 8388608): B = 37862691860242 (mod 79164837199872), clock 43, endpoint 5002942520 + 10460353203 z. -/
def route411 : Chain :=
  ⟨⟨37862691860242, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37862691860242 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 4012210 (mod 8388608): B = 37863965880082 (mod 79164837199872), clock 43, endpoint 135083993240 + 282429536481 z. -/
def route412 : Chain :=
  ⟨⟨37863965880082, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37863965880082 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 4012242 (mod 8388608): B = 37864267869970 (mod 79164837199872), clock 43, endpoint 405255211859 + 847288609443 z. -/
def route413 : Chain :=
  ⟨⟨37864267869970, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37864267869970 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 4012420 (mod 8388608): B = 37865947688722 (mod 79164837199872), clock 43, endpoint 405273190691 + 847288609443 z. -/
def route414 : Chain :=
  ⟨⟨37865947688722, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37865947688722 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 4012633 (mod 8388608): B = 37867957808914 (mod 79164837199872), clock 43, endpoint 15010914989 + 31381059609 z. -/
def route415 : Chain :=
  ⟨⟨37867957808914, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37867957808914 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 4013213 (mod 8388608): B = 37873431375634 (mod 79164837199872), clock 43, endpoint 45039254156 + 94143178827 z. -/
def route416 : Chain :=
  ⟨⟨37873431375634, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37873431375634 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 4013214 (mod 8388608): B = 37873440812818 (mod 79164837199872), clock 43, endpoint 405353388401 + 847288609443 z. -/
def route417 : Chain :=
  ⟨⟨37873440812818, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37873440812818 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 4013390 (mod 8388608): B = 37875101757202 (mod 79164837199872), clock 43, endpoint 135123721742 + 282429536481 z. -/
def route418 : Chain :=
  ⟨⟨37875101757202, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37875101757202 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 4013679 (mod 8388608): B = 37877829103378 (mod 79164837199872), clock 43, endpoint 5004942662 + 10460353203 z. -/
def route419 : Chain :=
  ⟨⟨37877829103378, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37877829103378 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 4013819 (mod 8388608): B = 37879150309138 (mod 79164837199872), clock 43, endpoint 135138165410 + 282429536481 z. -/
def route420 : Chain :=
  ⟨⟨37879150309138, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37879150309138 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 4013940 (mod 8388608): B = 37880292208402 (mod 79164837199872), clock 43, endpoint 405426717794 + 847288609443 z. -/
def route421 : Chain :=
  ⟨⟨37880292208402, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37880292208402 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 4014070 (mod 8388608): B = 37881519042322 (mod 79164837199872), clock 43, endpoint 45048872045 + 94143178827 z. -/
def route422 : Chain :=
  ⟨⟨37881519042322, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37881519042322 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 4014724 (mod 8388608): B = 37887690960658 (mod 79164837199872), clock 43, endpoint 135168635153 + 282429536481 z. -/
def route423 : Chain :=
  ⟨⟨37887690960658, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37887690960658 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 4014797 (mod 8388608): B = 37888379875090 (mod 79164837199872), clock 43, endpoint 15019010327 + 31381059609 z. -/
def route424 : Chain :=
  ⟨⟨37888379875090, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37888379875090 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 4014876 (mod 8388608): B = 37889125412626 (mod 79164837199872), clock 43, endpoint 405521258168 + 847288609443 z. -/
def route425 : Chain :=
  ⟨⟨37889125412626, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37889125412626 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 4015356 (mod 8388608): B = 37893655260946 (mod 79164837199872), clock 43, endpoint 405569740412 + 847288609443 z. -/
def route426 : Chain :=
  ⟨⟨37893655260946, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37893655260946 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 4015600 (mod 8388608): B = 37895957933842 (mod 79164837199872), clock 43, endpoint 405594385553 + 847288609443 z. -/
def route427 : Chain :=
  ⟨⟨37895957933842, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37895957933842 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 4015689 (mod 8388608): B = 37896797843218 (mod 79164837199872), clock 43, endpoint 135201124991 + 282429536481 z. -/
def route428 : Chain :=
  ⟨⟨37896797843218, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37896797843218 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 4015776 (mod 8388608): B = 37897618878226 (mod 79164837199872), clock 43, endpoint 45068018042 + 94143178827 z. -/
def route429 : Chain :=
  ⟨⟨37897618878226, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37897618878226 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 4016055 (mod 8388608): B = 37900251852562 (mod 79164837199872), clock 43, endpoint 45071149187 + 94143178827 z. -/
def route430 : Chain :=
  ⟨⟨37900251852562, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37900251852562 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 4016058 (mod 8388608): B = 37900280164114 (mod 79164837199872), clock 43, endpoint 45071182856 + 94143178827 z. -/
def route431 : Chain :=
  ⟨⟨37900280164114, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37900280164114 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 4016217 (mod 8388608): B = 37901780676370 (mod 79164837199872), clock 43, endpoint 15024322424 + 31381059609 z. -/
def route432 : Chain :=
  ⟨⟨37901780676370, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37901780676370 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 4016639 (mod 8388608): B = 37905763168018 (mod 79164837199872), clock 43, endpoint 135233109803 + 282429536481 z. -/
def route433 : Chain :=
  ⟨⟨37905763168018, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37905763168018 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 4016662 (mod 8388608): B = 37905980223250 (mod 79164837199872), clock 43, endpoint 135233884172 + 282429536481 z. -/
def route434 : Chain :=
  ⟨⟨37905980223250, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37905980223250 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 4016879 (mod 8388608): B = 37908028092178 (mod 79164837199872), clock 43, endpoint 15026798909 + 31381059609 z. -/
def route435 : Chain :=
  ⟨⟨37908028092178, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37908028092178 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 4016890 (mod 8388608): B = 37908131901202 (mod 79164837199872), clock 43, endpoint 45080520176 + 94143178827 z. -/
def route436 : Chain :=
  ⟨⟨37908131901202, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37908131901202 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 4017143 (mod 8388608): B = 37910519508754 (mod 79164837199872), clock 43, endpoint 405750235763 + 847288609443 z. -/
def route437 : Chain :=
  ⟨⟨37910519508754, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37910519508754 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 4017166 (mod 8388608): B = 37910736563986 (mod 79164837199872), clock 43, endpoint 3651773029832 + 7625597484987 z. -/
def route438 : Chain :=
  ⟨⟨37910736563986, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37910736563986 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 4017659 (mod 8388608): B = 37915389095698 (mod 79164837199872), clock 43, endpoint 1217407062521 + 2541865828329 z. -/
def route439 : Chain :=
  ⟨⟨37915389095698, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37915389095698 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 4017834 (mod 8388608): B = 37917040602898 (mod 79164837199872), clock 43, endpoint 45091114445 + 94143178827 z. -/
def route440 : Chain :=
  ⟨⟨37917040602898, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37917040602898 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 4018350 (mod 8388608): B = 37921910189842 (mod 79164837199872), clock 43, endpoint 3652849335638 + 7625597484987 z. -/
def route441 : Chain :=
  ⟨⟨37921910189842, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37921910189842 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 4018493 (mod 8388608): B = 37923259707154 (mod 79164837199872), clock 43, endpoint 45098510231 + 94143178827 z. -/
def route442 : Chain :=
  ⟨⟨37923259707154, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37923259707154 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 4018561 (mod 8388608): B = 37923901435666 (mod 79164837199872), clock 43, endpoint 45099273377 + 94143178827 z. -/
def route443 : Chain :=
  ⟨⟨37923901435666, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37923901435666 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 4018926 (mod 8388608): B = 37927346007826 (mod 79164837199872), clock 43, endpoint 135310109033 + 282429536481 z. -/
def route444 : Chain :=
  ⟨⟨37927346007826, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37927346007826 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 4019113 (mod 8388608): B = 37929110761234 (mod 79164837199872), clock 43, endpoint 15035156111 + 31381059609 z. -/
def route445 : Chain :=
  ⟨⟨37929110761234, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37929110761234 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 4019495 (mod 8388608): B = 37932715765522 (mod 79164837199872), clock 43, endpoint 15036585140 + 31381059609 z. -/
def route446 : Chain :=
  ⟨⟨37932715765522, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37932715765522 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 4019675 (mod 8388608): B = 37934414458642 (mod 79164837199872), clock 43, endpoint 45111775511 + 94143178827 z. -/
def route447 : Chain :=
  ⟨⟨37934414458642, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37934414458642 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 4019928 (mod 8388608): B = 37936802066194 (mod 79164837199872), clock 43, endpoint 406031533778 + 847288609443 z. -/
def route448 : Chain :=
  ⟨⟨37936802066194, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37936802066194 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 4020056 (mod 8388608): B = 37938010025746 (mod 79164837199872), clock 43, endpoint 406044462377 + 847288609443 z. -/
def route449 : Chain :=
  ⟨⟨37938010025746, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37938010025746 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 4020097 (mod 8388608): B = 37938396950290 (mod 79164837199872), clock 43, endpoint 45116511509 + 94143178827 z. -/
def route450 : Chain :=
  ⟨⟨37938396950290, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37938396950290 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 4020166 (mod 8388608): B = 37939048115986 (mod 79164837199872), clock 43, endpoint 135351857630 + 282429536481 z. -/
def route451 : Chain :=
  ⟨⟨37939048115986, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37939048115986 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 4020420 (mod 8388608): B = 37941445160722 (mod 79164837199872), clock 43, endpoint 406081228076 + 847288609443 z. -/
def route452 : Chain :=
  ⟨⟨37941445160722, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37941445160722 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 4020651 (mod 8388608): B = 37943625150226 (mod 79164837199872), clock 43, endpoint 45122728907 + 94143178827 z. -/
def route453 : Chain :=
  ⟨⟨37943625150226, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37943625150226 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 4020686 (mod 8388608): B = 37943955451666 (mod 79164837199872), clock 43, endpoint 45123121703 + 94143178827 z. -/
def route454 : Chain :=
  ⟨⟨37943955451666, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37943955451666 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 4021551 (mod 8388608): B = 37952118615826 (mod 79164837199872), clock 43, endpoint 1671586274 + 3486784401 z. -/
def route455 : Chain :=
  ⟨⟨37952118615826, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37952118615826 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 4021680 (mod 8388608): B = 37953336012562 (mod 79164837199872), clock 43, endpoint 406208493965 + 847288609443 z. -/
def route456 : Chain :=
  ⟨⟨37953336012562, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37953336012562 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 4021752 (mod 8388608): B = 37954015489810 (mod 79164837199872), clock 43, endpoint 15045028382 + 31381059609 z. -/
def route457 : Chain :=
  ⟨⟨37954015489810, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37954015489810 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 4021787 (mod 8388608): B = 37954345791250 (mod 79164837199872), clock 43, endpoint 15045159314 + 31381059609 z. -/
def route458 : Chain :=
  ⟨⟨37954345791250, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37954345791250 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 4021857 (mod 8388608): B = 37955006394130 (mod 79164837199872), clock 43, endpoint 15045421178 + 31381059609 z. -/
def route459 : Chain :=
  ⟨⟨37955006394130, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37955006394130 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 4022231 (mod 8388608): B = 37958535900946 (mod 79164837199872), clock 43, endpoint 1218792442619 + 2541865828329 z. -/
def route460 : Chain :=
  ⟨⟨37958535900946, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37958535900946 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 4022806 (mod 8388608): B = 37963962281746 (mod 79164837199872), clock 43, endpoint 406322225228 + 847288609443 z. -/
def route461 : Chain :=
  ⟨⟨37963962281746, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37963962281746 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 4022982 (mod 8388608): B = 37965623226130 (mod 79164837199872), clock 43, endpoint 45148889117 + 94143178827 z. -/
def route462 : Chain :=
  ⟨⟨37965623226130, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37965623226130 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 4023875 (mod 8388608): B = 37974050631442 (mod 79164837199872), clock 43, endpoint 1219290597665 + 2541865828329 z. -/
def route463 : Chain :=
  ⟨⟨37974050631442, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37974050631442 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 4023945 (mod 8388608): B = 37974711234322 (mod 79164837199872), clock 43, endpoint 15053232206 + 31381059609 z. -/
def route464 : Chain :=
  ⟨⟨37974711234322, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37974711234322 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 4024031 (mod 8388608): B = 37975522832146 (mod 79164837199872), clock 43, endpoint 45160661774 + 94143178827 z. -/
def route465 : Chain :=
  ⟨⟨37975522832146, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37975522832146 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 4024083 (mod 8388608): B = 37976013565714 (mod 79164837199872), clock 43, endpoint 406451208194 + 847288609443 z. -/
def route466 : Chain :=
  ⟨⟨37976013565714, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37976013565714 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 4024460 (mod 8388608): B = 37979571384082 (mod 79164837199872), clock 43, endpoint 135496428986 + 282429536481 z. -/
def route467 : Chain :=
  ⟨⟨37979571384082, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37979571384082 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 4024607 (mod 8388608): B = 37980958650130 (mod 79164837199872), clock 43, endpoint 15055708691 + 31381059609 z. -/
def route468 : Chain :=
  ⟨⟨37980958650130, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37980958650130 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 4024723 (mod 8388608): B = 37982053363474 (mod 79164837199872), clock 43, endpoint 45168427910 + 94143178827 z. -/
def route469 : Chain :=
  ⟨⟨37982053363474, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37982053363474 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 4024899 (mod 8388608): B = 37983714307858 (mod 79164837199872), clock 43, endpoint 406533628007 + 847288609443 z. -/
def route470 : Chain :=
  ⟨⟨37983714307858, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37983714307858 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 4025138 (mod 8388608): B = 37985969794834 (mod 79164837199872), clock 43, endpoint 406557768125 + 847288609443 z. -/
def route471 : Chain :=
  ⟨⟨37985969794834, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37985969794834 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 4025930 (mod 8388608): B = 37993444044562 (mod 79164837199872), clock 43, endpoint 5020219307 + 10460353203 z. -/
def route472 : Chain :=
  ⟨⟨37993444044562, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37993444044562 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 4026081 (mod 8388608): B = 37994869059346 (mod 79164837199872), clock 43, endpoint 45183668393 + 94143178827 z. -/
def route473 : Chain :=
  ⟨⟨37994869059346, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37994869059346 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 4026096 (mod 8388608): B = 37995010617106 (mod 79164837199872), clock 43, endpoint 135551510201 + 282429536481 z. -/
def route474 : Chain :=
  ⟨⟨37995010617106, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37995010617106 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 4026131 (mod 8388608): B = 37995340918546 (mod 79164837199872), clock 43, endpoint 135552688589 + 282429536481 z. -/
def route475 : Chain :=
  ⟨⟨37995340918546, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37995340918546 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 4026254 (mod 8388608): B = 37996501692178 (mod 79164837199872), clock 43, endpoint 45185609927 + 94143178827 z. -/
def route476 : Chain :=
  ⟨⟨37996501692178, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37996501692178 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 4026256 (mod 8388608): B = 37996520566546 (mod 79164837199872), clock 43, endpoint 45185632373 + 94143178827 z. -/
def route477 : Chain :=
  ⟨⟨37996520566546, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37996520566546 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 4026355 (mod 8388608): B = 37997454847762 (mod 79164837199872), clock 43, endpoint 135560230271 + 282429536481 z. -/
def route478 : Chain :=
  ⟨⟨37997454847762, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37997454847762 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 4026386 (mod 8388608): B = 37997747400466 (mod 79164837199872), clock 43, endpoint 135561273986 + 282429536481 z. -/
def route479 : Chain :=
  ⟨⟨37997747400466, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37997747400466 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 4026512 (mod 8388608): B = 37998936485650 (mod 79164837199872), clock 43, endpoint 406696548545 + 847288609443 z. -/
def route480 : Chain :=
  ⟨⟨37998936485650, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37998936485650 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 4027060 (mod 8388608): B = 38004108062482 (mod 79164837199872), clock 43, endpoint 406751899106 + 847288609443 z. -/
def route481 : Chain :=
  ⟨⟨38004108062482, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38004108062482 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 4027535 (mod 8388608): B = 38008590724882 (mod 79164837199872), clock 43, endpoint 15066662087 + 31381059609 z. -/
def route482 : Chain :=
  ⟨⟨38008590724882, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38008590724882 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 4027908 (mod 8388608): B = 38012110794514 (mod 79164837199872), clock 43, endpoint 135612517025 + 282429536481 z. -/
def route483 : Chain :=
  ⟨⟨38012110794514, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38012110794514 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 4028159 (mod 8388608): B = 38014479527698 (mod 79164837199872), clock 43, endpoint 406862903243 + 847288609443 z. -/
def route484 : Chain :=
  ⟨⟨38014479527698, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38014479527698 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 4028366 (mod 8388608): B = 38016433024786 (mod 79164837199872), clock 43, endpoint 15069770786 + 31381059609 z. -/
def route485 : Chain :=
  ⟨⟨38016433024786, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38016433024786 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 4028927 (mod 8388608): B = 38021727285010 (mod 79164837199872), clock 43, endpoint 135646824944 + 282429536481 z. -/
def route486 : Chain :=
  ⟨⟨38021727285010, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38021727285010 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 4028939 (mod 8388608): B = 38021840531218 (mod 79164837199872), clock 43, endpoint 45215742989 + 94143178827 z. -/
def route487 : Chain :=
  ⟨⟨38021840531218, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38021840531218 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 4028988 (mod 8388608): B = 38022302953234 (mod 79164837199872), clock 43, endpoint 1220839908347 + 2541865828329 z. -/
def route488 : Chain :=
  ⟨⟨38022302953234, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38022302953234 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 4029089 (mod 8388608): B = 38023256108818 (mod 79164837199872), clock 43, endpoint 1220870512766 + 2541865828329 z. -/
def route489 : Chain :=
  ⟨⟨38023256108818, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38023256108818 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 4029438 (mod 8388608): B = 38026549686034 (mod 79164837199872), clock 43, endpoint 135664029407 + 282429536481 z. -/
def route490 : Chain :=
  ⟨⟨38026549686034, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38026549686034 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 4030031 (mod 8388608): B = 38032145936146 (mod 79164837199872), clock 43, endpoint 135683994665 + 282429536481 z. -/
def route491 : Chain :=
  ⟨⟨38032145936146, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38032145936146 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 4030340 (mod 8388608): B = 38035062026002 (mod 79164837199872), clock 43, endpoint 407083194434 + 847288609443 z. -/
def route492 : Chain :=
  ⟨⟨38035062026002, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38035062026002 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 4030699 (mod 8388608): B = 38038449975058 (mod 79164837199872), clock 43, endpoint 15078498338 + 31381059609 z. -/
def route493 : Chain :=
  ⟨⟨38038449975058, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38038449975058 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 4031231 (mod 8388608): B = 38043470556946 (mod 79164837199872), clock 43, endpoint 407173189601 + 847288609443 z. -/
def route494 : Chain :=
  ⟨⟨38043470556946, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38043470556946 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 4031364 (mod 8388608): B = 38044725702418 (mod 79164837199872), clock 43, endpoint 135728874407 + 282429536481 z. -/
def route495 : Chain :=
  ⟨⟨38044725702418, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38044725702418 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 4031454 (mod 8388608): B = 38045575048978 (mod 79164837199872), clock 43, endpoint 407195713640 + 847288609443 z. -/
def route496 : Chain :=
  ⟨⟨38045575048978, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38045575048978 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 4031920 (mod 8388608): B = 38049972776722 (mod 79164837199872), clock 43, endpoint 1221728345453 + 2541865828329 z. -/
def route497 : Chain :=
  ⟨⟨38049972776722, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38049972776722 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 4032189 (mod 8388608): B = 38052511379218 (mod 79164837199872), clock 43, endpoint 135756650693 + 282429536481 z. -/
def route498 : Chain :=
  ⟨⟨38052511379218, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38052511379218 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 4032278 (mod 8388608): B = 38053351288594 (mod 79164837199872), clock 43, endpoint 45253215722 + 94143178827 z. -/
def route499 : Chain :=
  ⟨⟨38053351288594, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38053351288594 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 4032590 (mod 8388608): B = 38056295690002 (mod 79164837199872), clock 43, endpoint 45256717217 + 94143178827 z. -/
def route500 : Chain :=
  ⟨⟨38056295690002, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38056295690002 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 4033185 (mod 8388608): B = 38061910814482 (mod 79164837199872), clock 43, endpoint 1222111658189 + 2541865828329 z. -/
def route501 : Chain :=
  ⟨⟨38061910814482, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38061910814482 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 4033911 (mod 8388608): B = 38068762210066 (mod 79164837199872), clock 43, endpoint 407443882124 + 847288609443 z. -/
def route502 : Chain :=
  ⟨⟨38068762210066, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38068762210066 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 4034052 (mod 8388608): B = 38070092853010 (mod 79164837199872), clock 43, endpoint 45273124865 + 94143178827 z. -/
def route503 : Chain :=
  ⟨⟨38070092853010, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38070092853010 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 4034461 (mod 8388608): B = 38073952661266 (mod 79164837199872), clock 43, endpoint 15092571656 + 31381059609 z. -/
def route504 : Chain :=
  ⟨⟨38073952661266, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38073952661266 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 4034783 (mod 8388608): B = 38076991434514 (mod 79164837199872), clock 43, endpoint 45281328689 + 94143178827 z. -/
def route505 : Chain :=
  ⟨⟨38076991434514, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38076991434514 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 4034798 (mod 8388608): B = 38077132992274 (mod 79164837199872), clock 43, endpoint 1222600419803 + 2541865828329 z. -/
def route506 : Chain :=
  ⟨⟨38077132992274, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38077132992274 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 4034868 (mod 8388608): B = 38077793595154 (mod 79164837199872), clock 43, endpoint 135846847865 + 282429536481 z. -/
def route507 : Chain :=
  ⟨⟨38077793595154, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38077793595154 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 4035679 (mod 8388608): B = 38085447151378 (mod 79164837199872), clock 43, endpoint 5032376030 + 10460353203 z. -/
def route508 : Chain :=
  ⟨⟨38085447151378, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38085447151378 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 4035817 (mod 8388608): B = 38086749482770 (mod 79164837199872), clock 43, endpoint 15097644335 + 31381059609 z. -/
def route509 : Chain :=
  ⟨⟨38086749482770, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38086749482770 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 4036690 (mod 8388608): B = 38094988144402 (mod 79164837199872), clock 43, endpoint 135908191370 + 282429536481 z. -/
def route510 : Chain :=
  ⟨⟨38094988144402, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38094988144402 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 4036750 (mod 8388608): B = 38095554375442 (mod 79164837199872), clock 43, endpoint 135910211465 + 282429536481 z. -/
def route511 : Chain :=
  ⟨⟨38095554375442, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38095554375442 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 4037374 (mod 8388608): B = 38101443178258 (mod 79164837199872), clock 43, endpoint 1223380983917 + 2541865828329 z. -/
def route512 : Chain :=
  ⟨⟨38101443178258, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38101443178258 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 4037394 (mod 8388608): B = 38101631921938 (mod 79164837199872), clock 43, endpoint 45310631267 + 94143178827 z. -/
def route513 : Chain :=
  ⟨⟨38101631921938, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38101631921938 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 4037417 (mod 8388608): B = 38101848977170 (mod 79164837199872), clock 43, endpoint 5034543266 + 10460353203 z. -/
def route514 : Chain :=
  ⟨⟨38101848977170, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38101848977170 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 4037522 (mod 8388608): B = 38102839881490 (mod 79164837199872), clock 43, endpoint 5034674198 + 10460353203 z. -/
def route515 : Chain :=
  ⟨⟨38102839881490, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38102839881490 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 4037531 (mod 8388608): B = 38102924816146 (mod 79164837199872), clock 43, endpoint 407809519040 + 847288609443 z. -/
def route516 : Chain :=
  ⟨⟨38102924816146, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38102924816146 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 4037584 (mod 8388608): B = 38103424986898 (mod 79164837199872), clock 43, endpoint 135938290763 + 282429536481 z. -/
def route517 : Chain :=
  ⟨⟨38103424986898, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38103424986898 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 4037794 (mod 8388608): B = 38105406795538 (mod 79164837199872), clock 43, endpoint 135945361091 + 282429536481 z. -/
def route518 : Chain :=
  ⟨⟨38105406795538, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38105406795538 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 4038290 (mod 8388608): B = 38110087638802 (mod 79164837199872), clock 43, endpoint 15106895615 + 31381059609 z. -/
def route519 : Chain :=
  ⟨⟨38110087638802, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38110087638802 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 4038315 (mod 8388608): B = 38110323568402 (mod 79164837199872), clock 43, endpoint 135962902235 + 282429536481 z. -/
def route520 : Chain :=
  ⟨⟨38110323568402, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38110323568402 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 4038639 (mod 8388608): B = 38113381216018 (mod 79164837199872), clock 43, endpoint 5036067065 + 10460353203 z. -/
def route521 : Chain :=
  ⟨⟨38113381216018, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38113381216018 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 4039442 (mod 8388608): B = 38120959274770 (mod 79164837199872), clock 43, endpoint 15111205148 + 31381059609 z. -/
def route522 : Chain :=
  ⟨⟨38120959274770, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38120959274770 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 4039977 (mod 8388608): B = 38126008168210 (mod 79164837199872), clock 43, endpoint 45339619610 + 94143178827 z. -/
def route523 : Chain :=
  ⟨⟨38126008168210, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38126008168210 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 4040042 (mod 8388608): B = 38126621585170 (mod 79164837199872), clock 43, endpoint 5037816566 + 10460353203 z. -/
def route524 : Chain :=
  ⟨⟨38126621585170, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38126621585170 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 4040210 (mod 8388608): B = 38128207032082 (mod 79164837199872), clock 43, endpoint 136026703520 + 282429536481 z. -/
def route525 : Chain :=
  ⟨⟨38128207032082, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38128207032082 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 4040553 (mod 8388608): B = 38131443986194 (mod 79164837199872), clock 43, endpoint 15115361303 + 31381059609 z. -/
def route526 : Chain :=
  ⟨⟨38131443986194, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38131443986194 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 4040738 (mod 8388608): B = 38133189865234 (mod 79164837199872), clock 43, endpoint 45348160115 + 94143178827 z. -/
def route527 : Chain :=
  ⟨⟨38133189865234, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38133189865234 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 4040830 (mod 8388608): B = 38134058086162 (mod 79164837199872), clock 43, endpoint 408142733456 + 847288609443 z. -/
def route528 : Chain :=
  ⟨⟨38134058086162, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38134058086162 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 4040935 (mod 8388608): B = 38135048990482 (mod 79164837199872), clock 43, endpoint 15116790332 + 31381059609 z. -/
def route529 : Chain :=
  ⟨⟨38135048990482, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38135048990482 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 4040969 (mod 8388608): B = 38135369854738 (mod 79164837199872), clock 43, endpoint 5038972508 + 10460353203 z. -/
def route530 : Chain :=
  ⟨⟨38135369854738, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38135369854738 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 4041111 (mod 8388608): B = 38136709934866 (mod 79164837199872), clock 43, endpoint 136057038590 + 282429536481 z. -/
def route531 : Chain :=
  ⟨⟨38136709934866, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38136709934866 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 4041257 (mod 8388608): B = 38138087763730 (mod 79164837199872), clock 43, endpoint 408185862455 + 847288609443 z. -/
def route532 : Chain :=
  ⟨⟨38138087763730, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38138087763730 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 4041330 (mod 8388608): B = 38138776678162 (mod 79164837199872), clock 43, endpoint 45354803978 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨38138776678162, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38138776678162 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 4041432 (mod 8388608): B = 38139739270930 (mod 79164837199872), clock 43, endpoint 45355948697 + 94143178827 z. -/
def route534 : Chain :=
  ⟨⟨38139739270930, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38139739270930 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 4042153 (mod 8388608): B = 38146543480594 (mod 79164837199872), clock 43, endpoint 5040448922 + 10460353203 z. -/
def route535 : Chain :=
  ⟨⟨38146543480594, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38146543480594 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 4043069 (mod 8388608): B = 38155187941138 (mod 79164837199872), clock 43, endpoint 45374320325 + 94143178827 z. -/
def route536 : Chain :=
  ⟨⟨38155187941138, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38155187941138 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 4043370 (mod 8388608): B = 38158028533522 (mod 79164837199872), clock 43, endpoint 15125899457 + 31381059609 z. -/
def route537 : Chain :=
  ⟨⟨38158028533522, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38158028533522 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 4043780 (mod 8388608): B = 38161897778962 (mod 79164837199872), clock 43, endpoint 136146899081 + 282429536481 z. -/
def route538 : Chain :=
  ⟨⟨38161897778962, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38161897778962 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 4044078 (mod 8388608): B = 38164710059794 (mod 79164837199872), clock 43, endpoint 45385644071 + 94143178827 z. -/
def route539 : Chain :=
  ⟨⟨38164710059794, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38164710059794 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 4044755 (mod 8388608): B = 38171099033362 (mod 79164837199872), clock 43, endpoint 136179725600 + 282429536481 z. -/
def route540 : Chain :=
  ⟨⟨38171099033362, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38171099033362 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 4044894 (mod 8388608): B = 38172410801938 (mod 79164837199872), clock 43, endpoint 136184405483 + 282429536481 z. -/
def route541 : Chain :=
  ⟨⟨38172410801938, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38172410801938 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 4044984 (mod 8388608): B = 38173260148498 (mod 79164837199872), clock 43, endpoint 45395811875 + 94143178827 z. -/
def route542 : Chain :=
  ⟨⟨38173260148498, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38173260148498 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 4045227 (mod 8388608): B = 38175553384210 (mod 79164837199872), clock 43, endpoint 45398539001 + 94143178827 z. -/
def route543 : Chain :=
  ⟨⟨38175553384210, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38175553384210 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 4045439 (mod 8388608): B = 38177554067218 (mod 79164837199872), clock 43, endpoint 45400918223 + 94143178827 z. -/
def route544 : Chain :=
  ⟨⟨38177554067218, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38177554067218 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 4045532 (mod 8388608): B = 38178431725330 (mod 79164837199872), clock 43, endpoint 136205885810 + 282429536481 z. -/
def route545 : Chain :=
  ⟨⟨38178431725330, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38178431725330 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 4045695 (mod 8388608): B = 38179969986322 (mod 79164837199872), clock 43, endpoint 136211373731 + 282429536481 z. -/
def route546 : Chain :=
  ⟨⟨38179969986322, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38179969986322 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 4045751 (mod 8388608): B = 38180498468626 (mod 79164837199872), clock 43, endpoint 45404419718 + 94143178827 z. -/
def route547 : Chain :=
  ⟨⟨38180498468626, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38180498468626 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 4045776 (mod 8388608): B = 38180734398226 (mod 79164837199872), clock 43, endpoint 136214100857 + 282429536481 z. -/
def route548 : Chain :=
  ⟨⟨38180734398226, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38180734398226 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 4046078 (mod 8388608): B = 38183584427794 (mod 79164837199872), clock 43, endpoint 136224268661 + 282429536481 z. -/
def route549 : Chain :=
  ⟨⟨38183584427794, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38183584427794 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 4046306 (mod 8388608): B = 38185736105746 (mod 79164837199872), clock 43, endpoint 45410648339 + 94143178827 z. -/
def route550 : Chain :=
  ⟨⟨38185736105746, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38185736105746 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 4046646 (mod 8388608): B = 38188944748306 (mod 79164837199872), clock 43, endpoint 136243392212 + 282429536481 z. -/
def route551 : Chain :=
  ⟨⟨38188944748306, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38188944748306 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 4046890 (mod 8388608): B = 38191247421202 (mod 79164837199872), clock 43, endpoint 15139067474 + 31381059609 z. -/
def route552 : Chain :=
  ⟨⟨38191247421202, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38191247421202 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 4047037 (mod 8388608): B = 38192634687250 (mod 79164837199872), clock 43, endpoint 45418852163 + 94143178827 z. -/
def route553 : Chain :=
  ⟨⟨38192634687250, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38192634687250 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 4047234 (mod 8388608): B = 38194493812498 (mod 79164837199872), clock 43, endpoint 15140354348 + 31381059609 z. -/
def route554 : Chain :=
  ⟨⟨38194493812498, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38194493812498 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 4047578 (mod 8388608): B = 38197740203794 (mod 79164837199872), clock 43, endpoint 136274771000 + 282429536481 z. -/
def route555 : Chain :=
  ⟨⟨38197740203794, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38197740203794 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 4047826 (mod 8388608): B = 38200080625426 (mod 79164837199872), clock 43, endpoint 15142568969 + 31381059609 z. -/
def route556 : Chain :=
  ⟨⟨38200080625426, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38200080625426 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 4047907 (mod 8388608): B = 38200845037330 (mod 79164837199872), clock 43, endpoint 45428615948 + 94143178827 z. -/
def route557 : Chain :=
  ⟨⟨38200845037330, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38200845037330 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 4048170 (mod 8388608): B = 38203327016722 (mod 79164837199872), clock 43, endpoint 136294702589 + 282429536481 z. -/
def route558 : Chain :=
  ⟨⟨38203327016722, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38203327016722 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 4048429 (mod 8388608): B = 38205771247378 (mod 79164837199872), clock 43, endpoint 45434474219 + 94143178827 z. -/
def route559 : Chain :=
  ⟨⟨38205771247378, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38205771247378 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 4048863 (mod 8388608): B = 38209866985234 (mod 79164837199872), clock 43, endpoint 136318034666 + 282429536481 z. -/
def route560 : Chain :=
  ⟨⟨38209866985234, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38209866985234 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 4049204 (mod 8388608): B = 38213085064978 (mod 79164837199872), clock 43, endpoint 408988546589 + 847288609443 z. -/
def route561 : Chain :=
  ⟨⟨38213085064978, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38213085064978 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 4049680 (mod 8388608): B = 38217577164562 (mod 79164837199872), clock 43, endpoint 409036624814 + 847288609443 z. -/
def route562 : Chain :=
  ⟨⟨38217577164562, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38217577164562 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 4050264 (mod 8388608): B = 38223088480018 (mod 79164837199872), clock 43, endpoint 409095611543 + 847288609443 z. -/
def route563 : Chain :=
  ⟨⟨38223088480018, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38223088480018 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 4050727 (mod 8388608): B = 38227457896210 (mod 79164837199872), clock 43, endpoint 45460264079 + 94143178827 z. -/
def route564 : Chain :=
  ⟨⟨38227457896210, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38227457896210 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 4051343 (mod 8388608): B = 38233271201554 (mod 79164837199872), clock 43, endpoint 15155725763 + 31381059609 z. -/
def route565 : Chain :=
  ⟨⟨38233271201554, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38233271201554 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 4051969 (mod 8388608): B = 38239178878738 (mod 79164837199872), clock 43, endpoint 5052689192 + 10460353203 z. -/
def route566 : Chain :=
  ⟨⟨38239178878738, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38239178878738 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 4051972 (mod 8388608): B = 38239207190290 (mod 79164837199872), clock 43, endpoint 136422709175 + 282429536481 z. -/
def route567 : Chain :=
  ⟨⟨38239207190290, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38239207190290 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 4052257 (mod 8388608): B = 38241896787730 (mod 79164837199872), clock 43, endpoint 409296913859 + 847288609443 z. -/
def route568 : Chain :=
  ⟨⟨38241896787730, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38241896787730 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 4052274 (mod 8388608): B = 38242057219858 (mod 79164837199872), clock 43, endpoint 136432876979 + 282429536481 z. -/
def route569 : Chain :=
  ⟨⟨38242057219858, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38242057219858 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 4052457 (mod 8388608): B = 38243784224530 (mod 79164837199872), clock 43, endpoint 15159893141 + 31381059609 z. -/
def route570 : Chain :=
  ⟨⟨38243784224530, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38243784224530 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 4052472 (mod 8388608): B = 38243925782290 (mod 79164837199872), clock 43, endpoint 136439543288 + 282429536481 z. -/
def route571 : Chain :=
  ⟨⟨38243925782290, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38243925782290 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 4052810 (mod 8388608): B = 38247115550482 (mod 79164837199872), clock 43, endpoint 15161213684 + 31381059609 z. -/
def route572 : Chain :=
  ⟨⟨38247115550482, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38247115550482 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 4052847 (mod 8388608): B = 38247464726290 (mod 79164837199872), clock 43, endpoint 5053784033 + 10460353203 z. -/
def route573 : Chain :=
  ⟨⟨38247464726290, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38247464726290 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 4052922 (mod 8388608): B = 38248172515090 (mod 79164837199872), clock 43, endpoint 45484897997 + 94143178827 z. -/
def route574 : Chain :=
  ⟨⟨38248172515090, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38248172515090 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 4052947 (mod 8388608): B = 38248408444690 (mod 79164837199872), clock 43, endpoint 136455535694 + 282429536481 z. -/
def route575 : Chain :=
  ⟨⟨38248408444690, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38248408444690 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 4052987 (mod 8388608): B = 38248785932050 (mod 79164837199872), clock 43, endpoint 409370647268 + 847288609443 z. -/
def route576 : Chain :=
  ⟨⟨38248785932050, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38248785932050 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 4053001 (mod 8388608): B = 38248918052626 (mod 79164837199872), clock 43, endpoint 45485784596 + 94143178827 z. -/
def route577 : Chain :=
  ⟨⟨38248918052626, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38248918052626 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 4053039 (mod 8388608): B = 38249276665618 (mod 79164837199872), clock 43, endpoint 45486211061 + 94143178827 z. -/
def route578 : Chain :=
  ⟨⟨38249276665618, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38249276665618 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 4053086 (mod 8388608): B = 38249720213266 (mod 79164837199872), clock 43, endpoint 136460215577 + 282429536481 z. -/
def route579 : Chain :=
  ⟨⟨38249720213266, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38249720213266 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 4053215 (mod 8388608): B = 38250937610002 (mod 79164837199872), clock 43, endpoint 136464558779 + 282429536481 z. -/
def route580 : Chain :=
  ⟨⟨38250937610002, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38250937610002 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 4053326 (mod 8388608): B = 38251985137426 (mod 79164837199872), clock 43, endpoint 15163143995 + 31381059609 z. -/
def route581 : Chain :=
  ⟨⟨38251985137426, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38251985137426 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 4053572 (mod 8388608): B = 38254306684690 (mod 79164837199872), clock 43, endpoint 409429735001 + 847288609443 z. -/
def route582 : Chain :=
  ⟨⟨38254306684690, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38254306684690 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 4053711 (mod 8388608): B = 38255618453266 (mod 79164837199872), clock 43, endpoint 15164584247 + 31381059609 z. -/
def route583 : Chain :=
  ⟨⟨38255618453266, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38255618453266 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 4053985 (mod 8388608): B = 38258204241682 (mod 79164837199872), clock 43, endpoint 409471449932 + 847288609443 z. -/
def route584 : Chain :=
  ⟨⟨38258204241682, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38258204241682 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 4054367 (mod 8388608): B = 38261809245970 (mod 79164837199872), clock 43, endpoint 136503344576 + 282429536481 z. -/
def route585 : Chain :=
  ⟨⟨38261809245970, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38261809245970 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 4054625 (mod 8388608): B = 38264244039442 (mod 79164837199872), clock 43, endpoint 409536092927 + 847288609443 z. -/
def route586 : Chain :=
  ⟨⟨38264244039442, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38264244039442 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 4054698 (mod 8388608): B = 38264932953874 (mod 79164837199872), clock 43, endpoint 45504829586 + 94143178827 z. -/
def route587 : Chain :=
  ⟨⟨38264932953874, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38264932953874 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 4055250 (mod 8388608): B = 38270142279442 (mod 79164837199872), clock 43, endpoint 409599220844 + 847288609443 z. -/
def route588 : Chain :=
  ⟨⟨38270142279442, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38270142279442 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 4055296 (mod 8388608): B = 38270576389906 (mod 79164837199872), clock 43, endpoint 409603867058 + 847288609443 z. -/
def route589 : Chain :=
  ⟨⟨38270576389906, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38270576389906 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 4055455 (mod 8388608): B = 38272076902162 (mod 79164837199872), clock 43, endpoint 15171108401 + 31381059609 z. -/
def route590 : Chain :=
  ⟨⟨38272076902162, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38272076902162 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 4055540 (mod 8388608): B = 38272879062802 (mod 79164837199872), clock 43, endpoint 1228885536593 + 2541865828329 z. -/
def route591 : Chain :=
  ⟨⟨38272879062802, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38272879062802 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 4055659 (mod 8388608): B = 38274002087698 (mod 79164837199872), clock 43, endpoint 15171871547 + 31381059609 z. -/
def route592 : Chain :=
  ⟨⟨38274002087698, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38274002087698 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 4056148 (mod 8388608): B = 38278616870674 (mod 79164837199872), clock 43, endpoint 409689923039 + 847288609443 z. -/
def route593 : Chain :=
  ⟨⟨38278616870674, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38278616870674 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 4056159 (mod 8388608): B = 38278720679698 (mod 79164837199872), clock 43, endpoint 45521226011 + 94143178827 z. -/
def route594 : Chain :=
  ⟨⟨38278720679698, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38278720679698 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 4056819 (mod 8388608): B = 38284949221138 (mod 79164837199872), clock 43, endpoint 45528633020 + 94143178827 z. -/
def route595 : Chain :=
  ⟨⟨38284949221138, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38284949221138 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 4057601 (mod 8388608): B = 38292329099026 (mod 79164837199872), clock 43, endpoint 136612227611 + 282429536481 z. -/
def route596 : Chain :=
  ⟨⟨38292329099026, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38292329099026 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 4057879 (mod 8388608): B = 38294952636178 (mod 79164837199872), clock 43, endpoint 136621587377 + 282429536481 z. -/
def route597 : Chain :=
  ⟨⟨38294952636178, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38294952636178 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 4057995 (mod 8388608): B = 38296047349522 (mod 79164837199872), clock 43, endpoint 15180610322 + 31381059609 z. -/
def route598 : Chain :=
  ⟨⟨38296047349522, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38296047349522 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 4058398 (mod 8388608): B = 38299850534674 (mod 79164837199872), clock 43, endpoint 409917183554 + 847288609443 z. -/
def route599 : Chain :=
  ⟨⟨38299850534674, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38299850534674 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 4058409 (mod 8388608): B = 38299954343698 (mod 79164837199872), clock 43, endpoint 15182159060 + 31381059609 z. -/
def route600 : Chain :=
  ⟨⟨38299954343698, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38299954343698 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 4058521 (mod 8388608): B = 38301011308306 (mod 79164837199872), clock 43, endpoint 136643202377 + 282429536481 z. -/
def route601 : Chain :=
  ⟨⟨38301011308306, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38301011308306 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 4058610 (mod 8388608): B = 38301851217682 (mod 79164837199872), clock 43, endpoint 136646198849 + 282429536481 z. -/
def route602 : Chain :=
  ⟨⟨38301851217682, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38301851217682 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 4058750 (mod 8388608): B = 38303172423442 (mod 79164837199872), clock 43, endpoint 136650912401 + 282429536481 z. -/
def route603 : Chain :=
  ⟨⟨38303172423442, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38303172423442 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 4058889 (mod 8388608): B = 38304484192018 (mod 79164837199872), clock 43, endpoint 136655592284 + 282429536481 z. -/
def route604 : Chain :=
  ⟨⟨38304484192018, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38304484192018 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 4059102 (mod 8388608): B = 38306494312210 (mod 79164837199872), clock 43, endpoint 409988290844 + 847288609443 z. -/
def route605 : Chain :=
  ⟨⟨38306494312210, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38306494312210 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 4059186 (mod 8388608): B = 38307287035666 (mod 79164837199872), clock 43, endpoint 45555197249 + 94143178827 z. -/
def route606 : Chain :=
  ⟨⟨38307287035666, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38307287035666 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 4059307 (mod 8388608): B = 38308428934930 (mod 79164837199872), clock 43, endpoint 136669665602 + 282429536481 z. -/
def route607 : Chain :=
  ⟨⟨38308428934930, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38308428934930 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 4059593 (mod 8388608): B = 38311127969554 (mod 79164837199872), clock 43, endpoint 15186588302 + 31381059609 z. -/
def route608 : Chain :=
  ⟨⟨38311127969554, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38311127969554 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 4059664 (mod 8388608): B = 38311798009618 (mod 79164837199872), clock 43, endpoint 410045055470 + 847288609443 z. -/
def route609 : Chain :=
  ⟨⟨38311798009618, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38311798009618 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 4059863 (mod 8388608): B = 38313676009234 (mod 79164837199872), clock 43, endpoint 136688385134 + 282429536481 z. -/
def route610 : Chain :=
  ⟨⟨38313676009234, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38313676009234 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 4060115 (mod 8388608): B = 38316054179602 (mod 79164837199872), clock 43, endpoint 15188541059 + 31381059609 z. -/
def route611 : Chain :=
  ⟨⟨38316054179602, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38316054179602 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 4060125 (mod 8388608): B = 38316148551442 (mod 79164837199872), clock 43, endpoint 410091618629 + 847288609443 z. -/
def route612 : Chain :=
  ⟨⟨38316148551442, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38316148551442 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 4060185 (mod 8388608): B = 38316714782482 (mod 79164837199872), clock 43, endpoint 15188802923 + 31381059609 z. -/
def route613 : Chain :=
  ⟨⟨38316714782482, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38316714782482 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 4061031 (mod 8388608): B = 38324698640146 (mod 79164837199872), clock 43, endpoint 15191967737 + 31381059609 z. -/
def route614 : Chain :=
  ⟨⟨38324698640146, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38324698640146 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 4061118 (mod 8388608): B = 38325519675154 (mod 79164837199872), clock 43, endpoint 136730638757 + 282429536481 z. -/
def route615 : Chain :=
  ⟨⟨38325519675154, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38325519675154 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 4061867 (mod 8388608): B = 38332588125970 (mod 79164837199872), clock 43, endpoint 45585285419 + 94143178827 z. -/
def route616 : Chain :=
  ⟨⟨38332588125970, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38332588125970 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 4062162 (mod 8388608): B = 38335372095250 (mod 79164837199872), clock 43, endpoint 136765788383 + 282429536481 z. -/
def route617 : Chain :=
  ⟨⟨38335372095250, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38335372095250 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 4063467 (mod 8388608): B = 38347687620370 (mod 79164837199872), clock 43, endpoint 410429176247 + 847288609443 z. -/
def route618 : Chain :=
  ⟨⟨38347687620370, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38347687620370 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 4063577 (mod 8388608): B = 38348725710610 (mod 79164837199872), clock 43, endpoint 136813428920 + 282429536481 z. -/
def route619 : Chain :=
  ⟨⟨38348725710610, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38348725710610 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 4063609 (mod 8388608): B = 38349027700498 (mod 79164837199872), clock 43, endpoint 45604835435 + 94143178827 z. -/
def route620 : Chain :=
  ⟨⟨38349027700498, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38349027700498 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 4063728 (mod 8388608): B = 38350150725394 (mod 79164837199872), clock 43, endpoint 136818512822 + 282429536481 z. -/
def route621 : Chain :=
  ⟨⟨38350150725394, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38350150725394 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 4063858 (mod 8388608): B = 38351377559314 (mod 79164837199872), clock 43, endpoint 45607629899 + 94143178827 z. -/
def route622 : Chain :=
  ⟨⟨38351377559314, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38351377559314 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 4065033 (mod 8388608): B = 38362466250514 (mod 79164837199872), clock 43, endpoint 410587349564 + 847288609443 z. -/
def route623 : Chain :=
  ⟨⟨38362466250514, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38362466250514 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 4065165 (mod 8388608): B = 38363711958802 (mod 79164837199872), clock 43, endpoint 5069144225 + 10460353203 z. -/
def route624 : Chain :=
  ⟨⟨38363711958802, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38363711958802 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 4065198 (mod 8388608): B = 38364023385874 (mod 79164837199872), clock 43, endpoint 15207556124 + 31381059609 z. -/
def route625 : Chain :=
  ⟨⟨38364023385874, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38364023385874 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 4065728 (mod 8388608): B = 38369025093394 (mod 79164837199872), clock 43, endpoint 410657547809 + 847288609443 z. -/
def route626 : Chain :=
  ⟨⟨38369025093394, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38369025093394 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 4065873 (mod 8388608): B = 38370393485074 (mod 79164837199872), clock 43, endpoint 45630243722 + 94143178827 z. -/
def route627 : Chain :=
  ⟨⟨38370393485074, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38370393485074 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 4065991 (mod 8388608): B = 38371507072786 (mod 79164837199872), clock 43, endpoint 136894704014 + 282429536481 z. -/
def route628 : Chain :=
  ⟨⟨38371507072786, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38371507072786 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 4066073 (mod 8388608): B = 38372280921874 (mod 79164837199872), clock 43, endpoint 15210829424 + 31381059609 z. -/
def route629 : Chain :=
  ⟨⟨38372280921874, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38372280921874 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 4066802 (mod 8388608): B = 38379160629010 (mod 79164837199872), clock 43, endpoint 136922008943 + 282429536481 z. -/
def route630 : Chain :=
  ⟨⟨38379160629010, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38379160629010 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 4067105 (mod 8388608): B = 38382020095762 (mod 79164837199872), clock 43, endpoint 136932210416 + 282429536481 z. -/
def route631 : Chain :=
  ⟨⟨38382020095762, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38382020095762 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 4067191 (mod 8388608): B = 38382831693586 (mod 79164837199872), clock 43, endpoint 410805317648 + 847288609443 z. -/
def route632 : Chain :=
  ⟨⟨38382831693586, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38382831693586 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 4067422 (mod 8388608): B = 38385011683090 (mod 79164837199872), clock 43, endpoint 410828649725 + 847288609443 z. -/
def route633 : Chain :=
  ⟨⟨38385011683090, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38385011683090 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 4067533 (mod 8388608): B = 38386059210514 (mod 79164837199872), clock 43, endpoint 5072097053 + 10460353203 z. -/
def route634 : Chain :=
  ⟨⟨38386059210514, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38386059210514 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 4067538 (mod 8388608): B = 38386106396434 (mod 79164837199872), clock 43, endpoint 3697563296405 + 7625597484987 z. -/
def route635 : Chain :=
  ⟨⟨38386106396434, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38386106396434 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 4068238 (mod 8388608): B = 38392712425234 (mod 79164837199872), clock 43, endpoint 45656785505 + 94143178827 z. -/
def route636 : Chain :=
  ⟨⟨38392712425234, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38392712425234 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 4068596 (mod 8388608): B = 38396090937106 (mod 79164837199872), clock 43, endpoint 1232841687632 + 2541865828329 z. -/
def route637 : Chain :=
  ⟨⟨38396090937106, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38396090937106 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 4068621 (mod 8388608): B = 38396326866706 (mod 79164837199872), clock 43, endpoint 5073453758 + 10460353203 z. -/
def route638 : Chain :=
  ⟨⟨38396326866706, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38396326866706 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 4068999 (mod 8388608): B = 38399894122258 (mod 79164837199872), clock 43, endpoint 136995978032 + 282429536481 z. -/
def route639 : Chain :=
  ⟨⟨38399894122258, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38399894122258 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 4069341 (mod 8388608): B = 38403121639186 (mod 79164837199872), clock 43, endpoint 411022477694 + 847288609443 z. -/
def route640 : Chain :=
  ⟨⟨38403121639186, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38403121639186 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 4069487 (mod 8388608): B = 38404499468050 (mod 79164837199872), clock 43, endpoint 1691511212 + 3486784401 z. -/
def route641 : Chain :=
  ⟨⟨38404499468050, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38404499468050 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 4069552 (mod 8388608): B = 38405112885010 (mod 79164837199872), clock 43, endpoint 137014596560 + 282429536481 z. -/
def route642 : Chain :=
  ⟨⟨38405112885010, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38405112885010 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 4070237 (mod 8388608): B = 38411577356050 (mod 79164837199872), clock 43, endpoint 1233338933648 + 2541865828329 z. -/
def route643 : Chain :=
  ⟨⟨38411577356050, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38411577356050 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 4070291 (mod 8388608): B = 38412086963986 (mod 79164837199872), clock 43, endpoint 45679825793 + 94143178827 z. -/
def route644 : Chain :=
  ⟨⟨38412086963986, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38412086963986 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 4070698 (mod 8388608): B = 38415927897874 (mod 79164837199872), clock 43, endpoint 15228131150 + 31381059609 z. -/
def route645 : Chain :=
  ⟨⟨38415927897874, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38415927897874 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 4071734 (mod 8388608): B = 38425704820498 (mod 79164837199872), clock 43, endpoint 137088060626 + 282429536481 z. -/
def route646 : Chain :=
  ⟨⟨38425704820498, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38425704820498 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 4072461 (mod 8388608): B = 38432565653266 (mod 79164837199872), clock 43, endpoint 45704179145 + 94143178827 z. -/
def route647 : Chain :=
  ⟨⟨38432565653266, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38432565653266 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 4072708 (mod 8388608): B = 38434896637714 (mod 79164837199872), clock 43, endpoint 137120853476 + 282429536481 z. -/
def route648 : Chain :=
  ⟨⟨38434896637714, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38434896637714 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 4072801 (mod 8388608): B = 38435774295826 (mod 79164837199872), clock 43, endpoint 137123984621 + 282429536481 z. -/
def route649 : Chain :=
  ⟨⟨38435774295826, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38435774295826 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 4072856 (mod 8388608): B = 38436293340946 (mod 79164837199872), clock 43, endpoint 15236204042 + 31381059609 z. -/
def route650 : Chain :=
  ⟨⟨38436293340946, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38436293340946 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 4073027 (mod 8388608): B = 38437907099410 (mod 79164837199872), clock 43, endpoint 1234184342753 + 2541865828329 z. -/
def route651 : Chain :=
  ⟨⟨38437907099410, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38437907099410 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 4073034 (mod 8388608): B = 38437973159698 (mod 79164837199872), clock 43, endpoint 15236869925 + 31381059609 z. -/
def route652 : Chain :=
  ⟨⟨38437973159698, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38437973159698 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 4073091 (mod 8388608): B = 38438511079186 (mod 79164837199872), clock 43, endpoint 137133748406 + 282429536481 z. -/
def route653 : Chain :=
  ⟨⟨38438511079186, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38438511079186 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 4073799 (mod 8388608): B = 38445192605458 (mod 79164837199872), clock 43, endpoint 137157585509 + 282429536481 z. -/
def route654 : Chain :=
  ⟨⟨38445192605458, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38445192605458 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 4073842 (mod 8388608): B = 38445598404370 (mod 79164837199872), clock 43, endpoint 45719677748 + 94143178827 z. -/
def route655 : Chain :=
  ⟨⟨38445598404370, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38445598404370 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 4074008 (mod 8388608): B = 38447164976914 (mod 79164837199872), clock 43, endpoint 15240513575 + 31381059609 z. -/
def route656 : Chain :=
  ⟨⟨38447164976914, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38447164976914 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 4074310 (mod 8388608): B = 38450015006482 (mod 79164837199872), clock 43, endpoint 137174789972 + 282429536481 z. -/
def route657 : Chain :=
  ⟨⟨38450015006482, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38450015006482 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 4075192 (mod 8388608): B = 38458338602770 (mod 79164837199872), clock 43, endpoint 15244942817 + 31381059609 z. -/
def route658 : Chain :=
  ⟨⟨38458338602770, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38458338602770 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 4075514 (mod 8388608): B = 38461377376018 (mod 79164837199872), clock 43, endpoint 45738442172 + 94143178827 z. -/
def route659 : Chain :=
  ⟨⟨38461377376018, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38461377376018 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 4075517 (mod 8388608): B = 38461405687570 (mod 79164837199872), clock 43, endpoint 45738475841 + 94143178827 z. -/
def route660 : Chain :=
  ⟨⟨38461405687570, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38461405687570 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 4075783 (mod 8388608): B = 38463915978514 (mod 79164837199872), clock 43, endpoint 5082384566 + 10460353203 z. -/
def route661 : Chain :=
  ⟨⟨38463915978514, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38463915978514 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 4075842 (mod 8388608): B = 38464472772370 (mod 79164837199872), clock 43, endpoint 1235037327230 + 2541865828329 z. -/
def route662 : Chain :=
  ⟨⟨38464472772370, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38464472772370 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 4075963 (mod 8388608): B = 38465614671634 (mod 79164837199872), clock 43, endpoint 411691330640 + 847288609443 z. -/
def route663 : Chain :=
  ⟨⟨38465614671634, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38465614671634 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 4076081 (mod 8388608): B = 38466728259346 (mod 79164837199872), clock 43, endpoint 45744805466 + 94143178827 z. -/
def route664 : Chain :=
  ⟨⟨38466728259346, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38466728259346 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 4076337 (mod 8388608): B = 38469144178450 (mod 79164837199872), clock 43, endpoint 5083075388 + 10460353203 z. -/
def route665 : Chain :=
  ⟨⟨38469144178450, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38469144178450 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 4076676 (mod 8388608): B = 38472343383826 (mod 79164837199872), clock 43, endpoint 1235290040912 + 2541865828329 z. -/
def route666 : Chain :=
  ⟨⟨38472343383826, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38472343383826 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 4077185 (mod 8388608): B = 38477146910482 (mod 79164837199872), clock 43, endpoint 45757195373 + 94143178827 z. -/
def route667 : Chain :=
  ⟨⟨38477146910482, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38477146910482 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 4077255 (mod 8388608): B = 38477807513362 (mod 79164837199872), clock 43, endpoint 45757980965 + 94143178827 z. -/
def route668 : Chain :=
  ⟨⟨38477807513362, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38477807513362 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 4077321 (mod 8388608): B = 38478430367506 (mod 79164837199872), clock 43, endpoint 411828494987 + 847288609443 z. -/
def route669 : Chain :=
  ⟨⟨38478430367506, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38478430367506 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 4077742 (mod 8388608): B = 38482403421970 (mod 79164837199872), clock 43, endpoint 45763446440 + 94143178827 z. -/
def route670 : Chain :=
  ⟨⟨38482403421970, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38482403421970 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 4077841 (mod 8388608): B = 38483337703186 (mod 79164837199872), clock 43, endpoint 137293672472 + 282429536481 z. -/
def route671 : Chain :=
  ⟨⟨38483337703186, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38483337703186 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 4078011 (mod 8388608): B = 38484942024466 (mod 79164837199872), clock 43, endpoint 137299396070 + 282429536481 z. -/
def route672 : Chain :=
  ⟨⟨38484942024466, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38484942024466 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 4078046 (mod 8388608): B = 38485272325906 (mod 79164837199872), clock 43, endpoint 137300574458 + 282429536481 z. -/
def route673 : Chain :=
  ⟨⟨38485272325906, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38485272325906 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 4078452 (mod 8388608): B = 38489103822610 (mod 79164837199872), clock 43, endpoint 137314243757 + 282429536481 z. -/
def route674 : Chain :=
  ⟨⟨38489103822610, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38489103822610 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 4078507 (mod 8388608): B = 38489622867730 (mod 79164837199872), clock 43, endpoint 45772031837 + 94143178827 z. -/
def route675 : Chain :=
  ⟨⟨38489622867730, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38489622867730 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 4078897 (mod 8388608): B = 38493303369490 (mod 79164837199872), clock 43, endpoint 45776408708 + 94143178827 z. -/
def route676 : Chain :=
  ⟨⟨38493303369490, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38493303369490 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 4079359 (mod 8388608): B = 38497663348498 (mod 79164837199872), clock 43, endpoint 137344780838 + 282429536481 z. -/
def route677 : Chain :=
  ⟨⟨38497663348498, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38497663348498 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 4079766 (mod 8388608): B = 38501504282386 (mod 79164837199872), clock 43, endpoint 45786161270 + 94143178827 z. -/
def route678 : Chain :=
  ⟨⟨38501504282386, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38501504282386 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 4079887 (mod 8388608): B = 38502646181650 (mod 79164837199872), clock 43, endpoint 15262506407 + 31381059609 z. -/
def route679 : Chain :=
  ⟨⟨38502646181650, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38502646181650 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 4080163 (mod 8388608): B = 38505250844434 (mod 79164837199872), clock 43, endpoint 412115550266 + 847288609443 z. -/
def route680 : Chain :=
  ⟨⟨38505250844434, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38505250844434 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 4080734 (mod 8388608): B = 38510639476498 (mod 79164837199872), clock 43, endpoint 45797024882 + 94143178827 z. -/
def route681 : Chain :=
  ⟨⟨38510639476498, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38510639476498 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 4080829 (mod 8388608): B = 38511536008978 (mod 79164837199872), clock 43, endpoint 15266030348 + 31381059609 z. -/
def route682 : Chain :=
  ⟨⟨38511536008978, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38511536008978 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 4080979 (mod 8388608): B = 38512951586578 (mod 79164837199872), clock 43, endpoint 45799774454 + 94143178827 z. -/
def route683 : Chain :=
  ⟨⟨38512951586578, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38512951586578 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 4081084 (mod 8388608): B = 38513942490898 (mod 79164837199872), clock 43, endpoint 45800952842 + 94143178827 z. -/
def route684 : Chain :=
  ⟨⟨38513942490898, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38513942490898 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 4081086 (mod 8388608): B = 38513961365266 (mod 79164837199872), clock 43, endpoint 137402925860 + 282429536481 z. -/
def route685 : Chain :=
  ⟨⟨38513961365266, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38513961365266 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 4081981 (mod 8388608): B = 38522407644946 (mod 79164837199872), clock 43, endpoint 15270339881 + 31381059609 z. -/
def route686 : Chain :=
  ⟨⟨38522407644946, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38522407644946 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 4082290 (mod 8388608): B = 38525323734802 (mod 79164837199872), clock 43, endpoint 15271495823 + 31381059609 z. -/
def route687 : Chain :=
  ⟨⟨38525323734802, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38525323734802 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 4082783 (mod 8388608): B = 38529976266514 (mod 79164837199872), clock 43, endpoint 15273340094 + 31381059609 z. -/
def route688 : Chain :=
  ⟨⟨38529976266514, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38529976266514 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 4082791 (mod 8388608): B = 38530051763986 (mod 79164837199872), clock 43, endpoint 5091123341 + 10460353203 z. -/
def route689 : Chain :=
  ⟨⟨38530051763986, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38530051763986 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 4083176 (mod 8388608): B = 38533685079826 (mod 79164837199872), clock 43, endpoint 412419877346 + 847288609443 z. -/
def route690 : Chain :=
  ⟨⟨38533685079826, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38533685079826 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 4083198 (mod 8388608): B = 38533892697874 (mod 79164837199872), clock 43, endpoint 137474033150 + 282429536481 z. -/
def route691 : Chain :=
  ⟨⟨38533892697874, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38533892697874 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 4083726 (mod 8388608): B = 38538875531026 (mod 79164837199872), clock 43, endpoint 412475429918 + 847288609443 z. -/
def route692 : Chain :=
  ⟨⟨38538875531026, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38538875531026 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 4083848 (mod 8388608): B = 38540026867474 (mod 79164837199872), clock 43, endpoint 137495917496 + 282429536481 z. -/
def route693 : Chain :=
  ⟨⟨38540026867474, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38540026867474 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 4083867 (mod 8388608): B = 38540206173970 (mod 79164837199872), clock 43, endpoint 45832185731 + 94143178827 z. -/
def route694 : Chain :=
  ⟨⟨38540206173970, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38540206173970 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 4083972 (mod 8388608): B = 38541197078290 (mod 79164837199872), clock 43, endpoint 45833364119 + 94143178827 z. -/
def route695 : Chain :=
  ⟨⟨38541197078290, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38541197078290 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 4084407 (mod 8388608): B = 38545302253330 (mod 79164837199872), clock 43, endpoint 137514738035 + 282429536481 z. -/
def route696 : Chain :=
  ⟨⟨38545302253330, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38545302253330 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 4084611 (mod 8388608): B = 38547227438866 (mod 79164837199872), clock 43, endpoint 412564819052 + 847288609443 z. -/
def route697 : Chain :=
  ⟨⟨38547227438866, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38547227438866 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 4084830 (mod 8388608): B = 38549294182162 (mod 79164837199872), clock 43, endpoint 15280997744 + 31381059609 z. -/
def route698 : Chain :=
  ⟨⟨38549294182162, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38549294182162 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 4085053 (mod 8388608): B = 38551398674194 (mod 79164837199872), clock 43, endpoint 45845495903 + 94143178827 z. -/
def route699 : Chain :=
  ⟨⟨38551398674194, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38551398674194 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 4085507 (mod 8388608): B = 38555683155730 (mod 79164837199872), clock 43, endpoint 137551773080 + 282429536481 z. -/
def route700 : Chain :=
  ⟨⟨38555683155730, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38555683155730 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 4085808 (mod 8388608): B = 38558523748114 (mod 79164837199872), clock 43, endpoint 1238057164937 + 2541865828329 z. -/
def route701 : Chain :=
  ⟨⟨38558523748114, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38558523748114 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 4085970 (mod 8388608): B = 38560052571922 (mod 79164837199872), clock 43, endpoint 412702084403 + 847288609443 z. -/
def route702 : Chain :=
  ⟨⟨38560052571922, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38560052571922 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 4086100 (mod 8388608): B = 38561279405842 (mod 79164837199872), clock 43, endpoint 412715215010 + 847288609443 z. -/
def route703 : Chain :=
  ⟨⟨38561279405842, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38561279405842 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 4086980 (mod 8388608): B = 38569584127762 (mod 79164837199872), clock 43, endpoint 1238412297368 + 2541865828329 z. -/
def route704 : Chain :=
  ⟨⟨38569584127762, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38569584127762 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 4087062 (mod 8388608): B = 38570357976850 (mod 79164837199872), clock 43, endpoint 137604127169 + 282429536481 z. -/
def route705 : Chain :=
  ⟨⟨38570357976850, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38570357976850 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 4087538 (mod 8388608): B = 38574850076434 (mod 79164837199872), clock 43, endpoint 137620153244 + 282429536481 z. -/
def route706 : Chain :=
  ⟨⟨38574850076434, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38574850076434 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 4087593 (mod 8388608): B = 38575369121554 (mod 79164837199872), clock 43, endpoint 45874001666 + 94143178827 z. -/
def route707 : Chain :=
  ⟨⟨38575369121554, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38575369121554 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 4087615 (mod 8388608): B = 38575576739602 (mod 79164837199872), clock 43, endpoint 15291416189 + 31381059609 z. -/
def route708 : Chain :=
  ⟨⟨38575576739602, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38575576739602 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 4087920 (mod 8388608): B = 38578455080722 (mod 79164837199872), clock 43, endpoint 1238697130547 + 2541865828329 z. -/
def route709 : Chain :=
  ⟨⟨38578455080722, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38578455080722 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 4088073 (mod 8388608): B = 38579898969874 (mod 79164837199872), clock 43, endpoint 15293129528 + 31381059609 z. -/
def route710 : Chain :=
  ⟨⟨38579898969874, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38579898969874 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 4088393 (mod 8388608): B = 38582918868754 (mod 79164837199872), clock 43, endpoint 45882979859 + 94143178827 z. -/
def route711 : Chain :=
  ⟨⟨38582918868754, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38582918868754 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 4089040 (mod 8388608): B = 38589024726802 (mod 79164837199872), clock 43, endpoint 413012168750 + 847288609443 z. -/
def route712 : Chain :=
  ⟨⟨38589024726802, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38589024726802 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 4089162 (mod 8388608): B = 38590176063250 (mod 79164837199872), clock 43, endpoint 45891610148 + 94143178827 z. -/
def route713 : Chain :=
  ⟨⟨38590176063250, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38590176063250 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 4089447 (mod 8388608): B = 38592865660690 (mod 79164837199872), clock 43, endpoint 15298269545 + 31381059609 z. -/
def route714 : Chain :=
  ⟨⟨38592865660690, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38592865660690 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 4089705 (mod 8388608): B = 38595300454162 (mod 79164837199872), clock 43, endpoint 5099744900 + 10460353203 z. -/
def route715 : Chain :=
  ⟨⟨38595300454162, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38595300454162 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 4090185 (mod 8388608): B = 38599830302482 (mod 79164837199872), clock 43, endpoint 413127819101 + 847288609443 z. -/
def route716 : Chain :=
  ⟨⟨38599830302482, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38599830302482 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 4090862 (mod 8388608): B = 38606219276050 (mod 79164837199872), clock 43, endpoint 3718765793387 + 7625597484987 z. -/
def route717 : Chain :=
  ⟨⟨38606219276050, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38606219276050 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 4091088 (mod 8388608): B = 38608352079634 (mod 79164837199872), clock 43, endpoint 1239657078962 + 2541865828329 z. -/
def route718 : Chain :=
  ⟨⟨38608352079634, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38608352079634 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 4091177 (mod 8388608): B = 38609191989010 (mod 79164837199872), clock 43, endpoint 413228015741 + 847288609443 z. -/
def route719 : Chain :=
  ⟨⟨38609191989010, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38609191989010 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 4091527 (mod 8388608): B = 38612495003410 (mod 79164837199872), clock 43, endpoint 45918151931 + 94143178827 z. -/
def route720 : Chain :=
  ⟨⟨38612495003410, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38612495003410 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 4091964 (mod 8388608): B = 38616619052818 (mod 79164837199872), clock 43, endpoint 413307506414 + 847288609443 z. -/
def route721 : Chain :=
  ⟨⟨38616619052818, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38616619052818 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 4092222 (mod 8388608): B = 38619053846290 (mod 79164837199872), clock 43, endpoint 45925951736 + 94143178827 z. -/
def route722 : Chain :=
  ⟨⟨38619053846290, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38619053846290 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 4092744 (mod 8388608): B = 38623980056338 (mod 79164837199872), clock 43, endpoint 45931810007 + 94143178827 z. -/
def route723 : Chain :=
  ⟨⟨38623980056338, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38623980056338 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 4092746 (mod 8388608): B = 38623998930706 (mod 79164837199872), clock 43, endpoint 45931832453 + 94143178827 z. -/
def route724 : Chain :=
  ⟨⟨38623998930706, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38623998930706 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 4092958 (mod 8388608): B = 38625999613714 (mod 79164837199872), clock 43, endpoint 413407905059 + 847288609443 z. -/
def route725 : Chain :=
  ⟨⟨38625999613714, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38625999613714 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 4093230 (mod 8388608): B = 38628566527762 (mod 79164837199872), clock 43, endpoint 413435378333 + 847288609443 z. -/
def route726 : Chain :=
  ⟨⟨38628566527762, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38628566527762 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 4093303 (mod 8388608): B = 38629255442194 (mod 79164837199872), clock 43, endpoint 45938083520 + 94143178827 z. -/
def route727 : Chain :=
  ⟨⟨38629255442194, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38629255442194 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 4093354 (mod 8388608): B = 38629736738578 (mod 79164837199872), clock 43, endpoint 137815967639 + 282429536481 z. -/
def route728 : Chain :=
  ⟨⟨38629736738578, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38629736738578 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 4093371 (mod 8388608): B = 38629897170706 (mod 79164837199872), clock 43, endpoint 45938846666 + 94143178827 z. -/
def route729 : Chain :=
  ⟨⟨38629897170706, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38629897170706 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 4094014 (mod 8388608): B = 38635965280018 (mod 79164837199872), clock 43, endpoint 413514565994 + 847288609443 z. -/
def route730 : Chain :=
  ⟨⟨38635965280018, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38635965280018 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 4094068 (mod 8388608): B = 38636474887954 (mod 79164837199872), clock 43, endpoint 413520020246 + 847288609443 z. -/
def route731 : Chain :=
  ⟨⟨38636474887954, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38636474887954 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 4094227 (mod 8388608): B = 38637975400210 (mod 79164837199872), clock 43, endpoint 413536079990 + 847288609443 z. -/
def route732 : Chain :=
  ⟨⟨38637975400210, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38637975400210 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 4094382 (mod 8388608): B = 38639438163730 (mod 79164837199872), clock 43, endpoint 45950192858 + 94143178827 z. -/
def route733 : Chain :=
  ⟨⟨38639438163730, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38639438163730 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 4094697 (mod 8388608): B = 38642410876690 (mod 79164837199872), clock 43, endpoint 45953728022 + 94143178827 z. -/
def route734 : Chain :=
  ⟨⟨38642410876690, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38642410876690 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 4094779 (mod 8388608): B = 38643184725778 (mod 79164837199872), clock 43, endpoint 137863944857 + 282429536481 z. -/
def route735 : Chain :=
  ⟨⟨38643184725778, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38643184725778 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 4094891 (mod 8388608): B = 38644241690386 (mod 79164837199872), clock 43, endpoint 15318635078 + 31381059609 z. -/
def route736 : Chain :=
  ⟨⟨38644241690386, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38644241690386 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 4094952 (mod 8388608): B = 38644817358610 (mod 79164837199872), clock 43, endpoint 1240827925133 + 2541865828329 z. -/
def route737 : Chain :=
  ⟨⟨38644817358610, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38644817358610 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 4095033 (mod 8388608): B = 38645581770514 (mod 79164837199872), clock 43, endpoint 5106388763 + 10460353203 z. -/
def route738 : Chain :=
  ⟨⟨38645581770514, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38645581770514 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 4095184 (mod 8388608): B = 38647006785298 (mod 79164837199872), clock 43, endpoint 1240898224385 + 2541865828329 z. -/
def route739 : Chain :=
  ⟨⟨38647006785298, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38647006785298 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 4095875 (mod 8388608): B = 38653527879442 (mod 79164837199872), clock 43, endpoint 413702535692 + 847288609443 z. -/
def route740 : Chain :=
  ⟨⟨38653527879442, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38653527879442 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 4096260 (mod 8388608): B = 38657161195282 (mod 79164837199872), clock 43, endpoint 45971269166 + 94143178827 z. -/
def route741 : Chain :=
  ⟨⟨38657161195282, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38657161195282 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 4096427 (mod 8388608): B = 38658737205010 (mod 79164837199872), clock 43, endpoint 137919430091 + 282429536481 z. -/
def route742 : Chain :=
  ⟨⟨38658737205010, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38658737205010 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 4096713 (mod 8388608): B = 38661436239634 (mod 79164837199872), clock 43, endpoint 45976353068 + 94143178827 z. -/
def route743 : Chain :=
  ⟨⟨38661436239634, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38661436239634 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 4096768 (mod 8388608): B = 38661955284754 (mod 79164837199872), clock 43, endpoint 413792732864 + 847288609443 z. -/
def route744 : Chain :=
  ⟨⟨38661955284754, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38661955284754 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 4097030 (mod 8388608): B = 38664427826962 (mod 79164837199872), clock 43, endpoint 45979910678 + 94143178827 z. -/
def route745 : Chain :=
  ⟨⟨38664427826962, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38664427826962 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 4097619 (mod 8388608): B = 38669986328338 (mod 79164837199872), clock 43, endpoint 45986520872 + 94143178827 z. -/
def route746 : Chain :=
  ⟨⟨38669986328338, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38669986328338 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 4097923 (mod 8388608): B = 38672855232274 (mod 79164837199872), clock 43, endpoint 137969797754 + 282429536481 z. -/
def route747 : Chain :=
  ⟨⟨38672855232274, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38672855232274 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 4098121 (mod 8388608): B = 38674723794706 (mod 79164837199872), clock 43, endpoint 137976464063 + 282429536481 z. -/
def route748 : Chain :=
  ⟨⟨38674723794706, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38674723794706 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 4098176 (mod 8388608): B = 38675242839826 (mod 79164837199872), clock 43, endpoint 45992771939 + 94143178827 z. -/
def route749 : Chain :=
  ⟨⟨38675242839826, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38675242839826 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 4098248 (mod 8388608): B = 38675922317074 (mod 79164837199872), clock 43, endpoint 137980739927 + 282429536481 z. -/
def route750 : Chain :=
  ⟨⟨38675922317074, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38675922317074 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 4098435 (mod 8388608): B = 38677687070482 (mod 79164837199872), clock 43, endpoint 413961107654 + 847288609443 z. -/
def route751 : Chain :=
  ⟨⟨38677687070482, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38677687070482 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 4098660 (mod 8388608): B = 38679810436882 (mod 79164837199872), clock 43, endpoint 413983833707 + 847288609443 z. -/
def route752 : Chain :=
  ⟨⟨38679810436882, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38679810436882 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 4098685 (mod 8388608): B = 38680046366482 (mod 79164837199872), clock 43, endpoint 15332828105 + 31381059609 z. -/
def route753 : Chain :=
  ⟨⟨38680046366482, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38680046366482 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 4098720 (mod 8388608): B = 38680376667922 (mod 79164837199872), clock 43, endpoint 15332959037 + 31381059609 z. -/
def route754 : Chain :=
  ⟨⟨38680376667922, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38680376667922 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 4098768 (mod 8388608): B = 38680829652754 (mod 79164837199872), clock 43, endpoint 45999415802 + 94143178827 z. -/
def route755 : Chain :=
  ⟨⟨38680829652754, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38680829652754 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 4098803 (mod 8388608): B = 38681159954194 (mod 79164837199872), clock 43, endpoint 45999808598 + 94143178827 z. -/
def route756 : Chain :=
  ⟨⟨38681159954194, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38681159954194 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 4099048 (mod 8388608): B = 38683472064274 (mod 79164837199872), clock 43, endpoint 1242069070556 + 2541865828329 z. -/
def route757 : Chain :=
  ⟨⟨38683472064274, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38683472064274 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 4099396 (mod 8388608): B = 38686756204306 (mod 79164837199872), clock 43, endpoint 1242174519434 + 2541865828329 z. -/
def route758 : Chain :=
  ⟨⟨38686756204306, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38686756204306 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 4099487 (mod 8388608): B = 38687614988050 (mod 79164837199872), clock 43, endpoint 15335828318 + 31381059609 z. -/
def route759 : Chain :=
  ⟨⟨38687614988050, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38687614988050 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 4099626 (mod 8388608): B = 38688926756626 (mod 79164837199872), clock 43, endpoint 5112116102 + 10460353203 z. -/
def route760 : Chain :=
  ⟨⟨38688926756626, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38688926756626 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 4099803 (mod 8388608): B = 38690597138194 (mod 79164837199872), clock 43, endpoint 138033094016 + 282429536481 z. -/
def route761 : Chain :=
  ⟨⟨38690597138194, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38690597138194 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 4100267 (mod 8388608): B = 38694975991570 (mod 79164837199872), clock 43, endpoint 46016238692 + 94143178827 z. -/
def route762 : Chain :=
  ⟨⟨38694975991570, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38694975991570 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 4100708 (mod 8388608): B = 38699137789714 (mod 79164837199872), clock 43, endpoint 138063563759 + 282429536481 z. -/
def route763 : Chain :=
  ⟨⟨38699137789714, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38699137789714 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 4100899 (mod 8388608): B = 38700940291858 (mod 79164837199872), clock 43, endpoint 414209983169 + 847288609443 z. -/
def route764 : Chain :=
  ⟨⟨38700940291858, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38700940291858 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 4100961 (mod 8388608): B = 38701525397266 (mod 79164837199872), clock 43, endpoint 46024027274 + 94143178827 z. -/
def route765 : Chain :=
  ⟨⟨38701525397266, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38701525397266 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 4101087 (mod 8388608): B = 38702714482450 (mod 79164837199872), clock 43, endpoint 5113937927 + 10460353203 z. -/
def route766 : Chain :=
  ⟨⟨38702714482450, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38702714482450 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 4101533 (mod 8388608): B = 38706923466514 (mod 79164837199872), clock 43, endpoint 138091340045 + 282429536481 z. -/
def route767 : Chain :=
  ⟨⟨38706923466514, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38706923466514 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 4101590 (mod 8388608): B = 38707461386002 (mod 79164837199872), clock 43, endpoint 138093259133 + 282429536481 z. -/
def route768 : Chain :=
  ⟨⟨38707461386002, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38707461386002 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 4101635 (mod 8388608): B = 38707886059282 (mod 79164837199872), clock 43, endpoint 414284322608 + 847288609443 z. -/
def route769 : Chain :=
  ⟨⟨38707886059282, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38707886059282 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 4101950 (mod 8388608): B = 38710858772242 (mod 79164837199872), clock 43, endpoint 138105379694 + 282429536481 z. -/
def route770 : Chain :=
  ⟨⟨38710858772242, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38710858772242 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 4101985 (mod 8388608): B = 38711189073682 (mod 79164837199872), clock 43, endpoint 138106558082 + 282429536481 z. -/
def route771 : Chain :=
  ⟨⟨38711189073682, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38711189073682 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 4102145 (mod 8388608): B = 38712699023122 (mod 79164837199872), clock 43, endpoint 46037315000 + 94143178827 z. -/
def route772 : Chain :=
  ⟨⟨38712699023122, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38712699023122 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 4102342 (mod 8388608): B = 38714558148370 (mod 79164837199872), clock 43, endpoint 15346508627 + 31381059609 z. -/
def route773 : Chain :=
  ⟨⟨38714558148370, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38714558148370 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 4103319 (mod 8388608): B = 38723778277138 (mod 79164837199872), clock 43, endpoint 138151471493 + 282429536481 z. -/
def route774 : Chain :=
  ⟨⟨38723778277138, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38723778277138 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 4103455 (mod 8388608): B = 38725061734162 (mod 79164837199872), clock 43, endpoint 5116890755 + 10460353203 z. -/
def route775 : Chain :=
  ⟨⟨38725061734162, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38725061734162 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 4103647 (mod 8388608): B = 38726873673490 (mod 79164837199872), clock 43, endpoint 46054171559 + 94143178827 z. -/
def route776 : Chain :=
  ⟨⟨38726873673490, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38726873673490 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 4103742 (mod 8388608): B = 38727770205970 (mod 79164837199872), clock 43, endpoint 414497139455 + 847288609443 z. -/
def route777 : Chain :=
  ⟨⟨38727770205970, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38727770205970 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 4103867 (mod 8388608): B = 38728949853970 (mod 79164837199872), clock 43, endpoint 138169921682 + 282429536481 z. -/
def route778 : Chain :=
  ⟨⟨38728949853970, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38728949853970 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 4103880 (mod 8388608): B = 38729072537362 (mod 79164837199872), clock 43, endpoint 138170359367 + 282429536481 z. -/
def route779 : Chain :=
  ⟨⟨38729072537362, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38729072537362 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 4104406 (mod 8388608): B = 38734036496146 (mod 79164837199872), clock 43, endpoint 46062689618 + 94143178827 z. -/
def route780 : Chain :=
  ⟨⟨38734036496146, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38734036496146 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 4104408 (mod 8388608): B = 38734055370514 (mod 79164837199872), clock 43, endpoint 46062712064 + 94143178827 z. -/
def route781 : Chain :=
  ⟨⟨38734055370514, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38734055370514 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 4104500 (mod 8388608): B = 38734923591442 (mod 79164837199872), clock 43, endpoint 414573700997 + 847288609443 z. -/
def route782 : Chain :=
  ⟨⟨38734923591442, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38734923591442 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 4104580 (mod 8388608): B = 38735678566162 (mod 79164837199872), clock 43, endpoint 46064642375 + 94143178827 z. -/
def route783 : Chain :=
  ⟨⟨38735678566162, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38735678566162 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 4104605 (mod 8388608): B = 38735914495762 (mod 79164837199872), clock 43, endpoint 15354974315 + 31381059609 z. -/
def route784 : Chain :=
  ⟨⟨38735914495762, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38735914495762 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 4104927 (mod 8388608): B = 38738953269010 (mod 79164837199872), clock 43, endpoint 414616829996 + 847288609443 z. -/
def route785 : Chain :=
  ⟨⟨38738953269010, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38738953269010 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 4105148 (mod 8388608): B = 38741038886674 (mod 79164837199872), clock 43, endpoint 1243917456074 + 2541865828329 z. -/
def route786 : Chain :=
  ⟨⟨38741038886674, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38741038886674 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 4105241 (mod 8388608): B = 38741916544786 (mod 79164837199872), clock 43, endpoint 15357353537 + 31381059609 z. -/
def route787 : Chain :=
  ⟨⟨38741916544786, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38741916544786 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 4105579 (mod 8388608): B = 38745106312978 (mod 79164837199872), clock 43, endpoint 15358617965 + 31381059609 z. -/
def route788 : Chain :=
  ⟨⟨38745106312978, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38745106312978 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 4105823 (mod 8388608): B = 38747408985874 (mod 79164837199872), clock 43, endpoint 5119843583 + 10460353203 z. -/
def route789 : Chain :=
  ⟨⟨38747408985874, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38747408985874 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 4106139 (mod 8388608): B = 38750391136018 (mod 79164837199872), clock 43, endpoint 138246415886 + 282429536481 z. -/
def route790 : Chain :=
  ⟨⟨38750391136018, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38750391136018 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 4106771 (mod 8388608): B = 38756355436306 (mod 79164837199872), clock 43, endpoint 414803082611 + 847288609443 z. -/
def route791 : Chain :=
  ⟨⟨38756355436306, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38756355436306 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 4106963 (mod 8388608): B = 38758167375634 (mod 79164837199872), clock 43, endpoint 138274158503 + 282429536481 z. -/
def route792 : Chain :=
  ⟨⟨38758167375634, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38758167375634 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 4106974 (mod 8388608): B = 38758271184658 (mod 79164837199872), clock 43, endpoint 138274528853 + 282429536481 z. -/
def route793 : Chain :=
  ⟨⟨38758271184658, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38758271184658 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 4107226 (mod 8388608): B = 38760649355026 (mod 79164837199872), clock 43, endpoint 46094337749 + 94143178827 z. -/
def route794 : Chain :=
  ⟨⟨38760649355026, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38760649355026 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 4107250 (mod 8388608): B = 38760875847442 (mod 79164837199872), clock 43, endpoint 15364869032 + 31381059609 z. -/
def route795 : Chain :=
  ⟨⟨38760875847442, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38760875847442 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 4107502 (mod 8388608): B = 38763254017810 (mod 79164837199872), clock 43, endpoint 414876917027 + 847288609443 z. -/
def route796 : Chain :=
  ⟨⟨38763254017810, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38763254017810 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 4107599 (mod 8388608): B = 38764169424658 (mod 79164837199872), clock 43, endpoint 5122058204 + 10460353203 z. -/
def route797 : Chain :=
  ⟨⟨38764169424658, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38764169424658 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 4108048 (mod 8388608): B = 38768406720274 (mod 79164837199872), clock 43, endpoint 414932065577 + 847288609443 z. -/
def route798 : Chain :=
  ⟨⟨38768406720274, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38768406720274 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 4108132 (mod 8388608): B = 38769199443730 (mod 79164837199872), clock 43, endpoint 46104505553 + 94143178827 z. -/
def route799 : Chain :=
  ⟨⟨38769199443730, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38769199443730 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 4108202 (mod 8388608): B = 38769860046610 (mod 79164837199872), clock 43, endpoint 46105291145 + 94143178827 z. -/
def route800 : Chain :=
  ⟨⟨38769860046610, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38769860046610 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 4108600 (mod 8388608): B = 38773616045842 (mod 79164837199872), clock 43, endpoint 138329273387 + 282429536481 z. -/
def route801 : Chain :=
  ⟨⟨38773616045842, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38773616045842 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 4109419 (mod 8388608): B = 38781345099538 (mod 79164837199872), clock 43, endpoint 46118949221 + 94143178827 z. -/
def route802 : Chain :=
  ⟨⟨38781345099538, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38781345099538 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 4109423 (mod 8388608): B = 38781382848274 (mod 79164837199872), clock 43, endpoint 15372998039 + 31381059609 z. -/
def route803 : Chain :=
  ⟨⟨38781382848274, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38781382848274 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 4109523 (mod 8388608): B = 38782326566674 (mod 79164837199872), clock 43, endpoint 46120116386 + 94143178827 z. -/
def route804 : Chain :=
  ⟨⟨38782326566674, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38782326566674 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 4109713 (mod 8388608): B = 38784119631634 (mod 79164837199872), clock 43, endpoint 138366746120 + 282429536481 z. -/
def route805 : Chain :=
  ⟨⟨38784119631634, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38784119631634 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 4110029 (mod 8388608): B = 38787101781778 (mod 79164837199872), clock 43, endpoint 138377385281 + 282429536481 z. -/
def route806 : Chain :=
  ⟨⟨38787101781778, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38787101781778 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 4110352 (mod 8388608): B = 38790149992210 (mod 79164837199872), clock 43, endpoint 415164780344 + 847288609443 z. -/
def route807 : Chain :=
  ⟨⟨38790149992210, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38790149992210 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 4110941 (mod 8388608): B = 38795708493586 (mod 79164837199872), clock 43, endpoint 5126225582 + 10460353203 z. -/
def route808 : Chain :=
  ⟨⟨38795708493586, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38795708493586 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 4111152 (mod 8388608): B = 38797699739410 (mod 79164837199872), clock 43, endpoint 15379466078 + 31381059609 z. -/
def route809 : Chain :=
  ⟨⟨38797699739410, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38797699739410 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 4111315 (mod 8388608): B = 38799238000402 (mod 79164837199872), clock 43, endpoint 138420682616 + 282429536481 z. -/
def route810 : Chain :=
  ⟨⟨38799238000402, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38799238000402 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 4111796 (mod 8388608): B = 38803777285906 (mod 79164837199872), clock 43, endpoint 415310631092 + 847288609443 z. -/
def route811 : Chain :=
  ⟨⟨38803777285906, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38803777285906 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 4112169 (mod 8388608): B = 38807297355538 (mod 79164837199872), clock 43, endpoint 46149811760 + 94143178827 z. -/
def route812 : Chain :=
  ⟨⟨38807297355538, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38807297355538 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 4112298 (mod 8388608): B = 38808514752274 (mod 79164837199872), clock 43, endpoint 15383753165 + 31381059609 z. -/
def route813 : Chain :=
  ⟨⟨38808514752274, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38808514752274 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 4112521 (mod 8388608): B = 38810619244306 (mod 79164837199872), clock 43, endpoint 138461286494 + 282429536481 z. -/
def route814 : Chain :=
  ⟨⟨38810619244306, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38810619244306 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 4112650 (mod 8388608): B = 38811836641042 (mod 79164837199872), clock 43, endpoint 5128356656 + 10460353203 z. -/
def route815 : Chain :=
  ⟨⟨38811836641042, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38811836641042 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 4112658 (mod 8388608): B = 38811912138514 (mod 79164837199872), clock 43, endpoint 46155299681 + 94143178827 z. -/
def route816 : Chain :=
  ⟨⟨38811912138514, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38811912138514 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 4112823 (mod 8388608): B = 38813469273874 (mod 79164837199872), clock 43, endpoint 15385717145 + 31381059609 z. -/
def route817 : Chain :=
  ⟨⟨38813469273874, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38813469273874 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 4112828 (mod 8388608): B = 38813516459794 (mod 79164837199872), clock 43, endpoint 415414867916 + 847288609443 z. -/
def route818 : Chain :=
  ⟨⟨38813516459794, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38813516459794 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 4113636 (mod 8388608): B = 38821141704466 (mod 79164837199872), clock 43, endpoint 415496479691 + 847288609443 z. -/
def route819 : Chain :=
  ⟨⟨38821141704466, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38821141704466 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 4113842 (mod 8388608): B = 38823085764370 (mod 79164837199872), clock 43, endpoint 46168587407 + 94143178827 z. -/
def route820 : Chain :=
  ⟨⟨38823085764370, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38823085764370 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 4114607 (mod 8388608): B = 38830305210130 (mod 79164837199872), clock 43, endpoint 5130796979 + 10460353203 z. -/
def route821 : Chain :=
  ⟨⟨38830305210130, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38830305210130 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 4114899 (mod 8388608): B = 38833060867858 (mod 79164837199872), clock 43, endpoint 1246872145781 + 2541865828329 z. -/
def route822 : Chain :=
  ⟨⟨38833060867858, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38833060867858 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 4115058 (mod 8388608): B = 38834561380114 (mod 79164837199872), clock 43, endpoint 415640108342 + 847288609443 z. -/
def route823 : Chain :=
  ⟨⟨38834561380114, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38834561380114 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 4115513 (mod 8388608): B = 38838855298834 (mod 79164837199872), clock 43, endpoint 46187340608 + 94143178827 z. -/
def route824 : Chain :=
  ⟨⟨38838855298834, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38838855298834 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 4115840 (mod 8388608): B = 38841941258002 (mod 79164837199872), clock 43, endpoint 138573031331 + 282429536481 z. -/
def route825 : Chain :=
  ⟨⟨38841941258002, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38841941258002 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 4116068 (mod 8388608): B = 38844092935954 (mod 79164837199872), clock 43, endpoint 46193569229 + 94143178827 z. -/
def route826 : Chain :=
  ⟨⟨38844092935954, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38844092935954 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 4116432 (mod 8388608): B = 38847528070930 (mod 79164837199872), clock 43, endpoint 138592962920 + 282429536481 z. -/
def route827 : Chain :=
  ⟨⟨38847528070930, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38847528070930 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 4116671 (mod 8388608): B = 38849783557906 (mod 79164837199872), clock 43, endpoint 46200336545 + 94143178827 z. -/
def route828 : Chain :=
  ⟨⟨38849783557906, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38849783557906 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 4116924 (mod 8388608): B = 38852171165458 (mod 79164837199872), clock 43, endpoint 415828583057 + 847288609443 z. -/
def route829 : Chain :=
  ⟨⟨38852171165458, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38852171165458 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 4116971 (mod 8388608): B = 38852614713106 (mod 79164837199872), clock 43, endpoint 415833330278 + 847288609443 z. -/
def route830 : Chain :=
  ⟨⟨38852614713106, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38852614713106 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 4116975 (mod 8388608): B = 38852652461842 (mod 79164837199872), clock 43, endpoint 5133749807 + 10460353203 z. -/
def route831 : Chain :=
  ⟨⟨38852652461842, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38852652461842 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 4116996 (mod 8388608): B = 38852850642706 (mod 79164837199872), clock 43, endpoint 15401327978 + 31381059609 z. -/
def route832 : Chain :=
  ⟨⟨38852850642706, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38852850642706 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 4117110 (mod 8388608): B = 38853926481682 (mod 79164837199872), clock 43, endpoint 415847369927 + 847288609443 z. -/
def route833 : Chain :=
  ⟨⟨38853926481682, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38853926481682 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 4117655 (mod 8388608): B = 38859069746962 (mod 79164837199872), clock 43, endpoint 415902417473 + 847288609443 z. -/
def route834 : Chain :=
  ⟨⟨38859069746962, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38859069746962 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 4117693 (mod 8388608): B = 38859428359954 (mod 79164837199872), clock 43, endpoint 15403935395 + 31381059609 z. -/
def route835 : Chain :=
  ⟨⟨38859428359954, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38859428359954 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 4117998 (mod 8388608): B = 38862306701074 (mod 79164837199872), clock 43, endpoint 138645687359 + 282429536481 z. -/
def route836 : Chain :=
  ⟨⟨38862306701074, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38862306701074 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 4118145 (mod 8388608): B = 38863693967122 (mod 79164837199872), clock 43, endpoint 15405626288 + 31381059609 z. -/
def route837 : Chain :=
  ⟨⟨38863693967122, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38863693967122 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 4119375 (mod 8388608): B = 38875301703442 (mod 79164837199872), clock 43, endpoint 46230682835 + 94143178827 z. -/
def route838 : Chain :=
  ⟨⟨38875301703442, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38875301703442 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 4119750 (mod 8388608): B = 38878840647442 (mod 79164837199872), clock 43, endpoint 138704674088 + 282429536481 z. -/
def route839 : Chain :=
  ⟨⟨38878840647442, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38878840647442 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 4120359 (mod 8388608): B = 38884587892498 (mod 79164837199872), clock 43, endpoint 416175534110 + 847288609443 z. -/
def route840 : Chain :=
  ⟨⟨38884587892498, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38884587892498 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 4120626 (mod 8388608): B = 38887107620626 (mod 79164837199872), clock 43, endpoint 416202502358 + 847288609443 z. -/
def route841 : Chain :=
  ⟨⟨38887107620626, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38887107620626 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 4120911 (mod 8388608): B = 38889797218066 (mod 79164837199872), clock 43, endpoint 46247920967 + 94143178827 z. -/
def route842 : Chain :=
  ⟨⟨38889797218066, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38889797218066 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 4120972 (mod 8388608): B = 38890372886290 (mod 79164837199872), clock 43, endpoint 138745816658 + 282429536481 z. -/
def route843 : Chain :=
  ⟨⟨38890372886290, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38890372886290 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 4121618 (mod 8388608): B = 38896469307154 (mod 79164837199872), clock 43, endpoint 1248908096981 + 2541865828329 z. -/
def route844 : Chain :=
  ⟨⟨38896469307154, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38896469307154 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 4122079 (mod 8388608): B = 38900819848978 (mod 79164837199872), clock 43, endpoint 15420343043 + 31381059609 z. -/
def route845 : Chain :=
  ⟨⟨38900819848978, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38900819848978 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 4122141 (mod 8388608): B = 38901404954386 (mod 79164837199872), clock 43, endpoint 138785174813 + 282429536481 z. -/
def route846 : Chain :=
  ⟨⟨38901404954386, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38901404954386 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 4122752 (mod 8388608): B = 38907171073810 (mod 79164837199872), clock 43, endpoint 46268582033 + 94143178827 z. -/
def route847 : Chain :=
  ⟨⟨38907171073810, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38907171073810 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 4122977 (mod 8388608): B = 38909294440210 (mod 79164837199872), clock 43, endpoint 138813321449 + 282429536481 z. -/
def route848 : Chain :=
  ⟨⟨38909294440210, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38909294440210 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 4123039 (mod 8388608): B = 38909879545618 (mod 79164837199872), clock 43, endpoint 15423934322 + 31381059609 z. -/
def route849 : Chain :=
  ⟨⟨38909879545618, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38909879545618 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 4123158 (mod 8388608): B = 38911002570514 (mod 79164837199872), clock 43, endpoint 15424379489 + 31381059609 z. -/
def route850 : Chain :=
  ⟨⟨38911002570514, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38911002570514 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 4123263 (mod 8388608): B = 38911993474834 (mod 79164837199872), clock 43, endpoint 15424772285 + 31381059609 z. -/
def route851 : Chain :=
  ⟨⟨38911993474834, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38911993474834 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 4123344 (mod 8388608): B = 38912757886738 (mod 79164837199872), clock 43, endpoint 46275225896 + 94143178827 z. -/
def route852 : Chain :=
  ⟨⟨38912757886738, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38912757886738 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 4123441 (mod 8388608): B = 38913673293586 (mod 79164837199872), clock 43, endpoint 15425438168 + 31381059609 z. -/
def route853 : Chain :=
  ⟨⟨38913673293586, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38913673293586 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 4123603 (mod 8388608): B = 38915202117394 (mod 79164837199872), clock 43, endpoint 138834397757 + 282429536481 z. -/
def route854 : Chain :=
  ⟨⟨38915202117394, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38915202117394 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 4123855 (mod 8388608): B = 38917580287762 (mod 79164837199872), clock 43, endpoint 15426986906 + 31381059609 z. -/
def route855 : Chain :=
  ⟨⟨38917580287762, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38917580287762 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 4124136 (mod 8388608): B = 38920232136466 (mod 79164837199872), clock 43, endpoint 138852342920 + 282429536481 z. -/
def route856 : Chain :=
  ⟨⟨38920232136466, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38920232136466 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 4124160 (mod 8388608): B = 38920458628882 (mod 79164837199872), clock 43, endpoint 138853150958 + 282429536481 z. -/
def route857 : Chain :=
  ⟨⟨38920458628882, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38920458628882 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 4124167 (mod 8388608): B = 38920524689170 (mod 79164837199872), clock 43, endpoint 15428154071 + 31381059609 z. -/
def route858 : Chain :=
  ⟨⟨38920524689170, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38920524689170 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 4124249 (mod 8388608): B = 38921298538258 (mod 79164837199872), clock 43, endpoint 46285382477 + 94143178827 z. -/
def route859 : Chain :=
  ⟨⟨38921298538258, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38921298538258 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 4124342 (mod 8388608): B = 38922176196370 (mod 79164837199872), clock 43, endpoint 15428808731 + 31381059609 z. -/
def route860 : Chain :=
  ⟨⟨38922176196370, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38922176196370 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 4124984 (mod 8388608): B = 38928234868498 (mod 79164837199872), clock 43, endpoint 138880893575 + 282429536481 z. -/
def route861 : Chain :=
  ⟨⟨38928234868498, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38928234868498 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 4125163 (mod 8388608): B = 38929924124434 (mod 79164837199872), clock 43, endpoint 416660760560 + 847288609443 z. -/
def route862 : Chain :=
  ⟨⟨38929924124434, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38929924124434 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 4125514 (mod 8388608): B = 38933236576018 (mod 79164837199872), clock 43, endpoint 46299579245 + 94143178827 z. -/
def route863 : Chain :=
  ⟨⟨38933236576018, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38933236576018 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 4125921 (mod 8388608): B = 38937077509906 (mod 79164837199872), clock 43, endpoint 46304146901 + 94143178827 z. -/
def route864 : Chain :=
  ⟨⟨38937077509906, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38937077509906 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 4126026 (mod 8388608): B = 38938068414226 (mod 79164837199872), clock 43, endpoint 46305325289 + 94143178827 z. -/
def route865 : Chain :=
  ⟨⟨38938068414226, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38938068414226 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 4126153 (mod 8388608): B = 38939266936594 (mod 79164837199872), clock 43, endpoint 15435583526 + 31381059609 z. -/
def route866 : Chain :=
  ⟨⟨38939266936594, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38939266936594 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 4126164 (mod 8388608): B = 38939370745618 (mod 79164837199872), clock 43, endpoint 416761866236 + 847288609443 z. -/
def route867 : Chain :=
  ⟨⟨38939370745618, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38939370745618 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 4126190 (mod 8388608): B = 38939616112402 (mod 79164837199872), clock 43, endpoint 138921497453 + 282429536481 z. -/
def route868 : Chain :=
  ⟨⟨38939616112402, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38939616112402 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 4126203 (mod 8388608): B = 38939738795794 (mod 79164837199872), clock 43, endpoint 416765805419 + 847288609443 z. -/
def route869 : Chain :=
  ⟨⟨38939738795794, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38939738795794 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 4126249 (mod 8388608): B = 38940172906258 (mod 79164837199872), clock 43, endpoint 1250311354913 + 2541865828329 z. -/
def route870 : Chain :=
  ⟨⟨38940172906258, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38940172906258 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 4126257 (mod 8388608): B = 38940248403730 (mod 79164837199872), clock 43, endpoint 5145324194 + 10460353203 z. -/
def route871 : Chain :=
  ⟨⟨38940248403730, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38940248403730 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 4126849 (mod 8388608): B = 38945835216658 (mod 79164837199872), clock 43, endpoint 5146062401 + 10460353203 z. -/
def route872 : Chain :=
  ⟨⟨38945835216658, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38945835216658 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 4126898 (mod 8388608): B = 38946297638674 (mod 79164837199872), clock 43, endpoint 46315111520 + 94143178827 z. -/
def route873 : Chain :=
  ⟨⟨38946297638674, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38946297638674 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 4126945 (mod 8388608): B = 38946741186322 (mod 79164837199872), clock 43, endpoint 138946916963 + 282429536481 z. -/
def route874 : Chain :=
  ⟨⟨38946741186322, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38946741186322 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 4126962 (mod 8388608): B = 38946901618450 (mod 79164837199872), clock 43, endpoint 416842467968 + 847288609443 z. -/
def route875 : Chain :=
  ⟨⟨38946901618450, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38946901618450 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 4127022 (mod 8388608): B = 38947467849490 (mod 79164837199872), clock 43, endpoint 15438834380 + 31381059609 z. -/
def route876 : Chain :=
  ⟨⟨38947467849490, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38947467849490 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 4127279 (mod 8388608): B = 38949893205778 (mod 79164837199872), clock 43, endpoint 46319387384 + 94143178827 z. -/
def route877 : Chain :=
  ⟨⟨38949893205778, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38949893205778 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 4127467 (mod 8388608): B = 38951667396370 (mod 79164837199872), clock 43, endpoint 138964491776 + 282429536481 z. -/
def route878 : Chain :=
  ⟨⟨38951667396370, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38951667396370 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 4127491 (mod 8388608): B = 38951893888786 (mod 79164837199872), clock 43, endpoint 416895899438 + 847288609443 z. -/
def route879 : Chain :=
  ⟨⟨38951893888786, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38951893888786 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 4127574 (mod 8388608): B = 38952677175058 (mod 79164837199872), clock 43, endpoint 1250712848477 + 2541865828329 z. -/
def route880 : Chain :=
  ⟨⟨38952677175058, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38952677175058 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 4127593 (mod 8388608): B = 38952856481554 (mod 79164837199872), clock 43, endpoint 5146990148 + 10460353203 z. -/
def route881 : Chain :=
  ⟨⟨38952856481554, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38952856481554 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 4127791 (mod 8388608): B = 38954725043986 (mod 79164837199872), clock 43, endpoint 1715745683 + 3486784401 z. -/
def route882 : Chain :=
  ⟨⟨38954725043986, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38954725043986 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 4127938 (mod 8388608): B = 38956112310034 (mod 79164837199872), clock 43, endpoint 15442261058 + 31381059609 z. -/
def route883 : Chain :=
  ⟨⟨38956112310034, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38956112310034 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 4128516 (mod 8388608): B = 38961567002386 (mod 79164837199872), clock 43, endpoint 416999429228 + 847288609443 z. -/
def route884 : Chain :=
  ⟨⟨38961567002386, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38961567002386 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 4128797 (mod 8388608): B = 38964218851090 (mod 79164837199872), clock 43, endpoint 5148491501 + 10460353203 z. -/
def route885 : Chain :=
  ⟨⟨38964218851090, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38964218851090 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 4128899 (mod 8388608): B = 38965181443858 (mod 79164837199872), clock 43, endpoint 417038114018 + 847288609443 z. -/
def route886 : Chain :=
  ⟨⟨38965181443858, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38965181443858 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 4128914 (mod 8388608): B = 38965323001618 (mod 79164837199872), clock 43, endpoint 46337736566 + 94143178827 z. -/
def route887 : Chain :=
  ⟨⟨38965323001618, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38965323001618 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 4129314 (mod 8388608): B = 38969097875218 (mod 79164837199872), clock 43, endpoint 139026676988 + 282429536481 z. -/
def route888 : Chain :=
  ⟨⟨38969097875218, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38969097875218 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 4129923 (mod 8388608): B = 38974845120274 (mod 79164837199872), clock 43, endpoint 46349060312 + 94143178827 z. -/
def route889 : Chain :=
  ⟨⟨38974845120274, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38974845120274 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 4129990 (mod 8388608): B = 38975477411602 (mod 79164837199872), clock 43, endpoint 417148310117 + 847288609443 z. -/
def route890 : Chain :=
  ⟨⟨38975477411602, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38975477411602 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 4130173 (mod 8388608): B = 38977204416274 (mod 79164837199872), clock 43, endpoint 46351865999 + 94143178827 z. -/
def route891 : Chain :=
  ⟨⟨38977204416274, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38977204416274 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 4130345 (mod 8388608): B = 38978827611922 (mod 79164837199872), clock 43, endpoint 46353796310 + 94143178827 z. -/
def route892 : Chain :=
  ⟨⟨38978827611922, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38978827611922 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 4130689 (mod 8388608): B = 38982074003218 (mod 79164837199872), clock 43, endpoint 417218912390 + 847288609443 z. -/
def route893 : Chain :=
  ⟨⟨38982074003218, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38982074003218 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 4131214 (mod 8388608): B = 38987028524818 (mod 79164837199872), clock 43, endpoint 46363548872 + 94143178827 z. -/
def route894 : Chain :=
  ⟨⟨38987028524818, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38987028524818 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 4131342 (mod 8388608): B = 38988236484370 (mod 79164837199872), clock 43, endpoint 139094956145 + 282429536481 z. -/
def route895 : Chain :=
  ⟨⟨38988236484370, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38988236484370 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 4131438 (mod 8388608): B = 38989142454034 (mod 79164837199872), clock 43, endpoint 1251883694648 + 2541865828329 z. -/
def route896 : Chain :=
  ⟨⟨38989142454034, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38989142454034 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 4131504 (mod 8388608): B = 38989765308178 (mod 79164837199872), clock 43, endpoint 1251903693575 + 2541865828329 z. -/
def route897 : Chain :=
  ⟨⟨38989765308178, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38989765308178 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 4131723 (mod 8388608): B = 38991832051474 (mod 79164837199872), clock 43, endpoint 15456420416 + 31381059609 z. -/
def route898 : Chain :=
  ⟨⟨38991832051474, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38991832051474 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 4131870 (mod 8388608): B = 38993219317522 (mod 79164837199872), clock 43, endpoint 417338198903 + 847288609443 z. -/
def route899 : Chain :=
  ⟨⟨38993219317522, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38993219317522 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 4132105 (mod 8388608): B = 38995437055762 (mod 79164837199872), clock 43, endpoint 15457849445 + 31381059609 z. -/
def route900 : Chain :=
  ⟨⟨38995437055762, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38995437055762 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 4132206 (mod 8388608): B = 38996390211346 (mod 79164837199872), clock 43, endpoint 417372136472 + 847288609443 z. -/
def route901 : Chain :=
  ⟨⟨38996390211346, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38996390211346 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 4132306 (mod 8388608): B = 38997333929746 (mod 79164837199872), clock 43, endpoint 139127412314 + 282429536481 z. -/
def route902 : Chain :=
  ⟨⟨38997333929746, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38997333929746 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 4132603 (mod 8388608): B = 39000136773394 (mod 79164837199872), clock 43, endpoint 46379137259 + 94143178827 z. -/
def route903 : Chain :=
  ⟨⟨39000136773394, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39000136773394 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 4132673 (mod 8388608): B = 39000797376274 (mod 79164837199872), clock 43, endpoint 46379922851 + 94143178827 z. -/
def route904 : Chain :=
  ⟨⟨39000797376274, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39000797376274 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 4132778 (mod 8388608): B = 39001788280594 (mod 79164837199872), clock 43, endpoint 46381101239 + 94143178827 z. -/
def route905 : Chain :=
  ⟨⟨39001788280594, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39001788280594 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 4132882 (mod 8388608): B = 39002769747730 (mod 79164837199872), clock 43, endpoint 46382268404 + 94143178827 z. -/
def route906 : Chain :=
  ⟨⟨39002769747730, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39002769747730 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 4132898 (mod 8388608): B = 39002920742674 (mod 79164837199872), clock 43, endpoint 139147343903 + 282429536481 z. -/
def route907 : Chain :=
  ⟨⟨39002920742674, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39002920742674 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 4132914 (mod 8388608): B = 39003071737618 (mod 79164837199872), clock 43, endpoint 3756992830031 + 7625597484987 z. -/
def route908 : Chain :=
  ⟨⟨39003071737618, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39003071737618 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 4133918 (mod 8388608): B = 39012546670354 (mod 79164837199872), clock 43, endpoint 139181685491 + 282429536481 z. -/
def route909 : Chain :=
  ⟨⟨39012546670354, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39012546670354 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 4134081 (mod 8388608): B = 39014084931346 (mod 79164837199872), clock 43, endpoint 139187173412 + 282429536481 z. -/
def route910 : Chain :=
  ⟨⟨39014084931346, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39014084931346 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 4134125 (mod 8388608): B = 39014500167442 (mod 79164837199872), clock 43, endpoint 5155135364 + 10460353203 z. -/
def route911 : Chain :=
  ⟨⟨39014500167442, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39014500167442 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 4134594 (mod 8388608): B = 39018926206738 (mod 79164837199872), clock 43, endpoint 46401481739 + 94143178827 z. -/
def route912 : Chain :=
  ⟨⟨39018926206738, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39018926206738 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 4134674 (mod 8388608): B = 39019681181458 (mod 79164837199872), clock 43, endpoint 139207138670 + 282429536481 z. -/
def route913 : Chain :=
  ⟨⟨39019681181458, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39019681181458 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 4134728 (mod 8388608): B = 39020190789394 (mod 79164837199872), clock 43, endpoint 46402985585 + 94143178827 z. -/
def route914 : Chain :=
  ⟨⟨39020190789394, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39020190789394 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 4134785 (mod 8388608): B = 39020728708882 (mod 79164837199872), clock 43, endpoint 15467875094 + 31381059609 z. -/
def route915 : Chain :=
  ⟨⟨39020728708882, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39020728708882 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 4134895 (mod 8388608): B = 39021766799122 (mod 79164837199872), clock 43, endpoint 1718698511 + 3486784401 z. -/
def route916 : Chain :=
  ⟨⟨39021766799122, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39021766799122 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 4135033 (mod 8388608): B = 39023069130514 (mod 79164837199872), clock 43, endpoint 15468802841 + 31381059609 z. -/
def route917 : Chain :=
  ⟨⟨39023069130514, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39023069130514 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 4135040 (mod 8388608): B = 39023135190802 (mod 79164837199872), clock 43, endpoint 46406487080 + 94143178827 z. -/
def route918 : Chain :=
  ⟨⟨39023135190802, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39023135190802 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 4135186 (mod 8388608): B = 39024513019666 (mod 79164837199872), clock 43, endpoint 46408125602 + 94143178827 z. -/
def route919 : Chain :=
  ⟨⟨39024513019666, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39024513019666 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 4135241 (mod 8388608): B = 39025032064786 (mod 79164837199872), clock 43, endpoint 139226228552 + 282429536481 z. -/
def route920 : Chain :=
  ⟨⟨39025032064786, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39025032064786 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 4135386 (mod 8388608): B = 39026400456466 (mod 79164837199872), clock 43, endpoint 417693331334 + 847288609443 z. -/
def route921 : Chain :=
  ⟨⟨39026400456466, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39026400456466 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 4135807 (mod 8388608): B = 39030373510930 (mod 79164837199872), clock 43, endpoint 46415094923 + 94143178827 z. -/
def route922 : Chain :=
  ⟨⟨39030373510930, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39030373510930 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 4136146 (mod 8388608): B = 39033572716306 (mod 79164837199872), clock 43, endpoint 139256698295 + 282429536481 z. -/
def route923 : Chain :=
  ⟨⟨39033572716306, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39033572716306 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 4136526 (mod 8388608): B = 39037158846226 (mod 79164837199872), clock 43, endpoint 15474388025 + 31381059609 z. -/
def route924 : Chain :=
  ⟨⟨39037158846226, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39037158846226 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 4136832 (mod 8388608): B = 39040046624530 (mod 79164837199872), clock 43, endpoint 139279794698 + 282429536481 z. -/
def route925 : Chain :=
  ⟨⟨39040046624530, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39040046624530 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 4136905 (mod 8388608): B = 39040735538962 (mod 79164837199872), clock 43, endpoint 139282252481 + 282429536481 z. -/
def route926 : Chain :=
  ⟨⟨39040735538962, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39040735538962 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 4136943 (mod 8388608): B = 39041094151954 (mod 79164837199872), clock 43, endpoint 139283531876 + 282429536481 z. -/
def route927 : Chain :=
  ⟨⟨39041094151954, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39041094151954 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 4137086 (mod 8388608): B = 39042443669266 (mod 79164837199872), clock 43, endpoint 139288346426 + 282429536481 z. -/
def route928 : Chain :=
  ⟨⟨39042443669266, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39042443669266 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 4137121 (mod 8388608): B = 39042773970706 (mod 79164837199872), clock 43, endpoint 139289524814 + 282429536481 z. -/
def route929 : Chain :=
  ⟨⟨39042773970706, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39042773970706 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 4137424 (mod 8388608): B = 39045633437458 (mod 79164837199872), clock 43, endpoint 139299726287 + 282429536481 z. -/
def route930 : Chain :=
  ⟨⟨39045633437458, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39045633437458 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 4137639 (mod 8388608): B = 39047662432018 (mod 79164837199872), clock 43, endpoint 5159517221 + 10460353203 z. -/
def route931 : Chain :=
  ⟨⟨39047662432018, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39047662432018 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 4138585 (mod 8388608): B = 39056590008082 (mod 79164837199872), clock 43, endpoint 15482090567 + 31381059609 z. -/
def route932 : Chain :=
  ⟨⟨39056590008082, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39056590008082 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 4138939 (mod 8388608): B = 39059930771218 (mod 79164837199872), clock 43, endpoint 46450244549 + 94143178827 z. -/
def route933 : Chain :=
  ⟨⟨39059930771218, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39059930771218 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 4139059 (mod 8388608): B = 39061063233298 (mod 79164837199872), clock 43, endpoint 139354773833 + 282429536481 z. -/
def route934 : Chain :=
  ⟨⟨39061063233298, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39061063233298 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 4139217 (mod 8388608): B = 39062554308370 (mod 79164837199872), clock 43, endpoint 46453364471 + 94143178827 z. -/
def route935 : Chain :=
  ⟨⟨39062554308370, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39062554308370 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 4139357 (mod 8388608): B = 39063875514130 (mod 79164837199872), clock 43, endpoint 46454935655 + 94143178827 z. -/
def route936 : Chain :=
  ⟨⟨39063875514130, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39063875514130 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 4139392 (mod 8388608): B = 39064205815570 (mod 79164837199872), clock 43, endpoint 46455328451 + 94143178827 z. -/
def route937 : Chain :=
  ⟨⟨39064205815570, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39064205815570 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 4139547 (mod 8388608): B = 39065668579090 (mod 79164837199872), clock 43, endpoint 139371203927 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨39065668579090, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39065668579090 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 4140007 (mod 8388608): B = 39070009683730 (mod 79164837199872), clock 43, endpoint 5162470049 + 10460353203 z. -/
def route939 : Chain :=
  ⟨⟨39070009683730, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39070009683730 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 4140179 (mod 8388608): B = 39071632879378 (mod 79164837199872), clock 43, endpoint 418177446731 + 847288609443 z. -/
def route940 : Chain :=
  ⟨⟨39071632879378, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39071632879378 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 4140526 (mod 8388608): B = 39074907582226 (mod 79164837199872), clock 43, endpoint 418212495353 + 847288609443 z. -/
def route941 : Chain :=
  ⟨⟨39074907582226, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39074907582226 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 4140538 (mod 8388608): B = 39075020828434 (mod 79164837199872), clock 43, endpoint 1721044064 + 3486784401 z. -/
def route942 : Chain :=
  ⟨⟨39075020828434, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39075020828434 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 4140855 (mod 8388608): B = 39078012415762 (mod 79164837199872), clock 43, endpoint 46471747322 + 94143178827 z. -/
def route943 : Chain :=
  ⟨⟨39078012415762, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39078012415762 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 4140892 (mod 8388608): B = 39078361591570 (mod 79164837199872), clock 43, endpoint 139416487688 + 282429536481 z. -/
def route944 : Chain :=
  ⟨⟨39078361591570, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39078361591570 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 4141078 (mod 8388608): B = 39080116907794 (mod 79164837199872), clock 43, endpoint 139422749978 + 282429536481 z. -/
def route945 : Chain :=
  ⟨⟨39080116907794, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39080116907794 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 4141511 (mod 8388608): B = 39084203208466 (mod 79164837199872), clock 43, endpoint 139437328319 + 282429536481 z. -/
def route946 : Chain :=
  ⟨⟨39084203208466, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39084203208466 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 4141729 (mod 8388608): B = 39086260514578 (mod 79164837199872), clock 43, endpoint 418334003975 + 847288609443 z. -/
def route947 : Chain :=
  ⟨⟨39086260514578, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39086260514578 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 4142166 (mod 8388608): B = 39090384563986 (mod 79164837199872), clock 43, endpoint 418378143017 + 847288609443 z. -/
def route948 : Chain :=
  ⟨⟨39090384563986, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39090384563986 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 4142177 (mod 8388608): B = 39090488373010 (mod 79164837199872), clock 43, endpoint 46486583786 + 94143178827 z. -/
def route949 : Chain :=
  ⟨⟨39090488373010, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39090488373010 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 4142618 (mod 8388608): B = 39094650171154 (mod 79164837199872), clock 43, endpoint 15497177672 + 31381059609 z. -/
def route950 : Chain :=
  ⟨⟨39094650171154, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39094650171154 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 4142723 (mod 8388608): B = 39095641075474 (mod 79164837199872), clock 43, endpoint 418434402620 + 847288609443 z. -/
def route951 : Chain :=
  ⟨⟨39095641075474, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39095641075474 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 4143118 (mod 8388608): B = 39099368763154 (mod 79164837199872), clock 43, endpoint 46497144386 + 94143178827 z. -/
def route952 : Chain :=
  ⟨⟨39099368763154, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39099368763154 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 4143515 (mod 8388608): B = 39103115325202 (mod 79164837199872), clock 43, endpoint 139504799441 + 282429536481 z. -/
def route953 : Chain :=
  ⟨⟨39103115325202, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39103115325202 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 4143737 (mod 8388608): B = 39105210380050 (mod 79164837199872), clock 43, endpoint 1722373751 + 3486784401 z. -/
def route954 : Chain :=
  ⟨⟨39105210380050, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39105210380050 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 4143874 (mod 8388608): B = 39106503274258 (mod 79164837199872), clock 43, endpoint 5167292087 + 10460353203 z. -/
def route955 : Chain :=
  ⟨⟨39106503274258, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39106503274258 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 4143979 (mod 8388608): B = 39107494178578 (mod 79164837199872), clock 43, endpoint 139520421497 + 282429536481 z. -/
def route956 : Chain :=
  ⟨⟨39107494178578, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39107494178578 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 4144315 (mod 8388608): B = 39110665072402 (mod 79164837199872), clock 43, endpoint 1255785606182 + 2541865828329 z. -/
def route957 : Chain :=
  ⟨⟨39110665072402, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39110665072402 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 4144547 (mod 8388608): B = 39112854499090 (mod 79164837199872), clock 43, endpoint 139539545048 + 282429536481 z. -/
def route958 : Chain :=
  ⟨⟨39112854499090, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39112854499090 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 4144594 (mod 8388608): B = 39113298046738 (mod 79164837199872), clock 43, endpoint 139541127455 + 282429536481 z. -/
def route959 : Chain :=
  ⟨⟨39113298046738, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39113298046738 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 4144743 (mod 8388608): B = 39114704187154 (mod 79164837199872), clock 43, endpoint 5168375705 + 10460353203 z. -/
def route960 : Chain :=
  ⟨⟨39114704187154, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39114704187154 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 4144822 (mod 8388608): B = 39115449724690 (mod 79164837199872), clock 43, endpoint 46516267937 + 94143178827 z. -/
def route961 : Chain :=
  ⟨⟨39115449724690, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39115449724690 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 4145028 (mod 8388608): B = 39117393784594 (mod 79164837199872), clock 43, endpoint 3768004965521 + 7625597484987 z. -/
def route962 : Chain :=
  ⟨⟨39117393784594, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39117393784594 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 4145186 (mod 8388608): B = 39118884859666 (mod 79164837199872), clock 43, endpoint 139561059044 + 282429536481 z. -/
def route963 : Chain :=
  ⟨⟨39118884859666, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39118884859666 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 4145238 (mod 8388608): B = 39119375593234 (mod 79164837199872), clock 43, endpoint 418688429375 + 847288609443 z. -/
def route964 : Chain :=
  ⟨⟨39119375593234, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39119375593234 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 4145298 (mod 8388608): B = 39119941824274 (mod 79164837199872), clock 43, endpoint 15507203321 + 31381059609 z. -/
def route965 : Chain :=
  ⟨⟨39119941824274, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39119941824274 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 4145300 (mod 8388608): B = 39119960698642 (mod 79164837199872), clock 43, endpoint 418694691662 + 847288609443 z. -/
def route966 : Chain :=
  ⟨⟨39119960698642, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39119960698642 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 4145603 (mod 8388608): B = 39122820165394 (mod 79164837199872), clock 43, endpoint 139575098693 + 282429536481 z. -/
def route967 : Chain :=
  ⟨⟨39122820165394, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39122820165394 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 4145833 (mod 8388608): B = 39124990717714 (mod 79164837199872), clock 43, endpoint 46527614129 + 94143178827 z. -/
def route968 : Chain :=
  ⟨⟨39124990717714, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39124990717714 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 4146075 (mod 8388608): B = 39127274516242 (mod 79164837199872), clock 43, endpoint 46530330032 + 94143178827 z. -/
def route969 : Chain :=
  ⟨⟨39127274516242, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39127274516242 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 4146115 (mod 8388608): B = 39127652003602 (mod 79164837199872), clock 43, endpoint 418777010471 + 847288609443 z. -/
def route970 : Chain :=
  ⟨⟨39127652003602, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39127652003602 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 4146145 (mod 8388608): B = 39127935119122 (mod 79164837199872), clock 43, endpoint 46531115624 + 94143178827 z. -/
def route971 : Chain :=
  ⟨⟨39127935119122, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39127935119122 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 4146667 (mod 8388608): B = 39132861329170 (mod 79164837199872), clock 43, endpoint 46536973895 + 94143178827 z. -/
def route972 : Chain :=
  ⟨⟨39132861329170, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39132861329170 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 4146762 (mod 8388608): B = 39133757861650 (mod 79164837199872), clock 43, endpoint 15512680019 + 31381059609 z. -/
def route973 : Chain :=
  ⟨⟨39133757861650, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39133757861650 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 4146834 (mod 8388608): B = 39134437338898 (mod 79164837199872), clock 43, endpoint 139616544278 + 282429536481 z. -/
def route974 : Chain :=
  ⟨⟨39134437338898, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39134437338898 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 4147030 (mod 8388608): B = 39136287026962 (mod 79164837199872), clock 43, endpoint 1256608289243 + 2541865828329 z. -/
def route975 : Chain :=
  ⟨⟨39136287026962, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39136287026962 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 4147170 (mod 8388608): B = 39137608232722 (mod 79164837199872), clock 43, endpoint 1256650711211 + 2541865828329 z. -/
def route976 : Chain :=
  ⟨⟨39137608232722, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39137608232722 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 4147437 (mod 8388608): B = 39140127960850 (mod 79164837199872), clock 43, endpoint 46545615407 + 94143178827 z. -/
def route977 : Chain :=
  ⟨⟨39140127960850, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39140127960850 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 4147991 (mod 8388608): B = 39145356160786 (mod 79164837199872), clock 43, endpoint 46551832805 + 94143178827 z. -/
def route978 : Chain :=
  ⟨⟨39145356160786, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39145356160786 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 4148029 (mod 8388608): B = 39145714773778 (mod 79164837199872), clock 43, endpoint 46552259270 + 94143178827 z. -/
def route979 : Chain :=
  ⟨⟨39145714773778, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39145714773778 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 4148273 (mod 8388608): B = 39148017446674 (mod 79164837199872), clock 43, endpoint 139664992853 + 282429536481 z. -/
def route980 : Chain :=
  ⟨⟨39148017446674, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39148017446674 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 4148284 (mod 8388608): B = 39148121255698 (mod 79164837199872), clock 43, endpoint 139665363203 + 282429536481 z. -/
def route981 : Chain :=
  ⟨⟨39148121255698, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39148121255698 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 4148352 (mod 8388608): B = 39148762984210 (mod 79164837199872), clock 43, endpoint 419002957925 + 847288609443 z. -/
def route982 : Chain :=
  ⟨⟨39148762984210, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39148762984210 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 4148669 (mod 8388608): B = 39151754571538 (mod 79164837199872), clock 43, endpoint 139678325471 + 282429536481 z. -/
def route983 : Chain :=
  ⟨⟨39151754571538, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39151754571538 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 4148815 (mod 8388608): B = 39153132400402 (mod 79164837199872), clock 43, endpoint 15520360115 + 31381059609 z. -/
def route984 : Chain :=
  ⟨⟨39153132400402, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39153132400402 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 4148954 (mod 8388608): B = 39154444168978 (mod 79164837199872), clock 43, endpoint 5173626701 + 10460353203 z. -/
def route985 : Chain :=
  ⟨⟨39154444168978, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39154444168978 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 4149103 (mod 8388608): B = 39155850309394 (mod 79164837199872), clock 43, endpoint 1724604167 + 3486784401 z. -/
def route986 : Chain :=
  ⟨⟨39155850309394, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39155850309394 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 4149175 (mod 8388608): B = 39156529786642 (mod 79164837199872), clock 43, endpoint 46565120531 + 94143178827 z. -/
def route987 : Chain :=
  ⟨⟨39156529786642, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39156529786642 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 4149270 (mod 8388608): B = 39157426319122 (mod 79164837199872), clock 43, endpoint 139698560072 + 282429536481 z. -/
def route988 : Chain :=
  ⟨⟨39157426319122, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39157426319122 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 4149364 (mod 8388608): B = 39158313414418 (mod 79164837199872), clock 43, endpoint 419105174654 + 847288609443 z. -/
def route989 : Chain :=
  ⟨⟨39158313414418, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39158313414418 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 4149418 (mod 8388608): B = 39158823022354 (mod 79164837199872), clock 43, endpoint 46567847657 + 94143178827 z. -/
def route990 : Chain :=
  ⟨⟨39158823022354, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39158823022354 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 4149640 (mod 8388608): B = 39160918077202 (mod 79164837199872), clock 43, endpoint 419133051944 + 847288609443 z. -/
def route991 : Chain :=
  ⟨⟨39160918077202, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39160918077202 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 4150254 (mod 8388608): B = 39166712508178 (mod 79164837199872), clock 43, endpoint 46577229869 + 94143178827 z. -/
def route992 : Chain :=
  ⟨⟨39166712508178, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39166712508178 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 4150738 (mod 8388608): B = 39171280105234 (mod 79164837199872), clock 43, endpoint 419243955077 + 847288609443 z. -/
def route993 : Chain :=
  ⟨⟨39171280105234, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39171280105234 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 4150973 (mod 8388608): B = 39173497843474 (mod 79164837199872), clock 43, endpoint 15528433007 + 31381059609 z. -/
def route994 : Chain :=
  ⟨⟨39173497843474, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39173497843474 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 4150989 (mod 8388608): B = 39173648838418 (mod 79164837199872), clock 43, endpoint 46585478585 + 94143178827 z. -/
def route995 : Chain :=
  ⟨⟨39173648838418, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39173648838418 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 4151263 (mod 8388608): B = 39176234626834 (mod 79164837199872), clock 43, endpoint 46588553615 + 94143178827 z. -/
def route996 : Chain :=
  ⟨⟨39176234626834, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39176234626834 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 4151422 (mod 8388608): B = 39177735139090 (mod 79164837199872), clock 43, endpoint 419313042272 + 847288609443 z. -/
def route997 : Chain :=
  ⟨⟨39177735139090, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39177735139090 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 4151530 (mod 8388608): B = 39178754354962 (mod 79164837199872), clock 43, endpoint 15530516696 + 31381059609 z. -/
def route998 : Chain :=
  ⟨⟨39178754354962, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39178754354962 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 4151858 (mod 8388608): B = 39181849751314 (mod 79164837199872), clock 43, endpoint 46595231147 + 94143178827 z. -/
def route999 : Chain :=
  ⟨⟨39181849751314, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39181849751314 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 4151887 (mod 8388608): B = 39182123429650 (mod 79164837199872), clock 43, endpoint 3774240085025 + 7625597484987 z. -/
def route1000 : Chain :=
  ⟨⟨39182123429650, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39182123429650 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 4152063 (mod 8388608): B = 39183784374034 (mod 79164837199872), clock 43, endpoint 46597531808 + 94143178827 z. -/
def route1001 : Chain :=
  ⟨⟨39183784374034, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39183784374034 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 4152447 (mod 8388608): B = 39187408252690 (mod 79164837199872), clock 43, endpoint 46601841341 + 94143178827 z. -/
def route1002 : Chain :=
  ⟨⟨39187408252690, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39187408252690 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 4153039 (mod 8388608): B = 39192995065618 (mod 79164837199872), clock 43, endpoint 46608485204 + 94143178827 z. -/
def route1003 : Chain :=
  ⟨⟨39192995065618, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39192995065618 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 4153142 (mod 8388608): B = 39193967095570 (mod 79164837199872), clock 43, endpoint 46609641146 + 94143178827 z. -/
def route1004 : Chain :=
  ⟨⟨39193967095570, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39193967095570 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 4153195 (mod 8388608): B = 39194467266322 (mod 79164837199872), clock 43, endpoint 139830707855 + 282429536481 z. -/
def route1005 : Chain :=
  ⟨⟨39194467266322, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39194467266322 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 4153296 (mod 8388608): B = 39195420421906 (mod 79164837199872), clock 43, endpoint 1258506975089 + 2541865828329 z. -/
def route1006 : Chain :=
  ⟨⟨39195420421906, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39195420421906 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 4153472 (mod 8388608): B = 39197081366290 (mod 79164837199872), clock 43, endpoint 139840033952 + 282429536481 z. -/
def route1007 : Chain :=
  ⟨⟨39197081366290, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39197081366290 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 4153540 (mod 8388608): B = 39197723094802 (mod 79164837199872), clock 43, endpoint 139842323390 + 282429536481 z. -/
def route1008 : Chain :=
  ⟨⟨39197723094802, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39197723094802 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 4153634 (mod 8388608): B = 39198610190098 (mod 79164837199872), clock 43, endpoint 46615162736 + 94143178827 z. -/
def route1009 : Chain :=
  ⟨⟨39198610190098, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39198610190098 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 4153664 (mod 8388608): B = 39198893305618 (mod 79164837199872), clock 43, endpoint 46615499417 + 94143178827 z. -/
def route1010 : Chain :=
  ⟨⟨39198893305618, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39198893305618 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 4153838 (mod 8388608): B = 39200535375634 (mod 79164837199872), clock 43, endpoint 46617452174 + 94143178827 z. -/
def route1011 : Chain :=
  ⟨⟨39200535375634, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39200535375634 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 4153855 (mod 8388608): B = 39200695807762 (mod 79164837199872), clock 43, endpoint 419558786642 + 847288609443 z. -/
def route1012 : Chain :=
  ⟨⟨39200695807762, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39200695807762 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 4154172 (mod 8388608): B = 39203687395090 (mod 79164837199872), clock 43, endpoint 419590805123 + 847288609443 z. -/
def route1013 : Chain :=
  ⟨⟨39203687395090, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39203687395090 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 4154274 (mod 8388608): B = 39204649987858 (mod 79164837199872), clock 43, endpoint 139867035869 + 282429536481 z. -/
def route1014 : Chain :=
  ⟨⟨39204649987858, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39204649987858 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 4154596 (mod 8388608): B = 39207688761106 (mod 79164837199872), clock 43, endpoint 139877877035 + 282429536481 z. -/
def route1015 : Chain :=
  ⟨⟨39207688761106, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39207688761106 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 4154654 (mod 8388608): B = 39208236117778 (mod 79164837199872), clock 43, endpoint 139879829792 + 282429536481 z. -/
def route1016 : Chain :=
  ⟨⟨39208236117778, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39208236117778 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 4154802 (mod 8388608): B = 39209632821010 (mod 79164837199872), clock 43, endpoint 15542756966 + 31381059609 z. -/
def route1017 : Chain :=
  ⟨⟨39209632821010, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39209632821010 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 4154847 (mod 8388608): B = 39210057494290 (mod 79164837199872), clock 43, endpoint 419658983282 + 847288609443 z. -/
def route1018 : Chain :=
  ⟨⟨39210057494290, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39210057494290 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 4155394 (mod 8388608): B = 39215219633938 (mod 79164837199872), clock 43, endpoint 15544971587 + 31381059609 z. -/
def route1019 : Chain :=
  ⟨⟨39215219633938, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39215219633938 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 4155499 (mod 8388608): B = 39216210538258 (mod 79164837199872), clock 43, endpoint 419724838325 + 847288609443 z. -/
def route1020 : Chain :=
  ⟨⟨39216210538258, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39216210538258 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 4155706 (mod 8388608): B = 39218164035346 (mod 79164837199872), clock 43, endpoint 15546138752 + 31381059609 z. -/
def route1021 : Chain :=
  ⟨⟨39218164035346, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39218164035346 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 4155734 (mod 8388608): B = 39218428276498 (mod 79164837199872), clock 43, endpoint 139916191475 + 282429536481 z. -/
def route1022 : Chain :=
  ⟨⟨39218428276498, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39218428276498 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 4155915 (mod 8388608): B = 39220136406802 (mod 79164837199872), clock 43, endpoint 5182306868 + 10460353203 z. -/
def route1023 : Chain :=
  ⟨⟨39220136406802, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39220136406802 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 4155953 (mod 8388608): B = 39220495019794 (mod 79164837199872), clock 43, endpoint 5182354253 + 10460353203 z. -/
def route1024 : Chain :=
  ⟨⟨39220495019794, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39220495019794 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 4156089 (mod 8388608): B = 39221778476818 (mod 79164837199872), clock 43, endpoint 15547571522 + 31381059609 z. -/
def route1025 : Chain :=
  ⟨⟨39221778476818, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39221778476818 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 4156958 (mod 8388608): B = 39229979389714 (mod 79164837199872), clock 43, endpoint 419872204142 + 847288609443 z. -/
def route1026 : Chain :=
  ⟨⟨39229979389714, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39229979389714 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 4157447 (mod 8388608): B = 39234594172690 (mod 79164837199872), clock 43, endpoint 15552651683 + 31381059609 z. -/
def route1027 : Chain :=
  ⟨⟨39234594172690, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39234594172690 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 4157563 (mod 8388608): B = 39235688886034 (mod 79164837199872), clock 43, endpoint 46659256886 + 94143178827 z. -/
def route1028 : Chain :=
  ⟨⟨39235688886034, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39235688886034 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 4157715 (mod 8388608): B = 39237123338002 (mod 79164837199872), clock 43, endpoint 419948664680 + 847288609443 z. -/
def route1029 : Chain :=
  ⟨⟨39237123338002, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39237123338002 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 4157762 (mod 8388608): B = 39237566885650 (mod 79164837199872), clock 43, endpoint 15553830071 + 31381059609 z. -/
def route1030 : Chain :=
  ⟨⟨39237566885650, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39237566885650 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 4157764 (mod 8388608): B = 39237585760018 (mod 79164837199872), clock 43, endpoint 139984537970 + 282429536481 z. -/
def route1031 : Chain :=
  ⟨⟨39237585760018, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39237585760018 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 4157934 (mod 8388608): B = 39239190081298 (mod 79164837199872), clock 43, endpoint 15554473508 + 31381059609 z. -/
def route1032 : Chain :=
  ⟨⟨39239190081298, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39239190081298 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 4158319 (mod 8388608): B = 39242823397138 (mod 79164837199872), clock 43, endpoint 15555913760 + 31381059609 z. -/
def route1033 : Chain :=
  ⟨⟨39242823397138, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39242823397138 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 4158475 (mod 8388608): B = 39244295597842 (mod 79164837199872), clock 43, endpoint 46669492028 + 94143178827 z. -/
def route1034 : Chain :=
  ⟨⟨39244295597842, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39244295597842 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 4158561 (mod 8388608): B = 39245107195666 (mod 79164837199872), clock 43, endpoint 15556819061 + 31381059609 z. -/
def route1035 : Chain :=
  ⟨⟨39245107195666, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39245107195666 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 4158622 (mod 8388608): B = 39245682863890 (mod 79164837199872), clock 43, endpoint 1260120827756 + 2541865828329 z. -/
def route1036 : Chain :=
  ⟨⟨39245682863890, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39245682863890 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 4158976 (mod 8388608): B = 39249023627026 (mod 79164837199872), clock 43, endpoint 420076031573 + 847288609443 z. -/
def route1037 : Chain :=
  ⟨⟨39249023627026, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39249023627026 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 4159214 (mod 8388608): B = 39251269676818 (mod 79164837199872), clock 43, endpoint 1260300212057 + 2541865828329 z. -/
def route1038 : Chain :=
  ⟨⟨39251269676818, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39251269676818 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 4159304 (mod 8388608): B = 39252119023378 (mod 79164837199872), clock 43, endpoint 46678795679 + 94143178827 z. -/
def route1039 : Chain :=
  ⟨⟨39252119023378, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39252119023378 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 4159408 (mod 8388608): B = 39253100490514 (mod 79164837199872), clock 43, endpoint 46679962844 + 94143178827 z. -/
def route1040 : Chain :=
  ⟨⟨39253100490514, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39253100490514 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 4160210 (mod 8388608): B = 39260669112082 (mod 79164837199872), clock 43, endpoint 46688963483 + 94143178827 z. -/
def route1041 : Chain :=
  ⟨⟨39260669112082, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39260669112082 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 4160225 (mod 8388608): B = 39260810669842 (mod 79164837199872), clock 43, endpoint 140067395471 + 282429536481 z. -/
def route1042 : Chain :=
  ⟨⟨39260810669842, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39260810669842 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 4160278 (mod 8388608): B = 39261310840594 (mod 79164837199872), clock 43, endpoint 46689726629 + 94143178827 z. -/
def route1043 : Chain :=
  ⟨⟨39261310840594, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39261310840594 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 4160383 (mod 8388608): B = 39262301744914 (mod 79164837199872), clock 43, endpoint 46690905017 + 94143178827 z. -/
def route1044 : Chain :=
  ⟨⟨39262301744914, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39262301744914 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 4160839 (mod 8388608): B = 39266605100818 (mod 79164837199872), clock 43, endpoint 140088067760 + 282429536481 z. -/
def route1045 : Chain :=
  ⟨⟨39266605100818, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39266605100818 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 4161024 (mod 8388608): B = 39268350979858 (mod 79164837199872), clock 43, endpoint 1260848667431 + 2541865828329 z. -/
def route1046 : Chain :=
  ⟨⟨39268350979858, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39268350979858 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 4161057 (mod 8388608): B = 39268662406930 (mod 79164837199872), clock 43, endpoint 420286222298 + 847288609443 z. -/
def route1047 : Chain :=
  ⟨⟨39268662406930, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39268662406930 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 4161497 (mod 8388608): B = 39272814767890 (mod 79164837199872), clock 43, endpoint 1729755821 + 3486784401 z. -/
def route1048 : Chain :=
  ⟨⟨39272814767890, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39272814767890 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 4161625 (mod 8388608): B = 39274022727442 (mod 79164837199872), clock 43, endpoint 5189427074 + 10460353203 z. -/
def route1049 : Chain :=
  ⟨⟨39274022727442, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39274022727442 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 4161791 (mod 8388608): B = 39275589299986 (mod 79164837199872), clock 43, endpoint 140120119910 + 282429536481 z. -/
def route1050 : Chain :=
  ⟨⟨39275589299986, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39275589299986 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 4161801 (mod 8388608): B = 39275683671826 (mod 79164837199872), clock 43, endpoint 15568939622 + 31381059609 z. -/
def route1051 : Chain :=
  ⟨⟨39275683671826, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39275683671826 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 4161833 (mod 8388608): B = 39275985661714 (mod 79164837199872), clock 43, endpoint 15569059331 + 31381059609 z. -/
def route1052 : Chain :=
  ⟨⟨39275985661714, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39275985661714 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 4161846 (mod 8388608): B = 39276108345106 (mod 79164837199872), clock 43, endpoint 46707323888 + 94143178827 z. -/
def route1053 : Chain :=
  ⟨⟨39276108345106, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39276108345106 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 4162123 (mod 8388608): B = 39278722445074 (mod 79164837199872), clock 43, endpoint 46710432587 + 94143178827 z. -/
def route1054 : Chain :=
  ⟨⟨39278722445074, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39278722445074 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 4162266 (mod 8388608): B = 39280071962386 (mod 79164837199872), clock 43, endpoint 46712037440 + 94143178827 z. -/
def route1055 : Chain :=
  ⟨⟨39280071962386, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39280071962386 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 4162364 (mod 8388608): B = 39280996806418 (mod 79164837199872), clock 43, endpoint 3783764118647 + 7625597484987 z. -/
def route1056 : Chain :=
  ⟨⟨39280996806418, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39280996806418 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 4162394 (mod 8388608): B = 39281279921938 (mod 79164837199872), clock 43, endpoint 140140421849 + 282429536481 z. -/
def route1057 : Chain :=
  ⟨⟨39281279921938, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39281279921938 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 4162718 (mod 8388608): B = 39284337569554 (mod 79164837199872), clock 43, endpoint 1261361973179 + 2541865828329 z. -/
def route1058 : Chain :=
  ⟨⟨39284337569554, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39284337569554 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 4162858 (mod 8388608): B = 39285658775314 (mod 79164837199872), clock 43, endpoint 46718681303 + 94143178827 z. -/
def route1059 : Chain :=
  ⟨⟨39285658775314, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39285658775314 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 4163030 (mod 8388608): B = 39287281970962 (mod 79164837199872), clock 43, endpoint 46720611614 + 94143178827 z. -/
def route1060 : Chain :=
  ⟨⟨39287281970962, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39287281970962 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 4163937 (mod 8388608): B = 39295841496850 (mod 79164837199872), clock 43, endpoint 46730790641 + 94143178827 z. -/
def route1061 : Chain :=
  ⟨⟨39295841496850, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39295841496850 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 4164035 (mod 8388608): B = 39296766340882 (mod 79164837199872), clock 43, endpoint 3785283127928 + 7625597484987 z. -/
def route1062 : Chain :=
  ⟨⟨39296766340882, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39296766340882 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 4164039 (mod 8388608): B = 39296804089618 (mod 79164837199872), clock 43, endpoint 46731935360 + 94143178827 z. -/
def route1063 : Chain :=
  ⟨⟨39296804089618, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39296804089618 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 4165179 (mod 8388608): B = 39307562479378 (mod 79164837199872), clock 43, endpoint 140234187854 + 282429536481 z. -/
def route1064 : Chain :=
  ⟨⟨39307562479378, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39307562479378 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 4165997 (mod 8388608): B = 39315282095890 (mod 79164837199872), clock 43, endpoint 5194878833 + 10460353203 z. -/
def route1065 : Chain :=
  ⟨⟨39315282095890, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39315282095890 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 4166212 (mod 8388608): B = 39317311090450 (mod 79164837199872), clock 43, endpoint 140268967130 + 282429536481 z. -/
def route1066 : Chain :=
  ⟨⟨39317311090450, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39317311090450 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 4166407 (mod 8388608): B = 39319151341330 (mod 79164837199872), clock 43, endpoint 46758510812 + 94143178827 z. -/
def route1067 : Chain :=
  ⟨⟨39319151341330, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39319151341330 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 4166780 (mod 8388608): B = 39322671410962 (mod 79164837199872), clock 43, endpoint 140288090681 + 282429536481 z. -/
def route1068 : Chain :=
  ⟨⟨39322671410962, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39322671410962 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 4166881 (mod 8388608): B = 39323624566546 (mod 79164837199872), clock 43, endpoint 15587943464 + 31381059609 z. -/
def route1069 : Chain :=
  ⟨⟨39323624566546, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39323624566546 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 4166894 (mod 8388608): B = 39323747249938 (mod 79164837199872), clock 43, endpoint 46763976287 + 94143178827 z. -/
def route1070 : Chain :=
  ⟨⟨39323747249938, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39323747249938 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 4167403 (mod 8388608): B = 39328550776594 (mod 79164837199872), clock 43, endpoint 15589896221 + 31381059609 z. -/
def route1071 : Chain :=
  ⟨⟨39328550776594, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39328550776594 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 4168043 (mod 8388608): B = 39334590574354 (mod 79164837199872), clock 43, endpoint 46776871217 + 94143178827 z. -/
def route1072 : Chain :=
  ⟨⟨39334590574354, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39334590574354 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 4168530 (mod 8388608): B = 39339186482962 (mod 79164837199872), clock 43, endpoint 46782336692 + 94143178827 z. -/
def route1073 : Chain :=
  ⟨⟨39339186482962, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39339186482962 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 4169014 (mod 8388608): B = 39343754080018 (mod 79164837199872), clock 43, endpoint 421089916484 + 847288609443 z. -/
def route1074 : Chain :=
  ⟨⟨39343754080018, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39343754080018 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 4169275 (mod 8388608): B = 39346217185042 (mod 79164837199872), clock 43, endpoint 1263348836111 + 2541865828329 z. -/
def route1075 : Chain :=
  ⟨⟨39346217185042, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39346217185042 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 4169872 (mod 8388608): B = 39351851183890 (mod 79164837199872), clock 43, endpoint 421176578492 + 847288609443 z. -/
def route1076 : Chain :=
  ⟨⟨39351851183890, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39351851183890 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 4170077 (mod 8388608): B = 39353785806610 (mod 79164837199872), clock 43, endpoint 140399094818 + 282429536481 z. -/
def route1077 : Chain :=
  ⟨⟨39353785806610, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39353785806610 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 4170216 (mod 8388608): B = 39355097575186 (mod 79164837199872), clock 43, endpoint 421211324099 + 847288609443 z. -/
def route1078 : Chain :=
  ⟨⟨39355097575186, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39355097575186 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 4170271 (mod 8388608): B = 39355616620306 (mod 79164837199872), clock 43, endpoint 46801875485 + 94143178827 z. -/
def route1079 : Chain :=
  ⟨⟨39355616620306, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39355616620306 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 4171121 (mod 8388608): B = 39363638226706 (mod 79164837199872), clock 43, endpoint 140434244444 + 282429536481 z. -/
def route1080 : Chain :=
  ⟨⟨39363638226706, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39363638226706 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 4171508 (mod 8388608): B = 39367290416914 (mod 79164837199872), clock 43, endpoint 421341822137 + 847288609443 z. -/
def route1081 : Chain :=
  ⟨⟨39367290416914, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39367290416914 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 4171539 (mod 8388608): B = 39367582969618 (mod 79164837199872), clock 43, endpoint 421344953282 + 847288609443 z. -/
def route1082 : Chain :=
  ⟨⟨39367582969618, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39367582969618 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 4171747 (mod 8388608): B = 39369545903890 (mod 79164837199872), clock 43, endpoint 140455320752 + 282429536481 z. -/
def route1083 : Chain :=
  ⟨⟨39369545903890, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39369545903890 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 4172244 (mod 8388608): B = 39374236184338 (mod 79164837199872), clock 43, endpoint 421416161576 + 847288609443 z. -/
def route1084 : Chain :=
  ⟨⟨39374236184338, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39374236184338 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 4172567 (mod 8388608): B = 39377284394770 (mod 79164837199872), clock 43, endpoint 46827642899 + 94143178827 z. -/
def route1085 : Chain :=
  ⟨⟨39377284394770, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39377284394770 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 4173089 (mod 8388608): B = 39382210604818 (mod 79164837199872), clock 43, endpoint 46833501170 + 94143178827 z. -/
def route1086 : Chain :=
  ⟨⟨39382210604818, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39382210604818 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 4173161 (mod 8388608): B = 39382890082066 (mod 79164837199872), clock 43, endpoint 421508782874 + 847288609443 z. -/
def route1087 : Chain :=
  ⟨⟨39382890082066, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39382890082066 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 4173610 (mod 8388608): B = 39387127377682 (mod 79164837199872), clock 43, endpoint 421554133964 + 847288609443 z. -/
def route1088 : Chain :=
  ⟨⟨39387127377682, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39387127377682 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 4173742 (mod 8388608): B = 39388373085970 (mod 79164837199872), clock 43, endpoint 5204536625 + 10460353203 z. -/
def route1089 : Chain :=
  ⟨⟨39388373085970, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39388373085970 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 4173751 (mod 8388608): B = 39388458020626 (mod 79164837199872), clock 43, endpoint 46840930625 + 94143178827 z. -/
def route1090 : Chain :=
  ⟨⟨39388458020626, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39388458020626 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 4173906 (mod 8388608): B = 39389920784146 (mod 79164837199872), clock 43, endpoint 140528010449 + 282429536481 z. -/
def route1091 : Chain :=
  ⟨⟨39389920784146, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39389920784146 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 4173953 (mod 8388608): B = 39390364331794 (mod 79164837199872), clock 43, endpoint 15614399207 + 31381059609 z. -/
def route1092 : Chain :=
  ⟨⟨39390364331794, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39390364331794 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 4174377 (mod 8388608): B = 39394365697810 (mod 79164837199872), clock 43, endpoint 46847956061 + 94143178827 z. -/
def route1093 : Chain :=
  ⟨⟨39394365697810, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39394365697810 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 4174539 (mod 8388608): B = 39395894521618 (mod 79164837199872), clock 43, endpoint 15616591382 + 31381059609 z. -/
def route1094 : Chain :=
  ⟨⟨39395894521618, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39395894521618 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 4175162 (mod 8388608): B = 39401773887250 (mod 79164837199872), clock 43, endpoint 140570297738 + 282429536481 z. -/
def route1095 : Chain :=
  ⟨⟨39401773887250, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39401773887250 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 4175690 (mod 8388608): B = 39406756720402 (mod 79164837199872), clock 43, endpoint 5206965725 + 10460353203 z. -/
def route1096 : Chain :=
  ⟨⟨39406756720402, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39406756720402 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 4175839 (mod 8388608): B = 39408162860818 (mod 79164837199872), clock 43, endpoint 46864363709 + 94143178827 z. -/
def route1097 : Chain :=
  ⟨⟨39408162860818, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39408162860818 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 4175854 (mod 8388608): B = 39408304418578 (mod 79164837199872), clock 43, endpoint 1265342365343 + 2541865828329 z. -/
def route1098 : Chain :=
  ⟨⟨39408304418578, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39408304418578 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 4176214 (mod 8388608): B = 39411701804818 (mod 79164837199872), clock 43, endpoint 140605716710 + 282429536481 z. -/
def route1099 : Chain :=
  ⟨⟨39411701804818, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39411701804818 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 4176535 (mod 8388608): B = 39414731140882 (mod 79164837199872), clock 43, endpoint 46872174737 + 94143178827 z. -/
def route1100 : Chain :=
  ⟨⟨39414731140882, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39414731140882 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 4176907 (mod 8388608): B = 39418241773330 (mod 79164837199872), clock 43, endpoint 15625449866 + 31381059609 z. -/
def route1101 : Chain :=
  ⟨⟨39418241773330, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39418241773330 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 4176969 (mod 8388608): B = 39418826878738 (mod 79164837199872), clock 43, endpoint 140631136220 + 282429536481 z. -/
def route1102 : Chain :=
  ⟨⟨39418826878738, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39418826878738 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 4177066 (mod 8388608): B = 39419742285586 (mod 79164837199872), clock 43, endpoint 46878134015 + 94143178827 z. -/
def route1103 : Chain :=
  ⟨⟨39419742285586, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39419742285586 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 4178327 (mod 8388608): B = 39431642574610 (mod 79164837199872), clock 43, endpoint 140676857669 + 282429536481 z. -/
def route1104 : Chain :=
  ⟨⟨39431642574610, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39431642574610 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 4178891 (mod 8388608): B = 39436965146386 (mod 79164837199872), clock 43, endpoint 15632871839 + 31381059609 z. -/
def route1105 : Chain :=
  ⟨⟨39436965146386, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39436965146386 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 4179183 (mod 8388608): B = 39439720804114 (mod 79164837199872), clock 43, endpoint 46901892557 + 94143178827 z. -/
def route1106 : Chain :=
  ⟨⟨39439720804114, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39439720804114 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 4179567 (mod 8388608): B = 39443344682770 (mod 79164837199872), clock 43, endpoint 15635400698 + 31381059609 z. -/
def route1107 : Chain :=
  ⟨⟨39443344682770, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39443344682770 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 4179616 (mod 8388608): B = 39443807104786 (mod 79164837199872), clock 43, endpoint 140720256011 + 282429536481 z. -/
def route1108 : Chain :=
  ⟨⟨39443807104786, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39443807104786 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 4179901 (mod 8388608): B = 39446496702226 (mod 79164837199872), clock 43, endpoint 5212216721 + 10460353203 z. -/
def route1109 : Chain :=
  ⟨⟨39446496702226, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39446496702226 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 4180241 (mod 8388608): B = 39449705344786 (mod 79164837199872), clock 43, endpoint 140741298650 + 282429536481 z. -/
def route1110 : Chain :=
  ⟨⟨39449705344786, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39449705344786 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 4180249 (mod 8388608): B = 39449780842258 (mod 79164837199872), clock 43, endpoint 15637952000 + 31381059609 z. -/
def route1111 : Chain :=
  ⟨⟨39449780842258, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39449780842258 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 4180313 (mod 8388608): B = 39450384822034 (mod 79164837199872), clock 43, endpoint 140743722764 + 282429536481 z. -/
def route1112 : Chain :=
  ⟨⟨39450384822034, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39450384822034 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 4180427 (mod 8388608): B = 39451460661010 (mod 79164837199872), clock 43, endpoint 15638617883 + 31381059609 z. -/
def route1113 : Chain :=
  ⟨⟨39451460661010, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39451460661010 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 4181201 (mod 8388608): B = 39458765041426 (mod 79164837199872), clock 43, endpoint 46924540049 + 94143178827 z. -/
def route1114 : Chain :=
  ⟨⟨39458765041426, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39458765041426 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 4181295 (mod 8388608): B = 39459652136722 (mod 79164837199872), clock 43, endpoint 5213954999 + 10460353203 z. -/
def route1115 : Chain :=
  ⟨⟨39459652136722, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39459652136722 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 4181341 (mod 8388608): B = 39460086247186 (mod 79164837199872), clock 43, endpoint 46926111233 + 94143178827 z. -/
def route1116 : Chain :=
  ⟨⟨39460086247186, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39460086247186 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 4181499 (mod 8388608): B = 39461577322258 (mod 79164837199872), clock 43, endpoint 422350959827 + 847288609443 z. -/
def route1117 : Chain :=
  ⟨⟨39461577322258, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39461577322258 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 4181636 (mod 8388608): B = 39462870216466 (mod 79164837199872), clock 43, endpoint 1267094392400 + 2541865828329 z. -/
def route1118 : Chain :=
  ⟨⟨39462870216466, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39462870216466 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 4181803 (mod 8388608): B = 39464446226194 (mod 79164837199872), clock 43, endpoint 46931296139 + 94143178827 z. -/
def route1119 : Chain :=
  ⟨⟨39464446226194, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39464446226194 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 4181815 (mod 8388608): B = 39464559472402 (mod 79164837199872), clock 43, endpoint 15643810271 + 31381059609 z. -/
def route1120 : Chain :=
  ⟨⟨39464559472402, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39464559472402 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 4181876 (mod 8388608): B = 39465135140626 (mod 79164837199872), clock 43, endpoint 1267167115766 + 2541865828329 z. -/
def route1121 : Chain :=
  ⟨⟨39465135140626, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39465135140626 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 4182284 (mod 8388608): B = 39468985511698 (mod 79164837199872), clock 43, endpoint 422430248495 + 847288609443 z. -/
def route1122 : Chain :=
  ⟨⟨39468985511698, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39468985511698 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 4182315 (mod 8388608): B = 39469278064402 (mod 79164837199872), clock 43, endpoint 46937042183 + 94143178827 z. -/
def route1123 : Chain :=
  ⟨⟨39469278064402, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39469278064402 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 4182318 (mod 8388608): B = 39469306375954 (mod 79164837199872), clock 43, endpoint 46937075852 + 94143178827 z. -/
def route1124 : Chain :=
  ⟨⟨39469306375954, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39469306375954 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 4182340 (mod 8388608): B = 39469513994002 (mod 79164837199872), clock 43, endpoint 1267307714270 + 2541865828329 z. -/
def route1125 : Chain :=
  ⟨⟨39469513994002, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39469513994002 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 4182365 (mod 8388608): B = 39469749923602 (mod 79164837199872), clock 43, endpoint 140812809959 + 282429536481 z. -/
def route1126 : Chain :=
  ⟨⟨39469749923602, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39469749923602 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 4182593 (mod 8388608): B = 39471901601554 (mod 79164837199872), clock 43, endpoint 46940162105 + 94143178827 z. -/
def route1127 : Chain :=
  ⟨⟨39471901601554, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39471901601554 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 4183033 (mod 8388608): B = 39476053962514 (mod 79164837199872), clock 43, endpoint 5216122235 + 10460353203 z. -/
def route1128 : Chain :=
  ⟨⟨39476053962514, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39476053962514 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 4183104 (mod 8388608): B = 39476724002578 (mod 79164837199872), clock 43, endpoint 15648632309 + 31381059609 z. -/
def route1129 : Chain :=
  ⟨⟨39476724002578, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39476724002578 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 4183290 (mod 8388608): B = 39478479318802 (mod 79164837199872), clock 43, endpoint 5216442707 + 10460353203 z. -/
def route1130 : Chain :=
  ⟨⟨39478479318802, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39478479318802 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 4183314 (mod 8388608): B = 39478705811218 (mod 79164837199872), clock 43, endpoint 15649417901 + 31381059609 z. -/
def route1131 : Chain :=
  ⟨⟨39478705811218, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39478705811218 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 4183374 (mod 8388608): B = 39479272042258 (mod 79164837199872), clock 43, endpoint 140846781197 + 282429536481 z. -/
def route1132 : Chain :=
  ⟨⟨39479272042258, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39479272042258 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 4183673 (mod 8388608): B = 39482093760274 (mod 79164837199872), clock 43, endpoint 15650760890 + 31381059609 z. -/
def route1133 : Chain :=
  ⟨⟨39482093760274, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39482093760274 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 4184142 (mod 8388608): B = 39486519799570 (mod 79164837199872), clock 43, endpoint 140872638395 + 282429536481 z. -/
def route1134 : Chain :=
  ⟨⟨39486519799570, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39486519799570 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 4184564 (mod 8388608): B = 39490502291218 (mod 79164837199872), clock 43, endpoint 1267981617449 + 2541865828329 z. -/
def route1135 : Chain :=
  ⟨⟨39490502291218, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39490502291218 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 4184836 (mod 8388608): B = 39493069205266 (mod 79164837199872), clock 43, endpoint 140896004141 + 282429536481 z. -/
def route1136 : Chain :=
  ⟨⟨39493069205266, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39493069205266 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 4185449 (mod 8388608): B = 39498854199058 (mod 79164837199872), clock 43, endpoint 15657404753 + 31381059609 z. -/
def route1137 : Chain :=
  ⟨⟨39498854199058, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39498854199058 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 4185762 (mod 8388608): B = 39501808037650 (mod 79164837199872), clock 43, endpoint 46975726973 + 94143178827 z. -/
def route1138 : Chain :=
  ⟨⟨39501808037650, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39501808037650 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 4186194 (mod 8388608): B = 39505884901138 (mod 79164837199872), clock 43, endpoint 140941725590 + 282429536481 z. -/
def route1139 : Chain :=
  ⟨⟨39505884901138, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39505884901138 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 4186422 (mod 8388608): B = 39508036579090 (mod 79164837199872), clock 43, endpoint 46983133982 + 94143178827 z. -/
def route1140 : Chain :=
  ⟨⟨39508036579090, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39508036579090 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 4186454 (mod 8388608): B = 39508338568978 (mod 79164837199872), clock 43, endpoint 422851437983 + 847288609443 z. -/
def route1141 : Chain :=
  ⟨⟨39508338568978, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39508338568978 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 4186551 (mod 8388608): B = 39509253975826 (mod 79164837199872), clock 43, endpoint 15661527239 + 31381059609 z. -/
def route1142 : Chain :=
  ⟨⟨39509253975826, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39509253975826 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 4186612 (mod 8388608): B = 39509829644050 (mod 79164837199872), clock 43, endpoint 3805806570482 + 7625597484987 z. -/
def route1143 : Chain :=
  ⟨⟨39509829644050, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39509829644050 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 4187048 (mod 8388608): B = 39513944256274 (mod 79164837199872), clock 43, endpoint 46990159418 + 94143178827 z. -/
def route1144 : Chain :=
  ⟨⟨39513944256274, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39513944256274 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 4187111 (mod 8388608): B = 39514538798866 (mod 79164837199872), clock 43, endpoint 15663622151 + 31381059609 z. -/
def route1145 : Chain :=
  ⟨⟨39514538798866, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39514538798866 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 4187369 (mod 8388608): B = 39516973592338 (mod 79164837199872), clock 43, endpoint 46993761920 + 94143178827 z. -/
def route1146 : Chain :=
  ⟨⟨39516973592338, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39516973592338 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 4187505 (mod 8388608): B = 39518257049362 (mod 79164837199872), clock 43, endpoint 140985864632 + 282429536481 z. -/
def route1147 : Chain :=
  ⟨⟨39518257049362, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39518257049362 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 4187570 (mod 8388608): B = 39518870466322 (mod 79164837199872), clock 43, endpoint 422964159203 + 847288609443 z. -/
def route1148 : Chain :=
  ⟨⟨39518870466322, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39518870466322 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 4187795 (mod 8388608): B = 39520993832722 (mod 79164837199872), clock 43, endpoint 140995628417 + 282429536481 z. -/
def route1149 : Chain :=
  ⟨⟨39520993832722, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39520993832722 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 4188648 (mod 8388608): B = 39529043750674 (mod 79164837199872), clock 43, endpoint 423073042235 + 847288609443 z. -/
def route1150 : Chain :=
  ⟨⟨39529043750674, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39529043750674 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 4188910 (mod 8388608): B = 39531516292882 (mod 79164837199872), clock 43, endpoint 141033168488 + 282429536481 z. -/
def route1151 : Chain :=
  ⟨⟨39531516292882, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39531516292882 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 4188926 (mod 8388608): B = 39531667287826 (mod 79164837199872), clock 43, endpoint 423101121536 + 847288609443 z. -/
def route1152 : Chain :=
  ⟨⟨39531667287826, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39531667287826 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 4188953 (mod 8388608): B = 39531922091794 (mod 79164837199872), clock 43, endpoint 5223504305 + 10460353203 z. -/
def route1153 : Chain :=
  ⟨⟨39531922091794, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39531922091794 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 4189694 (mod 8388608): B = 39538915045138 (mod 79164837199872), clock 43, endpoint 47019854792 + 94143178827 z. -/
def route1154 : Chain :=
  ⟨⟨39538915045138, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39538915045138 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 4189918 (mod 8388608): B = 39541028974354 (mod 79164837199872), clock 43, endpoint 141067106057 + 282429536481 z. -/
def route1155 : Chain :=
  ⟨⟨39541028974354, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39541028974354 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 4189919 (mod 8388608): B = 39541038411538 (mod 79164837199872), clock 43, endpoint 1269604257536 + 2541865828329 z. -/
def route1156 : Chain :=
  ⟨⟨39541038411538, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39541038411538 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 4190040 (mod 8388608): B = 39542180310802 (mod 79164837199872), clock 43, endpoint 423213640742 + 847288609443 z. -/
def route1157 : Chain :=
  ⟨⟨39542180310802, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39542180310802 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 4190205 (mod 8388608): B = 39543737446162 (mod 79164837199872), clock 43, endpoint 15675196538 + 31381059609 z. -/
def route1158 : Chain :=
  ⟨⟨39543737446162, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39543737446162 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 4190615 (mod 8388608): B = 39547606691602 (mod 79164837199872), clock 43, endpoint 141090572810 + 282429536481 z. -/
def route1159 : Chain :=
  ⟨⟨39547606691602, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39547606691602 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 4190767 (mod 8388608): B = 39549041143570 (mod 79164837199872), clock 43, endpoint 5225766311 + 10460353203 z. -/
def route1160 : Chain :=
  ⟨⟨39549041143570, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39549041143570 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 4190788 (mod 8388608): B = 39549239324434 (mod 79164837199872), clock 43, endpoint 1269867576710 + 2541865828329 z. -/
def route1161 : Chain :=
  ⟨⟨39549239324434, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39549239324434 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 4191068 (mod 8388608): B = 39551881735954 (mod 79164837199872), clock 43, endpoint 141105824516 + 282429536481 z. -/
def route1162 : Chain :=
  ⟨⟨39551881735954, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39551881735954 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 4191137 (mod 8388608): B = 39552532901650 (mod 79164837199872), clock 43, endpoint 141108147623 + 282429536481 z. -/
def route1163 : Chain :=
  ⟨⟨39552532901650, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39552532901650 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 4191476 (mod 8388608): B = 39555732107026 (mod 79164837199872), clock 43, endpoint 1270076050352 + 2541865828329 z. -/
def route1164 : Chain :=
  ⟨⟨39555732107026, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39555732107026 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 4192619 (mod 8388608): B = 39566518808338 (mod 79164837199872), clock 43, endpoint 47052681311 + 94143178827 z. -/
def route1165 : Chain :=
  ⟨⟨39566518808338, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39566518808338 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 4192790 (mod 8388608): B = 39568132566802 (mod 79164837199872), clock 43, endpoint 423491403593 + 847288609443 z. -/
def route1166 : Chain :=
  ⟨⟨39568132566802, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39568132566802 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 4192984 (mod 8388608): B = 39569963380498 (mod 79164837199872), clock 43, endpoint 141170332835 + 282429536481 z. -/
def route1167 : Chain :=
  ⟨⟨39569963380498, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39569963380498 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 4193135 (mod 8388608): B = 39571388395282 (mod 79164837199872), clock 43, endpoint 5228719139 + 10460353203 z. -/
def route1168 : Chain :=
  ⟨⟨39571388395282, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39571388395282 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 4194015 (mod 8388608): B = 39579693117202 (mod 79164837199872), clock 43, endpoint 47068348259 + 94143178827 z. -/
def route1169 : Chain :=
  ⟨⟨39579693117202, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39579693117202 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 4194386 (mod 8388608): B = 39583194312466 (mod 79164837199872), clock 43, endpoint 141217535684 + 282429536481 z. -/
def route1170 : Chain :=
  ⟨⟨39583194312466, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39583194312466 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 4194722 (mod 8388608): B = 39586365206290 (mod 79164837199872), clock 43, endpoint 1271059633865 + 2541865828329 z. -/
def route1171 : Chain :=
  ⟨⟨39586365206290, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39586365206290 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 4194986 (mod 8388608): B = 39588856622866 (mod 79164837199872), clock 43, endpoint 47079245540 + 94143178827 z. -/
def route1172 : Chain :=
  ⟨⟨39588856622866, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39588856622866 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 4195056 (mod 8388608): B = 39589517225746 (mod 79164837199872), clock 43, endpoint 47080031132 + 94143178827 z. -/
def route1173 : Chain :=
  ⟨⟨39589517225746, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39589517225746 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 4195108 (mod 8388608): B = 39590007959314 (mod 79164837199872), clock 43, endpoint 1271176597271 + 2541865828329 z. -/
def route1174 : Chain :=
  ⟨⟨39590007959314, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39590007959314 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 4195900 (mod 8388608): B = 39597482209042 (mod 79164837199872), clock 43, endpoint 1271416584374 + 2541865828329 z. -/
def route1175 : Chain :=
  ⟨⟨39597482209042, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39597482209042 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 4196335 (mod 8388608): B = 39601587384082 (mod 79164837199872), clock 43, endpoint 15698128340 + 31381059609 z. -/
def route1176 : Chain :=
  ⟨⟨39601587384082, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39601587384082 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 4196339 (mod 8388608): B = 39601625132818 (mod 79164837199872), clock 43, endpoint 141283289726 + 282429536481 z. -/
def route1177 : Chain :=
  ⟨⟨39601625132818, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39601625132818 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 4196370 (mod 8388608): B = 39601917685522 (mod 79164837199872), clock 43, endpoint 141284333441 + 282429536481 z. -/
def route1178 : Chain :=
  ⟨⟨39601917685522, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39601917685522 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 4196568 (mod 8388608): B = 39603786247954 (mod 79164837199872), clock 43, endpoint 141290999750 + 282429536481 z. -/
def route1179 : Chain :=
  ⟨⟨39603786247954, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39603786247954 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 4196936 (mod 8388608): B = 39607259131666 (mod 79164837199872), clock 43, endpoint 15700376630 + 31381059609 z. -/
def route1180 : Chain :=
  ⟨⟨39607259131666, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39607259131666 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 4197025 (mod 8388608): B = 39608099041042 (mod 79164837199872), clock 43, endpoint 423919158383 + 847288609443 z. -/
def route1181 : Chain :=
  ⟨⟨39608099041042, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39608099041042 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 4197169 (mod 8388608): B = 39609457995538 (mod 79164837199872), clock 43, endpoint 15701248262 + 31381059609 z. -/
def route1182 : Chain :=
  ⟨⟨39609457995538, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39609457995538 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 4197405 (mod 8388608): B = 39611685170962 (mod 79164837199872), clock 43, endpoint 141319180055 + 282429536481 z. -/
def route1183 : Chain :=
  ⟨⟨39611685170962, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39611685170962 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 4197577 (mod 8388608): B = 39613308366610 (mod 79164837199872), clock 43, endpoint 1271924738894 + 2541865828329 z. -/
def route1184 : Chain :=
  ⟨⟨39613308366610, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39613308366610 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 4198551 (mod 8388608): B = 39622500183826 (mod 79164837199872), clock 43, endpoint 1272219874544 + 2541865828329 z. -/
def route1185 : Chain :=
  ⟨⟨39622500183826, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39622500183826 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 4198589 (mod 8388608): B = 39622858796818 (mod 79164837199872), clock 43, endpoint 141359043233 + 282429536481 z. -/
def route1186 : Chain :=
  ⟨⟨39622858796818, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39622858796818 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 4198638 (mod 8388608): B = 39623321218834 (mod 79164837199872), clock 43, endpoint 424082078921 + 847288609443 z. -/
def route1187 : Chain :=
  ⟨⟨39623321218834, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39623321218834 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 4198807 (mod 8388608): B = 39624916102930 (mod 79164837199872), clock 43, endpoint 141366382904 + 282429536481 z. -/
def route1188 : Chain :=
  ⟨⟨39624916102930, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39624916102930 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 4198911 (mod 8388608): B = 39625897570066 (mod 79164837199872), clock 43, endpoint 141369884399 + 282429536481 z. -/
def route1189 : Chain :=
  ⟨⟨39625897570066, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39625897570066 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 4199299 (mod 8388608): B = 39629559197458 (mod 79164837199872), clock 43, endpoint 3817339587083 + 7625597484987 z. -/
def route1190 : Chain :=
  ⟨⟨39629559197458, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39629559197458 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 4199373 (mod 8388608): B = 39630257549074 (mod 79164837199872), clock 43, endpoint 47128479707 + 94143178827 z. -/
def route1191 : Chain :=
  ⟨⟨39630257549074, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39630257549074 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 4199422 (mod 8388608): B = 39630719971090 (mod 79164837199872), clock 43, endpoint 141387088862 + 282429536481 z. -/
def route1192 : Chain :=
  ⟨⟨39630719971090, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39630719971090 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 4199581 (mod 8388608): B = 39632220483346 (mod 79164837199872), clock 43, endpoint 15710271347 + 31381059609 z. -/
def route1193 : Chain :=
  ⟨⟨39632220483346, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39632220483346 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 4199584 (mod 8388608): B = 39632248794898 (mod 79164837199872), clock 43, endpoint 141392543114 + 282429536481 z. -/
def route1194 : Chain :=
  ⟨⟨39632248794898, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39632248794898 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 4199681 (mod 8388608): B = 39633164201746 (mod 79164837199872), clock 43, endpoint 141395808932 + 282429536481 z. -/
def route1195 : Chain :=
  ⟨⟨39633164201746, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39633164201746 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 4199687 (mod 8388608): B = 39633220824850 (mod 79164837199872), clock 43, endpoint 424188032834 + 847288609443 z. -/
def route1196 : Chain :=
  ⟨⟨39633220824850, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39633220824850 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 4199722 (mod 8388608): B = 39633551126290 (mod 79164837199872), clock 43, endpoint 47132396444 + 94143178827 z. -/
def route1197 : Chain :=
  ⟨⟨39633551126290, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39633551126290 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 4199856 (mod 8388608): B = 39634815708946 (mod 79164837199872), clock 43, endpoint 3817845923510 + 7625597484987 z. -/
def route1198 : Chain :=
  ⟨⟨39634815708946, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39634815708946 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 4200015 (mod 8388608): B = 39636316221202 (mod 79164837199872), clock 43, endpoint 141407054120 + 282429536481 z. -/
def route1199 : Chain :=
  ⟨⟨39636316221202, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39636316221202 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 4200409 (mod 8388608): B = 39640034471698 (mod 79164837199872), clock 43, endpoint 5237789609 + 10460353203 z. -/
def route1200 : Chain :=
  ⟨⟨39640034471698, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39640034471698 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 4200663 (mod 8388608): B = 39642431516434 (mod 79164837199872), clock 43, endpoint 141428871128 + 282429536481 z. -/
def route1201 : Chain :=
  ⟨⟨39642431516434, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39642431516434 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 4200756 (mod 8388608): B = 39643309174546 (mod 79164837199872), clock 43, endpoint 141432002273 + 282429536481 z. -/
def route1202 : Chain :=
  ⟨⟨39643309174546, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39643309174546 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 4201024 (mod 8388608): B = 39645838339858 (mod 79164837199872), clock 43, endpoint 141441025358 + 282429536481 z. -/
def route1203 : Chain :=
  ⟨⟨39645838339858, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39645838339858 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 4201348 (mod 8388608): B = 39648895987474 (mod 79164837199872), clock 43, endpoint 141451933862 + 282429536481 z. -/
def route1204 : Chain :=
  ⟨⟨39648895987474, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39648895987474 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 4202173 (mod 8388608): B = 39656681664274 (mod 79164837199872), clock 43, endpoint 141479710148 + 282429536481 z. -/
def route1205 : Chain :=
  ⟨⟨39656681664274, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39656681664274 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 4202224 (mod 8388608): B = 39657162960658 (mod 79164837199872), clock 43, endpoint 424444281680 + 847288609443 z. -/
def route1206 : Chain :=
  ⟨⟨39657162960658, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39657162960658 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 4202367 (mod 8388608): B = 39658512477970 (mod 79164837199872), clock 43, endpoint 47162080595 + 94143178827 z. -/
def route1207 : Chain :=
  ⟨⟨39658512477970, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39658512477970 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 4203039 (mod 8388608): B = 39664854265618 (mod 79164837199872), clock 43, endpoint 47169622277 + 94143178827 z. -/
def route1208 : Chain :=
  ⟨⟨39664854265618, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39664854265618 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 4203086 (mod 8388608): B = 39665297813266 (mod 79164837199872), clock 43, endpoint 15723383249 + 31381059609 z. -/
def route1209 : Chain :=
  ⟨⟨39665297813266, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39665297813266 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 4203182 (mod 8388608): B = 39666203782930 (mod 79164837199872), clock 43, endpoint 1273623132476 + 2541865828329 z. -/
def route1210 : Chain :=
  ⟨⟨39666203782930, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39666203782930 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 4203357 (mod 8388608): B = 39667855290130 (mod 79164837199872), clock 43, endpoint 141519573326 + 282429536481 z. -/
def route1211 : Chain :=
  ⟨⟨39667855290130, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39667855290130 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 4203549 (mod 8388608): B = 39669667229458 (mod 79164837199872), clock 43, endpoint 47175345875 + 94143178827 z. -/
def route1212 : Chain :=
  ⟨⟨39669667229458, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39669667229458 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 4203959 (mod 8388608): B = 39673536474898 (mod 79164837199872), clock 43, endpoint 141539841596 + 282429536481 z. -/
def route1213 : Chain :=
  ⟨⟨39673536474898, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39673536474898 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 4204102 (mod 8388608): B = 39674885992210 (mod 79164837199872), clock 43, endpoint 141544656152 + 282429536481 z. -/
def route1214 : Chain :=
  ⟨⟨39674885992210, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39674885992210 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 4204208 (mod 8388608): B = 39675886333714 (mod 79164837199872), clock 43, endpoint 424644674951 + 847288609443 z. -/
def route1215 : Chain :=
  ⟨⟨39675886333714, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39675886333714 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 4204235 (mod 8388608): B = 39676141137682 (mod 79164837199872), clock 43, endpoint 15727681559 + 31381059609 z. -/
def route1216 : Chain :=
  ⟨⟨39676141137682, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39676141137682 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 4204254 (mod 8388608): B = 39676320444178 (mod 79164837199872), clock 43, endpoint 424649321165 + 847288609443 z. -/
def route1217 : Chain :=
  ⟨⟨39676320444178, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39676320444178 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 4204481 (mod 8388608): B = 39678462684946 (mod 79164837199872), clock 43, endpoint 141557416409 + 282429536481 z. -/
def route1218 : Chain :=
  ⟨⟨39678462684946, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39678462684946 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 4204861 (mod 8388608): B = 39682048814866 (mod 79164837199872), clock 43, endpoint 5243341124 + 10460353203 z. -/
def route1219 : Chain :=
  ⟨⟨39682048814866, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39682048814866 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 4205209 (mod 8388608): B = 39685332954898 (mod 79164837199872), clock 43, endpoint 15731325209 + 31381059609 z. -/
def route1220 : Chain :=
  ⟨⟨39685332954898, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39685332954898 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 4205399 (mod 8388608): B = 39687126019858 (mod 79164837199872), clock 43, endpoint 424764971516 + 847288609443 z. -/
def route1221 : Chain :=
  ⟨⟨39687126019858, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39687126019858 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 4205529 (mod 8388608): B = 39688352853778 (mod 79164837199872), clock 43, endpoint 5244174101 + 10460353203 z. -/
def route1222 : Chain :=
  ⟨⟨39688352853778, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39688352853778 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 4205807 (mod 8388608): B = 39690976390930 (mod 79164837199872), clock 43, endpoint 15733562276 + 31381059609 z. -/
def route1223 : Chain :=
  ⟨⟨39690976390930, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39690976390930 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 4205898 (mod 8388608): B = 39691835174674 (mod 79164837199872), clock 43, endpoint 141605124284 + 282429536481 z. -/
def route1224 : Chain :=
  ⟨⟨39691835174674, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39691835174674 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 4205903 (mod 8388608): B = 39691882360594 (mod 79164837199872), clock 43, endpoint 141605292629 + 282429536481 z. -/
def route1225 : Chain :=
  ⟨⟨39691882360594, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39691882360594 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 4206237 (mod 8388608): B = 39695034380050 (mod 79164837199872), clock 43, endpoint 47205512606 + 94143178827 z. -/
def route1226 : Chain :=
  ⟨⟨39695034380050, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39695034380050 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 4206249 (mod 8388608): B = 39695147626258 (mod 79164837199872), clock 43, endpoint 141616941830 + 282429536481 z. -/
def route1227 : Chain :=
  ⟨⟨39695147626258, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39695147626258 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 4206299 (mod 8388608): B = 39695619485458 (mod 79164837199872), clock 43, endpoint 47206208414 + 94143178827 z. -/
def route1228 : Chain :=
  ⟨⟨39695619485458, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39695619485458 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 4206848 (mod 8388608): B = 39700800499474 (mod 79164837199872), clock 43, endpoint 141637109096 + 282429536481 z. -/
def route1229 : Chain :=
  ⟨⟨39700800499474, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39700800499474 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 4206958 (mod 8388608): B = 39701838589714 (mod 79164837199872), clock 43, endpoint 424922437802 + 847288609443 z. -/
def route1230 : Chain :=
  ⟨⟨39701838589714, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39701838589714 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 4207278 (mod 8388608): B = 39704858488594 (mod 79164837199872), clock 43, endpoint 47217195479 + 94143178827 z. -/
def route1231 : Chain :=
  ⟨⟨39704858488594, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39704858488594 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 4207448 (mod 8388608): B = 39706462809874 (mod 79164837199872), clock 43, endpoint 47219103344 + 94143178827 z. -/
def route1232 : Chain :=
  ⟨⟨39706462809874, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39706462809874 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 4207515 (mod 8388608): B = 39707095101202 (mod 79164837199872), clock 43, endpoint 424978697405 + 847288609443 z. -/
def route1233 : Chain :=
  ⟨⟨39707095101202, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39707095101202 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 4207585 (mod 8388608): B = 39707755704082 (mod 79164837199872), clock 43, endpoint 424985767733 + 847288609443 z. -/
def route1234 : Chain :=
  ⟨⟨39707755704082, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39707755704082 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 4208169 (mod 8388608): B = 39713267019538 (mod 79164837199872), clock 43, endpoint 15742398314 + 31381059609 z. -/
def route1235 : Chain :=
  ⟨⟨39713267019538, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39713267019538 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 4208562 (mod 8388608): B = 39716975832850 (mod 79164837199872), clock 43, endpoint 47231605478 + 94143178827 z. -/
def route1236 : Chain :=
  ⟨⟨39716975832850, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39716975832850 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 4208763 (mod 8388608): B = 39718872706834 (mod 79164837199872), clock 43, endpoint 141701583746 + 282429536481 z. -/
def route1237 : Chain :=
  ⟨⟨39718872706834, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39718872706834 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 4208768 (mod 8388608): B = 39718919892754 (mod 79164837199872), clock 43, endpoint 3825947306342 + 7625597484987 z. -/
def route1238 : Chain :=
  ⟨⟨39718919892754, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39718919892754 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 4208856 (mod 8388608): B = 39719750364946 (mod 79164837199872), clock 43, endpoint 141704714891 + 282429536481 z. -/
def route1239 : Chain :=
  ⟨⟨39719750364946, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39719750364946 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 4209360 (mod 8388608): B = 39724506705682 (mod 79164837199872), clock 43, endpoint 3826485459245 + 7625597484987 z. -/
def route1240 : Chain :=
  ⟨⟨39724506705682, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39724506705682 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 4209424 (mod 8388608): B = 39725110685458 (mod 79164837199872), clock 43, endpoint 141723838442 + 282429536481 z. -/
def route1241 : Chain :=
  ⟨⟨39725110685458, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39725110685458 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 4209503 (mod 8388608): B = 39725856222994 (mod 79164837199872), clock 43, endpoint 47242166078 + 94143178827 z. -/
def route1242 : Chain :=
  ⟨⟨39725856222994, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39725856222994 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 4209675 (mod 8388608): B = 39727479418642 (mod 79164837199872), clock 43, endpoint 425196867503 + 847288609443 z. -/
def route1243 : Chain :=
  ⟨⟨39727479418642, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39727479418642 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 4209815 (mod 8388608): B = 39728800624402 (mod 79164837199872), clock 43, endpoint 47245667573 + 94143178827 z. -/
def route1244 : Chain :=
  ⟨⟨39728800624402, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39728800624402 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 4210167 (mod 8388608): B = 39732122513170 (mod 79164837199872), clock 43, endpoint 141748853933 + 282429536481 z. -/
def route1245 : Chain :=
  ⟨⟨39732122513170, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39732122513170 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 4210169 (mod 8388608): B = 39732141387538 (mod 79164837199872), clock 43, endpoint 5249960048 + 10460353203 z. -/
def route1246 : Chain :=
  ⟨⟨39732141387538, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39732141387538 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 4210555 (mod 8388608): B = 39735784140562 (mod 79164837199872), clock 43, endpoint 425285751611 + 847288609443 z. -/
def route1247 : Chain :=
  ⟨⟨39735784140562, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39735784140562 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 4210875 (mod 8388608): B = 39738804039442 (mod 79164837199872), clock 43, endpoint 141772691036 + 282429536481 z. -/
def route1248 : Chain :=
  ⟨⟨39738804039442, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39738804039442 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 4211718 (mod 8388608): B = 39746759585554 (mod 79164837199872), clock 43, endpoint 15755674817 + 31381059609 z. -/
def route1249 : Chain :=
  ⟨⟨39746759585554, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39746759585554 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 4211975 (mod 8388608): B = 39749184941842 (mod 79164837199872), clock 43, endpoint 15756636233 + 31381059609 z. -/
def route1250 : Chain :=
  ⟨⟨39749184941842, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39749184941842 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 4212334 (mod 8388608): B = 39752572890898 (mod 79164837199872), clock 43, endpoint 425465438924 + 847288609443 z. -/
def route1251 : Chain :=
  ⟨⟨39752572890898, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39752572890898 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 4212393 (mod 8388608): B = 39753129684754 (mod 79164837199872), clock 43, endpoint 47274599801 + 94143178827 z. -/
def route1252 : Chain :=
  ⟨⟨39753129684754, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39753129684754 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 4212557 (mod 8388608): B = 39754677382930 (mod 79164837199872), clock 43, endpoint 5252937815 + 10460353203 z. -/
def route1253 : Chain :=
  ⟨⟨39754677382930, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39754677382930 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 4212592 (mod 8388608): B = 39755007684370 (mod 79164837199872), clock 43, endpoint 141830499377 + 282429536481 z. -/
def route1254 : Chain :=
  ⟨⟨39755007684370, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39755007684370 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 4212697 (mod 8388608): B = 39755998588690 (mod 79164837199872), clock 43, endpoint 1751037464 + 3486784401 z. -/
def route1255 : Chain :=
  ⟨⟨39755998588690, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39755998588690 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 4212754 (mod 8388608): B = 39756536508178 (mod 79164837199872), clock 43, endpoint 1276523582663 + 2541865828329 z. -/
def route1256 : Chain :=
  ⟨⟨39756536508178, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39756536508178 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 4213354 (mod 8388608): B = 39762198818578 (mod 79164837199872), clock 43, endpoint 15761794952 + 31381059609 z. -/
def route1257 : Chain :=
  ⟨⟨39762198818578, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39762198818578 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 4213721 (mod 8388608): B = 39765662265106 (mod 79164837199872), clock 43, endpoint 5254389290 + 10460353203 z. -/
def route1258 : Chain :=
  ⟨⟨39765662265106, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39765662265106 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 4214062 (mod 8388608): B = 39768880344850 (mod 79164837199872), clock 43, endpoint 47293330556 + 94143178827 z. -/
def route1259 : Chain :=
  ⟨⟨39768880344850, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39768880344850 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 4214461 (mod 8388608): B = 39772645781266 (mod 79164837199872), clock 43, endpoint 141893425289 + 282429536481 z. -/
def route1260 : Chain :=
  ⟨⟨39772645781266, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39772645781266 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 4214621 (mod 8388608): B = 39774155730706 (mod 79164837199872), clock 43, endpoint 47299604069 + 94143178827 z. -/
def route1261 : Chain :=
  ⟨⟨39774155730706, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39774155730706 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 4215092 (mod 8388608): B = 39778600644370 (mod 79164837199872), clock 43, endpoint 425744009813 + 847288609443 z. -/
def route1262 : Chain :=
  ⟨⟨39778600644370, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39778600644370 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 4215211 (mod 8388608): B = 39779723669266 (mod 79164837199872), clock 43, endpoint 47306225486 + 94143178827 z. -/
def route1263 : Chain :=
  ⟨⟨39779723669266, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39779723669266 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 4215296 (mod 8388608): B = 39780525829906 (mod 79164837199872), clock 43, endpoint 141921538256 + 282429536481 z. -/
def route1264 : Chain :=
  ⟨⟨39780525829906, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39780525829906 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 4215517 (mod 8388608): B = 39782611447570 (mod 79164837199872), clock 43, endpoint 5256628850 + 10460353203 z. -/
def route1265 : Chain :=
  ⟨⟨39782611447570, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39782611447570 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 4215586 (mod 8388608): B = 39783262613266 (mod 79164837199872), clock 43, endpoint 141931302041 + 282429536481 z. -/
def route1266 : Chain :=
  ⟨⟨39783262613266, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39783262613266 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 4215757 (mod 8388608): B = 39784876371730 (mod 79164837199872), clock 43, endpoint 15770784368 + 31381059609 z. -/
def route1267 : Chain :=
  ⟨⟨39784876371730, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39784876371730 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 4216290 (mod 8388608): B = 39789906390802 (mod 79164837199872), clock 43, endpoint 47318334824 + 94143178827 z. -/
def route1268 : Chain :=
  ⟨⟨39789906390802, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39789906390802 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 4217304 (mod 8388608): B = 39799475695378 (mod 79164837199872), clock 43, endpoint 47329714685 + 94143178827 z. -/
def route1269 : Chain :=
  ⟨⟨39799475695378, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39799475695378 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 4217454 (mod 8388608): B = 39800891272978 (mod 79164837199872), clock 43, endpoint 141994194284 + 282429536481 z. -/
def route1270 : Chain :=
  ⟨⟨39800891272978, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39800891272978 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 4217810 (mod 8388608): B = 39804250910482 (mod 79164837199872), clock 43, endpoint 15778464464 + 31381059609 z. -/
def route1271 : Chain :=
  ⟨⟨39804250910482, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39804250910482 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 4218404 (mod 8388608): B = 39809856597778 (mod 79164837199872), clock 43, endpoint 426078537290 + 847288609443 z. -/
def route1272 : Chain :=
  ⟨⟨39809856597778, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39809856597778 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 4218545 (mod 8388608): B = 39811187240722 (mod 79164837199872), clock 43, endpoint 15781214036 + 31381059609 z. -/
def route1273 : Chain :=
  ⟨⟨39811187240722, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39811187240722 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 4219067 (mod 8388608): B = 39816113450770 (mod 79164837199872), clock 43, endpoint 142048501130 + 282429536481 z. -/
def route1274 : Chain :=
  ⟨⟨39816113450770, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39816113450770 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 4219169 (mod 8388608): B = 39817076043538 (mod 79164837199872), clock 43, endpoint 426155805866 + 847288609443 z. -/
def route1275 : Chain :=
  ⟨⟨39817076043538, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39817076043538 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 4219601 (mod 8388608): B = 39821152907026 (mod 79164837199872), clock 43, endpoint 142066479962 + 282429536481 z. -/
def route1276 : Chain :=
  ⟨⟨39821152907026, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39821152907026 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 4219664 (mod 8388608): B = 39821747449618 (mod 79164837199872), clock 43, endpoint 426205803179 + 847288609443 z. -/
def route1277 : Chain :=
  ⟨⟨39821747449618, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39821747449618 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 4219682 (mod 8388608): B = 39821917318930 (mod 79164837199872), clock 43, endpoint 1278622863794 + 2541865828329 z. -/
def route1278 : Chain :=
  ⟨⟨39821917318930, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39821917318930 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 4219690 (mod 8388608): B = 39821992816402 (mod 79164837199872), clock 43, endpoint 5261832461 + 10460353203 z. -/
def route1279 : Chain :=
  ⟨⟨39821992816402, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39821992816402 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 4220449 (mod 8388608): B = 39829155639058 (mod 79164837199872), clock 43, endpoint 426285091847 + 847288609443 z. -/
def route1280 : Chain :=
  ⟨⟨39829155639058, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39829155639058 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 4221040 (mod 8388608): B = 39834733014802 (mod 79164837199872), clock 43, endpoint 142114928537 + 282429536481 z. -/
def route1281 : Chain :=
  ⟨⟨39834733014802, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39834733014802 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 4221179 (mod 8388608): B = 39836044783378 (mod 79164837199872), clock 43, endpoint 142119608420 + 282429536481 z. -/
def route1282 : Chain :=
  ⟨⟨39836044783378, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39836044783378 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 4221250 (mod 8388608): B = 39836714823442 (mod 79164837199872), clock 43, endpoint 142121998865 + 282429536481 z. -/
def route1283 : Chain :=
  ⟨⟨39836714823442, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39836714823442 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 4221303 (mod 8388608): B = 39837214994194 (mod 79164837199872), clock 43, endpoint 47374594427 + 94143178827 z. -/
def route1284 : Chain :=
  ⟨⟨39837214994194, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39837214994194 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 4221790 (mod 8388608): B = 39841810902802 (mod 79164837199872), clock 43, endpoint 47380059902 + 94143178827 z. -/
def route1285 : Chain :=
  ⟨⟨39841810902802, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39841810902802 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 4222301 (mod 8388608): B = 39846633303826 (mod 79164837199872), clock 43, endpoint 15795264908 + 31381059609 z. -/
def route1286 : Chain :=
  ⟨⟨39846633303826, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39846633303826 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 4222382 (mod 8388608): B = 39847397715730 (mod 79164837199872), clock 43, endpoint 47386703765 + 94143178827 z. -/
def route1287 : Chain :=
  ⟨⟨39847397715730, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39847397715730 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 4222486 (mod 8388608): B = 39848379182866 (mod 79164837199872), clock 43, endpoint 47387870930 + 94143178827 z. -/
def route1288 : Chain :=
  ⟨⟨39848379182866, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39848379182866 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 4223415 (mod 8388608): B = 39857146326802 (mod 79164837199872), clock 43, endpoint 15799432286 + 31381059609 z. -/
def route1289 : Chain :=
  ⟨⟨39857146326802, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39857146326802 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 4223988 (mod 8388608): B = 39862553833234 (mod 79164837199872), clock 43, endpoint 426642547385 + 847288609443 z. -/
def route1290 : Chain :=
  ⟨⟨39862553833234, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39862553833234 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 4224006 (mod 8388608): B = 39862723702546 (mod 79164837199872), clock 43, endpoint 5267214389 + 10460353203 z. -/
def route1291 : Chain :=
  ⟨⟨39862723702546, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39862723702546 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 4224112 (mod 8388608): B = 39863724044050 (mod 79164837199872), clock 43, endpoint 426655071965 + 847288609443 z. -/
def route1292 : Chain :=
  ⟨⟨39863724044050, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39863724044050 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 4224278 (mod 8388608): B = 39865290616594 (mod 79164837199872), clock 43, endpoint 142223946248 + 282429536481 z. -/
def route1293 : Chain :=
  ⟨⟨39865290616594, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39865290616594 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 4224298 (mod 8388608): B = 39865479360274 (mod 79164837199872), clock 43, endpoint 47408206538 + 94143178827 z. -/
def route1294 : Chain :=
  ⟨⟨39865479360274, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39865479360274 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 4224370 (mod 8388608): B = 39866158837522 (mod 79164837199872), clock 43, endpoint 47409014576 + 94143178827 z. -/
def route1295 : Chain :=
  ⟨⟨39866158837522, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39866158837522 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 4224523 (mod 8388608): B = 39867602726674 (mod 79164837199872), clock 43, endpoint 142232194964 + 282429536481 z. -/
def route1296 : Chain :=
  ⟨⟨39867602726674, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39867602726674 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 4224637 (mod 8388608): B = 39868678565650 (mod 79164837199872), clock 43, endpoint 15804003683 + 31381059609 z. -/
def route1297 : Chain :=
  ⟨⟨39868678565650, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39868678565650 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 4224669 (mod 8388608): B = 39868980555538 (mod 79164837199872), clock 43, endpoint 15804123392 + 31381059609 z. -/
def route1298 : Chain :=
  ⟨⟨39868980555538, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39868980555538 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 4224682 (mod 8388608): B = 39869103238930 (mod 79164837199872), clock 43, endpoint 47412516071 + 94143178827 z. -/
def route1299 : Chain :=
  ⟨⟨39869103238930, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39869103238930 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 4225295 (mod 8388608): B = 39874888232722 (mod 79164837199872), clock 43, endpoint 5268821735 + 10460353203 z. -/
def route1300 : Chain :=
  ⟨⟨39874888232722, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39874888232722 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 4225472 (mod 8388608): B = 39876558614290 (mod 79164837199872), clock 43, endpoint 142264146107 + 282429536481 z. -/
def route1301 : Chain :=
  ⟨⟨39876558614290, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39876558614290 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 4225503 (mod 8388608): B = 39876851166994 (mod 79164837199872), clock 43, endpoint 15807243314 + 31381059609 z. -/
def route1302 : Chain :=
  ⟨⟨39876851166994, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39876851166994 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 4225689 (mod 8388608): B = 39878606483218 (mod 79164837199872), clock 43, endpoint 47423817371 + 94143178827 z. -/
def route1303 : Chain :=
  ⟨⟨39878606483218, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39878606483218 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 4225707 (mod 8388608): B = 39878776352530 (mod 79164837199872), clock 43, endpoint 142272058142 + 282429536481 z. -/
def route1304 : Chain :=
  ⟨⟨39878776352530, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39878776352530 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 4225853 (mod 8388608): B = 39880154181394 (mod 79164837199872), clock 43, endpoint 15808552634 + 31381059609 z. -/
def route1305 : Chain :=
  ⟨⟨39880154181394, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39880154181394 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 4225924 (mod 8388608): B = 39880824221458 (mod 79164837199872), clock 43, endpoint 1280514277298 + 2541865828329 z. -/
def route1306 : Chain :=
  ⟨⟨39880824221458, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39880824221458 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 4226000 (mod 8388608): B = 39881541447442 (mod 79164837199872), clock 43, endpoint 426845768789 + 847288609443 z. -/
def route1307 : Chain :=
  ⟨⟨39881541447442, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39881541447442 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 4226246 (mod 8388608): B = 39883862994706 (mod 79164837199872), clock 43, endpoint 47430068438 + 94143178827 z. -/
def route1308 : Chain :=
  ⟨⟨39883862994706, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39883862994706 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 4226727 (mod 8388608): B = 39888402280210 (mod 79164837199872), clock 43, endpoint 5270607398 + 10460353203 z. -/
def route1309 : Chain :=
  ⟨⟨39888402280210, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39888402280210 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 4226827 (mod 8388608): B = 39889345998610 (mod 79164837199872), clock 43, endpoint 15812196284 + 31381059609 z. -/
def route1310 : Chain :=
  ⟨⟨39889345998610, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39889345998610 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 4227005 (mod 8388608): B = 39891025817362 (mod 79164837199872), clock 43, endpoint 15812862167 + 31381059609 z. -/
def route1311 : Chain :=
  ⟨⟨39891025817362, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39891025817362 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 4227143 (mod 8388608): B = 39892328148754 (mod 79164837199872), clock 43, endpoint 142320405710 + 282429536481 z. -/
def route1312 : Chain :=
  ⟨⟨39892328148754, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39892328148754 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 4227543 (mod 8388608): B = 39896103022354 (mod 79164837199872), clock 43, endpoint 427001618999 + 847288609443 z. -/
def route1313 : Chain :=
  ⟨⟨39896103022354, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39896103022354 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 4227597 (mod 8388608): B = 39896612630290 (mod 79164837199872), clock 43, endpoint 15815076788 + 31381059609 z. -/
def route1314 : Chain :=
  ⟨⟨39896612630290, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39896612630290 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 4227619 (mod 8388608): B = 39896820248338 (mod 79164837199872), clock 43, endpoint 142336431785 + 282429536481 z. -/
def route1315 : Chain :=
  ⟨⟨39896820248338, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39896820248338 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 4227863 (mod 8388608): B = 39899122921234 (mod 79164837199872), clock 43, endpoint 142344646832 + 282429536481 z. -/
def route1316 : Chain :=
  ⟨⟨39899122921234, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39899122921234 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 4228028 (mod 8388608): B = 39900680056594 (mod 79164837199872), clock 43, endpoint 1281151818794 + 2541865828329 z. -/
def route1317 : Chain :=
  ⟨⟨39900680056594, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39900680056594 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 4228038 (mod 8388608): B = 39900774428434 (mod 79164837199872), clock 43, endpoint 427051616312 + 847288609443 z. -/
def route1318 : Chain :=
  ⟨⟨39900774428434, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39900774428434 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 4228118 (mod 8388608): B = 39901529403154 (mod 79164837199872), clock 43, endpoint 142353232229 + 282429536481 z. -/
def route1319 : Chain :=
  ⟨⟨39901529403154, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39901529403154 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 4228813 (mod 8388608): B = 39908088246034 (mod 79164837199872), clock 43, endpoint 15819625739 + 31381059609 z. -/
def route1320 : Chain :=
  ⟨⟨39908088246034, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39908088246034 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 4228873 (mod 8388608): B = 39908654477074 (mod 79164837199872), clock 43, endpoint 142378651739 + 282429536481 z. -/
def route1321 : Chain :=
  ⟨⟨39908654477074, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39908654477074 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 4229402 (mod 8388608): B = 39913646747410 (mod 79164837199872), clock 43, endpoint 15821829137 + 31381059609 z. -/
def route1322 : Chain :=
  ⟨⟨39913646747410, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39913646747410 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 4229682 (mod 8388608): B = 39916289158930 (mod 79164837199872), clock 43, endpoint 15822876593 + 31381059609 z. -/
def route1323 : Chain :=
  ⟨⟨39916289158930, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39916289158930 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 4229934 (mod 8388608): B = 39918667329298 (mod 79164837199872), clock 43, endpoint 427243121174 + 847288609443 z. -/
def route1324 : Chain :=
  ⟨⟨39918667329298, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39918667329298 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 4229959 (mod 8388608): B = 39918903258898 (mod 79164837199872), clock 43, endpoint 15823912826 + 31381059609 z. -/
def route1325 : Chain :=
  ⟨⟨39918903258898, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39918903258898 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 4230169 (mod 8388608): B = 39920885067538 (mod 79164837199872), clock 43, endpoint 15824698418 + 31381059609 z. -/
def route1326 : Chain :=
  ⟨⟨39920885067538, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39920885067538 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 4230338 (mod 8388608): B = 39922479951634 (mod 79164837199872), clock 43, endpoint 142427975690 + 282429536481 z. -/
def route1327 : Chain :=
  ⟨⟨39922479951634, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39922479951634 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 4230454 (mod 8388608): B = 39923574664978 (mod 79164837199872), clock 43, endpoint 142431881201 + 282429536481 z. -/
def route1328 : Chain :=
  ⟨⟨39923574664978, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39923574664978 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 4231031 (mod 8388608): B = 39929019920146 (mod 79164837199872), clock 43, endpoint 142451307767 + 282429536481 z. -/
def route1329 : Chain :=
  ⟨⟨39929019920146, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39929019920146 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 4231073 (mod 8388608): B = 39929416281874 (mod 79164837199872), clock 43, endpoint 15828080204 + 31381059609 z. -/
def route1330 : Chain :=
  ⟨⟨39929416281874, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39929416281874 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 4231261 (mod 8388608): B = 39931190472466 (mod 79164837199872), clock 43, endpoint 47486350487 + 94143178827 z. -/
def route1331 : Chain :=
  ⟨⟨39931190472466, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39931190472466 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 4231458 (mod 8388608): B = 39933049597714 (mod 79164837199872), clock 43, endpoint 15829520456 + 31381059609 z. -/
def route1332 : Chain :=
  ⟨⟨39933049597714, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39933049597714 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 4231503 (mod 8388608): B = 39933474270994 (mod 79164837199872), clock 43, endpoint 427401597512 + 847288609443 z. -/
def route1333 : Chain :=
  ⟨⟨39933474270994, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39933474270994 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 4231713 (mod 8388608): B = 39935456079634 (mod 79164837199872), clock 43, endpoint 47491423166 + 94143178827 z. -/
def route1334 : Chain :=
  ⟨⟨39935456079634, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39935456079634 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 4231945 (mod 8388608): B = 39937645506322 (mod 79164837199872), clock 43, endpoint 15831342281 + 31381059609 z. -/
def route1335 : Chain :=
  ⟨⟨39937645506322, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39937645506322 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 4232028 (mod 8388608): B = 39938428792594 (mod 79164837199872), clock 43, endpoint 47494958330 + 94143178827 z. -/
def route1336 : Chain :=
  ⟨⟨39938428792594, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39938428792594 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 4232429 (mod 8388608): B = 39942213103378 (mod 79164837199872), clock 43, endpoint 142498375949 + 282429536481 z. -/
def route1337 : Chain :=
  ⟨⟨39942213103378, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39942213103378 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 4233716 (mod 8388608): B = 39954358759186 (mod 79164837199872), clock 43, endpoint 427625120846 + 847288609443 z. -/
def route1338 : Chain :=
  ⟨⟨39954358759186, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39954358759186 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 4235088 (mod 8388608): B = 39967306575634 (mod 79164837199872), clock 43, endpoint 47529299918 + 94143178827 z. -/
def route1339 : Chain :=
  ⟨⟨39967306575634, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39967306575634 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 4235599 (mod 8388608): B = 39972128976658 (mod 79164837199872), clock 43, endpoint 15845011580 + 31381059609 z. -/
def route1340 : Chain :=
  ⟨⟨39972128976658, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39972128976658 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 4235610 (mod 8388608): B = 39972232785682 (mod 79164837199872), clock 43, endpoint 47535158189 + 94143178827 z. -/
def route1341 : Chain :=
  ⟨⟨39972232785682, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39972232785682 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 4235811 (mod 8388608): B = 39974129659666 (mod 79164837199872), clock 43, endpoint 142612241879 + 282429536481 z. -/
def route1342 : Chain :=
  ⟨⟨39974129659666, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39974129659666 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 4235818 (mod 8388608): B = 39974195719954 (mod 79164837199872), clock 43, endpoint 15845830841 + 31381059609 z. -/
def route1343 : Chain :=
  ⟨⟨39974195719954, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39974195719954 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 4236496 (mod 8388608): B = 39980594130706 (mod 79164837199872), clock 43, endpoint 142635304613 + 282429536481 z. -/
def route1344 : Chain :=
  ⟨⟨39980594130706, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39980594130706 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 4236505 (mod 8388608): B = 39980679065362 (mod 79164837199872), clock 43, endpoint 5282800283 + 10460353203 z. -/
def route1345 : Chain :=
  ⟨⟨39980679065362, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39980679065362 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 4236688 (mod 8388608): B = 39982406070034 (mod 79164837199872), clock 43, endpoint 427925306738 + 847288609443 z. -/
def route1346 : Chain :=
  ⟨⟨39982406070034, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39982406070034 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 4237054 (mod 8388608): B = 39985860079378 (mod 79164837199872), clock 43, endpoint 142654091483 + 282429536481 z. -/
def route1347 : Chain :=
  ⟨⟨39985860079378, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39985860079378 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 4237089 (mod 8388608): B = 39986190380818 (mod 79164837199872), clock 43, endpoint 142655269871 + 282429536481 z. -/
def route1348 : Chain :=
  ⟨⟨39986190380818, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39986190380818 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 4237168 (mod 8388608): B = 39986935918354 (mod 79164837199872), clock 43, endpoint 1283921366933 + 2541865828329 z. -/
def route1349 : Chain :=
  ⟨⟨39986935918354, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39986935918354 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 4238047 (mod 8388608): B = 39995231203090 (mod 79164837199872), clock 43, endpoint 47562508010 + 94143178827 z. -/
def route1350 : Chain :=
  ⟨⟨39995231203090, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39995231203090 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 4238281 (mod 8388608): B = 39997439504146 (mod 79164837199872), clock 43, endpoint 5285014904 + 10460353203 z. -/
def route1351 : Chain :=
  ⟨⟨39997439504146, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39997439504146 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 4238846 (mod 8388608): B = 40002771513106 (mod 79164837199872), clock 43, endpoint 428143274822 + 847288609443 z. -/
def route1352 : Chain :=
  ⟨⟨40002771513106, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40002771513106 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 4239166 (mod 8388608): B = 40005791411986 (mod 79164837199872), clock 43, endpoint 428175596315 + 847288609443 z. -/
def route1353 : Chain :=
  ⟨⟨40005791411986, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40005791411986 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 4239406 (mod 8388608): B = 40008056336146 (mod 79164837199872), clock 43, endpoint 47577759716 + 94143178827 z. -/
def route1354 : Chain :=
  ⟨⟨40008056336146, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40008056336146 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 4239860 (mod 8388608): B = 40012340817682 (mod 79164837199872), clock 43, endpoint 1284737080673 + 2541865828329 z. -/
def route1355 : Chain :=
  ⟨⟨40012340817682, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40012340817682 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 4239890 (mod 8388608): B = 40012623933202 (mod 79164837199872), clock 43, endpoint 428248723700 + 847288609443 z. -/
def route1356 : Chain :=
  ⟨⟨40012623933202, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40012623933202 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 4240103 (mod 8388608): B = 40014634053394 (mod 79164837199872), clock 43, endpoint 47585581967 + 94143178827 z. -/
def route1357 : Chain :=
  ⟨⟨40014634053394, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40014634053394 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 4240639 (mod 8388608): B = 40019692384018 (mod 79164837199872), clock 43, endpoint 142774792067 + 282429536481 z. -/
def route1358 : Chain :=
  ⟨⟨40019692384018, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40019692384018 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 4242112 (mod 8388608): B = 40033593356050 (mod 79164837199872), clock 43, endpoint 142824385361 + 282429536481 z. -/
def route1359 : Chain :=
  ⟨⟨40033593356050, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40033593356050 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 4243250 (mod 8388608): B = 40044332871442 (mod 79164837199872), clock 43, endpoint 142862699801 + 282429536481 z. -/
def route1360 : Chain :=
  ⟨⟨40044332871442, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40044332871442 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 4243467 (mod 8388608): B = 40046380740370 (mod 79164837199872), clock 43, endpoint 15874445090 + 31381059609 z. -/
def route1361 : Chain :=
  ⟨⟨40046380740370, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40046380740370 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 4243617 (mod 8388608): B = 40047796317970 (mod 79164837199872), clock 43, endpoint 47625018680 + 94143178827 z. -/
def route1362 : Chain :=
  ⟨⟨40047796317970, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40047796317970 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 4243702 (mod 8388608): B = 40048598478610 (mod 79164837199872), clock 43, endpoint 142877917838 + 282429536481 z. -/
def route1363 : Chain :=
  ⟨⟨40048598478610, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40048598478610 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 4243919 (mod 8388608): B = 40050646347538 (mod 79164837199872), clock 43, endpoint 15876135983 + 31381059609 z. -/
def route1364 : Chain :=
  ⟨⟨40050646347538, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40050646347538 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 4243969 (mod 8388608): B = 40051118206738 (mod 79164837199872), clock 43, endpoint 142886907254 + 282429536481 z. -/
def route1365 : Chain :=
  ⟨⟨40051118206738, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40051118206738 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 4244097 (mod 8388608): B = 40052326166290 (mod 79164837199872), clock 43, endpoint 15876801866 + 31381059609 z. -/
def route1366 : Chain :=
  ⟨⟨40052326166290, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40052326166290 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 4244259 (mod 8388608): B = 40053854990098 (mod 79164837199872), clock 43, endpoint 142896671039 + 282429536481 z. -/
def route1367 : Chain :=
  ⟨⟨40053854990098, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40053854990098 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 4244592 (mod 8388608): B = 40056997572370 (mod 79164837199872), clock 43, endpoint 47635960853 + 94143178827 z. -/
def route1368 : Chain :=
  ⟨⟨40056997572370, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40056997572370 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 4244688 (mod 8388608): B = 40057903542034 (mod 79164837199872), clock 43, endpoint 142911114707 + 282429536481 z. -/
def route1369 : Chain :=
  ⟨⟨40057903542034, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40057903542034 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 4245033 (mod 8388608): B = 40061159370514 (mod 79164837199872), clock 43, endpoint 15880303361 + 31381059609 z. -/
def route1370 : Chain :=
  ⟨⟨40061159370514, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40061159370514 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 4245291 (mod 8388608): B = 40063594163986 (mod 79164837199872), clock 43, endpoint 47643805550 + 94143178827 z. -/
def route1371 : Chain :=
  ⟨⟨40063594163986, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40063594163986 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 4245377 (mod 8388608): B = 40064405761810 (mod 79164837199872), clock 43, endpoint 142934312117 + 282429536481 z. -/
def route1372 : Chain :=
  ⟨⟨40064405761810, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40064405761810 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 4245379 (mod 8388608): B = 40064424636178 (mod 79164837199872), clock 43, endpoint 428803138349 + 847288609443 z. -/
def route1373 : Chain :=
  ⟨⟨40064424636178, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40064424636178 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 4246000 (mod 8388608): B = 40070285127442 (mod 79164837199872), clock 43, endpoint 142955287418 + 282429536481 z. -/
def route1374 : Chain :=
  ⟨⟨40070285127442, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40070285127442 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 4246746 (mod 8388608): B = 40077325266706 (mod 79164837199872), clock 43, endpoint 142980403913 + 282429536481 z. -/
def route1375 : Chain :=
  ⟨⟨40077325266706, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40077325266706 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 4247010 (mod 8388608): B = 40079816683282 (mod 79164837199872), clock 43, endpoint 142989292325 + 282429536481 z. -/
def route1376 : Chain :=
  ⟨⟨40079816683282, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40079816683282 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 4247044 (mod 8388608): B = 40080137547538 (mod 79164837199872), clock 43, endpoint 142990437044 + 282429536481 z. -/
def route1377 : Chain :=
  ⟨⟨40080137547538, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40080137547538 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 4247169 (mod 8388608): B = 40081317195538 (mod 79164837199872), clock 43, endpoint 47664881858 + 94143178827 z. -/
def route1378 : Chain :=
  ⟨⟨40081317195538, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40081317195538 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 4248003 (mod 8388608): B = 40089187806994 (mod 79164837199872), clock 43, endpoint 47674241624 + 94143178827 z. -/
def route1379 : Chain :=
  ⟨⟨40089187806994, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40089187806994 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 4248082 (mod 8388608): B = 40089933344530 (mod 79164837199872), clock 43, endpoint 429076153982 + 847288609443 z. -/
def route1380 : Chain :=
  ⟨⟨40089933344530, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40089933344530 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 4249047 (mod 8388608): B = 40099040227090 (mod 79164837199872), clock 43, endpoint 47685958166 + 94143178827 z. -/
def route1381 : Chain :=
  ⟨⟨40099040227090, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40099040227090 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 4249987 (mod 8388608): B = 40107911180050 (mod 79164837199872), clock 43, endpoint 47696507543 + 94143178827 z. -/
def route1382 : Chain :=
  ⟨⟨40107911180050, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40107911180050 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 4250603 (mod 8388608): B = 40113724485394 (mod 79164837199872), clock 43, endpoint 15901140251 + 31381059609 z. -/
def route1383 : Chain :=
  ⟨⟨40113724485394, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40113724485394 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 4250781 (mod 8388608): B = 40115404304146 (mod 79164837199872), clock 43, endpoint 15901806134 + 31381059609 z. -/
def route1384 : Chain :=
  ⟨⟨40115404304146, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40115404304146 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 4251090 (mod 8388608): B = 40118320394002 (mod 79164837199872), clock 43, endpoint 15902962076 + 31381059609 z. -/
def route1385 : Chain :=
  ⟨⟨40118320394002, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40118320394002 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 4251324 (mod 8388608): B = 40120528695058 (mod 79164837199872), clock 43, endpoint 429403611131 + 847288609443 z. -/
def route1386 : Chain :=
  ⟨⟨40120528695058, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40120528695058 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 4251528 (mod 8388608): B = 40122453880594 (mod 79164837199872), clock 43, endpoint 429424216085 + 847288609443 z. -/
def route1387 : Chain :=
  ⟨⟨40122453880594, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40122453880594 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 4251537 (mod 8388608): B = 40122538815250 (mod 79164837199872), clock 43, endpoint 429425125127 + 847288609443 z. -/
def route1388 : Chain :=
  ⟨⟨40122538815250, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40122538815250 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 4251795 (mod 8388608): B = 40124973608722 (mod 79164837199872), clock 43, endpoint 429451184333 + 847288609443 z. -/
def route1389 : Chain :=
  ⟨⟨40124973608722, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40124973608722 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 4251902 (mod 8388608): B = 40125983387410 (mod 79164837199872), clock 43, endpoint 47717999093 + 94143178827 z. -/
def route1390 : Chain :=
  ⟨⟨40125983387410, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40125983387410 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 4252103 (mod 8388608): B = 40127880261394 (mod 79164837199872), clock 43, endpoint 143160764591 + 282429536481 z. -/
def route1391 : Chain :=
  ⟨⟨40127880261394, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40127880261394 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 4252233 (mod 8388608): B = 40129107095314 (mod 79164837199872), clock 43, endpoint 143165141462 + 282429536481 z. -/
def route1392 : Chain :=
  ⟨⟨40129107095314, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40129107095314 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 4252932 (mod 8388608): B = 40135703686930 (mod 79164837199872), clock 43, endpoint 429566026646 + 847288609443 z. -/
def route1393 : Chain :=
  ⟨⟨40135703686930, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40135703686930 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 4253016 (mod 8388608): B = 40136496410386 (mod 79164837199872), clock 43, endpoint 47730501227 + 94143178827 z. -/
def route1394 : Chain :=
  ⟨⟨40136496410386, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40136496410386 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 4253277 (mod 8388608): B = 40138959515410 (mod 79164837199872), clock 43, endpoint 143200291088 + 282429536481 z. -/
def route1395 : Chain :=
  ⟨⟨40138959515410, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40138959515410 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 4253315 (mod 8388608): B = 40139318128402 (mod 79164837199872), clock 43, endpoint 429604711436 + 847288609443 z. -/
def route1396 : Chain :=
  ⟨⟨40139318128402, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40139318128402 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 4253588 (mod 8388608): B = 40141894479634 (mod 79164837199872), clock 43, endpoint 143210761904 + 282429536481 z. -/
def route1397 : Chain :=
  ⟨⟨40141894479634, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40141894479634 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 4253597 (mod 8388608): B = 40141979414290 (mod 79164837199872), clock 43, endpoint 5304113516 + 10460353203 z. -/
def route1398 : Chain :=
  ⟨⟨40141979414290, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40141979414290 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 4253710 (mod 8388608): B = 40143045816082 (mod 79164837199872), clock 43, endpoint 429644608283 + 847288609443 z. -/
def route1399 : Chain :=
  ⟨⟨40143045816082, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40143045816082 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 4254122 (mod 8388608): B = 40146933935890 (mod 79164837199872), clock 43, endpoint 5304768176 + 10460353203 z. -/
def route1400 : Chain :=
  ⟨⟨40146933935890, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40146933935890 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 4254296 (mod 8388608): B = 40148576005906 (mod 79164837199872), clock 43, endpoint 143234599007 + 282429536481 z. -/
def route1401 : Chain :=
  ⟨⟨40148576005906, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40148576005906 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 4254484 (mod 8388608): B = 40150350196498 (mod 79164837199872), clock 43, endpoint 429722785898 + 847288609443 z. -/
def route1402 : Chain :=
  ⟨⟨40150350196498, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40150350196498 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 4255058 (mod 8388608): B = 40155767140114 (mod 79164837199872), clock 43, endpoint 5305935341 + 10460353203 z. -/
def route1403 : Chain :=
  ⟨⟨40155767140114, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40155767140114 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 4255758 (mod 8388608): B = 40162373168914 (mod 79164837199872), clock 43, endpoint 143283821951 + 282429536481 z. -/
def route1404 : Chain :=
  ⟨⟨40162373168914, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40162373168914 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 4256137 (mod 8388608): B = 40165949861650 (mod 79164837199872), clock 43, endpoint 5307280823 + 10460353203 z. -/
def route1405 : Chain :=
  ⟨⟨40165949861650, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40165949861650 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 4256176 (mod 8388608): B = 40166317911826 (mod 79164837199872), clock 43, endpoint 143297895269 + 282429536481 z. -/
def route1406 : Chain :=
  ⟨⟨40166317911826, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40166317911826 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 4256221 (mod 8388608): B = 40166742585106 (mod 79164837199872), clock 43, endpoint 47766470114 + 94143178827 z. -/
def route1407 : Chain :=
  ⟨⟨40166742585106, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40166742585106 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 4256304 (mod 8388608): B = 40167525871378 (mod 79164837199872), clock 43, endpoint 143302204802 + 282429536481 z. -/
def route1408 : Chain :=
  ⟨⟨40167525871378, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40167525871378 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 4256834 (mod 8388608): B = 40172527578898 (mod 79164837199872), clock 43, endpoint 5308149962 + 10460353203 z. -/
def route1409 : Chain :=
  ⟨⟨40172527578898, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40172527578898 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 4257160 (mod 8388608): B = 40175604100882 (mod 79164837199872), clock 43, endpoint 47777008268 + 94143178827 z. -/
def route1410 : Chain :=
  ⟨⟨40175604100882, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40175604100882 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 4257195 (mod 8388608): B = 40175934402322 (mod 79164837199872), clock 43, endpoint 47777401064 + 94143178827 z. -/
def route1411 : Chain :=
  ⟨⟨40175934402322, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40175934402322 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 4257951 (mod 8388608): B = 40183068913426 (mod 79164837199872), clock 43, endpoint 5309542829 + 10460353203 z. -/
def route1412 : Chain :=
  ⟨⟨40183068913426, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40183068913426 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 4258274 (mod 8388608): B = 40186117123858 (mod 79164837199872), clock 43, endpoint 47789510402 + 94143178827 z. -/
def route1413 : Chain :=
  ⟨⟨40186117123858, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40186117123858 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 4258377 (mod 8388608): B = 40187089153810 (mod 79164837199872), clock 43, endpoint 47790666344 + 94143178827 z. -/
def route1414 : Chain :=
  ⟨⟨40187089153810, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40187089153810 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 4258543 (mod 8388608): B = 40188655726354 (mod 79164837199872), clock 43, endpoint 5310281036 + 10460353203 z. -/
def route1415 : Chain :=
  ⟨⟨40188655726354, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40188655726354 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 4258688 (mod 8388608): B = 40190024118034 (mod 79164837199872), clock 43, endpoint 430147409546 + 847288609443 z. -/
def route1416 : Chain :=
  ⟨⟨40190024118034, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40190024118034 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 4259024 (mod 8388608): B = 40193195011858 (mod 79164837199872), clock 43, endpoint 430181347115 + 847288609443 z. -/
def route1417 : Chain :=
  ⟨⟨40193195011858, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40193195011858 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 4259298 (mod 8388608): B = 40195780800274 (mod 79164837199872), clock 43, endpoint 143403007466 + 282429536481 z. -/
def route1418 : Chain :=
  ⟨⟨40195780800274, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40195780800274 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 4259353 (mod 8388608): B = 40196299845394 (mod 79164837199872), clock 43, endpoint 47801619740 + 94143178827 z. -/
def route1419 : Chain :=
  ⟨⟨40196299845394, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40196299845394 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 4259456 (mod 8388608): B = 40197271875346 (mod 79164837199872), clock 43, endpoint 47802775682 + 94143178827 z. -/
def route1420 : Chain :=
  ⟨⟨40197271875346, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40197271875346 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 4259550 (mod 8388608): B = 40198158970642 (mod 79164837199872), clock 43, endpoint 430234475573 + 847288609443 z. -/
def route1421 : Chain :=
  ⟨⟨40198158970642, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40198158970642 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 4259604 (mod 8388608): B = 40198668578578 (mod 79164837199872), clock 43, endpoint 430239929825 + 847288609443 z. -/
def route1422 : Chain :=
  ⟨⟨40198668578578, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40198668578578 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 4259767 (mod 8388608): B = 40200206839570 (mod 79164837199872), clock 43, endpoint 3872307542294 + 7625597484987 z. -/
def route1423 : Chain :=
  ⟨⟨40200206839570, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40200206839570 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 4259920 (mod 8388608): B = 40201650728722 (mod 79164837199872), clock 43, endpoint 47807983034 + 94143178827 z. -/
def route1424 : Chain :=
  ⟨⟨40201650728722, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40201650728722 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 4260040 (mod 8388608): B = 40202783190802 (mod 79164837199872), clock 43, endpoint 143427989288 + 282429536481 z. -/
def route1425 : Chain :=
  ⟨⟨40202783190802, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40202783190802 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 4260115 (mod 8388608): B = 40203490979602 (mod 79164837199872), clock 43, endpoint 430291543214 + 847288609443 z. -/
def route1426 : Chain :=
  ⟨⟨40203490979602, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40203490979602 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 4260330 (mod 8388608): B = 40205519974162 (mod 79164837199872), clock 43, endpoint 47812584359 + 94143178827 z. -/
def route1427 : Chain :=
  ⟨⟨40205519974162, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40205519974162 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 4260535 (mod 8388608): B = 40207454596882 (mod 79164837199872), clock 43, endpoint 47814885020 + 94143178827 z. -/
def route1428 : Chain :=
  ⟨⟨40207454596882, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40207454596882 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 4260559 (mod 8388608): B = 40207681089298 (mod 79164837199872), clock 43, endpoint 15938384789 + 31381059609 z. -/
def route1429 : Chain :=
  ⟨⟨40207681089298, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40207681089298 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 4260839 (mod 8388608): B = 40210323500818 (mod 79164837199872), clock 43, endpoint 15939432245 + 31381059609 z. -/
def route1430 : Chain :=
  ⟨⟨40210323500818, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40210323500818 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 4261282 (mod 8388608): B = 40214504173330 (mod 79164837199872), clock 43, endpoint 143469805223 + 282429536481 z. -/
def route1431 : Chain :=
  ⟨⟨40214504173330, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40214504173330 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 4261616 (mod 8388608): B = 40217656192786 (mod 79164837199872), clock 43, endpoint 47827016804 + 94143178827 z. -/
def route1432 : Chain :=
  ⟨⟨40217656192786, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40217656192786 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 4261978 (mod 8388608): B = 40221072453394 (mod 79164837199872), clock 43, endpoint 143493238307 + 282429536481 z. -/
def route1433 : Chain :=
  ⟨⟨40221072453394, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40221072453394 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 4262152 (mod 8388608): B = 40222714523410 (mod 79164837199872), clock 43, endpoint 143499096578 + 282429536481 z. -/
def route1434 : Chain :=
  ⟨⟨40222714523410, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40222714523410 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 4262206 (mod 8388608): B = 40223224131346 (mod 79164837199872), clock 43, endpoint 47833638221 + 94143178827 z. -/
def route1435 : Chain :=
  ⟨⟨40223224131346, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40223224131346 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 4262695 (mod 8388608): B = 40227838914322 (mod 79164837199872), clock 43, endpoint 47839126142 + 94143178827 z. -/
def route1436 : Chain :=
  ⟨⟨40227838914322, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40227838914322 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 4262717 (mod 8388608): B = 40228046532370 (mod 79164837199872), clock 43, endpoint 15946457681 + 31381059609 z. -/
def route1437 : Chain :=
  ⟨⟨40228046532370, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40228046532370 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 4262888 (mod 8388608): B = 40229660290834 (mod 79164837199872), clock 43, endpoint 430571629172 + 847288609443 z. -/
def route1438 : Chain :=
  ⟨⟨40229660290834, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40229660290834 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 4262912 (mod 8388608): B = 40229886783250 (mod 79164837199872), clock 43, endpoint 1291722159851 + 2541865828329 z. -/
def route1439 : Chain :=
  ⟨⟨40229886783250, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40229886783250 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 4263022 (mod 8388608): B = 40230924873490 (mod 79164837199872), clock 43, endpoint 143528387933 + 282429536481 z. -/
def route1440 : Chain :=
  ⟨⟨40230924873490, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40230924873490 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 4263343 (mod 8388608): B = 40233954209554 (mod 79164837199872), clock 43, endpoint 1772088833 + 3486784401 z. -/
def route1441 : Chain :=
  ⟨⟨40233954209554, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40233954209554 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 4263351 (mod 8388608): B = 40234029707026 (mod 79164837199872), clock 43, endpoint 143539464779 + 282429536481 z. -/
def route1442 : Chain :=
  ⟨⟨40234029707026, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40234029707026 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 4263355 (mod 8388608): B = 40234067455762 (mod 79164837199872), clock 43, endpoint 47846533151 + 94143178827 z. -/
def route1443 : Chain :=
  ⟨⟨40234067455762, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40234067455762 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 4263457 (mod 8388608): B = 40235030048530 (mod 79164837199872), clock 43, endpoint 430629100832 + 847288609443 z. -/
def route1444 : Chain :=
  ⟨⟨40235030048530, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40235030048530 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 4263471 (mod 8388608): B = 40235162169106 (mod 79164837199872), clock 43, endpoint 47847834992 + 94143178827 z. -/
def route1445 : Chain :=
  ⟨⟨40235162169106, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40235162169106 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 4263510 (mod 8388608): B = 40235530219282 (mod 79164837199872), clock 43, endpoint 143544818027 + 282429536481 z. -/
def route1446 : Chain :=
  ⟨⟨40235530219282, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40235530219282 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 4263719 (mod 8388608): B = 40237502590738 (mod 79164837199872), clock 43, endpoint 143551854686 + 282429536481 z. -/
def route1447 : Chain :=
  ⟨⟨40237502590738, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40237502590738 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 4263866 (mod 8388608): B = 40238889856786 (mod 79164837199872), clock 43, endpoint 15950755991 + 31381059609 z. -/
def route1448 : Chain :=
  ⟨⟨40238889856786, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40238889856786 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 4263996 (mod 8388608): B = 40240116690706 (mod 79164837199872), clock 43, endpoint 1292050627049 + 2541865828329 z. -/
def route1449 : Chain :=
  ⟨⟨40240116690706, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40240116690706 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 4264496 (mod 8388608): B = 40244835282706 (mod 79164837199872), clock 43, endpoint 143578014896 + 282429536481 z. -/
def route1450 : Chain :=
  ⟨⟨40244835282706, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40244835282706 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 4264983 (mod 8388608): B = 40249431191314 (mod 79164837199872), clock 43, endpoint 143594411321 + 282429536481 z. -/
def route1451 : Chain :=
  ⟨⟨40249431191314, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40249431191314 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 4265295 (mod 8388608): B = 40252375592722 (mod 79164837199872), clock 43, endpoint 15956101757 + 31381059609 z. -/
def route1452 : Chain :=
  ⟨⟨40252375592722, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40252375592722 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 4266093 (mod 8388608): B = 40259906465554 (mod 79164837199872), clock 43, endpoint 591077297 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨40259906465554, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40259906465554 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 4266142 (mod 8388608): B = 40260368887570 (mod 79164837199872), clock 43, endpoint 430900298378 + 847288609443 z. -/
def route1454 : Chain :=
  ⟨⟨40260368887570, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40260368887570 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 4266680 (mod 8388608): B = 40265446092562 (mod 79164837199872), clock 43, endpoint 143651546300 + 282429536481 z. -/
def route1455 : Chain :=
  ⟨⟨40265446092562, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40265446092562 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 4266697 (mod 8388608): B = 40265606524690 (mod 79164837199872), clock 43, endpoint 47884039553 + 94143178827 z. -/
def route1456 : Chain :=
  ⟨⟨40265606524690, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40265606524690 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 4266782 (mod 8388608): B = 40266408685330 (mod 79164837199872), clock 43, endpoint 143654980457 + 282429536481 z. -/
def route1457 : Chain :=
  ⟨⟨40266408685330, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40266408685330 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 4267081 (mod 8388608): B = 40269230403346 (mod 79164837199872), clock 43, endpoint 47888349086 + 94143178827 z. -/
def route1458 : Chain :=
  ⟨⟨40269230403346, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40269230403346 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 4267219 (mod 8388608): B = 40270532734738 (mod 79164837199872), clock 43, endpoint 47889897824 + 94143178827 z. -/
def route1459 : Chain :=
  ⟨⟨40270532734738, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40270532734738 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 4267313 (mod 8388608): B = 40271419830034 (mod 79164837199872), clock 43, endpoint 15963650921 + 31381059609 z. -/
def route1460 : Chain :=
  ⟨⟨40271419830034, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40271419830034 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 4267826 (mod 8388608): B = 40276261105426 (mod 79164837199872), clock 43, endpoint 1293211170749 + 2541865828329 z. -/
def route1461 : Chain :=
  ⟨⟨40276261105426, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40276261105426 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 4267924 (mod 8388608): B = 40277185949458 (mod 79164837199872), clock 43, endpoint 431080288706 + 847288609443 z. -/
def route1462 : Chain :=
  ⟨⟨40277185949458, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40277185949458 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 4268182 (mod 8388608): B = 40279620742930 (mod 79164837199872), clock 43, endpoint 15966901775 + 31381059609 z. -/
def route1463 : Chain :=
  ⟨⟨40279620742930, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40279620742930 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 4268368 (mod 8388608): B = 40281376059154 (mod 79164837199872), clock 43, endpoint 47902792754 + 94143178827 z. -/
def route1464 : Chain :=
  ⟨⟨40281376059154, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40281376059154 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 4268752 (mod 8388608): B = 40284999937810 (mod 79164837199872), clock 43, endpoint 47907102287 + 94143178827 z. -/
def route1465 : Chain :=
  ⟨⟨40284999937810, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40284999937810 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 4268879 (mod 8388608): B = 40286198460178 (mod 79164837199872), clock 43, endpoint 15969509192 + 31381059609 z. -/
def route1466 : Chain :=
  ⟨⟨40286198460178, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40286198460178 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 4269057 (mod 8388608): B = 40287878278930 (mod 79164837199872), clock 43, endpoint 15970175075 + 31381059609 z. -/
def route1467 : Chain :=
  ⟨⟨40287878278930, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40287878278930 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 4269274 (mod 8388608): B = 40289926147858 (mod 79164837199872), clock 43, endpoint 47912960558 + 94143178827 z. -/
def route1468 : Chain :=
  ⟨⟨40289926147858, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40289926147858 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 4269418 (mod 8388608): B = 40291285102354 (mod 79164837199872), clock 43, endpoint 5323841849 + 10460353203 z. -/
def route1469 : Chain :=
  ⟨⟨40291285102354, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40291285102354 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 4269447 (mod 8388608): B = 40291558780690 (mod 79164837199872), clock 43, endpoint 47914902092 + 94143178827 z. -/
def route1470 : Chain :=
  ⟨⟨40291558780690, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40291558780690 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 4269474 (mod 8388608): B = 40291813584658 (mod 79164837199872), clock 43, endpoint 143745615317 + 282429536481 z. -/
def route1471 : Chain :=
  ⟨⟨40291813584658, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40291813584658 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 4269586 (mod 8388608): B = 40292870549266 (mod 79164837199872), clock 43, endpoint 47916462053 + 94143178827 z. -/
def route1472 : Chain :=
  ⟨⟨40292870549266, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40292870549266 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 4269725 (mod 8388608): B = 40294182317842 (mod 79164837199872), clock 43, endpoint 15972674006 + 31381059609 z. -/
def route1473 : Chain :=
  ⟨⟨40294182317842, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40294182317842 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 4269919 (mod 8388608): B = 40296013131538 (mod 79164837199872), clock 43, endpoint 143760597677 + 282429536481 z. -/
def route1474 : Chain :=
  ⟨⟨40296013131538, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40296013131538 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 4270268 (mod 8388608): B = 40299306708754 (mod 79164837199872), clock 43, endpoint 431317043660 + 847288609443 z. -/
def route1475 : Chain :=
  ⟨⟨40299306708754, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40299306708754 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 4270346 (mod 8388608): B = 40300042809106 (mod 79164837199872), clock 43, endpoint 15974997113 + 31381059609 z. -/
def route1476 : Chain :=
  ⟨⟨40300042809106, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40300042809106 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 4271118 (mod 8388608): B = 40307328315154 (mod 79164837199872), clock 43, endpoint 47933655293 + 94143178827 z. -/
def route1477 : Chain :=
  ⟨⟨40307328315154, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40307328315154 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 4271530 (mod 8388608): B = 40311216434962 (mod 79164837199872), clock 43, endpoint 15979426355 + 31381059609 z. -/
def route1478 : Chain :=
  ⟨⟨40311216434962, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40311216434962 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 4271539 (mod 8388608): B = 40311301369618 (mod 79164837199872), clock 43, endpoint 143815140200 + 282429536481 z. -/
def route1479 : Chain :=
  ⟨⟨40311301369618, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40311301369618 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 4271592 (mod 8388608): B = 40311801540370 (mod 79164837199872), clock 43, endpoint 431450773847 + 847288609443 z. -/
def route1480 : Chain :=
  ⟨⟨40311801540370, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40311801540370 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 4271839 (mod 8388608): B = 40314132524818 (mod 79164837199872), clock 43, endpoint 15980582297 + 31381059609 z. -/
def route1481 : Chain :=
  ⟨⟨40314132524818, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40314132524818 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 4272336 (mod 8388608): B = 40318822805266 (mod 79164837199872), clock 43, endpoint 47947324592 + 94143178827 z. -/
def route1482 : Chain :=
  ⟨⟨40318822805266, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40318822805266 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 4272403 (mod 8388608): B = 40319455096594 (mod 79164837199872), clock 43, endpoint 3883794197735 + 7625597484987 z. -/
def route1483 : Chain :=
  ⟨⟨40319455096594, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40319455096594 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 4272526 (mod 8388608): B = 40320615870226 (mod 79164837199872), clock 43, endpoint 143848370738 + 282429536481 z. -/
def route1484 : Chain :=
  ⟨⟨40320615870226, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40320615870226 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 4272815 (mod 8388608): B = 40323343216402 (mod 79164837199872), clock 43, endpoint 1776025937 + 3486784401 z. -/
def route1485 : Chain :=
  ⟨⟨40323343216402, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40323343216402 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 4272931 (mod 8388608): B = 40324437929746 (mod 79164837199872), clock 43, endpoint 1294758057314 + 2541865828329 z. -/
def route1486 : Chain :=
  ⟨⟨40324437929746, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40324437929746 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 4272942 (mod 8388608): B = 40324541738770 (mod 79164837199872), clock 43, endpoint 431587130156 + 847288609443 z. -/
def route1487 : Chain :=
  ⟨⟨40324541738770, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40324541738770 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 4273094 (mod 8388608): B = 40325976190738 (mod 79164837199872), clock 43, endpoint 143867494289 + 282429536481 z. -/
def route1488 : Chain :=
  ⟨⟨40325976190738, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40325976190738 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 4273606 (mod 8388608): B = 40330808028946 (mod 79164837199872), clock 43, endpoint 143884732421 + 282429536481 z. -/
def route1489 : Chain :=
  ⟨⟨40330808028946, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40330808028946 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 4273686 (mod 8388608): B = 40331563003666 (mod 79164837199872), clock 43, endpoint 143887425878 + 282429536481 z. -/
def route1490 : Chain :=
  ⟨⟨40331563003666, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40331563003666 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 4273897 (mod 8388608): B = 40333554249490 (mod 79164837199872), clock 43, endpoint 5329427033 + 10460353203 z. -/
def route1491 : Chain :=
  ⟨⟨40333554249490, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40333554249490 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 4273994 (mod 8388608): B = 40334469656338 (mod 79164837199872), clock 43, endpoint 143897795696 + 282429536481 z. -/
def route1492 : Chain :=
  ⟨⟨40334469656338, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40334469656338 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 4274249 (mod 8388608): B = 40336876138258 (mod 79164837199872), clock 43, endpoint 431719143266 + 847288609443 z. -/
def route1493 : Chain :=
  ⟨⟨40336876138258, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40336876138258 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 4274390 (mod 8388608): B = 40338206781202 (mod 79164837199872), clock 43, endpoint 47970376103 + 94143178827 z. -/
def route1494 : Chain :=
  ⟨⟨40338206781202, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40338206781202 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 4274510 (mod 8388608): B = 40339339243282 (mod 79164837199872), clock 43, endpoint 1295236516457 + 2541865828329 z. -/
def route1495 : Chain :=
  ⟨⟨40339339243282, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40339339243282 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 4274777 (mod 8388608): B = 40341858971410 (mod 79164837199872), clock 43, endpoint 47974719305 + 94143178827 z. -/
def route1496 : Chain :=
  ⟨⟨40341858971410, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40341858971410 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 4274964 (mod 8388608): B = 40343623724818 (mod 79164837199872), clock 43, endpoint 1295374084814 + 2541865828329 z. -/
def route1497 : Chain :=
  ⟨⟨40343623724818, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40343623724818 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 4274974 (mod 8388608): B = 40343718096658 (mod 79164837199872), clock 43, endpoint 143930790551 + 282429536481 z. -/
def route1498 : Chain :=
  ⟨⟨40343718096658, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40343718096658 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 4275276 (mod 8388608): B = 40346568126226 (mod 79164837199872), clock 43, endpoint 143940958355 + 282429536481 z. -/
def route1499 : Chain :=
  ⟨⟨40346568126226, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40346568126226 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 4275328 (mod 8388608): B = 40347058859794 (mod 79164837199872), clock 43, endpoint 431828127308 + 847288609443 z. -/
def route1500 : Chain :=
  ⟨⟨40347058859794, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40347058859794 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 4275398 (mod 8388608): B = 40347719462674 (mod 79164837199872), clock 43, endpoint 431835197636 + 847288609443 z. -/
def route1501 : Chain :=
  ⟨⟨40347719462674, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40347719462674 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 4275522 (mod 8388608): B = 40348889673490 (mod 79164837199872), clock 43, endpoint 143949240740 + 282429536481 z. -/
def route1502 : Chain :=
  ⟨⟨40348889673490, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40348889673490 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 4275745 (mod 8388608): B = 40350994165522 (mod 79164837199872), clock 43, endpoint 3886832216297 + 7625597484987 z. -/
def route1503 : Chain :=
  ⟨⟨40350994165522, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40350994165522 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 4275798 (mod 8388608): B = 40351494336274 (mod 79164837199872), clock 43, endpoint 143958533168 + 282429536481 z. -/
def route1504 : Chain :=
  ⟨⟨40351494336274, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40351494336274 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 4276009 (mod 8388608): B = 40353485582098 (mod 79164837199872), clock 43, endpoint 143965637165 + 282429536481 z. -/
def route1505 : Chain :=
  ⟨⟨40353485582098, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40353485582098 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 4276063 (mod 8388608): B = 40353995190034 (mod 79164837199872), clock 43, endpoint 47989151750 + 94143178827 z. -/
def route1506 : Chain :=
  ⟨⟨40353995190034, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40353995190034 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 4276207 (mod 8388608): B = 40355354144530 (mod 79164837199872), clock 43, endpoint 5332307537 + 10460353203 z. -/
def route1507 : Chain :=
  ⟨⟨40355354144530, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40355354144530 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 4276355 (mod 8388608): B = 40356750847762 (mod 79164837199872), clock 43, endpoint 143977286369 + 282429536481 z. -/
def route1508 : Chain :=
  ⟨⟨40356750847762, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40356750847762 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 4276424 (mod 8388608): B = 40357402013458 (mod 79164837199872), clock 43, endpoint 1295816485286 + 2541865828329 z. -/
def route1509 : Chain :=
  ⟨⟨40357402013458, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40357402013458 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 4276432 (mod 8388608): B = 40357477510930 (mod 79164837199872), clock 43, endpoint 15997764314 + 31381059609 z. -/
def route1510 : Chain :=
  ⟨⟨40357477510930, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40357477510930 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 4277140 (mod 8388608): B = 40364159037202 (mod 79164837199872), clock 43, endpoint 48001238642 + 94143178827 z. -/
def route1511 : Chain :=
  ⟨⟨40364159037202, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40364159037202 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 4277307 (mod 8388608): B = 40365735046930 (mod 79164837199872), clock 43, endpoint 16001037614 + 31381059609 z. -/
def route1512 : Chain :=
  ⟨⟨40365735046930, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40365735046930 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 4277358 (mod 8388608): B = 40366216343314 (mod 79164837199872), clock 43, endpoint 432033166793 + 847288609443 z. -/
def route1513 : Chain :=
  ⟨⟨40366216343314, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40366216343314 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 4277594 (mod 8388608): B = 40368443518738 (mod 79164837199872), clock 43, endpoint 48006333767 + 94143178827 z. -/
def route1514 : Chain :=
  ⟨⟨40368443518738, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40368443518738 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 4277712 (mod 8388608): B = 40369557106450 (mod 79164837199872), clock 43, endpoint 1296206767343 + 2541865828329 z. -/
def route1515 : Chain :=
  ⟨⟨40369557106450, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40369557106450 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 4277836 (mod 8388608): B = 40370727317266 (mod 79164837199872), clock 43, endpoint 48009049670 + 94143178827 z. -/
def route1516 : Chain :=
  ⟨⟨40370727317266, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40370727317266 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 4278078 (mod 8388608): B = 40373011115794 (mod 79164837199872), clock 43, endpoint 432105890159 + 847288609443 z. -/
def route1517 : Chain :=
  ⟨⟨40373011115794, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40373011115794 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 4278186 (mod 8388608): B = 40374030331666 (mod 79164837199872), clock 43, endpoint 48012977630 + 94143178827 z. -/
def route1518 : Chain :=
  ⟨⟨40374030331666, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40374030331666 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 4278258 (mod 8388608): B = 40374709808914 (mod 79164837199872), clock 43, endpoint 144041357000 + 282429536481 z. -/
def route1519 : Chain :=
  ⟨⟨40374709808914, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40374709808914 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 4278749 (mod 8388608): B = 40379343466258 (mod 79164837199872), clock 43, endpoint 48019296035 + 94143178827 z. -/
def route1520 : Chain :=
  ⟨⟨40379343466258, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40379343466258 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 4278858 (mod 8388608): B = 40380372119314 (mod 79164837199872), clock 43, endpoint 48020519312 + 94143178827 z. -/
def route1521 : Chain :=
  ⟨⟨40380372119314, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40380372119314 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 4278881 (mod 8388608): B = 40380589174546 (mod 79164837199872), clock 43, endpoint 48020777435 + 94143178827 z. -/
def route1522 : Chain :=
  ⟨⟨40380589174546, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40380589174546 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 4279256 (mod 8388608): B = 40384128118546 (mod 79164837199872), clock 43, endpoint 144074957888 + 282429536481 z. -/
def route1523 : Chain :=
  ⟨⟨40384128118546, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40384128118546 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 4279403 (mod 8388608): B = 40385515384594 (mod 79164837199872), clock 43, endpoint 48026635706 + 94143178827 z. -/
def route1524 : Chain :=
  ⟨⟨40385515384594, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40385515384594 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 4279809 (mod 8388608): B = 40389346881298 (mod 79164837199872), clock 43, endpoint 16010397380 + 31381059609 z. -/
def route1525 : Chain :=
  ⟨⟨40389346881298, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40389346881298 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 4279952 (mod 8388608): B = 40390696398610 (mod 79164837199872), clock 43, endpoint 144098390972 + 282429536481 z. -/
def route1526 : Chain :=
  ⟨⟨40390696398610, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40390696398610 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 4280290 (mod 8388608): B = 40393886166802 (mod 79164837199872), clock 43, endpoint 144109770833 + 282429536481 z. -/
def route1527 : Chain :=
  ⟨⟨40393886166802, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40393886166802 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 4280525 (mod 8388608): B = 40396103905042 (mod 79164837199872), clock 43, endpoint 48039227624 + 94143178827 z. -/
def route1528 : Chain :=
  ⟨⟨40396103905042, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40396103905042 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 4280687 (mod 8388608): B = 40397632728850 (mod 79164837199872), clock 43, endpoint 16013681903 + 31381059609 z. -/
def route1529 : Chain :=
  ⟨⟨40397632728850, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40397632728850 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 4281074 (mod 8388608): B = 40401284919058 (mod 79164837199872), clock 43, endpoint 48045388907 + 94143178827 z. -/
def route1530 : Chain :=
  ⟨⟨40401284919058, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40401284919058 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 4281627 (mod 8388608): B = 40406503681810 (mod 79164837199872), clock 43, endpoint 144154785248 + 282429536481 z. -/
def route1531 : Chain :=
  ⟨⟨40406503681810, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40406503681810 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 4281929 (mod 8388608): B = 40409353711378 (mod 79164837199872), clock 43, endpoint 144164953055 + 282429536481 z. -/
def route1532 : Chain :=
  ⟨⟨40409353711378, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40409353711378 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 4282082 (mod 8388608): B = 40410797600530 (mod 79164837199872), clock 43, endpoint 432510312872 + 847288609443 z. -/
def route1533 : Chain :=
  ⟨⟨40410797600530, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40410797600530 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 4282132 (mod 8388608): B = 40411269459730 (mod 79164837199872), clock 43, endpoint 432515363102 + 847288609443 z. -/
def route1534 : Chain :=
  ⟨⟨40411269459730, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40411269459730 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 4282484 (mod 8388608): B = 40414591348498 (mod 79164837199872), clock 43, endpoint 432550916747 + 847288609443 z. -/
def route1535 : Chain :=
  ⟨⟨40414591348498, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40414591348498 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 4282499 (mod 8388608): B = 40414732906258 (mod 79164837199872), clock 43, endpoint 432552431819 + 847288609443 z. -/
def route1536 : Chain :=
  ⟨⟨40414732906258, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40414732906258 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 4282701 (mod 8388608): B = 40416639217426 (mod 79164837199872), clock 43, endpoint 5340405368 + 10460353203 z. -/
def route1537 : Chain :=
  ⟨⟨40416639217426, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40416639217426 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 4282812 (mod 8388608): B = 40417686744850 (mod 79164837199872), clock 43, endpoint 432584046281 + 847288609443 z. -/
def route1538 : Chain :=
  ⟨⟨40417686744850, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40417686744850 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 4283352 (mod 8388608): B = 40422782824210 (mod 79164837199872), clock 43, endpoint 1297915766417 + 2541865828329 z. -/
def route1539 : Chain :=
  ⟨⟨40422782824210, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40422782824210 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 4283609 (mod 8388608): B = 40425208180498 (mod 79164837199872), clock 43, endpoint 16024612853 + 31381059609 z. -/
def route1540 : Chain :=
  ⟨⟨40425208180498, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40425208180498 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 4283972 (mod 8388608): B = 40428633878290 (mod 79164837199872), clock 43, endpoint 432701211701 + 847288609443 z. -/
def route1541 : Chain :=
  ⟨⟨40428633878290, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40428633878290 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 4284030 (mod 8388608): B = 40429181234962 (mod 79164837199872), clock 43, endpoint 3894363629750 + 7625597484987 z. -/
def route1542 : Chain :=
  ⟨⟨40429181234962, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40429181234962 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 4284416 (mod 8388608): B = 40432823987986 (mod 79164837199872), clock 43, endpoint 48082895309 + 94143178827 z. -/
def route1543 : Chain :=
  ⟨⟨40432823987986, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40432823987986 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 4284476 (mod 8388608): B = 40433390219026 (mod 79164837199872), clock 43, endpoint 432752118056 + 847288609443 z. -/
def route1544 : Chain :=
  ⟨⟨40433390219026, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40433390219026 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 4284547 (mod 8388608): B = 40434060259090 (mod 79164837199872), clock 43, endpoint 144253096463 + 282429536481 z. -/
def route1545 : Chain :=
  ⟨⟨40434060259090, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40434060259090 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 4284783 (mod 8388608): B = 40436287434514 (mod 79164837199872), clock 43, endpoint 48087014060 + 94143178827 z. -/
def route1546 : Chain :=
  ⟨⟨40436287434514, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40436287434514 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 4284800 (mod 8388608): B = 40436447866642 (mod 79164837199872), clock 43, endpoint 48087204842 + 94143178827 z. -/
def route1547 : Chain :=
  ⟨⟨40436447866642, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40436447866642 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 4285102 (mod 8388608): B = 40439297896210 (mod 79164837199872), clock 43, endpoint 16030198037 + 31381059609 z. -/
def route1548 : Chain :=
  ⟨⟨40439297896210, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40439297896210 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 4285392 (mod 8388608): B = 40442034679570 (mod 79164837199872), clock 43, endpoint 48093848705 + 94143178827 z. -/
def route1549 : Chain :=
  ⟨⟨40442034679570, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40442034679570 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 4286017 (mod 8388608): B = 40447932919570 (mod 79164837199872), clock 43, endpoint 48100862918 + 94143178827 z. -/
def route1550 : Chain :=
  ⟨⟨40447932919570, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40447932919570 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 4286052 (mod 8388608): B = 40448263221010 (mod 79164837199872), clock 43, endpoint 48101255714 + 94143178827 z. -/
def route1551 : Chain :=
  ⟨⟨40448263221010, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40448263221010 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 4286288 (mod 8388608): B = 40450490396434 (mod 79164837199872), clock 43, endpoint 144311712842 + 282429536481 z. -/
def route1552 : Chain :=
  ⟨⟨40450490396434, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40450490396434 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 4286569 (mod 8388608): B = 40453142245138 (mod 79164837199872), clock 43, endpoint 16035685958 + 31381059609 z. -/
def route1553 : Chain :=
  ⟨⟨40453142245138, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40453142245138 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 4287122 (mod 8388608): B = 40458361007890 (mod 79164837199872), clock 43, endpoint 5345918228 + 10460353203 z. -/
def route1554 : Chain :=
  ⟨⟨40458361007890, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40458361007890 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 4287257 (mod 8388608): B = 40459635027730 (mod 79164837199872), clock 43, endpoint 144344337356 + 282429536481 z. -/
def route1555 : Chain :=
  ⟨⟨40459635027730, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40459635027730 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 4287306 (mod 8388608): B = 40460097449746 (mod 79164837199872), clock 43, endpoint 48115329032 + 94143178827 z. -/
def route1556 : Chain :=
  ⟨⟨40460097449746, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40460097449746 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 4287635 (mod 8388608): B = 40463202283282 (mod 79164837199872), clock 43, endpoint 433071191819 + 847288609443 z. -/
def route1557 : Chain :=
  ⟨⟨40463202283282, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40463202283282 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 4288188 (mod 8388608): B = 40468421046034 (mod 79164837199872), clock 43, endpoint 433127047403 + 847288609443 z. -/
def route1558 : Chain :=
  ⟨⟨40468421046034, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40468421046034 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 4288295 (mod 8388608): B = 40469430824722 (mod 79164837199872), clock 43, endpoint 1299413564714 + 2541865828329 z. -/
def route1559 : Chain :=
  ⟨⟨40469430824722, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40469430824722 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 4288861 (mod 8388608): B = 40474772270866 (mod 79164837199872), clock 43, endpoint 16044260132 + 31381059609 z. -/
def route1560 : Chain :=
  ⟨⟨40474772270866, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40474772270866 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 4289214 (mod 8388608): B = 40478103596818 (mod 79164837199872), clock 43, endpoint 16045580675 + 31381059609 z. -/
def route1561 : Chain :=
  ⟨⟨40478103596818, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40478103596818 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 4289619 (mod 8388608): B = 40481925656338 (mod 79164837199872), clock 43, endpoint 144423861698 + 282429536481 z. -/
def route1562 : Chain :=
  ⟨⟨40481925656338, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40481925656338 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 4290020 (mod 8388608): B = 40485709967122 (mod 79164837199872), clock 43, endpoint 48145787552 + 94143178827 z. -/
def route1563 : Chain :=
  ⟨⟨40485709967122, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40485709967122 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 4290610 (mod 8388608): B = 40491277905682 (mod 79164837199872), clock 43, endpoint 433371680723 + 847288609443 z. -/
def route1564 : Chain :=
  ⟨⟨40491277905682, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40491277905682 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 4291277 (mod 8388608): B = 40497572507410 (mod 79164837199872), clock 43, endpoint 48159894539 + 94143178827 z. -/
def route1565 : Chain :=
  ⟨⟨40497572507410, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40497572507410 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 4291554 (mod 8388608): B = 40500186607378 (mod 79164837199872), clock 43, endpoint 48163003238 + 94143178827 z. -/
def route1566 : Chain :=
  ⟨⟨40500186607378, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40500186607378 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 4291657 (mod 8388608): B = 40501158637330 (mod 79164837199872), clock 43, endpoint 48164159180 + 94143178827 z. -/
def route1567 : Chain :=
  ⟨⟨40501158637330, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40501158637330 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 4291927 (mod 8388608): B = 40503706677010 (mod 79164837199872), clock 43, endpoint 144501567959 + 282429536481 z. -/
def route1568 : Chain :=
  ⟨⟨40503706677010, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40503706677010 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 4292022 (mod 8388608): B = 40504603209490 (mod 79164837199872), clock 43, endpoint 144504766442 + 282429536481 z. -/
def route1569 : Chain :=
  ⟨⟨40504603209490, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40504603209490 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 4292509 (mod 8388608): B = 40509199118098 (mod 79164837199872), clock 43, endpoint 1300690465805 + 2541865828329 z. -/
def route1570 : Chain :=
  ⟨⟨40509199118098, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40509199118098 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 4293587 (mod 8388608): B = 40519372402450 (mod 79164837199872), clock 43, endpoint 144557457212 + 282429536481 z. -/
def route1571 : Chain :=
  ⟨⟨40519372402450, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40519372402450 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 4294177 (mod 8388608): B = 40524940341010 (mod 79164837199872), clock 43, endpoint 433731964391 + 847288609443 z. -/
def route1572 : Chain :=
  ⟨⟨40524940341010, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40524940341010 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 4294337 (mod 8388608): B = 40526450290450 (mod 79164837199872), clock 43, endpoint 48194236127 + 94143178827 z. -/
def route1573 : Chain :=
  ⟨⟨40526450290450, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40526450290450 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 4294352 (mod 8388608): B = 40526591848210 (mod 79164837199872), clock 43, endpoint 1301248920629 + 2541865828329 z. -/
def route1574 : Chain :=
  ⟨⟨40526591848210, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40526591848210 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 4294466 (mod 8388608): B = 40527667687186 (mod 79164837199872), clock 43, endpoint 16065227954 + 31381059609 z. -/
def route1575 : Chain :=
  ⟨⟨40527667687186, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40527667687186 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 4294516 (mod 8388608): B = 40528139546386 (mod 79164837199872), clock 43, endpoint 433766204975 + 847288609443 z. -/
def route1576 : Chain :=
  ⟨⟨40528139546386, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40528139546386 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 4294894 (mod 8388608): B = 40531706801938 (mod 79164837199872), clock 43, endpoint 48200487194 + 94143178827 z. -/
def route1577 : Chain :=
  ⟨⟨40531706801938, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40531706801938 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 4295128 (mod 8388608): B = 40533915102994 (mod 79164837199872), clock 43, endpoint 16067704439 + 31381059609 z. -/
def route1578 : Chain :=
  ⟨⟨40533915102994, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40533915102994 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 4295252 (mod 8388608): B = 40535085313810 (mod 79164837199872), clock 43, endpoint 433840544414 + 847288609443 z. -/
def route1579 : Chain :=
  ⟨⟨40535085313810, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40535085313810 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 4295292 (mod 8388608): B = 40535462801170 (mod 79164837199872), clock 43, endpoint 144614861534 + 282429536481 z. -/
def route1580 : Chain :=
  ⟨⟨40535462801170, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40535462801170 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 4295325 (mod 8388608): B = 40535774228242 (mod 79164837199872), clock 43, endpoint 48205324199 + 94143178827 z. -/
def route1581 : Chain :=
  ⟨⟨40535774228242, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40535774228242 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 4295870 (mod 8388608): B = 40540917493522 (mod 79164837199872), clock 43, endpoint 48211440590 + 94143178827 z. -/
def route1582 : Chain :=
  ⟨⟨40540917493522, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40540917493522 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 4296605 (mod 8388608): B = 40547853823762 (mod 79164837199872), clock 43, endpoint 48219689306 + 94143178827 z. -/
def route1583 : Chain :=
  ⟨⟨40547853823762, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40547853823762 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 4296833 (mod 8388608): B = 40550005501714 (mod 79164837199872), clock 43, endpoint 5358027566 + 10460353203 z. -/
def route1584 : Chain :=
  ⟨⟨40550005501714, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40550005501714 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 4296971 (mod 8388608): B = 40551307833106 (mod 79164837199872), clock 43, endpoint 16074598943 + 31381059609 z. -/
def route1585 : Chain :=
  ⟨⟨40551307833106, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40551307833106 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 4297181 (mod 8388608): B = 40553289641746 (mod 79164837199872), clock 43, endpoint 16075384535 + 31381059609 z. -/
def route1586 : Chain :=
  ⟨⟨40553289641746, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40553289641746 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 4297417 (mod 8388608): B = 40555516817170 (mod 79164837199872), clock 43, endpoint 144686406512 + 282429536481 z. -/
def route1587 : Chain :=
  ⟨⟨40555516817170, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40555516817170 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 4297451 (mod 8388608): B = 40555837681426 (mod 79164837199872), clock 43, endpoint 144687551231 + 282429536481 z. -/
def route1588 : Chain :=
  ⟨⟨40555837681426, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40555837681426 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 4297611 (mod 8388608): B = 40557347630866 (mod 79164837199872), clock 43, endpoint 48230979383 + 94143178827 z. -/
def route1589 : Chain :=
  ⟨⟨40557347630866, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40557347630866 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 4298219 (mod 8388608): B = 40563085438738 (mod 79164837199872), clock 43, endpoint 144713408429 + 282429536481 z. -/
def route1590 : Chain :=
  ⟨⟨40563085438738, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40563085438738 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 4298384 (mod 8388608): B = 40564642574098 (mod 79164837199872), clock 43, endpoint 434156891051 + 847288609443 z. -/
def route1591 : Chain :=
  ⟨⟨40564642574098, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40564642574098 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 4298739 (mod 8388608): B = 40567992774418 (mod 79164837199872), clock 43, endpoint 144730915904 + 282429536481 z. -/
def route1592 : Chain :=
  ⟨⟨40567992774418, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40567992774418 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 4299234 (mod 8388608): B = 40572664180498 (mod 79164837199872), clock 43, endpoint 16083064631 + 31381059609 z. -/
def route1593 : Chain :=
  ⟨⟨40572664180498, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40572664180498 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 4299594 (mod 8388608): B = 40576061566738 (mod 79164837199872), clock 43, endpoint 434279106713 + 847288609443 z. -/
def route1594 : Chain :=
  ⟨⟨40576061566738, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40576061566738 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 4299699 (mod 8388608): B = 40577052471058 (mod 79164837199872), clock 43, endpoint 48254412467 + 94143178827 z. -/
def route1595 : Chain :=
  ⟨⟨40577052471058, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40577052471058 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 4300175 (mod 8388608): B = 40581544570642 (mod 79164837199872), clock 43, endpoint 5362194944 + 10460353203 z. -/
def route1596 : Chain :=
  ⟨⟨40581544570642, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40581544570642 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 4300313 (mod 8388608): B = 40582846902034 (mod 79164837199872), clock 43, endpoint 16087101077 + 31381059609 z. -/
def route1597 : Chain :=
  ⟨⟨40582846902034, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40582846902034 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 4300434 (mod 8388608): B = 40583988801298 (mod 79164837199872), clock 43, endpoint 48262661183 + 94143178827 z. -/
def route1598 : Chain :=
  ⟨⟨40583988801298, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40583988801298 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 4300548 (mod 8388608): B = 40585064640274 (mod 79164837199872), clock 43, endpoint 1303126395491 + 2541865828329 z. -/
def route1599 : Chain :=
  ⟨⟨40585064640274, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40585064640274 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 4300569 (mod 8388608): B = 40585262821138 (mod 79164837199872), clock 43, endpoint 48264176252 + 94143178827 z. -/
def route1600 : Chain :=
  ⟨⟨40585262821138, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40585262821138 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 4301200 (mod 8388608): B = 40591217684242 (mod 79164837199872), clock 43, endpoint 434441320211 + 847288609443 z. -/
def route1601 : Chain :=
  ⟨⟨40591217684242, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40591217684242 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 4301211 (mod 8388608): B = 40591321493266 (mod 79164837199872), clock 43, endpoint 144814143755 + 282429536481 z. -/
def route1602 : Chain :=
  ⟨⟨40591321493266, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40591321493266 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 4301647 (mod 8388608): B = 40595436105490 (mod 79164837199872), clock 43, endpoint 434486469305 + 847288609443 z. -/
def route1603 : Chain :=
  ⟨⟨40595436105490, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40595436105490 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 4301918 (mod 8388608): B = 40597993582354 (mod 79164837199872), clock 43, endpoint 144837947189 + 282429536481 z. -/
def route1604 : Chain :=
  ⟨⟨40597993582354, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40597993582354 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 4302052 (mod 8388608): B = 40599258165010 (mod 79164837199872), clock 43, endpoint 434527376192 + 847288609443 z. -/
def route1605 : Chain :=
  ⟨⟨40599258165010, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40599258165010 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 4302068 (mod 8388608): B = 40599409159954 (mod 79164837199872), clock 43, endpoint 1303586976800 + 2541865828329 z. -/
def route1606 : Chain :=
  ⟨⟨40599409159954, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40599409159954 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 4302162 (mod 8388608): B = 40600296255250 (mod 79164837199872), clock 43, endpoint 16094018027 + 31381059609 z. -/
def route1607 : Chain :=
  ⟨⟨40600296255250, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40600296255250 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 4302164 (mod 8388608): B = 40600315129618 (mod 79164837199872), clock 43, endpoint 434538688715 + 847288609443 z. -/
def route1608 : Chain :=
  ⟨⟨40600315129618, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40600315129618 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 4302194 (mod 8388608): B = 40600598245138 (mod 79164837199872), clock 43, endpoint 16094137736 + 31381059609 z. -/
def route1609 : Chain :=
  ⟨⟨40600598245138, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40600598245138 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 4302657 (mod 8388608): B = 40604967661330 (mod 79164837199872), clock 43, endpoint 48287609336 + 94143178827 z. -/
def route1610 : Chain :=
  ⟨⟨40604967661330, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40604967661330 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 4302695 (mod 8388608): B = 40605326274322 (mod 79164837199872), clock 43, endpoint 5365337312 + 10460353203 z. -/
def route1611 : Chain :=
  ⟨⟨40605326274322, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40605326274322 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 4302762 (mod 8388608): B = 40605958565650 (mod 79164837199872), clock 43, endpoint 48288787724 + 94143178827 z. -/
def route1612 : Chain :=
  ⟨⟨40605958565650, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40605958565650 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 4302850 (mod 8388608): B = 40606789037842 (mod 79164837199872), clock 43, endpoint 144869325977 + 282429536481 z. -/
def route1613 : Chain :=
  ⟨⟨40606789037842, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40606789037842 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 4303079 (mod 8388608): B = 40608950152978 (mod 79164837199872), clock 43, endpoint 48292345334 + 94143178827 z. -/
def route1614 : Chain :=
  ⟨⟨40608950152978, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40608950152978 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 4303690 (mod 8388608): B = 40614716272402 (mod 79164837199872), clock 43, endpoint 16099734143 + 31381059609 z. -/
def route1615 : Chain :=
  ⟨⟨40614716272402, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40614716272402 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 4303773 (mod 8388608): B = 40615499558674 (mod 79164837199872), clock 43, endpoint 48300133916 + 94143178827 z. -/
def route1616 : Chain :=
  ⟨⟨40615499558674, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40615499558674 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 4303838 (mod 8388608): B = 40616112975634 (mod 79164837199872), clock 43, endpoint 434707770539 + 847288609443 z. -/
def route1617 : Chain :=
  ⟨⟨40616112975634, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40616112975634 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 4304100 (mod 8388608): B = 40618585517842 (mod 79164837199872), clock 43, endpoint 144911411255 + 282429536481 z. -/
def route1618 : Chain :=
  ⟨⟨40618585517842, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40618585517842 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 4304712 (mod 8388608): B = 40624361074450 (mod 79164837199872), clock 43, endpoint 48310672070 + 94143178827 z. -/
def route1619 : Chain :=
  ⟨⟨40624361074450, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40624361074450 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 4305049 (mod 8388608): B = 40627541405458 (mod 79164837199872), clock 43, endpoint 16104818045 + 31381059609 z. -/
def route1620 : Chain :=
  ⟨⟨40627541405458, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40627541405458 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 4305121 (mod 8388608): B = 40628220882706 (mod 79164837199872), clock 43, endpoint 144945786512 + 282429536481 z. -/
def route1621 : Chain :=
  ⟨⟨40628220882706, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40628220882706 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 4305238 (mod 8388608): B = 40629325033234 (mod 79164837199872), clock 43, endpoint 434849177081 + 847288609443 z. -/
def route1622 : Chain :=
  ⟨⟨40629325033234, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40629325033234 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 4305667 (mod 8388608): B = 40633373585170 (mod 79164837199872), clock 43, endpoint 144964169363 + 282429536481 z. -/
def route1623 : Chain :=
  ⟨⟨40633373585170, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40633373585170 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 4305995 (mod 8388608): B = 40636468981522 (mod 79164837199872), clock 43, endpoint 144975212540 + 282429536481 z. -/
def route1624 : Chain :=
  ⟨⟨40636468981522, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40636468981522 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 4306023 (mod 8388608): B = 40636733222674 (mod 79164837199872), clock 43, endpoint 16108461695 + 31381059609 z. -/
def route1625 : Chain :=
  ⟨⟨40636733222674, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40636733222674 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 4306339 (mod 8388608): B = 40639715372818 (mod 79164837199872), clock 43, endpoint 144986794409 + 282429536481 z. -/
def route1626 : Chain :=
  ⟨⟨40639715372818, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40639715372818 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 4306363 (mod 8388608): B = 40639941865234 (mod 79164837199872), clock 43, endpoint 144987602447 + 282429536481 z. -/
def route1627 : Chain :=
  ⟨⟨40639941865234, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40639941865234 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 4306500 (mod 8388608): B = 40641234759442 (mod 79164837199872), clock 43, endpoint 434976644978 + 847288609443 z. -/
def route1628 : Chain :=
  ⟨⟨40641234759442, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40641234759442 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 4306646 (mod 8388608): B = 40642612588306 (mod 79164837199872), clock 43, endpoint 434991391661 + 847288609443 z. -/
def route1629 : Chain :=
  ⟨⟨40642612588306, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40642612588306 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 4307217 (mod 8388608): B = 40648001220370 (mod 79164837199872), clock 43, endpoint 48338785037 + 94143178827 z. -/
def route1630 : Chain :=
  ⟨⟨40648001220370, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40648001220370 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 4307241 (mod 8388608): B = 40648227712786 (mod 79164837199872), clock 43, endpoint 5371006043 + 10460353203 z. -/
def route1631 : Chain :=
  ⟨⟨40648227712786, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40648227712786 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 4307372 (mod 8388608): B = 40649463983890 (mod 79164837199872), clock 43, endpoint 145021573685 + 282429536481 z. -/
def route1632 : Chain :=
  ⟨⟨40649463983890, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40649463983890 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 4307408 (mod 8388608): B = 40649803722514 (mod 79164837199872), clock 43, endpoint 145022785742 + 282429536481 z. -/
def route1633 : Chain :=
  ⟨⟨40649803722514, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40649803722514 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 4307442 (mod 8388608): B = 40650124586770 (mod 79164837199872), clock 43, endpoint 145023930461 + 282429536481 z. -/
def route1634 : Chain :=
  ⟨⟨40650124586770, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40650124586770 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 4307767 (mod 8388608): B = 40653191671570 (mod 79164837199872), clock 43, endpoint 16114985849 + 31381059609 z. -/
def route1635 : Chain :=
  ⟨⟨40653191671570, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40653191671570 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 4308194 (mod 8388608): B = 40657221349138 (mod 79164837199872), clock 43, endpoint 48349749656 + 94143178827 z. -/
def route1636 : Chain :=
  ⟨⟨40657221349138, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40657221349138 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 4308259 (mod 8388608): B = 40657834766098 (mod 79164837199872), clock 43, endpoint 435154312199 + 847288609443 z. -/
def route1637 : Chain :=
  ⟨⟨40657834766098, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40657834766098 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 4308297 (mod 8388608): B = 40658193379090 (mod 79164837199872), clock 43, endpoint 48350905598 + 94143178827 z. -/
def route1638 : Chain :=
  ⟨⟨40658193379090, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40658193379090 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 4308320 (mod 8388608): B = 40658410434322 (mod 79164837199872), clock 43, endpoint 5372351525 + 10460353203 z. -/
def route1639 : Chain :=
  ⟨⟨40658410434322, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40658410434322 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 4308398 (mod 8388608): B = 40659146534674 (mod 79164837199872), clock 43, endpoint 35248636499708 + 68630377364883 z. -/
def route1640 : Chain :=
  ⟨⟨40659146534674, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40659146534674 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 4308526 (mod 8388608): B = 40660354494226 (mod 79164837199872), clock 43, endpoint 435181280447 + 847288609443 z. -/
def route1641 : Chain :=
  ⟨⟨40660354494226, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40660354494226 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 4308681 (mod 8388608): B = 40661817257746 (mod 79164837199872), clock 43, endpoint 48355215131 + 94143178827 z. -/
def route1642 : Chain :=
  ⟨⟨40661817257746, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40661817257746 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 4308703 (mod 8388608): B = 40662024875794 (mod 79164837199872), clock 43, endpoint 16118487344 + 31381059609 z. -/
def route1643 : Chain :=
  ⟨⟨40662024875794, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40662024875794 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 4308868 (mod 8388608): B = 40663582011154 (mod 79164837199872), clock 43, endpoint 1305647472134 + 2541865828329 z. -/
def route1644 : Chain :=
  ⟨⟨40663582011154, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40663582011154 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 4308923 (mod 8388608): B = 40664101056274 (mod 79164837199872), clock 43, endpoint 48357931034 + 94143178827 z. -/
def route1645 : Chain :=
  ⟨⟨40664101056274, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40664101056274 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 4309236 (mod 8388608): B = 40667054894866 (mod 79164837199872), clock 43, endpoint 48361443752 + 94143178827 z. -/
def route1646 : Chain :=
  ⟨⟨40667054894866, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40667054894866 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 4309427 (mod 8388608): B = 40668857397010 (mod 79164837199872), clock 43, endpoint 435272285657 + 847288609443 z. -/
def route1647 : Chain :=
  ⟨⟨40668857397010, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40668857397010 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 4309705 (mod 8388608): B = 40671480934162 (mod 79164837199872), clock 43, endpoint 145100121653 + 282429536481 z. -/
def route1648 : Chain :=
  ⟨⟨40671480934162, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40671480934162 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 4309891 (mod 8388608): B = 40673236250386 (mod 79164837199872), clock 43, endpoint 435319151825 + 847288609443 z. -/
def route1649 : Chain :=
  ⟨⟨40673236250386, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40673236250386 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 4310247 (mod 8388608): B = 40676595887890 (mod 79164837199872), clock 43, endpoint 48372789944 + 94143178827 z. -/
def route1650 : Chain :=
  ⟨⟨40676595887890, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40676595887890 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 4310839 (mod 8388608): B = 40682182700818 (mod 79164837199872), clock 43, endpoint 48379433807 + 94143178827 z. -/
def route1651 : Chain :=
  ⟨⟨40682182700818, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40682182700818 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 4311369 (mod 8388608): B = 40687184408338 (mod 79164837199872), clock 43, endpoint 435468436733 + 847288609443 z. -/
def route1652 : Chain :=
  ⟨⟨40687184408338, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40687184408338 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 4311482 (mod 8388608): B = 40688250810130 (mod 79164837199872), clock 43, endpoint 145159950089 + 282429536481 z. -/
def route1653 : Chain :=
  ⟨⟨40688250810130, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40688250810130 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 4312058 (mod 8388608): B = 40693686628114 (mod 79164837199872), clock 43, endpoint 48393114329 + 94143178827 z. -/
def route1654 : Chain :=
  ⟨⟨40693686628114, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40693686628114 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 4312385 (mod 8388608): B = 40696772587282 (mod 79164837199872), clock 43, endpoint 145190352494 + 282429536481 z. -/
def route1655 : Chain :=
  ⟨⟨40696772587282, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40696772587282 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 4312683 (mod 8388608): B = 40699584868114 (mod 79164837199872), clock 43, endpoint 48400128542 + 94143178827 z. -/
def route1656 : Chain :=
  ⟨⟨40699584868114, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40699584868114 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 4312881 (mod 8388608): B = 40701453430546 (mod 79164837199872), clock 43, endpoint 1792679654 + 3486784401 z. -/
def route1657 : Chain :=
  ⟨⟨40701453430546, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40701453430546 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 4313258 (mod 8388608): B = 40705011248914 (mod 79164837199872), clock 43, endpoint 145219744856 + 282429536481 z. -/
def route1658 : Chain :=
  ⟨⟨40705011248914, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40705011248914 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 4313344 (mod 8388608): B = 40705822846738 (mod 79164837199872), clock 43, endpoint 48407546774 + 94143178827 z. -/
def route1659 : Chain :=
  ⟨⟨40705822846738, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40705822846738 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 4313499 (mod 8388608): B = 40707285610258 (mod 79164837199872), clock 43, endpoint 145227858896 + 282429536481 z. -/
def route1660 : Chain :=
  ⟨⟨40707285610258, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40707285610258 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 4313707 (mod 8388608): B = 40709248544530 (mod 79164837199872), clock 43, endpoint 11764023812786 + 22876792454961 z. -/
def route1661 : Chain :=
  ⟨⟨40709248544530, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40709248544530 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 4313762 (mod 8388608): B = 40709767589650 (mod 79164837199872), clock 43, endpoint 48412237880 + 94143178827 z. -/
def route1662 : Chain :=
  ⟨⟨40709767589650, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40709767589650 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 4313844 (mod 8388608): B = 40710541438738 (mod 79164837199872), clock 43, endpoint 435718423298 + 847288609443 z. -/
def route1663 : Chain :=
  ⟨⟨40710541438738, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40710541438738 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 4314214 (mod 8388608): B = 40714033196818 (mod 79164837199872), clock 43, endpoint 48417310559 + 94143178827 z. -/
def route1664 : Chain :=
  ⟨⟨40714033196818, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40714033196818 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 4314354 (mod 8388608): B = 40715354402578 (mod 79164837199872), clock 43, endpoint 48418881743 + 94143178827 z. -/
def route1665 : Chain :=
  ⟨⟨40715354402578, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40715354402578 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 4314908 (mod 8388608): B = 40720582602514 (mod 79164837199872), clock 43, endpoint 435825892271 + 847288609443 z. -/
def route1666 : Chain :=
  ⟨⟨40720582602514, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40720582602514 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 4315198 (mod 8388608): B = 40723319385874 (mod 79164837199872), clock 43, endpoint 435855183626 + 847288609443 z. -/
def route1667 : Chain :=
  ⟨⟨40723319385874, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40723319385874 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 4315386 (mod 8388608): B = 40725093576466 (mod 79164837199872), clock 43, endpoint 5381162624 + 10460353203 z. -/
def route1668 : Chain :=
  ⟨⟨40725093576466, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40725093576466 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 4315855 (mod 8388608): B = 40729519615762 (mod 79164837199872), clock 43, endpoint 48435727079 + 94143178827 z. -/
def route1669 : Chain :=
  ⟨⟨40729519615762, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40729519615762 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 4315903 (mod 8388608): B = 40729972600594 (mod 79164837199872), clock 43, endpoint 145308797309 + 282429536481 z. -/
def route1670 : Chain :=
  ⟨⟨40729972600594, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40729972600594 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 4316686 (mod 8388608): B = 40737361915666 (mod 79164837199872), clock 43, endpoint 48445053176 + 94143178827 z. -/
def route1671 : Chain :=
  ⟨⟨40737361915666, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40737361915666 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 4316953 (mod 8388608): B = 40739881643794 (mod 79164837199872), clock 43, endpoint 16149349883 + 31381059609 z. -/
def route1672 : Chain :=
  ⟨⟨40739881643794, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40739881643794 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 4317136 (mod 8388608): B = 40741608648466 (mod 79164837199872), clock 43, endpoint 436050930683 + 847288609443 z. -/
def route1673 : Chain :=
  ⟨⟨40741608648466, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40741608648466 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 4317163 (mod 8388608): B = 40741863452434 (mod 79164837199872), clock 43, endpoint 16150135475 + 31381059609 z. -/
def route1674 : Chain :=
  ⟨⟨40741863452434, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40741863452434 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 4317201 (mod 8388608): B = 40742222065426 (mod 79164837199872), clock 43, endpoint 16150277630 + 31381059609 z. -/
def route1675 : Chain :=
  ⟨⟨40742222065426, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40742222065426 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 4317328 (mod 8388608): B = 40743420587794 (mod 79164837199872), clock 43, endpoint 145356774527 + 282429536481 z. -/
def route1676 : Chain :=
  ⟨⟨40743420587794, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40743420587794 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 4317545 (mod 8388608): B = 40745468456722 (mod 79164837199872), clock 43, endpoint 16151564504 + 31381059609 z. -/
def route1677 : Chain :=
  ⟨⟨40745468456722, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40745468456722 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 4317827 (mod 8388608): B = 40748129742610 (mod 79164837199872), clock 43, endpoint 145373574971 + 282429536481 z. -/
def route1678 : Chain :=
  ⟨⟨40748129742610, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40748129742610 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 4317955 (mod 8388608): B = 40749337702162 (mod 79164837199872), clock 43, endpoint 145377884504 + 282429536481 z. -/
def route1679 : Chain :=
  ⟨⟨40749337702162, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40749337702162 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 4318078 (mod 8388608): B = 40750498475794 (mod 79164837199872), clock 43, endpoint 48460675232 + 94143178827 z. -/
def route1680 : Chain :=
  ⟨⟨40750498475794, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40750498475794 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 4318080 (mod 8388608): B = 40750517350162 (mod 79164837199872), clock 43, endpoint 48460697678 + 94143178827 z. -/
def route1681 : Chain :=
  ⟨⟨40750517350162, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40750517350162 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 4318136 (mod 8388608): B = 40751045832466 (mod 79164837199872), clock 43, endpoint 5384591795 + 10460353203 z. -/
def route1682 : Chain :=
  ⟨⟨40751045832466, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40751045832466 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 4319364 (mod 8388608): B = 40762634694418 (mod 79164837199872), clock 43, endpoint 436275969095 + 847288609443 z. -/
def route1683 : Chain :=
  ⟨⟨40762634694418, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40762634694418 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 4320722 (mod 8388608): B = 40775450390290 (mod 79164837199872), clock 43, endpoint 436413133442 + 847288609443 z. -/
def route1684 : Chain :=
  ⟨⟨40775450390290, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40775450390290 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 4320762 (mod 8388608): B = 40775827877650 (mod 79164837199872), clock 43, endpoint 16163599025 + 31381059609 z. -/
def route1685 : Chain :=
  ⟨⟨40775827877650, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40775827877650 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 4320957 (mod 8388608): B = 40777668128530 (mod 79164837199872), clock 43, endpoint 16164328502 + 31381059609 z. -/
def route1686 : Chain :=
  ⟨⟨40777668128530, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40777668128530 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 4321000 (mod 8388608): B = 40778073927442 (mod 79164837199872), clock 43, endpoint 436441212740 + 847288609443 z. -/
def route1687 : Chain :=
  ⟨⟨40778073927442, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40778073927442 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 4321028 (mod 8388608): B = 40778338168594 (mod 79164837199872), clock 43, endpoint 436444040870 + 847288609443 z. -/
def route1688 : Chain :=
  ⟨⟨40778338168594, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40778338168594 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 4321262 (mod 8388608): B = 40780546469650 (mod 79164837199872), clock 43, endpoint 145489225322 + 282429536481 z. -/
def route1689 : Chain :=
  ⟨⟨40780546469650, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40780546469650 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 4321314 (mod 8388608): B = 40781037203218 (mod 79164837199872), clock 43, endpoint 436472928209 + 847288609443 z. -/
def route1690 : Chain :=
  ⟨⟨40781037203218, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40781037203218 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 4321416 (mod 8388608): B = 40781999795986 (mod 79164837199872), clock 43, endpoint 145494410228 + 282429536481 z. -/
def route1691 : Chain :=
  ⟨⟨40781999795986, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40781999795986 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 4321966 (mod 8388608): B = 40787190247186 (mod 79164837199872), clock 43, endpoint 16168103084 + 31381059609 z. -/
def route1692 : Chain :=
  ⟨⟨40787190247186, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40787190247186 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 4322047 (mod 8388608): B = 40787954659090 (mod 79164837199872), clock 43, endpoint 48505218293 + 94143178827 z. -/
def route1693 : Chain :=
  ⟨⟨40787954659090, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40787954659090 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 4322351 (mod 8388608): B = 40790823563026 (mod 79164837199872), clock 43, endpoint 16169543336 + 31381059609 z. -/
def route1694 : Chain :=
  ⟨⟨40790823563026, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40790823563026 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 4322743 (mod 8388608): B = 40794522939154 (mod 79164837199872), clock 43, endpoint 48513029321 + 94143178827 z. -/
def route1695 : Chain :=
  ⟨⟨40794522939154, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40794522939154 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 4323091 (mod 8388608): B = 40797807079186 (mod 79164837199872), clock 43, endpoint 48516934835 + 94143178827 z. -/
def route1696 : Chain :=
  ⟨⟨40797807079186, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40797807079186 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 4323325 (mod 8388608): B = 40800015380242 (mod 79164837199872), clock 43, endpoint 16173186986 + 31381059609 z. -/
def route1697 : Chain :=
  ⟨⟨40800015380242, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40800015380242 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 4323604 (mod 8388608): B = 40802648354578 (mod 79164837199872), clock 43, endpoint 436704228908 + 847288609443 z. -/
def route1698 : Chain :=
  ⟨⟨40802648354578, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40802648354578 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 4324310 (mod 8388608): B = 40809311006482 (mod 79164837199872), clock 43, endpoint 48530615357 + 94143178827 z. -/
def route1699 : Chain :=
  ⟨⟨40809311006482, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40809311006482 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 4324342 (mod 8388608): B = 40809612996370 (mod 79164837199872), clock 43, endpoint 436778770358 + 847288609443 z. -/
def route1700 : Chain :=
  ⟨⟨40809612996370, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40809612996370 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 4324509 (mod 8388608): B = 40811189006098 (mod 79164837199872), clock 43, endpoint 16177616228 + 31381059609 z. -/
def route1701 : Chain :=
  ⟨⟨40811189006098, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40811189006098 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 4325520 (mod 8388608): B = 40820729999122 (mod 79164837199872), clock 43, endpoint 145632584621 + 282429536481 z. -/
def route1702 : Chain :=
  ⟨⟨40820729999122, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40820729999122 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 4325683 (mod 8388608): B = 40822268260114 (mod 79164837199872), clock 43, endpoint 145638072542 + 282429536481 z. -/
def route1703 : Chain :=
  ⟨⟨40822268260114, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40822268260114 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 4325929 (mod 8388608): B = 40824589807378 (mod 79164837199872), clock 43, endpoint 145646354927 + 282429536481 z. -/
def route1704 : Chain :=
  ⟨⟨40824589807378, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40824589807378 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 4326075 (mod 8388608): B = 40825967636242 (mod 79164837199872), clock 43, endpoint 16183474499 + 31381059609 z. -/
def route1705 : Chain :=
  ⟨⟨40825967636242, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40825967636242 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 4326419 (mod 8388608): B = 40829214027538 (mod 79164837199872), clock 43, endpoint 436988557064 + 847288609443 z. -/
def route1706 : Chain :=
  ⟨⟨40829214027538, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40829214027538 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 4326460 (mod 8388608): B = 40829600952082 (mod 79164837199872), clock 43, endpoint 145664232752 + 282429536481 z. -/
def route1707 : Chain :=
  ⟨⟨40829600952082, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40829600952082 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 4326558 (mod 8388608): B = 40830525796114 (mod 79164837199872), clock 43, endpoint 437002596713 + 847288609443 z. -/
def route1708 : Chain :=
  ⟨⟨40830525796114, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40830525796114 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 4326843 (mod 8388608): B = 40833215393554 (mod 79164837199872), clock 43, endpoint 145677127682 + 282429536481 z. -/
def route1709 : Chain :=
  ⟨⟨40833215393554, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40833215393554 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 4326845 (mod 8388608): B = 40833234267922 (mod 79164837199872), clock 43, endpoint 16186355003 + 31381059609 z. -/
def route1710 : Chain :=
  ⟨⟨40833234267922, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40833234267922 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 4327252 (mod 8388608): B = 40837075201810 (mod 79164837199872), clock 43, endpoint 1311218081867 + 2541865828329 z. -/
def route1711 : Chain :=
  ⟨⟨40837075201810, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40837075201810 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 4327342 (mod 8388608): B = 40837924548370 (mod 79164837199872), clock 43, endpoint 48564642710 + 94143178827 z. -/
def route1712 : Chain :=
  ⟨⟨40837924548370, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40837924548370 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 4327641 (mod 8388608): B = 40840746266386 (mod 79164837199872), clock 43, endpoint 16189332770 + 31381059609 z. -/
def route1713 : Chain :=
  ⟨⟨40840746266386, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40840746266386 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 4327668 (mod 8388608): B = 40841001070354 (mod 79164837199872), clock 43, endpoint 437114711900 + 847288609443 z. -/
def route1714 : Chain :=
  ⟨⟨40841001070354, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40841001070354 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 4327714 (mod 8388608): B = 40841435180818 (mod 79164837199872), clock 43, endpoint 16189605857 + 31381059609 z. -/
def route1715 : Chain :=
  ⟨⟨40841435180818, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40841435180818 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 4328001 (mod 8388608): B = 40844143652626 (mod 79164837199872), clock 43, endpoint 48572038496 + 94143178827 z. -/
def route1716 : Chain :=
  ⟨⟨40844143652626, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40844143652626 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 4328141 (mod 8388608): B = 40845464858386 (mod 79164837199872), clock 43, endpoint 48573609680 + 94143178827 z. -/
def route1717 : Chain :=
  ⟨⟨40845464858386, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40845464858386 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 4328338 (mod 8388608): B = 40847323983634 (mod 79164837199872), clock 43, endpoint 16191940187 + 31381059609 z. -/
def route1718 : Chain :=
  ⟨⟨40847323983634, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40847323983634 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 4328340 (mod 8388608): B = 40847342858002 (mod 79164837199872), clock 43, endpoint 145727529014 + 282429536481 z. -/
def route1719 : Chain :=
  ⟨⟨40847342858002, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40847342858002 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 4328364 (mod 8388608): B = 40847569350418 (mod 79164837199872), clock 43, endpoint 145728337052 + 282429536481 z. -/
def route1720 : Chain :=
  ⟨⟨40847569350418, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40847569350418 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 4328434 (mod 8388608): B = 40848229953298 (mod 79164837199872), clock 43, endpoint 145730693828 + 282429536481 z. -/
def route1721 : Chain :=
  ⟨⟨40848229953298, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40848229953298 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 4328523 (mod 8388608): B = 40849069862674 (mod 79164837199872), clock 43, endpoint 48577896767 + 94143178827 z. -/
def route1722 : Chain :=
  ⟨⟨40849069862674, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40849069862674 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 4328955 (mod 8388608): B = 40853146726162 (mod 79164837199872), clock 43, endpoint 145748234972 + 282429536481 z. -/
def route1723 : Chain :=
  ⟨⟨40853146726162, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40853146726162 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 4329060 (mod 8388608): B = 40854137630482 (mod 79164837199872), clock 43, endpoint 145751770136 + 282429536481 z. -/
def route1724 : Chain :=
  ⟨⟨40854137630482, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40854137630482 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 4329198 (mod 8388608): B = 40855439961874 (mod 79164837199872), clock 43, endpoint 1311807747152 + 2541865828329 z. -/
def route1725 : Chain :=
  ⟨⟨40855439961874, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40855439961874 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 4329241 (mod 8388608): B = 40855845760786 (mod 79164837199872), clock 43, endpoint 5398439411 + 10460353203 z. -/
def route1726 : Chain :=
  ⟨⟨40855845760786, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40855845760786 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 4329323 (mod 8388608): B = 40856619609874 (mod 79164837199872), clock 43, endpoint 48586874960 + 94143178827 z. -/
def route1727 : Chain :=
  ⟨⟨40856619609874, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40856619609874 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 4329520 (mod 8388608): B = 40858478735122 (mod 79164837199872), clock 43, endpoint 1311905317664 + 2541865828329 z. -/
def route1728 : Chain :=
  ⟨⟨40858478735122, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40858478735122 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 4329949 (mod 8388608): B = 40862527287058 (mod 79164837199872), clock 43, endpoint 437345103566 + 847288609443 z. -/
def route1729 : Chain :=
  ⟨⟨40862527287058, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40862527287058 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 4330379 (mod 8388608): B = 40866585276178 (mod 79164837199872), clock 43, endpoint 48598726175 + 94143178827 z. -/
def route1730 : Chain :=
  ⟨⟨40866585276178, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40866585276178 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 4330560 (mod 8388608): B = 40868293406482 (mod 79164837199872), clock 43, endpoint 145802272475 + 282429536481 z. -/
def route1731 : Chain :=
  ⟨⟨40868293406482, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40868293406482 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 4330697 (mod 8388608): B = 40869586300690 (mod 79164837199872), clock 43, endpoint 145806885020 + 282429536481 z. -/
def route1732 : Chain :=
  ⟨⟨40869586300690, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40869586300690 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 4330751 (mod 8388608): B = 40870095908626 (mod 79164837199872), clock 43, endpoint 48602901035 + 94143178827 z. -/
def route1733 : Chain :=
  ⟨⟨40870095908626, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40870095908626 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 4330823 (mod 8388608): B = 40870775385874 (mod 79164837199872), clock 43, endpoint 145811127215 + 282429536481 z. -/
def route1734 : Chain :=
  ⟨⟨40870775385874, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40870775385874 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 4331411 (mod 8388608): B = 40876324450066 (mod 79164837199872), clock 43, endpoint 48610308044 + 94143178827 z. -/
def route1735 : Chain :=
  ⟨⟨40876324450066, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40876324450066 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 4331563 (mod 8388608): B = 40877758902034 (mod 79164837199872), clock 43, endpoint 48612013901 + 94143178827 z. -/
def route1736 : Chain :=
  ⟨⟨40877758902034, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40877758902034 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 4331602 (mod 8388608): B = 40878126952210 (mod 79164837199872), clock 43, endpoint 437512064285 + 847288609443 z. -/
def route1737 : Chain :=
  ⟨⟨40878126952210, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40878126952210 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 4331801 (mod 8388608): B = 40880004951826 (mod 79164837199872), clock 43, endpoint 48614684915 + 94143178827 z. -/
def route1738 : Chain :=
  ⟨⟨40880004951826, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40880004951826 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 4332562 (mod 8388608): B = 40887186648850 (mod 79164837199872), clock 43, endpoint 48623225420 + 94143178827 z. -/
def route1739 : Chain :=
  ⟨⟨40887186648850, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40887186648850 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 4332654 (mod 8388608): B = 40888054869778 (mod 79164837199872), clock 43, endpoint 437618321201 + 847288609443 z. -/
def route1740 : Chain :=
  ⟨⟨40888054869778, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40888054869778 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 4332842 (mod 8388608): B = 40889829060370 (mod 79164837199872), clock 43, endpoint 48626367788 + 94143178827 z. -/
def route1741 : Chain :=
  ⟨⟨40889829060370, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40889829060370 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 4333050 (mod 8388608): B = 40891791994642 (mod 79164837199872), clock 43, endpoint 5403189125 + 10460353203 z. -/
def route1742 : Chain :=
  ⟨⟨40891791994642, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40891791994642 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 4333377 (mod 8388608): B = 40894877953810 (mod 79164837199872), clock 43, endpoint 145897115861 + 282429536481 z. -/
def route1743 : Chain :=
  ⟨⟨40894877953810, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40894877953810 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 4333764 (mod 8388608): B = 40898530144018 (mod 79164837199872), clock 43, endpoint 437730436388 + 847288609443 z. -/
def route1744 : Chain :=
  ⟨⟨40898530144018, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40898530144018 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 4334823 (mod 8388608): B = 40908524121874 (mod 79164837199872), clock 43, endpoint 48648600038 + 94143178827 z. -/
def route1745 : Chain :=
  ⟨⟨40908524121874, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40908524121874 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 4334878 (mod 8388608): B = 40909043166994 (mod 79164837199872), clock 43, endpoint 437842955594 + 847288609443 z. -/
def route1746 : Chain :=
  ⟨⟨40909043166994, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40909043166994 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 4335164 (mod 8388608): B = 40911742201618 (mod 79164837199872), clock 43, endpoint 437871842930 + 847288609443 z. -/
def route1747 : Chain :=
  ⟨⟨40911742201618, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40911742201618 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 4335681 (mod 8388608): B = 40916621225746 (mod 79164837199872), clock 43, endpoint 16219409717 + 31381059609 z. -/
def route1748 : Chain :=
  ⟨⟨40916621225746, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40916621225746 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 4335689 (mod 8388608): B = 40916696723218 (mod 79164837199872), clock 43, endpoint 145974956795 + 282429536481 z. -/
def route1749 : Chain :=
  ⟨⟨40916696723218, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40916696723218 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 4336004 (mod 8388608): B = 40919669436178 (mod 79164837199872), clock 43, endpoint 437956686857 + 847288609443 z. -/
def route1750 : Chain :=
  ⟨⟨40919669436178, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40919669436178 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 4336023 (mod 8388608): B = 40919848742674 (mod 79164837199872), clock 43, endpoint 437958605945 + 847288609443 z. -/
def route1751 : Chain :=
  ⟨⟨40919848742674, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40919848742674 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 4336104 (mod 8388608): B = 40920613154578 (mod 79164837199872), clock 43, endpoint 437966787323 + 847288609443 z. -/
def route1752 : Chain :=
  ⟨⟨40920613154578, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40920613154578 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 4336391 (mod 8388608): B = 40923321626386 (mod 79164837199872), clock 43, endpoint 48666197297 + 94143178827 z. -/
def route1753 : Chain :=
  ⟨⟨40923321626386, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40923321626386 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 4336455 (mod 8388608): B = 40923925606162 (mod 79164837199872), clock 43, endpoint 146000746655 + 282429536481 z. -/
def route1754 : Chain :=
  ⟨⟨40923925606162, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40923925606162 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 4337450 (mod 8388608): B = 40933315604242 (mod 79164837199872), clock 43, endpoint 146034246539 + 282429536481 z. -/
def route1755 : Chain :=
  ⟨⟨40933315604242, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40933315604242 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 4337538 (mod 8388608): B = 40934146076434 (mod 79164837199872), clock 43, endpoint 48679069781 + 94143178827 z. -/
def route1756 : Chain :=
  ⟨⟨40934146076434, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40934146076434 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 4337640 (mod 8388608): B = 40935108669202 (mod 79164837199872), clock 43, endpoint 438121930502 + 847288609443 z. -/
def route1757 : Chain :=
  ⟨⟨40935108669202, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40935108669202 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 4337902 (mod 8388608): B = 40937581211410 (mod 79164837199872), clock 43, endpoint 146049464576 + 282429536481 z. -/
def route1758 : Chain :=
  ⟨⟨40937581211410, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40937581211410 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 4337919 (mod 8388608): B = 40937741643538 (mod 79164837199872), clock 43, endpoint 438150110807 + 847288609443 z. -/
def route1759 : Chain :=
  ⟨⟨40937741643538, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40937741643538 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 4338159 (mod 8388608): B = 40940006567698 (mod 79164837199872), clock 43, endpoint 5409559901 + 10460353203 z. -/
def route1760 : Chain :=
  ⟨⟨40940006567698, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40940006567698 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 4338505 (mod 8388608): B = 40943271833362 (mod 79164837199872), clock 43, endpoint 146069766515 + 282429536481 z. -/
def route1761 : Chain :=
  ⟨⟨40943271833362, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40943271833362 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 4338620 (mod 8388608): B = 40944357109522 (mod 79164837199872), clock 43, endpoint 1314662745242 + 2541865828329 z. -/
def route1762 : Chain :=
  ⟨⟨40944357109522, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40944357109522 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 4338947 (mod 8388608): B = 40947443068690 (mod 79164837199872), clock 43, endpoint 146084647871 + 282429536481 z. -/
def route1763 : Chain :=
  ⟨⟨40947443068690, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40947443068690 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 4339326 (mod 8388608): B = 40951019761426 (mod 79164837199872), clock 43, endpoint 438292224380 + 847288609443 z. -/
def route1764 : Chain :=
  ⟨⟨40951019761426, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40951019761426 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 4339328 (mod 8388608): B = 40951038635794 (mod 79164837199872), clock 43, endpoint 1314877279169 + 2541865828329 z. -/
def route1765 : Chain :=
  ⟨⟨40951038635794, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40951038635794 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 4339520 (mod 8388608): B = 40952850575122 (mod 79164837199872), clock 43, endpoint 438311819288 + 847288609443 z. -/
def route1766 : Chain :=
  ⟨⟨40952850575122, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40952850575122 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 4339538 (mod 8388608): B = 40953020444434 (mod 79164837199872), clock 43, endpoint 146104545791 + 282429536481 z. -/
def route1767 : Chain :=
  ⟨⟨40953020444434, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40953020444434 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 4339679 (mod 8388608): B = 40954351087378 (mod 79164837199872), clock 43, endpoint 146109293012 + 282429536481 z. -/
def route1768 : Chain :=
  ⟨⟨40954351087378, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40954351087378 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 4339731 (mod 8388608): B = 40954841820946 (mod 79164837199872), clock 43, endpoint 48703681253 + 94143178827 z. -/
def route1769 : Chain :=
  ⟨⟨40954841820946, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40954841820946 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 4340513 (mod 8388608): B = 40962221698834 (mod 79164837199872), clock 43, endpoint 146137372310 + 282429536481 z. -/
def route1770 : Chain :=
  ⟨⟨40962221698834, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40962221698834 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 4341504 (mod 8388608): B = 40971573948178 (mod 79164837199872), clock 43, endpoint 438512212559 + 847288609443 z. -/
def route1771 : Chain :=
  ⟨⟨40971573948178, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40971573948178 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 4341615 (mod 8388608): B = 40972621475602 (mod 79164837199872), clock 43, endpoint 5413869434 + 10460353203 z. -/
def route1772 : Chain :=
  ⟨⟨40972621475602, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40972621475602 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 4341673 (mod 8388608): B = 40973168832274 (mod 79164837199872), clock 43, endpoint 5413941758 + 10460353203 z. -/
def route1773 : Chain :=
  ⟨⟨40973168832274, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40973168832274 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 4341801 (mod 8388608): B = 40974376791826 (mod 79164837199872), clock 43, endpoint 146180736983 + 282429536481 z. -/
def route1774 : Chain :=
  ⟨⟨40974376791826, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40974376791826 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 4341961 (mod 8388608): B = 40975886741266 (mod 79164837199872), clock 43, endpoint 48728707967 + 94143178827 z. -/
def route1775 : Chain :=
  ⟨⟨40975886741266, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40975886741266 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 4342481 (mod 8388608): B = 40980794076946 (mod 79164837199872), clock 43, endpoint 48734543792 + 94143178827 z. -/
def route1776 : Chain :=
  ⟨⟨40980794076946, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40980794076946 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 4343073 (mod 8388608): B = 40986380889874 (mod 79164837199872), clock 43, endpoint 48741187655 + 94143178827 z. -/
def route1777 : Chain :=
  ⟨⟨40986380889874, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40986380889874 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 4343960 (mod 8388608): B = 40994751672082 (mod 79164837199872), clock 43, endpoint 146253426680 + 282429536481 z. -/
def route1778 : Chain :=
  ⟨⟨40994751672082, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40994751672082 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 4344013 (mod 8388608): B = 40995251842834 (mod 79164837199872), clock 43, endpoint 16250579012 + 31381059609 z. -/
def route1779 : Chain :=
  ⟨⟨40995251842834, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40995251842834 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 4344042 (mod 8388608): B = 40995525521170 (mod 79164837199872), clock 43, endpoint 16250687498 + 31381059609 z. -/
def route1780 : Chain :=
  ⟨⟨40995525521170, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40995525521170 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 4344049 (mod 8388608): B = 40995591581458 (mod 79164837199872), clock 43, endpoint 48752141051 + 94143178827 z. -/
def route1781 : Chain :=
  ⟨⟨40995591581458, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40995591581458 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 4344152 (mod 8388608): B = 40996563611410 (mod 79164837199872), clock 43, endpoint 48753296993 + 94143178827 z. -/
def route1782 : Chain :=
  ⟨⟨40996563611410, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40996563611410 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 4344481 (mod 8388608): B = 40999668444946 (mod 79164837199872), clock 43, endpoint 146270967824 + 282429536481 z. -/
def route1783 : Chain :=
  ⟨⟨40999668444946, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40999668444946 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 4344781 (mod 8388608): B = 41002499600146 (mod 79164837199872), clock 43, endpoint 48760356098 + 94143178827 z. -/
def route1784 : Chain :=
  ⟨⟨41002499600146, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41002499600146 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 4344826 (mod 8388608): B = 41002924273426 (mod 79164837199872), clock 43, endpoint 48760861121 + 94143178827 z. -/
def route1785 : Chain :=
  ⟨⟨41002924273426, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41002924273426 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 4344911 (mod 8388608): B = 41003726434066 (mod 79164837199872), clock 43, endpoint 146285445161 + 282429536481 z. -/
def route1786 : Chain :=
  ⟨⟨41003726434066, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41003726434066 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 4345074 (mod 8388608): B = 41005264695058 (mod 79164837199872), clock 43, endpoint 146290933082 + 282429536481 z. -/
def route1787 : Chain :=
  ⟨⟨41005264695058, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41005264695058 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 4345467 (mod 8388608): B = 41008973508370 (mod 79164837199872), clock 43, endpoint 146304164693 + 282429536481 z. -/
def route1788 : Chain :=
  ⟨⟨41008973508370, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41008973508370 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 4345599 (mod 8388608): B = 41010219216658 (mod 79164837199872), clock 43, endpoint 146308608902 + 282429536481 z. -/
def route1789 : Chain :=
  ⟨⟨41010219216658, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41010219216658 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 4345665 (mod 8388608): B = 41010842070802 (mod 79164837199872), clock 43, endpoint 146310831002 + 282429536481 z. -/
def route1790 : Chain :=
  ⟨⟨41010842070802, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41010842070802 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 4345752 (mod 8388608): B = 41011663105810 (mod 79164837199872), clock 43, endpoint 438941280413 + 847288609443 z. -/
def route1791 : Chain :=
  ⟨⟨41011663105810, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41011663105810 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 4345788 (mod 8388608): B = 41012002844434 (mod 79164837199872), clock 43, endpoint 48771657398 + 94143178827 z. -/
def route1792 : Chain :=
  ⟨⟨41012002844434, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41012002844434 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 4345903 (mod 8388608): B = 41013088120594 (mod 79164837199872), clock 43, endpoint 16257649340 + 31381059609 z. -/
def route1793 : Chain :=
  ⟨⟨41013088120594, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41013088120594 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 4346191 (mod 8388608): B = 41015806029586 (mod 79164837199872), clock 43, endpoint 146328540491 + 282429536481 z. -/
def route1794 : Chain :=
  ⟨⟨41015806029586, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41015806029586 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 4346198 (mod 8388608): B = 41015872089874 (mod 79164837199872), clock 43, endpoint 146328776165 + 282429536481 z. -/
def route1795 : Chain :=
  ⟨⟨41015872089874, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41015872089874 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 4346902 (mod 8388608): B = 41022515867410 (mod 79164837199872), clock 43, endpoint 48784159532 + 94143178827 z. -/
def route1796 : Chain :=
  ⟨⟨41022515867410, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41022515867410 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 4347042 (mod 8388608): B = 41023837073170 (mod 79164837199872), clock 43, endpoint 1317214729316 + 2541865828329 z. -/
def route1797 : Chain :=
  ⟨⟨41023837073170, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41023837073170 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 4347120 (mod 8388608): B = 41024573173522 (mod 79164837199872), clock 43, endpoint 439079454803 + 847288609443 z. -/
def route1798 : Chain :=
  ⟨⟨41024573173522, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41024573173522 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 4347279 (mod 8388608): B = 41026073685778 (mod 79164837199872), clock 43, endpoint 16262796836 + 31381059609 z. -/
def route1799 : Chain :=
  ⟨⟨41026073685778, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41026073685778 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 4347281 (mod 8388608): B = 41026092560146 (mod 79164837199872), clock 43, endpoint 146365238852 + 282429536481 z. -/
def route1800 : Chain :=
  ⟨⟨41026092560146, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41026092560146 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 4347972 (mod 8388608): B = 41032613654290 (mod 79164837199872), clock 43, endpoint 439165510784 + 847288609443 z. -/
def route1801 : Chain :=
  ⟨⟨41032613654290, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41032613654290 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 4348777 (mod 8388608): B = 41040210587410 (mod 79164837199872), clock 43, endpoint 5422800242 + 10460353203 z. -/
def route1802 : Chain :=
  ⟨⟨41040210587410, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41040210587410 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 4349007 (mod 8388608): B = 41042381139730 (mod 79164837199872), clock 43, endpoint 146423350208 + 282429536481 z. -/
def route1803 : Chain :=
  ⟨⟨41042381139730, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41042381139730 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 4349086 (mod 8388608): B = 41043126677266 (mod 79164837199872), clock 43, endpoint 439278029990 + 847288609443 z. -/
def route1804 : Chain :=
  ⟨⟨41043126677266, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41043126677266 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 4349540 (mod 8388608): B = 41047411158802 (mod 79164837199872), clock 43, endpoint 146441295371 + 282429536481 z. -/
def route1805 : Chain :=
  ⟨⟨41047411158802, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41047411158802 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 4349641 (mod 8388608): B = 41048364314386 (mod 79164837199872), clock 43, endpoint 16271632874 + 31381059609 z. -/
def route1806 : Chain :=
  ⟨⟨41048364314386, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41048364314386 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 4349718 (mod 8388608): B = 41049090977554 (mod 79164837199872), clock 43, endpoint 146447288315 + 282429536481 z. -/
def route1807 : Chain :=
  ⟨⟨41049090977554, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41049090977554 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 4350411 (mod 8388608): B = 41055630946066 (mod 79164837199872), clock 43, endpoint 16274513378 + 31381059609 z. -/
def route1808 : Chain :=
  ⟨⟨41055630946066, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41055630946066 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 4350418 (mod 8388608): B = 41055697006354 (mod 79164837199872), clock 43, endpoint 48823618691 + 94143178827 z. -/
def route1809 : Chain :=
  ⟨⟨41055697006354, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41055697006354 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 4350477 (mod 8388608): B = 41056253800210 (mod 79164837199872), clock 43, endpoint 5424920093 + 10460353203 z. -/
def route1810 : Chain :=
  ⟨⟨41056253800210, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41056253800210 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 4350548 (mod 8388608): B = 41056923840274 (mod 79164837199872), clock 43, endpoint 439425698822 + 847288609443 z. -/
def route1811 : Chain :=
  ⟨⟨41056923840274, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41056923840274 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 4350574 (mod 8388608): B = 41057169207058 (mod 79164837199872), clock 43, endpoint 146476108316 + 282429536481 z. -/
def route1812 : Chain :=
  ⟨⟨41057169207058, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41057169207058 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 4351131 (mod 8388608): B = 41062425718546 (mod 79164837199872), clock 43, endpoint 146494861517 + 282429536481 z. -/
def route1813 : Chain :=
  ⟨⟨41062425718546, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41062425718546 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 4351319 (mod 8388608): B = 41064199909138 (mod 79164837199872), clock 43, endpoint 146501191142 + 282429536481 z. -/
def route1814 : Chain :=
  ⟨⟨41064199909138, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41064199909138 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 4352009 (mod 8388608): B = 41070711566098 (mod 79164837199872), clock 43, endpoint 16280491358 + 31381059609 z. -/
def route1815 : Chain :=
  ⟨⟨41070711566098, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41070711566098 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 4352404 (mod 8388608): B = 41074439253778 (mod 79164837199872), clock 43, endpoint 48845907056 + 94143178827 z. -/
def route1816 : Chain :=
  ⟨⟨41074439253778, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41074439253778 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 4352732 (mod 8388608): B = 41077534650130 (mod 79164837199872), clock 43, endpoint 146548764344 + 282429536481 z. -/
def route1817 : Chain :=
  ⟨⟨41077534650130, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41077534650130 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 4353037 (mod 8388608): B = 41080412991250 (mod 79164837199872), clock 43, endpoint 48853011053 + 94143178827 z. -/
def route1818 : Chain :=
  ⟨⟨41080412991250, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41080412991250 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 4353088 (mod 8388608): B = 41080894287634 (mod 79164837199872), clock 43, endpoint 16284527804 + 31381059609 z. -/
def route1819 : Chain :=
  ⟨⟨41080894287634, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41080894287634 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 4353394 (mod 8388608): B = 41083782065938 (mod 79164837199872), clock 43, endpoint 146571052709 + 282429536481 z. -/
def route1820 : Chain :=
  ⟨⟨41083782065938, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41083782065938 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 4353622 (mod 8388608): B = 41085933743890 (mod 79164837199872), clock 43, endpoint 439736187188 + 847288609443 z. -/
def route1821 : Chain :=
  ⟨⟨41085933743890, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41085933743890 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 4353746 (mod 8388608): B = 41087103954706 (mod 79164837199872), clock 43, endpoint 439748711768 + 847288609443 z. -/
def route1822 : Chain :=
  ⟨⟨41087103954706, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41087103954706 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 4354594 (mod 8388608): B = 41095106686738 (mod 79164837199872), clock 43, endpoint 439834363733 + 847288609443 z. -/
def route1823 : Chain :=
  ⟨⟨41095106686738, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41095106686738 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 4355246 (mod 8388608): B = 41101259730706 (mod 79164837199872), clock 43, endpoint 16292600696 + 31381059609 z. -/
def route1824 : Chain :=
  ⟨⟨41101259730706, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41101259730706 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 4355259 (mod 8388608): B = 41101382414098 (mod 79164837199872), clock 43, endpoint 48877947983 + 94143178827 z. -/
def route1825 : Chain :=
  ⟨⟨41101382414098, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41101382414098 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 4355327 (mod 8388608): B = 41102024142610 (mod 79164837199872), clock 43, endpoint 48878711129 + 94143178827 z. -/
def route1826 : Chain :=
  ⟨⟨41102024142610, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41102024142610 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 4355552 (mod 8388608): B = 41104147509010 (mod 79164837199872), clock 43, endpoint 146643708737 + 282429536481 z. -/
def route1827 : Chain :=
  ⟨⟨41104147509010, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41104147509010 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 4355619 (mod 8388608): B = 41104779800338 (mod 79164837199872), clock 43, endpoint 439937893520 + 847288609443 z. -/
def route1828 : Chain :=
  ⟨⟨41104779800338, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41104779800338 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 4355945 (mod 8388608): B = 41107856322322 (mod 79164837199872), clock 43, endpoint 1810579511 + 3486784401 z. -/
def route1829 : Chain :=
  ⟨⟨41107856322322, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41107856322322 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 4356989 (mod 8388608): B = 41117708742418 (mod 79164837199872), clock 43, endpoint 5433040370 + 10460353203 z. -/
def route1830 : Chain :=
  ⟨⟨41117708742418, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41117708742418 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 4357522 (mod 8388608): B = 41122738761490 (mod 79164837199872), clock 43, endpoint 48903345047 + 94143178827 z. -/
def route1831 : Chain :=
  ⟨⟨41122738761490, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41122738761490 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 4357815 (mod 8388608): B = 41125503856402 (mod 79164837199872), clock 43, endpoint 146719899929 + 282429536481 z. -/
def route1832 : Chain :=
  ⟨⟨41125503856402, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41125503856402 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 4357847 (mod 8388608): B = 41125805846290 (mod 79164837199872), clock 43, endpoint 440162931932 + 847288609443 z. -/
def route1833 : Chain :=
  ⟨⟨41125805846290, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41125805846290 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 4358007 (mod 8388608): B = 41127315795730 (mod 79164837199872), clock 43, endpoint 48908788076 + 94143178827 z. -/
def route1834 : Chain :=
  ⟨⟨41127315795730, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41127315795730 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 4358132 (mod 8388608): B = 41128495443730 (mod 79164837199872), clock 43, endpoint 440191718264 + 847288609443 z. -/
def route1835 : Chain :=
  ⟨⟨41128495443730, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41128495443730 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 4358547 (mod 8388608): B = 41132411875090 (mod 79164837199872), clock 43, endpoint 146744545070 + 282429536481 z. -/
def route1836 : Chain :=
  ⟨⟨41132411875090, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41132411875090 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 4358601 (mod 8388608): B = 41132921483026 (mod 79164837199872), clock 43, endpoint 48915454385 + 94143178827 z. -/
def route1837 : Chain :=
  ⟨⟨41132921483026, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41132921483026 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 4358800 (mod 8388608): B = 41134799482642 (mod 79164837199872), clock 43, endpoint 146753063129 + 282429536481 z. -/
def route1838 : Chain :=
  ⟨⟨41134799482642, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41134799482642 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 4359607 (mod 8388608): B = 41142415290130 (mod 79164837199872), clock 43, endpoint 440340700160 + 847288609443 z. -/
def route1839 : Chain :=
  ⟨⟨41142415290130, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41142415290130 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 4359639 (mod 8388608): B = 41142717280018 (mod 79164837199872), clock 43, endpoint 146781310769 + 282429536481 z. -/
def route1840 : Chain :=
  ⟨⟨41142717280018, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41142717280018 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 4360024 (mod 8388608): B = 41146350595858 (mod 79164837199872), clock 43, endpoint 440382819107 + 847288609443 z. -/
def route1841 : Chain :=
  ⟨⟨41146350595858, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41146350595858 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 4360062 (mod 8388608): B = 41146709208850 (mod 79164837199872), clock 43, endpoint 48931850810 + 94143178827 z. -/
def route1842 : Chain :=
  ⟨⟨41146709208850, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41146709208850 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 4360103 (mod 8388608): B = 41147096133394 (mod 79164837199872), clock 43, endpoint 48932310944 + 94143178827 z. -/
def route1843 : Chain :=
  ⟨⟨41147096133394, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41147096133394 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 4360445 (mod 8388608): B = 41150323650322 (mod 79164837199872), clock 43, endpoint 5437349903 + 10460353203 z. -/
def route1844 : Chain :=
  ⟨⟨41150323650322, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41150323650322 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 4361091 (mod 8388608): B = 41156420071186 (mod 79164837199872), clock 43, endpoint 440490591092 + 847288609443 z. -/
def route1845 : Chain :=
  ⟨⟨41156420071186, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41156420071186 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 4361121 (mod 8388608): B = 41156703186706 (mod 79164837199872), clock 43, endpoint 146831207078 + 282429536481 z. -/
def route1846 : Chain :=
  ⟨⟨41156703186706, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41156703186706 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 4361245 (mod 8388608): B = 41157873397522 (mod 79164837199872), clock 43, endpoint 48945127313 + 94143178827 z. -/
def route1847 : Chain :=
  ⟨⟨41157873397522, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41157873397522 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 4361524 (mod 8388608): B = 41160506371858 (mod 79164837199872), clock 43, endpoint 440534326115 + 847288609443 z. -/
def route1848 : Chain :=
  ⟨⟨41160506371858, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41160506371858 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 4363012 (mod 8388608): B = 41174548901650 (mod 79164837199872), clock 43, endpoint 146894873690 + 282429536481 z. -/
def route1849 : Chain :=
  ⟨⟨41174548901650, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41174548901650 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 4363644 (mod 8388608): B = 41180513201938 (mod 79164837199872), clock 43, endpoint 440748456023 + 847288609443 z. -/
def route1850 : Chain :=
  ⟨⟨41180513201938, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41180513201938 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 4363696 (mod 8388608): B = 41181003935506 (mod 79164837199872), clock 43, endpoint 1322261124797 + 2541865828329 z. -/
def route1851 : Chain :=
  ⟨⟨41181003935506, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41181003935506 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 4364206 (mod 8388608): B = 41185816899346 (mod 79164837199872), clock 43, endpoint 48978357851 + 94143178827 z. -/
def route1852 : Chain :=
  ⟨⟨41185816899346, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41185816899346 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 4364399 (mod 8388608): B = 41187638275858 (mod 79164837199872), clock 43, endpoint 48980523845 + 94143178827 z. -/
def route1853 : Chain :=
  ⟨⟨41187638275858, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41187638275858 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 4364486 (mod 8388608): B = 41188459310866 (mod 79164837199872), clock 43, endpoint 48981500219 + 94143178827 z. -/
def route1854 : Chain :=
  ⟨⟨41188459310866, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41188459310866 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 4364866 (mod 8388608): B = 41192045440786 (mod 79164837199872), clock 43, endpoint 5442862763 + 10460353203 z. -/
def route1855 : Chain :=
  ⟨⟨41192045440786, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41192045440786 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 4364916 (mod 8388608): B = 41192517299986 (mod 79164837199872), clock 43, endpoint 146958977990 + 282429536481 z. -/
def route1856 : Chain :=
  ⟨⟨41192517299986, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41192517299986 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 4365020 (mod 8388608): B = 41193498767122 (mod 79164837199872), clock 43, endpoint 146962479485 + 282429536481 z. -/
def route1857 : Chain :=
  ⟨⟨41193498767122, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41193498767122 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 4365075 (mod 8388608): B = 41194017812242 (mod 79164837199872), clock 43, endpoint 48988110413 + 94143178827 z. -/
def route1858 : Chain :=
  ⟨⟨41194017812242, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41194017812242 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 4365143 (mod 8388608): B = 41194659540754 (mod 79164837199872), clock 43, endpoint 48988873559 + 94143178827 z. -/
def route1859 : Chain :=
  ⟨⟨41194659540754, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41194659540754 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 4365174 (mod 8388608): B = 41194952093458 (mod 79164837199872), clock 43, endpoint 146967664391 + 282429536481 z. -/
def route1860 : Chain :=
  ⟨⟨41194952093458, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41194952093458 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 4365353 (mod 8388608): B = 41196641349394 (mod 79164837199872), clock 43, endpoint 48991230335 + 94143178827 z. -/
def route1861 : Chain :=
  ⟨⟨41196641349394, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41196641349394 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 4365704 (mod 8388608): B = 41199953800978 (mod 79164837199872), clock 43, endpoint 146985508550 + 282429536481 z. -/
def route1862 : Chain :=
  ⟨⟨41199953800978, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41199953800978 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 4365794 (mod 8388608): B = 41200803147538 (mod 79164837199872), clock 43, endpoint 16332059855 + 31381059609 z. -/
def route1863 : Chain :=
  ⟨⟨41200803147538, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41200803147538 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 4366134 (mod 8388608): B = 41204011790098 (mod 79164837199872), clock 43, endpoint 146999985887 + 282429536481 z. -/
def route1864 : Chain :=
  ⟨⟨41204011790098, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41204011790098 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 4366749 (mod 8388608): B = 41209815658258 (mod 79164837199872), clock 43, endpoint 49006897283 + 94143178827 z. -/
def route1865 : Chain :=
  ⟨⟨41209815658258, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41209815658258 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 4367235 (mod 8388608): B = 41214402129682 (mod 79164837199872), clock 43, endpoint 1323333491411 + 2541865828329 z. -/
def route1866 : Chain :=
  ⟨⟨41214402129682, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41214402129682 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 4367406 (mod 8388608): B = 41216015888146 (mod 79164837199872), clock 43, endpoint 49014270623 + 94143178827 z. -/
def route1867 : Chain :=
  ⟨⟨41216015888146, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41216015888146 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 4368360 (mod 8388608): B = 41225018961682 (mod 79164837199872), clock 43, endpoint 441224794061 + 847288609443 z. -/
def route1868 : Chain :=
  ⟨⟨41225018961682, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41225018961682 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 4368908 (mod 8388608): B = 41230190538514 (mod 79164837199872), clock 43, endpoint 441280144622 + 847288609443 z. -/
def route1869 : Chain :=
  ⟨⟨41230190538514, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41230190538514 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 4369079 (mod 8388608): B = 41231804296978 (mod 79164837199872), clock 43, endpoint 49033046270 + 94143178827 z. -/
def route1870 : Chain :=
  ⟨⟨41231804296978, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41231804296978 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 4369394 (mod 8388608): B = 41234777009938 (mod 79164837199872), clock 43, endpoint 49036581434 + 94143178827 z. -/
def route1871 : Chain :=
  ⟨⟨41234777009938, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41234777009938 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 4369665 (mod 8388608): B = 41237334486802 (mod 79164837199872), clock 43, endpoint 147118868387 + 282429536481 z. -/
def route1872 : Chain :=
  ⟨⟨41237334486802, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41237334486802 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 4369693 (mod 8388608): B = 41237598727954 (mod 79164837199872), clock 43, endpoint 16346645678 + 31381059609 z. -/
def route1873 : Chain :=
  ⟨⟨41237598727954, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41237598727954 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 4369999 (mod 8388608): B = 41240486506258 (mod 79164837199872), clock 43, endpoint 147130113575 + 282429536481 z. -/
def route1874 : Chain :=
  ⟨⟨41240486506258, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41240486506258 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 4370142 (mod 8388608): B = 41241836023570 (mod 79164837199872), clock 43, endpoint 441404784389 + 847288609443 z. -/
def route1875 : Chain :=
  ⟨⟨41241836023570, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41241836023570 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 4370171 (mod 8388608): B = 41242109701906 (mod 79164837199872), clock 43, endpoint 1324223140574 + 2541865828329 z. -/
def route1876 : Chain :=
  ⟨⟨41242109701906, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41242109701906 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 4370562 (mod 8388608): B = 41245799640850 (mod 79164837199872), clock 43, endpoint 16349896532 + 31381059609 z. -/
def route1877 : Chain :=
  ⟨⟨41245799640850, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41245799640850 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 4370810 (mod 8388608): B = 41248140062482 (mod 79164837199872), clock 43, endpoint 1816758254 + 3486784401 z. -/
def route1878 : Chain :=
  ⟨⟨41248140062482, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41248140062482 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 4370887 (mod 8388608): B = 41248866725650 (mod 79164837199872), clock 43, endpoint 49053336986 + 94143178827 z. -/
def route1879 : Chain :=
  ⟨⟨41248866725650, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41248866725650 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 4370911 (mod 8388608): B = 41249093218066 (mod 79164837199872), clock 43, endpoint 5450400704 + 10460353203 z. -/
def route1880 : Chain :=
  ⟨⟨41249093218066, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41249093218066 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 4371649 (mod 8388608): B = 41256057859858 (mod 79164837199872), clock 43, endpoint 147185666144 + 282429536481 z. -/
def route1881 : Chain :=
  ⟨⟨41256057859858, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41256057859858 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 4371790 (mod 8388608): B = 41257388502802 (mod 79164837199872), clock 43, endpoint 441571240091 + 847288609443 z. -/
def route1882 : Chain :=
  ⟨⟨41257388502802, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41257388502802 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 4371864 (mod 8388608): B = 41258086854418 (mod 79164837199872), clock 43, endpoint 49064301605 + 94143178827 z. -/
def route1883 : Chain :=
  ⟨⟨41258086854418, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41258086854418 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 4371967 (mod 8388608): B = 41259058884370 (mod 79164837199872), clock 43, endpoint 49065457547 + 94143178827 z. -/
def route1884 : Chain :=
  ⟨⟨41259058884370, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41259058884370 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 4372208 (mod 8388608): B = 41261333245714 (mod 79164837199872), clock 43, endpoint 441613460045 + 847288609443 z. -/
def route1885 : Chain :=
  ⟨⟨41261333245714, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41261333245714 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 4372351 (mod 8388608): B = 41262682763026 (mod 79164837199872), clock 43, endpoint 49069767080 + 94143178827 z. -/
def route1886 : Chain :=
  ⟨⟨41262682763026, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41262682763026 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 4372559 (mod 8388608): B = 41264645697298 (mod 79164837199872), clock 43, endpoint 49072101410 + 94143178827 z. -/
def route1887 : Chain :=
  ⟨⟨41264645697298, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41264645697298 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 4372604 (mod 8388608): B = 41265070370578 (mod 79164837199872), clock 43, endpoint 1324960373681 + 2541865828329 z. -/
def route1888 : Chain :=
  ⟨⟨41265070370578, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41265070370578 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 4373078 (mod 8388608): B = 41269543595794 (mod 79164837199872), clock 43, endpoint 441701334110 + 847288609443 z. -/
def route1889 : Chain :=
  ⟨⟨41269543595794, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41269543595794 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 4373699 (mod 8388608): B = 41275404087058 (mod 79164837199872), clock 43, endpoint 147254686004 + 282429536481 z. -/
def route1890 : Chain :=
  ⟨⟨41275404087058, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41275404087058 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 4373879 (mod 8388608): B = 41277102780178 (mod 79164837199872), clock 43, endpoint 441782238854 + 847288609443 z. -/
def route1891 : Chain :=
  ⟨⟨41277102780178, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41277102780178 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 4373917 (mod 8388608): B = 41277461393170 (mod 79164837199872), clock 43, endpoint 49087341893 + 94143178827 z. -/
def route1892 : Chain :=
  ⟨⟨41277461393170, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41277461393170 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 4373997 (mod 8388608): B = 41278216367890 (mod 79164837199872), clock 43, endpoint 49088239712 + 94143178827 z. -/
def route1893 : Chain :=
  ⟨⟨41278216367890, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41278216367890 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 4374086 (mod 8388608): B = 41279056277266 (mod 79164837199872), clock 43, endpoint 147267715607 + 282429536481 z. -/
def route1894 : Chain :=
  ⟨⟨41279056277266, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41279056277266 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 4374192 (mod 8388608): B = 41280056618770 (mod 79164837199872), clock 43, endpoint 441813853316 + 847288609443 z. -/
def route1895 : Chain :=
  ⟨⟨41280056618770, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41280056618770 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 4374256 (mod 8388608): B = 41280660598546 (mod 79164837199872), clock 43, endpoint 147273439205 + 282429536481 z. -/
def route1896 : Chain :=
  ⟨⟨41280660598546, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41280660598546 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 4374350 (mod 8388608): B = 41281547693842 (mod 79164837199872), clock 43, endpoint 147276604019 + 282429536481 z. -/
def route1897 : Chain :=
  ⟨⟨41281547693842, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41281547693842 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 4374429 (mod 8388608): B = 41282293231378 (mod 79164837199872), clock 43, endpoint 16364362646 + 31381059609 z. -/
def route1898 : Chain :=
  ⟨⟨41282293231378, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41282293231378 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 4375022 (mod 8388608): B = 41287889481490 (mod 79164837199872), clock 43, endpoint 147299229065 + 282429536481 z. -/
def route1899 : Chain :=
  ⟨⟨41287889481490, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41287889481490 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 4375039 (mod 8388608): B = 41288049913618 (mod 79164837199872), clock 43, endpoint 441899404274 + 847288609443 z. -/
def route1900 : Chain :=
  ⟨⟨41288049913618, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41288049913618 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 4375130 (mod 8388608): B = 41288908697362 (mod 79164837199872), clock 43, endpoint 147302865233 + 282429536481 z. -/
def route1901 : Chain :=
  ⟨⟨41288908697362, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41288908697362 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 4375550 (mod 8388608): B = 41292872314642 (mod 79164837199872), clock 43, endpoint 441951017663 + 847288609443 z. -/
def route1902 : Chain :=
  ⟨⟨41292872314642, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41292872314642 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 4376211 (mod 8388608): B = 41299110293266 (mod 79164837199872), clock 43, endpoint 442017781751 + 847288609443 z. -/
def route1903 : Chain :=
  ⟨⟨41299110293266, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41299110293266 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 4376482 (mod 8388608): B = 41301667770130 (mod 79164837199872), clock 43, endpoint 16372042742 + 31381059609 z. -/
def route1904 : Chain :=
  ⟨⟨41301667770130, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41301667770130 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 4376658 (mod 8388608): B = 41303328714514 (mod 79164837199872), clock 43, endpoint 147354310280 + 282429536481 z. -/
def route1905 : Chain :=
  ⟨⟨41303328714514, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41303328714514 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 4376699 (mod 8388608): B = 41303715639058 (mod 79164837199872), clock 43, endpoint 442067072033 + 847288609443 z. -/
def route1906 : Chain :=
  ⟨⟨41303715639058, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41303715639058 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 4377138 (mod 8388608): B = 41307858562834 (mod 79164837199872), clock 43, endpoint 147370471031 + 282429536481 z. -/
def route1907 : Chain :=
  ⟨⟨41307858562834, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41307858562834 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 4377499 (mod 8388608): B = 41311265386258 (mod 79164837199872), clock 43, endpoint 442147875770 + 847288609443 z. -/
def route1908 : Chain :=
  ⟨⟨41311265386258, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41311265386258 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 4377549 (mod 8388608): B = 41311737245458 (mod 79164837199872), clock 43, endpoint 49128102890 + 94143178827 z. -/
def route1909 : Chain :=
  ⟨⟨41311737245458, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41311737245458 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 4377569 (mod 8388608): B = 41311925989138 (mod 79164837199872), clock 43, endpoint 442154946098 + 847288609443 z. -/
def route1910 : Chain :=
  ⟨⟨41311925989138, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41311925989138 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 4378015 (mod 8388608): B = 41316134973202 (mod 79164837199872), clock 43, endpoint 5459259188 + 10460353203 z. -/
def route1911 : Chain :=
  ⟨⟨41316134973202, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41316134973202 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 4378319 (mod 8388608): B = 41319003877138 (mod 79164837199872), clock 43, endpoint 147410233202 + 282429536481 z. -/
def route1912 : Chain :=
  ⟨⟨41319003877138, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41319003877138 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 4378334 (mod 8388608): B = 41319145434898 (mod 79164837199872), clock 43, endpoint 3980089932041 + 7625597484987 z. -/
def route1913 : Chain :=
  ⟨⟨41319145434898, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41319145434898 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 4378475 (mod 8388608): B = 41320476077842 (mod 79164837199872), clock 43, endpoint 442246456334 + 847288609443 z. -/
def route1914 : Chain :=
  ⟨⟨41320476077842, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41320476077842 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 4378535 (mod 8388608): B = 41321042308882 (mod 79164837199872), clock 43, endpoint 16379722838 + 31381059609 z. -/
def route1915 : Chain :=
  ⟨⟨41321042308882, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41321042308882 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 4378546 (mod 8388608): B = 41321146117906 (mod 79164837199872), clock 43, endpoint 49139291963 + 94143178827 z. -/
def route1916 : Chain :=
  ⟨⟨41321146117906, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41321146117906 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 4378929 (mod 8388608): B = 41324760559378 (mod 79164837199872), clock 43, endpoint 49143590273 + 94143178827 z. -/
def route1917 : Chain :=
  ⟨⟨41324760559378, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41324760559378 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 4378930 (mod 8388608): B = 41324769996562 (mod 79164837199872), clock 43, endpoint 442292413457 + 847288609443 z. -/
def route1918 : Chain :=
  ⟨⟨41324769996562, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41324769996562 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 4379328 (mod 8388608): B = 41328525995794 (mod 79164837199872), clock 43, endpoint 147444204440 + 282429536481 z. -/
def route1919 : Chain :=
  ⟨⟨41328525995794, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41328525995794 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 4380317 (mod 8388608): B = 41337859370770 (mod 79164837199872), clock 43, endpoint 16386389147 + 31381059609 z. -/
def route1920 : Chain :=
  ⟨⟨41337859370770, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41337859370770 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 4380617 (mod 8388608): B = 41340690525970 (mod 79164837199872), clock 43, endpoint 147487602782 + 282429536481 z. -/
def route1921 : Chain :=
  ⟨⟨41340690525970, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41340690525970 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 4380706 (mod 8388608): B = 41341530435346 (mod 79164837199872), clock 43, endpoint 49163533085 + 94143178827 z. -/
def route1922 : Chain :=
  ⟨⟨41341530435346, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41341530435346 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 4380879 (mod 8388608): B = 41343163068178 (mod 79164837199872), clock 43, endpoint 49165474619 + 94143178827 z. -/
def route1923 : Chain :=
  ⟨⟨41343163068178, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41343163068178 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 4380937 (mod 8388608): B = 41343710424850 (mod 79164837199872), clock 43, endpoint 5462902838 + 10460353203 z. -/
def route1924 : Chain :=
  ⟨⟨41343710424850, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41343710424850 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 4381005 (mod 8388608): B = 41344352153362 (mod 79164837199872), clock 43, endpoint 147500666057 + 282429536481 z. -/
def route1925 : Chain :=
  ⟨⟨41344352153362, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41344352153362 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 4381079 (mod 8388608): B = 41345050504978 (mod 79164837199872), clock 43, endpoint 147503157500 + 282429536481 z. -/
def route1926 : Chain :=
  ⟨⟨41345050504978, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41345050504978 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 4381428 (mod 8388608): B = 41348344082194 (mod 79164837199872), clock 43, endpoint 1327634169389 + 2541865828329 z. -/
def route1927 : Chain :=
  ⟨⟨41348344082194, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41348344082194 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 4381475 (mod 8388608): B = 41348787629842 (mod 79164837199872), clock 43, endpoint 442549470350 + 847288609443 z. -/
def route1928 : Chain :=
  ⟨⟨41348787629842, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41348787629842 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 4381574 (mod 8388608): B = 41349721911058 (mod 79164837199872), clock 43, endpoint 49173274424 + 94143178827 z. -/
def route1929 : Chain :=
  ⟨⟨41349721911058, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41349721911058 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 4382377 (mod 8388608): B = 41357299969810 (mod 79164837199872), clock 43, endpoint 49182286286 + 94143178827 z. -/
def route1930 : Chain :=
  ⟨⟨41357299969810, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41357299969810 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 4383351 (mod 8388608): B = 41366491787026 (mod 79164837199872), clock 43, endpoint 49193217236 + 94143178827 z. -/
def route1931 : Chain :=
  ⟨⟨41366491787026, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41366491787026 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 4383402 (mod 8388608): B = 41366973083410 (mod 79164837199872), clock 43, endpoint 147581368787 + 282429536481 z. -/
def route1932 : Chain :=
  ⟨⟨41366973083410, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41366973083410 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 4383870 (mod 8388608): B = 41371389685522 (mod 79164837199872), clock 43, endpoint 442791376544 + 847288609443 z. -/
def route1933 : Chain :=
  ⟨⟨41371389685522, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41371389685522 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 4384046 (mod 8388608): B = 41373050629906 (mod 79164837199872), clock 43, endpoint 49201017041 + 94143178827 z. -/
def route1934 : Chain :=
  ⟨⟨41373050629906, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41373050629906 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 4384423 (mod 8388608): B = 41376608448274 (mod 79164837199872), clock 43, endpoint 16401749339 + 31381059609 z. -/
def route1935 : Chain :=
  ⟨⟨41376608448274, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41376608448274 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 4384541 (mod 8388608): B = 41377722035986 (mod 79164837199872), clock 43, endpoint 147619716893 + 282429536481 z. -/
def route1936 : Chain :=
  ⟨⟨41377722035986, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41377722035986 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 4384932 (mod 8388608): B = 41381411974930 (mod 79164837199872), clock 43, endpoint 147632881169 + 282429536481 z. -/
def route1937 : Chain :=
  ⟨⟨41381411974930, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41381411974930 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 4384978 (mod 8388608): B = 41381846085394 (mod 79164837199872), clock 43, endpoint 147634429907 + 282429536481 z. -/
def route1938 : Chain :=
  ⟨⟨41381846085394, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41381846085394 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 4384984 (mod 8388608): B = 41381902708498 (mod 79164837199872), clock 43, endpoint 442903895750 + 847288609443 z. -/
def route1939 : Chain :=
  ⟨⟨41381902708498, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41381902708498 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 4385195 (mod 8388608): B = 41383893954322 (mod 79164837199872), clock 43, endpoint 49213911971 + 94143178827 z. -/
def route1940 : Chain :=
  ⟨⟨41383893954322, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41383893954322 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 4385426 (mod 8388608): B = 41386073943826 (mod 79164837199872), clock 43, endpoint 147649513277 + 282429536481 z. -/
def route1941 : Chain :=
  ⟨⟨41386073943826, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41386073943826 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 4385489 (mod 8388608): B = 41386668486418 (mod 79164837199872), clock 43, endpoint 147651634370 + 282429536481 z. -/
def route1942 : Chain :=
  ⟨⟨41386668486418, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41386668486418 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 4385596 (mod 8388608): B = 41387678265106 (mod 79164837199872), clock 43, endpoint 1328897131823 + 2541865828329 z. -/
def route1943 : Chain :=
  ⟨⟨41387678265106, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41387678265106 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 4385918 (mod 8388608): B = 41390717038354 (mod 79164837199872), clock 43, endpoint 147666078038 + 282429536481 z. -/
def route1944 : Chain :=
  ⟨⟨41390717038354, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41390717038354 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 4386239 (mod 8388608): B = 41393746374418 (mod 79164837199872), clock 43, endpoint 49225628513 + 94143178827 z. -/
def route1945 : Chain :=
  ⟨⟨41393746374418, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41393746374418 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 4386486 (mod 8388608): B = 41396077358866 (mod 79164837199872), clock 43, endpoint 49228400531 + 94143178827 z. -/
def route1946 : Chain :=
  ⟨⟨41396077358866, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41396077358866 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 4386846 (mod 8388608): B = 41399474745106 (mod 79164837199872), clock 43, endpoint 147697322150 + 282429536481 z. -/
def route1947 : Chain :=
  ⟨⟨41399474745106, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41399474745106 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 4386948 (mod 8388608): B = 41400437337874 (mod 79164837199872), clock 43, endpoint 443102268926 + 847288609443 z. -/
def route1948 : Chain :=
  ⟨⟨41400437337874, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41400437337874 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 4387122 (mod 8388608): B = 41402079407890 (mod 79164837199872), clock 43, endpoint 3988078593653 + 7625597484987 z. -/
def route1949 : Chain :=
  ⟨⟨41402079407890, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41402079407890 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 4387161 (mod 8388608): B = 41402447458066 (mod 79164837199872), clock 43, endpoint 147707927642 + 282429536481 z. -/
def route1950 : Chain :=
  ⟨⟨41402447458066, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41402447458066 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 4387267 (mod 8388608): B = 41403447799570 (mod 79164837199872), clock 43, endpoint 1329403468250 + 2541865828329 z. -/
def route1951 : Chain :=
  ⟨⟨41403447799570, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41403447799570 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 4387691 (mod 8388608): B = 41407449165586 (mod 79164837199872), clock 43, endpoint 443177315399 + 847288609443 z. -/
def route1952 : Chain :=
  ⟨⟨41407449165586, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41407449165586 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 4387875 (mod 8388608): B = 41409185607442 (mod 79164837199872), clock 43, endpoint 49243988918 + 94143178827 z. -/
def route1953 : Chain :=
  ⟨⟨41409185607442, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41409185607442 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 4388146 (mod 8388608): B = 41411743084306 (mod 79164837199872), clock 43, endpoint 147741090842 + 282429536481 z. -/
def route1954 : Chain :=
  ⟨⟨41411743084306, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41411743084306 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 4388307 (mod 8388608): B = 41413262470930 (mod 79164837199872), clock 43, endpoint 443239534277 + 847288609443 z. -/
def route1955 : Chain :=
  ⟨⟨41413262470930, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41413262470930 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 4388363 (mod 8388608): B = 41413790953234 (mod 79164837199872), clock 43, endpoint 49249465616 + 94143178827 z. -/
def route1956 : Chain :=
  ⟨⟨41413790953234, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41413790953234 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 4388587 (mod 8388608): B = 41415904882450 (mod 79164837199872), clock 43, endpoint 1329803446763 + 2541865828329 z. -/
def route1957 : Chain :=
  ⟨⟨41415904882450, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41415904882450 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 4388954 (mod 8388608): B = 41419368328978 (mod 79164837199872), clock 43, endpoint 49256098256 + 94143178827 z. -/
def route1958 : Chain :=
  ⟨⟨41419368328978, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41419368328978 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 4389524 (mod 8388608): B = 41424747523858 (mod 79164837199872), clock 43, endpoint 443362456964 + 847288609443 z. -/
def route1959 : Chain :=
  ⟨⟨41424747523858, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41424747523858 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 4389599 (mod 8388608): B = 41425455312658 (mod 79164837199872), clock 43, endpoint 147790010774 + 282429536481 z. -/
def route1960 : Chain :=
  ⟨⟨41425455312658, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41425455312658 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 4389700 (mod 8388608): B = 41426408468242 (mod 79164837199872), clock 43, endpoint 1330140701360 + 2541865828329 z. -/
def route1961 : Chain :=
  ⟨⟨41426408468242, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41426408468242 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 4389713 (mod 8388608): B = 41426531151634 (mod 79164837199872), clock 43, endpoint 16421538773 + 31381059609 z. -/
def route1962 : Chain :=
  ⟨⟨41426531151634, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41426531151634 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 4390057 (mod 8388608): B = 41429777542930 (mod 79164837199872), clock 43, endpoint 16422825647 + 31381059609 z. -/
def route1963 : Chain :=
  ⟨⟨41429777542930, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41429777542930 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 4390383 (mod 8388608): B = 41432854064914 (mod 79164837199872), clock 43, endpoint 49272135554 + 94143178827 z. -/
def route1964 : Chain :=
  ⟨⟨41432854064914, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41432854064914 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 4390589 (mod 8388608): B = 41434798124818 (mod 79164837199872), clock 43, endpoint 443470026944 + 847288609443 z. -/
def route1965 : Chain :=
  ⟨⟨41434798124818, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41434798124818 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 4390931 (mod 8388608): B = 41438025641746 (mod 79164837199872), clock 43, endpoint 147834856847 + 282429536481 z. -/
def route1966 : Chain :=
  ⟨⟨41438025641746, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41438025641746 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 4391024 (mod 8388608): B = 41438903299858 (mod 79164837199872), clock 43, endpoint 147837987992 + 282429536481 z. -/
def route1967 : Chain :=
  ⟨⟨41438903299858, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41438903299858 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 4391311 (mod 8388608): B = 41441611771666 (mod 79164837199872), clock 43, endpoint 16427516753 + 31381059609 z. -/
def route1968 : Chain :=
  ⟨⟨41441611771666, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41441611771666 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 4391384 (mod 8388608): B = 41442300686098 (mod 79164837199872), clock 43, endpoint 16427789840 + 31381059609 z. -/
def route1969 : Chain :=
  ⟨⟨41442300686098, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41442300686098 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 4391527 (mod 8388608): B = 41443650203410 (mod 79164837199872), clock 43, endpoint 16428324791 + 31381059609 z. -/
def route1970 : Chain :=
  ⟨⟨41443650203410, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41443650203410 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 4391879 (mod 8388608): B = 41446972092178 (mod 79164837199872), clock 43, endpoint 49288924775 + 94143178827 z. -/
def route1971 : Chain :=
  ⟨⟨41446972092178, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41446972092178 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 4392285 (mod 8388608): B = 41450803588882 (mod 79164837199872), clock 43, endpoint 16431160403 + 31381059609 z. -/
def route1972 : Chain :=
  ⟨⟨41450803588882, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41450803588882 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 4392911 (mod 8388608): B = 41456711266066 (mod 79164837199872), clock 43, endpoint 5477834072 + 10460353203 z. -/
def route1973 : Chain :=
  ⟨⟨41456711266066, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41456711266066 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 4393472 (mod 8388608): B = 41462005526290 (mod 79164837199872), clock 43, endpoint 147920407805 + 282429536481 z. -/
def route1974 : Chain :=
  ⟨⟨41462005526290, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41462005526290 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 4393867 (mod 8388608): B = 41465733213970 (mod 79164837199872), clock 43, endpoint 49311235586 + 94143178827 z. -/
def route1975 : Chain :=
  ⟨⟨41465733213970, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41465733213970 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 4394238 (mod 8388608): B = 41469234409234 (mod 79164837199872), clock 43, endpoint 147946197665 + 282429536481 z. -/
def route1976 : Chain :=
  ⟨⟨41469234409234, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41469234409234 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 4394443 (mod 8388608): B = 41471169031954 (mod 79164837199872), clock 43, endpoint 16439233295 + 31381059609 z. -/
def route1977 : Chain :=
  ⟨⟨41471169031954, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41471169031954 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 4394703 (mod 8388608): B = 41473622699794 (mod 79164837199872), clock 43, endpoint 147961853390 + 282429536481 z. -/
def route1978 : Chain :=
  ⟨⟨41473622699794, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41473622699794 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 4395104 (mod 8388608): B = 41477407010578 (mod 79164837199872), clock 43, endpoint 1826856227 + 3486784401 z. -/
def route1979 : Chain :=
  ⟨⟨41477407010578, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41477407010578 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 4395471 (mod 8388608): B = 41480870457106 (mod 79164837199872), clock 43, endpoint 49329236864 + 94143178827 z. -/
def route1980 : Chain :=
  ⟨⟨41480870457106, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41480870457106 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 4395491 (mod 8388608): B = 41481059200786 (mod 79164837199872), clock 43, endpoint 147988383950 + 282429536481 z. -/
def route1981 : Chain :=
  ⟨⟨41481059200786, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41481059200786 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 4395535 (mod 8388608): B = 41481474436882 (mod 79164837199872), clock 43, endpoint 49329955118 + 94143178827 z. -/
def route1982 : Chain :=
  ⟨⟨41481474436882, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41481474436882 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 4395536 (mod 8388608): B = 41481483874066 (mod 79164837199872), clock 43, endpoint 443969697059 + 847288609443 z. -/
def route1983 : Chain :=
  ⟨⟨41481483874066, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41481483874066 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 4395691 (mod 8388608): B = 41482946637586 (mod 79164837199872), clock 43, endpoint 147995117597 + 282429536481 z. -/
def route1984 : Chain :=
  ⟨⟨41482946637586, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41482946637586 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 4395704 (mod 8388608): B = 41483069320978 (mod 79164837199872), clock 43, endpoint 147995555282 + 282429536481 z. -/
def route1985 : Chain :=
  ⟨⟨41483069320978, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41483069320978 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 4395745 (mod 8388608): B = 41483456245522 (mod 79164837199872), clock 43, endpoint 49332311894 + 94143178827 z. -/
def route1986 : Chain :=
  ⟨⟨41483456245522, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41483456245522 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 4396397 (mod 8388608): B = 41489609289490 (mod 79164837199872), clock 43, endpoint 16446543041 + 31381059609 z. -/
def route1987 : Chain :=
  ⟨⟨41489609289490, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41489609289490 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 4396509 (mod 8388608): B = 41490666254098 (mod 79164837199872), clock 43, endpoint 49340886068 + 94143178827 z. -/
def route1988 : Chain :=
  ⟨⟨41490666254098, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41490666254098 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 4396988 (mod 8388608): B = 41495186665234 (mod 79164837199872), clock 43, endpoint 148038785282 + 282429536481 z. -/
def route1989 : Chain :=
  ⟨⟨41495186665234, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41495186665234 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 4397047 (mod 8388608): B = 41495743459090 (mod 79164837199872), clock 43, endpoint 148040771708 + 282429536481 z. -/
def route1990 : Chain :=
  ⟨⟨41495743459090, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41495743459090 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 4397065 (mod 8388608): B = 41495913328402 (mod 79164837199872), clock 43, endpoint 16449041972 + 31381059609 z. -/
def route1991 : Chain :=
  ⟨⟨41495913328402, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41495913328402 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 4397657 (mod 8388608): B = 41501500141330 (mod 79164837199872), clock 43, endpoint 16451256593 + 31381059609 z. -/
def route1992 : Chain :=
  ⟨⟨41501500141330, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41501500141330 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 4397719 (mod 8388608): B = 41502085246738 (mod 79164837199872), clock 43, endpoint 148063396754 + 282429536481 z. -/
def route1993 : Chain :=
  ⟨⟨41502085246738, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41502085246738 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 4398301 (mod 8388608): B = 41507577687826 (mod 79164837199872), clock 43, endpoint 148082991662 + 282429536481 z. -/
def route1994 : Chain :=
  ⟨⟨41507577687826, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41507577687826 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 4398493 (mod 8388608): B = 41509389627154 (mod 79164837199872), clock 43, endpoint 49363151987 + 94143178827 z. -/
def route1995 : Chain :=
  ⟨⟨41509389627154, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41509389627154 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 4399359 (mod 8388608): B = 41517562228498 (mod 79164837199872), clock 43, endpoint 148118612642 + 282429536481 z. -/
def route1996 : Chain :=
  ⟨⟨41517562228498, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41517562228498 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 4400061 (mod 8388608): B = 41524187131666 (mod 79164837199872), clock 43, endpoint 49380749246 + 94143178827 z. -/
def route1997 : Chain :=
  ⟨⟨41524187131666, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41524187131666 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 4400612 (mod 8388608): B = 41529387020050 (mod 79164837199872), clock 43, endpoint 148160798927 + 282429536481 z. -/
def route1998 : Chain :=
  ⟨⟨41529387020050, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41529387020050 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 4401442 (mod 8388608): B = 41537219882770 (mod 79164837199872), clock 43, endpoint 16465415951 + 31381059609 z. -/
def route1999 : Chain :=
  ⟨⟨41537219882770, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41537219882770 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 4401548 (mod 8388608): B = 41538220224274 (mod 79164837199872), clock 43, endpoint 148192312385 + 282429536481 z. -/
def route2000 : Chain :=
  ⟨⟨41538220224274, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41538220224274 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 4401618 (mod 8388608): B = 41538880827154 (mod 79164837199872), clock 43, endpoint 148194669161 + 282429536481 z. -/
def route2001 : Chain :=
  ⟨⟨41538880827154, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41538880827154 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 4401835 (mod 8388608): B = 41540928696082 (mod 79164837199872), clock 43, endpoint 49400658389 + 94143178827 z. -/
def route2002 : Chain :=
  ⟨⟨41540928696082, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41540928696082 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 4401940 (mod 8388608): B = 41541919600402 (mod 79164837199872), clock 43, endpoint 444616530986 + 847288609443 z. -/
def route2003 : Chain :=
  ⟨⟨41541919600402, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41541919600402 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 4402175 (mod 8388608): B = 41544137338642 (mod 79164837199872), clock 43, endpoint 148213422362 + 282429536481 z. -/
def route2004 : Chain :=
  ⟨⟨41544137338642, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41544137338642 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 4402176 (mod 8388608): B = 41544146775826 (mod 79164837199872), clock 43, endpoint 444640368089 + 847288609443 z. -/
def route2005 : Chain :=
  ⟨⟨41544146775826, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41544146775826 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 4402393 (mod 8388608): B = 41546194644754 (mod 79164837199872), clock 43, endpoint 16468973561 + 31381059609 z. -/
def route2006 : Chain :=
  ⟨⟨41546194644754, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41546194644754 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 4402461 (mod 8388608): B = 41546836373266 (mod 79164837199872), clock 43, endpoint 444669154427 + 847288609443 z. -/
def route2007 : Chain :=
  ⟨⟨41546836373266, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41546836373266 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 4402996 (mod 8388608): B = 41551885266706 (mod 79164837199872), clock 43, endpoint 444723191921 + 847288609443 z. -/
def route2008 : Chain :=
  ⟨⟨41551885266706, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41551885266706 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 4403088 (mod 8388608): B = 41552753487634 (mod 79164837199872), clock 43, endpoint 49414720484 + 94143178827 z. -/
def route2009 : Chain :=
  ⟨⟨41552753487634, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41552753487634 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 4403454 (mod 8388608): B = 41556207496978 (mod 79164837199872), clock 43, endpoint 148256484023 + 282429536481 z. -/
def route2010 : Chain :=
  ⟨⟨41556207496978, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41556207496978 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 4403545 (mod 8388608): B = 41557066280722 (mod 79164837199872), clock 43, endpoint 148259547830 + 282429536481 z. -/
def route2011 : Chain :=
  ⟨⟨41557066280722, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41557066280722 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 4403634 (mod 8388608): B = 41557906190098 (mod 79164837199872), clock 43, endpoint 5491205345 + 10460353203 z. -/
def route2012 : Chain :=
  ⟨⟨41557906190098, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41557906190098 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 4404474 (mod 8388608): B = 41565833424658 (mod 79164837199872), clock 43, endpoint 5492252801 + 10460353203 z. -/
def route2013 : Chain :=
  ⟨⟨41565833424658, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41565833424658 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 4404762 (mod 8388608): B = 41568551333650 (mod 79164837199872), clock 43, endpoint 49433507354 + 94143178827 z. -/
def route2014 : Chain :=
  ⟨⟨41568551333650, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41568551333650 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 4405343 (mod 8388608): B = 41574034337554 (mod 79164837199872), clock 43, endpoint 5493336419 + 10460353203 z. -/
def route2015 : Chain :=
  ⟨⟨41574034337554, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41574034337554 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 4405471 (mod 8388608): B = 41575242297106 (mod 79164837199872), clock 43, endpoint 148324392830 + 282429536481 z. -/
def route2016 : Chain :=
  ⟨⟨41575242297106, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41575242297106 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 4405666 (mod 8388608): B = 41577082547986 (mod 79164837199872), clock 43, endpoint 49443652712 + 94143178827 z. -/
def route2017 : Chain :=
  ⟨⟨41577082547986, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41577082547986 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 4405959 (mod 8388608): B = 41579847642898 (mod 79164837199872), clock 43, endpoint 148340822924 + 282429536481 z. -/
def route2018 : Chain :=
  ⟨⟨41579847642898, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41579847642898 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 4406279 (mod 8388608): B = 41582867541778 (mod 79164837199872), clock 43, endpoint 5494503584 + 10460353203 z. -/
def route2019 : Chain :=
  ⟨⟨41582867541778, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41582867541778 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 4406288 (mod 8388608): B = 41582952476434 (mod 79164837199872), clock 43, endpoint 445055699306 + 847288609443 z. -/
def route2020 : Chain :=
  ⟨⟨41582952476434, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41582952476434 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 4406446 (mod 8388608): B = 41584443551506 (mod 79164837199872), clock 43, endpoint 148357219349 + 282429536481 z. -/
def route2021 : Chain :=
  ⟨⟨41584443551506, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41584443551506 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 4406460 (mod 8388608): B = 41584575672082 (mod 79164837199872), clock 43, endpoint 1335219216326 + 2541865828329 z. -/
def route2022 : Chain :=
  ⟨⟨41584575672082, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41584575672082 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 4406743 (mod 8388608): B = 41587246395154 (mod 79164837199872), clock 43, endpoint 49455739604 + 94143178827 z. -/
def route2023 : Chain :=
  ⟨⟨41587246395154, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41587246395154 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 4406767 (mod 8388608): B = 41587472887570 (mod 79164837199872), clock 43, endpoint 16485336317 + 31381059609 z. -/
def route2024 : Chain :=
  ⟨⟨41587472887570, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41587472887570 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 4407420 (mod 8388608): B = 41593635368722 (mod 79164837199872), clock 43, endpoint 148390012199 + 282429536481 z. -/
def route2025 : Chain :=
  ⟨⟨41593635368722, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41593635368722 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 4407630 (mod 8388608): B = 41595617177362 (mod 79164837199872), clock 43, endpoint 148397082527 + 282429536481 z. -/
def route2026 : Chain :=
  ⟨⟨41595617177362, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41595617177362 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 4407706 (mod 8388608): B = 41596334403346 (mod 79164837199872), clock 43, endpoint 16488849035 + 31381059609 z. -/
def route2027 : Chain :=
  ⟨⟨41596334403346, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41596334403346 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 4407996 (mod 8388608): B = 41599071186706 (mod 79164837199872), clock 43, endpoint 49469801699 + 94143178827 z. -/
def route2028 : Chain :=
  ⟨⟨41599071186706, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41599071186706 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 4408232 (mod 8388608): B = 41601298362130 (mod 79164837199872), clock 43, endpoint 148417350797 + 282429536481 z. -/
def route2029 : Chain :=
  ⟨⟨41601298362130, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41601298362130 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 4408414 (mod 8388608): B = 41603015929618 (mod 79164837199872), clock 43, endpoint 49474492805 + 94143178827 z. -/
def route2030 : Chain :=
  ⟨⟨41603015929618, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41603015929618 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 4408534 (mod 8388608): B = 41604148391698 (mod 79164837199872), clock 43, endpoint 148427518601 + 282429536481 z. -/
def route2031 : Chain :=
  ⟨⟨41604148391698, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41604148391698 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 4408580 (mod 8388608): B = 41604582502162 (mod 79164837199872), clock 43, endpoint 148429067339 + 282429536481 z. -/
def route2032 : Chain :=
  ⟨⟨41604582502162, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41604582502162 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 4408906 (mod 8388608): B = 41607659024146 (mod 79164837199872), clock 43, endpoint 49480014395 + 94143178827 z. -/
def route2033 : Chain :=
  ⟨⟨41607659024146, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41607659024146 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 4409422 (mod 8388608): B = 41612528611090 (mod 79164837199872), clock 43, endpoint 445372247954 + 847288609443 z. -/
def route2034 : Chain :=
  ⟨⟨41612528611090, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41612528611090 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 4409788 (mod 8388608): B = 41615982620434 (mod 79164837199872), clock 43, endpoint 148469738555 + 282429536481 z. -/
def route2035 : Chain :=
  ⟨⟨41615982620434, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41615982620434 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 4410494 (mod 8388608): B = 41622645272338 (mod 79164837199872), clock 43, endpoint 1336441574882 + 2541865828329 z. -/
def route2036 : Chain :=
  ⟨⟨41622645272338, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41622645272338 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 4410666 (mod 8388608): B = 41624268467986 (mod 79164837199872), clock 43, endpoint 16499922140 + 31381059609 z. -/
def route2037 : Chain :=
  ⟨⟨41624268467986, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41624268467986 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 4410671 (mod 8388608): B = 41624315653906 (mod 79164837199872), clock 43, endpoint 5499980282 + 10460353203 z. -/
def route2038 : Chain :=
  ⟨⟨41624315653906, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41624315653906 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 4410735 (mod 8388608): B = 41624919633682 (mod 79164837199872), clock 43, endpoint 1833353363 + 3486784401 z. -/
def route2039 : Chain :=
  ⟨⟨41624919633682, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41624919633682 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 4410902 (mod 8388608): B = 41626495643410 (mod 79164837199872), clock 43, endpoint 148507244957 + 282429536481 z. -/
def route2040 : Chain :=
  ⟨⟨41626495643410, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41626495643410 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 4410959 (mod 8388608): B = 41627033562898 (mod 79164837199872), clock 43, endpoint 49503054683 + 94143178827 z. -/
def route2041 : Chain :=
  ⟨⟨41627033562898, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41627033562898 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 4411382 (mod 8388608): B = 41631025491730 (mod 79164837199872), clock 43, endpoint 445570217111 + 847288609443 z. -/
def route2042 : Chain :=
  ⟨⟨41631025491730, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41631025491730 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 4411539 (mod 8388608): B = 41632507129618 (mod 79164837199872), clock 43, endpoint 148528691615 + 282429536481 z. -/
def route2043 : Chain :=
  ⟨⟨41632507129618, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41632507129618 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 4411704 (mod 8388608): B = 41634064264978 (mod 79164837199872), clock 43, endpoint 148534246874 + 282429536481 z. -/
def route2044 : Chain :=
  ⟨⟨41634064264978, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41634064264978 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 4412162 (mod 8388608): B = 41638386495250 (mod 79164837199872), clock 43, endpoint 16505518547 + 31381059609 z. -/
def route2045 : Chain :=
  ⟨⟨41638386495250, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41638386495250 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 4413002 (mod 8388608): B = 41646313729810 (mod 79164837199872), clock 43, endpoint 16508660915 + 31381059609 z. -/
def route2046 : Chain :=
  ⟨⟨41646313729810, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41646313729810 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 4413392 (mod 8388608): B = 41649994231570 (mod 79164837199872), clock 43, endpoint 49530359612 + 94143178827 z. -/
def route2047 : Chain :=
  ⟨⟨41649994231570, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41649994231570 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 4413565 (mod 8388608): B = 41651626864402 (mod 79164837199872), clock 43, endpoint 16510767050 + 31381059609 z. -/
def route2048 : Chain :=
  ⟨⟨41651626864402, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41651626864402 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 4413671 (mod 8388608): B = 41652627205906 (mod 79164837199872), clock 43, endpoint 445801416815 + 847288609443 z. -/
def route2049 : Chain :=
  ⟨⟨41652627205906, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41652627205906 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 4413892 (mod 8388608): B = 41654712823570 (mod 79164837199872), clock 43, endpoint 445823738840 + 847288609443 z. -/
def route2050 : Chain :=
  ⟨⟨41654712823570, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41654712823570 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 4414282 (mod 8388608): B = 41658393325330 (mod 79164837199872), clock 43, endpoint 148621043558 + 282429536481 z. -/
def route2051 : Chain :=
  ⟨⟨41658393325330, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41658393325330 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 4415533 (mod 8388608): B = 41670199242514 (mod 79164837199872), clock 43, endpoint 148663162505 + 282429536481 z. -/
def route2052 : Chain :=
  ⟨⟨41670199242514, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41670199242514 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 4415612 (mod 8388608): B = 41670944780050 (mod 79164837199872), clock 43, endpoint 148665822293 + 282429536481 z. -/
def route2053 : Chain :=
  ⟨⟨41670944780050, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41670944780050 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 4415679 (mod 8388608): B = 41671577071378 (mod 79164837199872), clock 43, endpoint 16518675341 + 31381059609 z. -/
def route2054 : Chain :=
  ⟨⟨41671577071378, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41671577071378 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 4415961 (mod 8388608): B = 41674238357266 (mod 79164837199872), clock 43, endpoint 5506576760 + 10460353203 z. -/
def route2055 : Chain :=
  ⟨⟨41674238357266, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41674238357266 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 4416201 (mod 8388608): B = 41676503281426 (mod 79164837199872), clock 43, endpoint 16520628098 + 31381059609 z. -/
def route2056 : Chain :=
  ⟨⟨41676503281426, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41676503281426 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 4416302 (mod 8388608): B = 41677456437010 (mod 79164837199872), clock 43, endpoint 446067160103 + 847288609443 z. -/
def route2057 : Chain :=
  ⟨⟨41677456437010, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41677456437010 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 4416317 (mod 8388608): B = 41677597994770 (mod 79164837199872), clock 43, endpoint 49563186131 + 94143178827 z. -/
def route2058 : Chain :=
  ⟨⟨41677597994770, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41677597994770 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 4416525 (mod 8388608): B = 41679560929042 (mod 79164837199872), clock 43, endpoint 16521840155 + 31381059609 z. -/
def route2059 : Chain :=
  ⟨⟨41679560929042, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41679560929042 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 4416726 (mod 8388608): B = 41681457803026 (mod 79164837199872), clock 43, endpoint 148703328695 + 282429536481 z. -/
def route2060 : Chain :=
  ⟨⟨41681457803026, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41681457803026 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 4416820 (mod 8388608): B = 41682344898322 (mod 79164837199872), clock 43, endpoint 446119480523 + 847288609443 z. -/
def route2061 : Chain :=
  ⟨⟨41682344898322, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41682344898322 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 4417326 (mod 8388608): B = 41687120113426 (mod 79164837199872), clock 43, endpoint 49574509877 + 94143178827 z. -/
def route2062 : Chain :=
  ⟨⟨41687120113426, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41687120113426 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 4417538 (mod 8388608): B = 41689120796434 (mod 79164837199872), clock 43, endpoint 49576889099 + 94143178827 z. -/
def route2063 : Chain :=
  ⟨⟨41689120796434, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41689120796434 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 4417767 (mod 8388608): B = 41691281911570 (mod 79164837199872), clock 43, endpoint 16526486369 + 31381059609 z. -/
def route2064 : Chain :=
  ⟨⟨41691281911570, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41691281911570 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 4417796 (mod 8388608): B = 41691555589906 (mod 79164837199872), clock 43, endpoint 148739353697 + 282429536481 z. -/
def route2065 : Chain :=
  ⟨⟨41691555589906, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41691555589906 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 4417986 (mod 8388608): B = 41693348654866 (mod 79164837199872), clock 43, endpoint 16527305630 + 31381059609 z. -/
def route2066 : Chain :=
  ⟨⟨41693348654866, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41693348654866 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 4418014 (mod 8388608): B = 41693612896018 (mod 79164837199872), clock 43, endpoint 148746693368 + 282429536481 z. -/
def route2067 : Chain :=
  ⟨⟨41693612896018, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41693612896018 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 4418264 (mod 8388608): B = 41695972192018 (mod 79164837199872), clock 43, endpoint 446265331274 + 847288609443 z. -/
def route2068 : Chain :=
  ⟨⟨41695972192018, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41695972192018 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 4418300 (mod 8388608): B = 41696311930642 (mod 79164837199872), clock 43, endpoint 49585440827 + 94143178827 z. -/
def route2069 : Chain :=
  ⟨⟨41696311930642, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41696311930642 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 4418386 (mod 8388608): B = 41697123528466 (mod 79164837199872), clock 43, endpoint 148759217948 + 282429536481 z. -/
def route2070 : Chain :=
  ⟨⟨41697123528466, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41697123528466 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 4418415 (mod 8388608): B = 41697397206802 (mod 79164837199872), clock 43, endpoint 16528910483 + 31381059609 z. -/
def route2071 : Chain :=
  ⟨⟨41697397206802, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41697397206802 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 4418606 (mod 8388608): B = 41699199708946 (mod 79164837199872), clock 43, endpoint 148766624957 + 282429536481 z. -/
def route2072 : Chain :=
  ⟨⟨41699199708946, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41699199708946 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 4418921 (mod 8388608): B = 41702172421906 (mod 79164837199872), clock 43, endpoint 5510267795 + 10460353203 z. -/
def route2073 : Chain :=
  ⟨⟨41702172421906, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41702172421906 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 4419048 (mod 8388608): B = 41703370944274 (mod 79164837199872), clock 43, endpoint 446344518935 + 847288609443 z. -/
def route2074 : Chain :=
  ⟨⟨41703370944274, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41703370944274 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 4419291 (mod 8388608): B = 41705664179986 (mod 79164837199872), clock 43, endpoint 148789687691 + 282429536481 z. -/
def route2075 : Chain :=
  ⟨⟨41705664179986, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41705664179986 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 4419326 (mod 8388608): B = 41705994481426 (mod 79164837199872), clock 43, endpoint 148790866079 + 282429536481 z. -/
def route2076 : Chain :=
  ⟨⟨41705994481426, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41705994481426 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 4419849 (mod 8388608): B = 41710930128658 (mod 79164837199872), clock 43, endpoint 1339276271051 + 2541865828329 z. -/
def route2077 : Chain :=
  ⟨⟨41710930128658, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41710930128658 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 4420033 (mod 8388608): B = 41712666570514 (mod 79164837199872), clock 43, endpoint 148814669513 + 282429536481 z. -/
def route2078 : Chain :=
  ⟨⟨41712666570514, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41712666570514 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 4420205 (mod 8388608): B = 41714289766162 (mod 79164837199872), clock 43, endpoint 16535606717 + 31381059609 z. -/
def route2079 : Chain :=
  ⟨⟨41714289766162, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41714289766162 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 4420352 (mod 8388608): B = 41715677032210 (mod 79164837199872), clock 43, endpoint 446476229030 + 847288609443 z. -/
def route2080 : Chain :=
  ⟨⟨41715677032210, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41715677032210 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 4420726 (mod 8388608): B = 41719206539026 (mod 79164837199872), clock 43, endpoint 5512518578 + 10460353203 z. -/
def route2081 : Chain :=
  ⟨⟨41719206539026, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41719206539026 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 4421138 (mod 8388608): B = 41723094658834 (mod 79164837199872), clock 43, endpoint 148851872903 + 282429536481 z. -/
def route2082 : Chain :=
  ⟨⟨41723094658834, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41723094658834 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 4422052 (mod 8388608): B = 41731720245010 (mod 79164837199872), clock 43, endpoint 148882645658 + 282429536481 z. -/
def route2083 : Chain :=
  ⟨⟨41731720245010, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41731720245010 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 4422199 (mod 8388608): B = 41733107511058 (mod 79164837199872), clock 43, endpoint 49629198296 + 94143178827 z. -/
def route2084 : Chain :=
  ⟨⟨41733107511058, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41733107511058 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 4422271 (mod 8388608): B = 41733786988306 (mod 79164837199872), clock 43, endpoint 49630006334 + 94143178827 z. -/
def route2085 : Chain :=
  ⟨⟨41733786988306, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41733786988306 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 4423232 (mod 8388608): B = 41742856122130 (mod 79164837199872), clock 43, endpoint 16546930463 + 31381059609 z. -/
def route2086 : Chain :=
  ⟨⟨41742856122130, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41742856122130 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 4423313 (mod 8388608): B = 41743620534034 (mod 79164837199872), clock 43, endpoint 49641700430 + 94143178827 z. -/
def route2087 : Chain :=
  ⟨⟨41743620534034, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41743620534034 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 4423591 (mod 8388608): B = 41746244071186 (mod 79164837199872), clock 43, endpoint 16548273452 + 31381059609 z. -/
def route2088 : Chain :=
  ⟨⟨41746244071186, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41746244071186 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 4423773 (mod 8388608): B = 41747961638674 (mod 79164837199872), clock 43, endpoint 49646862893 + 94143178827 z. -/
def route2089 : Chain :=
  ⟨⟨41747961638674, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41747961638674 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 4423869 (mod 8388608): B = 41748867608338 (mod 79164837199872), clock 43, endpoint 446831462468 + 847288609443 z. -/
def route2090 : Chain :=
  ⟨⟨41748867608338, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41748867608338 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 4423940 (mod 8388608): B = 41749537648402 (mod 79164837199872), clock 43, endpoint 49648737089 + 94143178827 z. -/
def route2091 : Chain :=
  ⟨⟨41749537648402, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41749537648402 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 4423945 (mod 8388608): B = 41749584834322 (mod 79164837199872), clock 43, endpoint 49648793204 + 94143178827 z. -/
def route2092 : Chain :=
  ⟨⟨41749584834322, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41749584834322 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 4424280 (mod 8388608): B = 41752746290962 (mod 79164837199872), clock 43, endpoint 148957658462 + 282429536481 z. -/
def route2093 : Chain :=
  ⟨⟨41752746290962, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41752746290962 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 4424722 (mod 8388608): B = 41756917526290 (mod 79164837199872), clock 43, endpoint 148972539818 + 282429536481 z. -/
def route2094 : Chain :=
  ⟨⟨41756917526290, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41756917526290 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 4425545 (mod 8388608): B = 41764684328722 (mod 79164837199872), clock 43, endpoint 149000248766 + 282429536481 z. -/
def route2095 : Chain :=
  ⟨⟨41764684328722, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41764684328722 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 4425576 (mod 8388608): B = 41764976881426 (mod 79164837199872), clock 43, endpoint 49667097494 + 94143178827 z. -/
def route2096 : Chain :=
  ⟨⟨41764976881426, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41764976881426 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 4425715 (mod 8388608): B = 41766288650002 (mod 79164837199872), clock 43, endpoint 49668657455 + 94143178827 z. -/
def route2097 : Chain :=
  ⟨⟨41766288650002, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41766288650002 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 4426428 (mod 8388608): B = 41773017362194 (mod 79164837199872), clock 43, endpoint 149029977809 + 282429536481 z. -/
def route2098 : Chain :=
  ⟨⟨41773017362194, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41773017362194 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 4426856 (mod 8388608): B = 41777056476946 (mod 79164837199872), clock 43, endpoint 149044387808 + 282429536481 z. -/
def route2099 : Chain :=
  ⟨⟨41777056476946, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41777056476946 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 4427179 (mod 8388608): B = 41780104687378 (mod 79164837199872), clock 43, endpoint 49685087549 + 94143178827 z. -/
def route2100 : Chain :=
  ⟨⟨41780104687378, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41780104687378 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 4427506 (mod 8388608): B = 41783190646546 (mod 79164837199872), clock 43, endpoint 149066272154 + 282429536481 z. -/
def route2101 : Chain :=
  ⟨⟨41783190646546, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41783190646546 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 4428203 (mod 8388608): B = 41789768363794 (mod 79164837199872), clock 43, endpoint 149089738907 + 282429536481 z. -/
def route2102 : Chain :=
  ⟨⟨41789768363794, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41789768363794 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 4428532 (mod 8388608): B = 41792873197330 (mod 79164837199872), clock 43, endpoint 4025722025297 + 7625597484987 z. -/
def route2103 : Chain :=
  ⟨⟨41792873197330, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41792873197330 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 4428910 (mod 8388608): B = 41796440452882 (mod 79164837199872), clock 43, endpoint 149113542341 + 282429536481 z. -/
def route2104 : Chain :=
  ⟨⟨41796440452882, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41796440452882 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 4429023 (mod 8388608): B = 41797506854674 (mod 79164837199872), clock 43, endpoint 49705782284 + 94143178827 z. -/
def route2105 : Chain :=
  ⟨⟨41797506854674, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41797506854674 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 4430099 (mod 8388608): B = 41807661264658 (mod 79164837199872), clock 43, endpoint 447460721579 + 847288609443 z. -/
def route2106 : Chain :=
  ⟨⟨41807661264658, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41807661264658 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 4431072 (mod 8388608): B = 41816843644690 (mod 79164837199872), clock 43, endpoint 149186333042 + 282429536481 z. -/
def route2107 : Chain :=
  ⟨⟨41816843644690, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41816843644690 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 4431113 (mod 8388608): B = 41817230569234 (mod 79164837199872), clock 43, endpoint 49729237814 + 94143178827 z. -/
def route2108 : Chain :=
  ⟨⟨41817230569234, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41817230569234 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 4431299 (mod 8388608): B = 41818985885458 (mod 79164837199872), clock 43, endpoint 447581927186 + 847288609443 z. -/
def route2109 : Chain :=
  ⟨⟨41818985885458, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41818985885458 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 4431869 (mod 8388608): B = 41824365080338 (mod 79164837199872), clock 43, endpoint 5526413579 + 10460353203 z. -/
def route2110 : Chain :=
  ⟨⟨41824365080338, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41824365080338 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 4432701 (mod 8388608): B = 41832216817426 (mod 79164837199872), clock 43, endpoint 16582353176 + 31381059609 z. -/
def route2111 : Chain :=
  ⟨⟨41832216817426, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41832216817426 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 4432948 (mod 8388608): B = 41834547801874 (mod 79164837199872), clock 43, endpoint 149249494631 + 282429536481 z. -/
def route2112 : Chain :=
  ⟨⟨41834547801874, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41834547801874 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 4432956 (mod 8388608): B = 41834623299346 (mod 79164837199872), clock 43, endpoint 49749921326 + 94143178827 z. -/
def route2113 : Chain :=
  ⟨⟨41834623299346, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41834623299346 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 4433053 (mod 8388608): B = 41835538706194 (mod 79164837199872), clock 43, endpoint 5527889993 + 10460353203 z. -/
def route2114 : Chain :=
  ⟨⟨41835538706194, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41835538706194 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 4433366 (mod 8388608): B = 41838492544786 (mod 79164837199872), clock 43, endpoint 149263567949 + 282429536481 z. -/
def route2115 : Chain :=
  ⟨⟨41838492544786, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41838492544786 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 4433374 (mod 8388608): B = 41838568042258 (mod 79164837199872), clock 43, endpoint 49754612432 + 94143178827 z. -/
def route2116 : Chain :=
  ⟨⟨41838568042258, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41838568042258 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 4433540 (mod 8388608): B = 41840134614802 (mod 79164837199872), clock 43, endpoint 149269426220 + 282429536481 z. -/
def route2117 : Chain :=
  ⟨⟨41840134614802, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41840134614802 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 4433812 (mod 8388608): B = 41842701528850 (mod 79164837199872), clock 43, endpoint 447835751930 + 847288609443 z. -/
def route2118 : Chain :=
  ⟨⟨41842701528850, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41842701528850 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 4433966 (mod 8388608): B = 41844154855186 (mod 79164837199872), clock 43, endpoint 49761256295 + 94143178827 z. -/
def route2119 : Chain :=
  ⟨⟨41844154855186, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41844154855186 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 4434044 (mod 8388608): B = 41844890955538 (mod 79164837199872), clock 43, endpoint 447859185014 + 847288609443 z. -/
def route2120 : Chain :=
  ⟨⟨41844890955538, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41844890955538 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 4434195 (mod 8388608): B = 41846315970322 (mod 79164837199872), clock 43, endpoint 447874436720 + 847288609443 z. -/
def route2121 : Chain :=
  ⟨⟨41846315970322, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41846315970322 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 4434942 (mod 8388608): B = 41853365546770 (mod 79164837199872), clock 43, endpoint 49772209691 + 94143178827 z. -/
def route2122 : Chain :=
  ⟨⟨41853365546770, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41853365546770 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 4435460 (mod 8388608): B = 41858254008082 (mod 79164837199872), clock 43, endpoint 448002207632 + 847288609443 z. -/
def route2123 : Chain :=
  ⟨⟨41858254008082, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41858254008082 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 4435534 (mod 8388608): B = 41858952359698 (mod 79164837199872), clock 43, endpoint 49778853554 + 94143178827 z. -/
def route2124 : Chain :=
  ⟨⟨41858952359698, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41858952359698 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 4435585 (mod 8388608): B = 41859433656082 (mod 79164837199872), clock 43, endpoint 149338277741 + 282429536481 z. -/
def route2125 : Chain :=
  ⟨⟨41859433656082, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41859433656082 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 4435699 (mod 8388608): B = 41860509495058 (mod 79164837199872), clock 43, endpoint 16593568436 + 31381059609 z. -/
def route2126 : Chain :=
  ⟨⟨41860509495058, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41860509495058 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 4436771 (mod 8388608): B = 41870626156306 (mod 79164837199872), clock 43, endpoint 448134624758 + 847288609443 z. -/
def route2127 : Chain :=
  ⟨⟨41870626156306, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41870626156306 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 4437010 (mod 8388608): B = 41872881643282 (mod 79164837199872), clock 43, endpoint 149386254959 + 282429536481 z. -/
def route2128 : Chain :=
  ⟨⟨41872881643282, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41872881643282 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 4437168 (mod 8388608): B = 41874372718354 (mod 79164837199872), clock 43, endpoint 49797191513 + 94143178827 z. -/
def route2129 : Chain :=
  ⟨⟨41874372718354, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41874372718354 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 4437534 (mod 8388608): B = 41877826727698 (mod 79164837199872), clock 43, endpoint 448211691323 + 847288609443 z. -/
def route2130 : Chain :=
  ⟨⟨41877826727698, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41877826727698 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 4437974 (mod 8388608): B = 41881979088658 (mod 79164837199872), clock 43, endpoint 448256133380 + 847288609443 z. -/
def route2131 : Chain :=
  ⟨⟨41881979088658, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41881979088658 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 4438135 (mod 8388608): B = 41883498475282 (mod 79164837199872), clock 43, endpoint 149424131711 + 282429536481 z. -/
def route2132 : Chain :=
  ⟨⟨41883498475282, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41883498475282 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 4438230 (mod 8388608): B = 41884395007762 (mod 79164837199872), clock 43, endpoint 149427330194 + 282429536481 z. -/
def route2133 : Chain :=
  ⟨⟨41884395007762, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41884395007762 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 4438306 (mod 8388608): B = 41885112233746 (mod 79164837199872), clock 43, endpoint 16603320998 + 31381059609 z. -/
def route2134 : Chain :=
  ⟨⟨41885112233746, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41885112233746 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 4438419 (mod 8388608): B = 41886178635538 (mod 79164837199872), clock 43, endpoint 448301080460 + 847288609443 z. -/
def route2135 : Chain :=
  ⟨⟨41886178635538, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41886178635538 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 4438576 (mod 8388608): B = 41887660273426 (mod 79164837199872), clock 43, endpoint 149438979398 + 282429536481 z. -/
def route2136 : Chain :=
  ⟨⟨41887660273426, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41887660273426 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 4438994 (mod 8388608): B = 41891605016338 (mod 79164837199872), clock 43, endpoint 1345077474446 + 2541865828329 z. -/
def route2137 : Chain :=
  ⟨⟨41891605016338, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41891605016338 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 4439760 (mod 8388608): B = 41898833899282 (mod 79164837199872), clock 43, endpoint 149478842576 + 282429536481 z. -/
def route2138 : Chain :=
  ⟨⟨41898833899282, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41898833899282 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 4440132 (mod 8388608): B = 41902344531730 (mod 79164837199872), clock 43, endpoint 448474101464 + 847288609443 z. -/
def route2139 : Chain :=
  ⟨⟨41902344531730, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41902344531730 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 4440328 (mod 8388608): B = 41904194219794 (mod 79164837199872), clock 43, endpoint 149497966127 + 282429536481 z. -/
def route2140 : Chain :=
  ⟨⟨41904194219794, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41904194219794 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 4440560 (mod 8388608): B = 41906383646482 (mod 79164837199872), clock 43, endpoint 1345551994397 + 2541865828329 z. -/
def route2141 : Chain :=
  ⟨⟨41906383646482, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41906383646482 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 4440607 (mod 8388608): B = 41906827194130 (mod 79164837199872), clock 43, endpoint 16611928841 + 31381059609 z. -/
def route2142 : Chain :=
  ⟨⟨41906827194130, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41906827194130 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 4440823 (mod 8388608): B = 41908865625874 (mod 79164837199872), clock 43, endpoint 49838210633 + 94143178827 z. -/
def route2143 : Chain :=
  ⟨⟨41908865625874, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41908865625874 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 4441102 (mod 8388608): B = 41911498600210 (mod 79164837199872), clock 43, endpoint 49841341778 + 94143178827 z. -/
def route2144 : Chain :=
  ⟨⟨41911498600210, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41911498600210 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 4441239 (mod 8388608): B = 41912791494418 (mod 79164837199872), clock 43, endpoint 448585913639 + 847288609443 z. -/
def route2145 : Chain :=
  ⟨⟨41912791494418, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41912791494418 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 4441266 (mod 8388608): B = 41913046298386 (mod 79164837199872), clock 43, endpoint 16614394103 + 31381059609 z. -/
def route2146 : Chain :=
  ⟨⟨41913046298386, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41913046298386 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 4441501 (mod 8388608): B = 41915264036626 (mod 79164837199872), clock 43, endpoint 149537458955 + 282429536481 z. -/
def route2147 : Chain :=
  ⟨⟨41915264036626, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41915264036626 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 4441686 (mod 8388608): B = 41917009915666 (mod 79164837199872), clock 43, endpoint 149543687576 + 282429536481 z. -/
def route2148 : Chain :=
  ⟨⟨41917009915666, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41917009915666 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 4441726 (mod 8388608): B = 41917387403026 (mod 79164837199872), clock 43, endpoint 448635102914 + 847288609443 z. -/
def route2149 : Chain :=
  ⟨⟨41917387403026, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41917387403026 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 4441842 (mod 8388608): B = 41918482116370 (mod 79164837199872), clock 43, endpoint 448646819456 + 847288609443 z. -/
def route2150 : Chain :=
  ⟨⟨41918482116370, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41918482116370 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 4442004 (mod 8388608): B = 41920010940178 (mod 79164837199872), clock 43, endpoint 4037968639910 + 7625597484987 z. -/
def route2151 : Chain :=
  ⟨⟨41920010940178, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41920010940178 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 4442205 (mod 8388608): B = 41921907814162 (mod 79164837199872), clock 43, endpoint 16617906821 + 31381059609 z. -/
def route2152 : Chain :=
  ⟨⟨41921907814162, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41921907814162 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 4442300 (mod 8388608): B = 41922804346642 (mod 79164837199872), clock 43, endpoint 1346079238787 + 2541865828329 z. -/
def route2153 : Chain :=
  ⟨⟨41922804346642, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41922804346642 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 4442726 (mod 8388608): B = 41926824587026 (mod 79164837199872), clock 43, endpoint 5539951946 + 10460353203 z. -/
def route2154 : Chain :=
  ⟨⟨41926824587026, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41926824587026 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 4443102 (mod 8388608): B = 41930372968210 (mod 79164837199872), clock 43, endpoint 149591361782 + 282429536481 z. -/
def route2155 : Chain :=
  ⟨⟨41930372968210, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41930372968210 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 4443126 (mod 8388608): B = 41930599460626 (mod 79164837199872), clock 43, endpoint 448776509456 + 847288609443 z. -/
def route2156 : Chain :=
  ⟨⟨41930599460626, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41930599460626 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 4443243 (mod 8388608): B = 41931703611154 (mod 79164837199872), clock 43, endpoint 149596109003 + 282429536481 z. -/
def route2157 : Chain :=
  ⟨⟨41931703611154, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41931703611154 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 4443246 (mod 8388608): B = 41931731922706 (mod 79164837199872), clock 43, endpoint 448788630017 + 847288609443 z. -/
def route2158 : Chain :=
  ⟨⟨41931731922706, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41931731922706 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 4443367 (mod 8388608): B = 41932873821970 (mod 79164837199872), clock 43, endpoint 49866761288 + 94143178827 z. -/
def route2159 : Chain :=
  ⟨⟨41932873821970, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41932873821970 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 4443453 (mod 8388608): B = 41933685419794 (mod 79164837199872), clock 43, endpoint 149603179331 + 282429536481 z. -/
def route2160 : Chain :=
  ⟨⟨41933685419794, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41933685419794 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 4443694 (mod 8388608): B = 41935959781138 (mod 79164837199872), clock 43, endpoint 149611293371 + 282429536481 z. -/
def route2161 : Chain :=
  ⟨⟨41935959781138, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41935959781138 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 4444374 (mod 8388608): B = 41942377066258 (mod 79164837199872), clock 43, endpoint 49878062588 + 94143178827 z. -/
def route2162 : Chain :=
  ⟨⟨41942377066258, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41942377066258 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 4444376 (mod 8388608): B = 41942395940626 (mod 79164837199872), clock 43, endpoint 49878085034 + 94143178827 z. -/
def route2163 : Chain :=
  ⟨⟨41942395940626, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41942395940626 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 4444528 (mod 8388608): B = 41943830392594 (mod 79164837199872), clock 43, endpoint 1346754354023 + 2541865828329 z. -/
def route2164 : Chain :=
  ⟨⟨41943830392594, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41943830392594 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 4444599 (mod 8388608): B = 41944500432658 (mod 79164837199872), clock 43, endpoint 1346775868028 + 2541865828329 z. -/
def route2165 : Chain :=
  ⟨⟨41944500432658, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41944500432658 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 4445248 (mod 8388608): B = 41950625165074 (mod 79164837199872), clock 43, endpoint 49887871265 + 94143178827 z. -/
def route2166 : Chain :=
  ⟨⟨41950625165074, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41950625165074 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 4445447 (mod 8388608): B = 41952503164690 (mod 79164837199872), clock 43, endpoint 5543344955 + 10460353203 z. -/
def route2167 : Chain :=
  ⟨⟨41952503164690, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41952503164690 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 4445458 (mod 8388608): B = 41952606973714 (mod 79164837199872), clock 43, endpoint 49890228041 + 94143178827 z. -/
def route2168 : Chain :=
  ⟨⟨41952606973714, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41952606973714 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 4445922 (mod 8388608): B = 41956985827090 (mod 79164837199872), clock 43, endpoint 149686306175 + 282429536481 z. -/
def route2169 : Chain :=
  ⟨⟨41956985827090, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41956985827090 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 4446047 (mod 8388608): B = 41958165475090 (mod 79164837199872), clock 43, endpoint 49896838235 + 94143178827 z. -/
def route2170 : Chain :=
  ⟨⟨41958165475090, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41958165475090 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 4446147 (mod 8388608): B = 41959109193490 (mod 79164837199872), clock 43, endpoint 449081644574 + 847288609443 z. -/
def route2171 : Chain :=
  ⟨⟨41959109193490, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41959109193490 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 4446228 (mod 8388608): B = 41959873605394 (mod 79164837199872), clock 43, endpoint 449089825952 + 847288609443 z. -/
def route2172 : Chain :=
  ⟨⟨41959873605394, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41959873605394 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 4446948 (mod 8388608): B = 41966668377874 (mod 79164837199872), clock 43, endpoint 449162549318 + 847288609443 z. -/
def route2173 : Chain :=
  ⟨⟨41966668377874, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41966668377874 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 4447037 (mod 8388608): B = 41967508287250 (mod 79164837199872), clock 43, endpoint 149723846246 + 282429536481 z. -/
def route2174 : Chain :=
  ⟨⟨41967508287250, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41967508287250 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 4447194 (mod 8388608): B = 41968989925138 (mod 79164837199872), clock 43, endpoint 49909710719 + 94143178827 z. -/
def route2175 : Chain :=
  ⟨⟨41968989925138, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41968989925138 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 4447218 (mod 8388608): B = 41969216417554 (mod 79164837199872), clock 43, endpoint 16636660022 + 31381059609 z. -/
def route2176 : Chain :=
  ⟨⟨41969216417554, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41969216417554 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 4447360 (mod 8388608): B = 41970556497682 (mod 79164837199872), clock 43, endpoint 149734721081 + 282429536481 z. -/
def route2177 : Chain :=
  ⟨⟨41970556497682, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41970556497682 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 4447379 (mod 8388608): B = 41970735804178 (mod 79164837199872), clock 43, endpoint 1347618246992 + 2541865828329 z. -/
def route2178 : Chain :=
  ⟨⟨41970735804178, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41970735804178 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 4447516 (mod 8388608): B = 41972028698386 (mod 79164837199872), clock 43, endpoint 449219919971 + 847288609443 z. -/
def route2179 : Chain :=
  ⟨⟨41972028698386, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41972028698386 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 4447696 (mod 8388608): B = 41973727391506 (mod 79164837199872), clock 43, endpoint 1347714302438 + 2541865828329 z. -/
def route2180 : Chain :=
  ⟨⟨41973727391506, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41973727391506 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 4448242 (mod 8388608): B = 41978880093970 (mod 79164837199872), clock 43, endpoint 149764416455 + 282429536481 z. -/
def route2181 : Chain :=
  ⟨⟨41978880093970, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41978880093970 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 4448370 (mod 8388608): B = 41980088053522 (mod 79164837199872), clock 43, endpoint 149768725988 + 282429536481 z. -/
def route2182 : Chain :=
  ⟨⟨41980088053522, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41980088053522 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 4448402 (mod 8388608): B = 41980390043410 (mod 79164837199872), clock 43, endpoint 16641089264 + 31381059609 z. -/
def route2183 : Chain :=
  ⟨⟨41980390043410, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41980390043410 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 4448695 (mod 8388608): B = 41983155138322 (mod 79164837199872), clock 43, endpoint 49926556055 + 94143178827 z. -/
def route2184 : Chain :=
  ⟨⟨41983155138322, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41983155138322 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 4448751 (mod 8388608): B = 41983683620626 (mod 79164837199872), clock 43, endpoint 5547464948 + 10460353203 z. -/
def route2185 : Chain :=
  ⟨⟨41983683620626, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41983683620626 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 4448865 (mod 8388608): B = 41984759459602 (mod 79164837199872), clock 43, endpoint 49928463920 + 94143178827 z. -/
def route2186 : Chain :=
  ⟨⟨41984759459602, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41984759459602 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 4448994 (mod 8388608): B = 41985976856338 (mod 79164837199872), clock 43, endpoint 16643303885 + 31381059609 z. -/
def route2187 : Chain :=
  ⟨⟨41985976856338, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41985976856338 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 4449074 (mod 8388608): B = 41986731831058 (mod 79164837199872), clock 43, endpoint 49930809473 + 94143178827 z. -/
def route2188 : Chain :=
  ⟨⟨41986731831058, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41986731831058 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 4449159 (mod 8388608): B = 41987533991698 (mod 79164837199872), clock 43, endpoint 149795290217 + 282429536481 z. -/
def route2189 : Chain :=
  ⟨⟨41987533991698, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41987533991698 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 4449222 (mod 8388608): B = 41988128534290 (mod 79164837199872), clock 43, endpoint 449392233944 + 847288609443 z. -/
def route2190 : Chain :=
  ⟨⟨41988128534290, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41988128534290 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 4449277 (mod 8388608): B = 41988647579410 (mod 79164837199872), clock 43, endpoint 16644362564 + 31381059609 z. -/
def route2191 : Chain :=
  ⟨⟨41988647579410, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41988647579410 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 4449387 (mod 8388608): B = 41989685669650 (mod 79164837199872), clock 43, endpoint 49934322191 + 94143178827 z. -/
def route2192 : Chain :=
  ⟨⟨41989685669650, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41989685669650 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 4449508 (mod 8388608): B = 41990827568914 (mod 79164837199872), clock 43, endpoint 449421121280 + 847288609443 z. -/
def route2193 : Chain :=
  ⟨⟨41990827568914, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41990827568914 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 4449650 (mod 8388608): B = 41992167649042 (mod 79164837199872), clock 43, endpoint 149811821318 + 282429536481 z. -/
def route2194 : Chain :=
  ⟨⟨41992167649042, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41992167649042 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 4449936 (mod 8388608): B = 41994866683666 (mod 79164837199872), clock 43, endpoint 149821450427 + 282429536481 z. -/
def route2195 : Chain :=
  ⟨⟨41994866683666, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41994866683666 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 4449981 (mod 8388608): B = 41995291356946 (mod 79164837199872), clock 43, endpoint 49940988500 + 94143178827 z. -/
def route2196 : Chain :=
  ⟨⟨41995291356946, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41995291356946 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 4450110 (mod 8388608): B = 41996508753682 (mod 79164837199872), clock 43, endpoint 149827308698 + 282429536481 z. -/
def route2197 : Chain :=
  ⟨⟨41996508753682, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41996508753682 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 4450640 (mod 8388608): B = 42001510461202 (mod 79164837199872), clock 43, endpoint 49948384286 + 94143178827 z. -/
def route2198 : Chain :=
  ⟨⟨42001510461202, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42001510461202 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 4450665 (mod 8388608): B = 42001746390802 (mod 79164837199872), clock 43, endpoint 16649554952 + 31381059609 z. -/
def route2199 : Chain :=
  ⟨⟨42001746390802, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42001746390802 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 4451047 (mod 8388608): B = 42005351395090 (mod 79164837199872), clock 43, endpoint 16650983981 + 31381059609 z. -/
def route2200 : Chain :=
  ⟨⟨42005351395090, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42005351395090 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 4451162 (mod 8388608): B = 42006436671250 (mod 79164837199872), clock 43, endpoint 49954242557 + 94143178827 z. -/
def route2201 : Chain :=
  ⟨⟨42006436671250, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42006436671250 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 4451572 (mod 8388608): B = 42010305916690 (mod 79164837199872), clock 43, endpoint 149876531642 + 282429536481 z. -/
def route2202 : Chain :=
  ⟨⟨42010305916690, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42010305916690 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 4451645 (mod 8388608): B = 42010994831122 (mod 79164837199872), clock 43, endpoint 16653221048 + 31381059609 z. -/
def route2203 : Chain :=
  ⟨⟨42010994831122, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42010994831122 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 4452135 (mod 8388608): B = 42015619051282 (mod 79164837199872), clock 43, endpoint 449686460558 + 847288609443 z. -/
def route2204 : Chain :=
  ⟨⟨42015619051282, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42015619051282 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 4452161 (mod 8388608): B = 42015864418066 (mod 79164837199872), clock 43, endpoint 16655151359 + 31381059609 z. -/
def route2205 : Chain :=
  ⟨⟨42015864418066, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42015864418066 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 4452796 (mod 8388608): B = 42021857029906 (mod 79164837199872), clock 43, endpoint 449753224646 + 847288609443 z. -/
def route2206 : Chain :=
  ⟨⟨42021857029906, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42021857029906 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 4453698 (mod 8388608): B = 42030369369874 (mod 79164837199872), clock 43, endpoint 16660901144 + 31381059609 z. -/
def route2207 : Chain :=
  ⟨⟨42030369369874, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42030369369874 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 4453705 (mod 8388608): B = 42030435430162 (mod 79164837199872), clock 43, endpoint 49982781989 + 94143178827 z. -/
def route2208 : Chain :=
  ⟨⟨42030435430162, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42030435430162 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 4453727 (mod 8388608): B = 42030643048210 (mod 79164837199872), clock 43, endpoint 16661009630 + 31381059609 z. -/
def route2209 : Chain :=
  ⟨⟨42030643048210, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42030643048210 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 4454087 (mod 8388608): B = 42034040434450 (mod 79164837199872), clock 43, endpoint 49987069076 + 94143178827 z. -/
def route2210 : Chain :=
  ⟨⟨42034040434450, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42034040434450 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 4454102 (mod 8388608): B = 42034181992210 (mod 79164837199872), clock 43, endpoint 149961712250 + 282429536481 z. -/
def route2211 : Chain :=
  ⟨⟨42034181992210, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42034181992210 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 4454224 (mod 8388608): B = 42035333328658 (mod 79164837199872), clock 43, endpoint 449897459321 + 847288609443 z. -/
def route2212 : Chain :=
  ⟨⟨42035333328658, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42035333328658 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 4454290 (mod 8388608): B = 42035956182802 (mod 79164837199872), clock 43, endpoint 16663115765 + 31381059609 z. -/
def route2213 : Chain :=
  ⟨⟨42035956182802, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42035956182802 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 4454605 (mod 8388608): B = 42038928895762 (mod 79164837199872), clock 43, endpoint 16664294153 + 31381059609 z. -/
def route2214 : Chain :=
  ⟨⟨42038928895762, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42038928895762 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 4455043 (mod 8388608): B = 42043062382354 (mod 79164837199872), clock 43, endpoint 449980182146 + 847288609443 z. -/
def route2215 : Chain :=
  ⟨⟨42043062382354, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42043062382354 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 4455054 (mod 8388608): B = 42043166191378 (mod 79164837199872), clock 43, endpoint 16665973823 + 31381059609 z. -/
def route2216 : Chain :=
  ⟨⟨42043166191378, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42043166191378 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 4455862 (mod 8388608): B = 42050791436050 (mod 79164837199872), clock 43, endpoint 50006989442 + 94143178827 z. -/
def route2217 : Chain :=
  ⟨⟨42050791436050, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42050791436050 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 4456140 (mod 8388608): B = 42053414973202 (mod 79164837199872), clock 43, endpoint 50010109364 + 94143178827 z. -/
def route2218 : Chain :=
  ⟨⟨42053414973202, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42053414973202 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 4456400 (mod 8388608): B = 42055868641042 (mod 79164837199872), clock 43, endpoint 150039081830 + 282429536481 z. -/
def route2219 : Chain :=
  ⟨⟨42055868641042, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42055868641042 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 4456733 (mod 8388608): B = 42059011223314 (mod 79164837199872), clock 43, endpoint 50016764450 + 94143178827 z. -/
def route2220 : Chain :=
  ⟨⟨42059011223314, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42059011223314 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 4457566 (mod 8388608): B = 42066872397586 (mod 79164837199872), clock 43, endpoint 450235016939 + 847288609443 z. -/
def route2221 : Chain :=
  ⟨⟨42066872397586, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42066872397586 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 4457916 (mod 8388608): B = 42070175411986 (mod 79164837199872), clock 43, endpoint 50030040953 + 94143178827 z. -/
def route2222 : Chain :=
  ⟨⟨42070175411986, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42070175411986 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 4458299 (mod 8388608): B = 42073789853458 (mod 79164837199872), clock 43, endpoint 50034339263 + 94143178827 z. -/
def route2223 : Chain :=
  ⟨⟨42073789853458, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42073789853458 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 4458384 (mod 8388608): B = 42074592014098 (mod 79164837199872), clock 43, endpoint 150105879587 + 282429536481 z. -/
def route2224 : Chain :=
  ⟨⟨42074592014098, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42074592014098 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 4458558 (mod 8388608): B = 42076234084114 (mod 79164837199872), clock 43, endpoint 150111737858 + 282429536481 z. -/
def route2225 : Chain :=
  ⟨⟨42076234084114, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42076234084114 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 4458683 (mod 8388608): B = 42077413732114 (mod 79164837199872), clock 43, endpoint 50038648796 + 94143178827 z. -/
def route2226 : Chain :=
  ⟨⟨42077413732114, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42077413732114 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 4458916 (mod 8388608): B = 42079612595986 (mod 79164837199872), clock 43, endpoint 450371373245 + 847288609443 z. -/
def route2227 : Chain :=
  ⟨⟨42079612595986, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42079612595986 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 4459313 (mod 8388608): B = 42083359158034 (mod 79164837199872), clock 43, endpoint 50045719124 + 94143178827 z. -/
def route2228 : Chain :=
  ⟨⟨42083359158034, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42083359158034 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 4459369 (mod 8388608): B = 42083887640338 (mod 79164837199872), clock 43, endpoint 5560705289 + 10460353203 z. -/
def route2229 : Chain :=
  ⟨⟨42083887640338, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42083887640338 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 4460284 (mod 8388608): B = 42092522663698 (mod 79164837199872), clock 43, endpoint 50056616405 + 94143178827 z. -/
def route2230 : Chain :=
  ⟨⟨42092522663698, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42092522663698 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 4460735 (mod 8388608): B = 42096778833682 (mod 79164837199872), clock 43, endpoint 16687225955 + 31381059609 z. -/
def route2231 : Chain :=
  ⟨⟨42096778833682, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42096778833682 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 4460929 (mod 8388608): B = 42098609647378 (mod 79164837199872), clock 43, endpoint 150191565218 + 282429536481 z. -/
def route2232 : Chain :=
  ⟨⟨42098609647378, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42098609647378 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 4460979 (mod 8388608): B = 42099081506578 (mod 79164837199872), clock 43, endpoint 50064416210 + 94143178827 z. -/
def route2233 : Chain :=
  ⟨⟨42099081506578, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42099081506578 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 4461075 (mod 8388608): B = 42099987476242 (mod 79164837199872), clock 43, endpoint 1351768327004 + 2541865828329 z. -/
def route2234 : Chain :=
  ⟨⟨42099987476242, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42099987476242 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 4461633 (mod 8388608): B = 42105253424914 (mod 79164837199872), clock 43, endpoint 16690585295 + 31381059609 z. -/
def route2235 : Chain :=
  ⟨⟨42105253424914, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42105253424914 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 4461665 (mod 8388608): B = 42105555414802 (mod 79164837199872), clock 43, endpoint 16690705004 + 31381059609 z. -/
def route2236 : Chain :=
  ⟨⟨42105555414802, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42105555414802 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 4461671 (mod 8388608): B = 42105612037906 (mod 79164837199872), clock 43, endpoint 16690727450 + 31381059609 z. -/
def route2237 : Chain :=
  ⟨⟨42105612037906, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42105612037906 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 4461696 (mod 8388608): B = 42105847967506 (mod 79164837199872), clock 43, endpoint 450652166237 + 847288609443 z. -/
def route2238 : Chain :=
  ⟨⟨42105847967506, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42105847967506 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 4462187 (mod 8388608): B = 42110481624850 (mod 79164837199872), clock 43, endpoint 16692657761 + 31381059609 z. -/
def route2239 : Chain :=
  ⟨⟨42110481624850, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42110481624850 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 4462294 (mod 8388608): B = 42111491403538 (mod 79164837199872), clock 43, endpoint 150237522344 + 282429536481 z. -/
def route2240 : Chain :=
  ⟨⟨42111491403538, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42111491403538 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 4462302 (mod 8388608): B = 42111566901010 (mod 79164837199872), clock 43, endpoint 50079263897 + 94143178827 z. -/
def route2241 : Chain :=
  ⟨⟨42111566901010, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42111566901010 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 4462369 (mod 8388608): B = 42112199192338 (mod 79164837199872), clock 43, endpoint 4056481281440 + 7625597484987 z. -/
def route2242 : Chain :=
  ⟨⟨42112199192338, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42112199192338 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 4462720 (mod 8388608): B = 42115511643922 (mod 79164837199872), clock 43, endpoint 50083955003 + 94143178827 z. -/
def route2243 : Chain :=
  ⟨⟨42115511643922, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42115511643922 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 4462780 (mod 8388608): B = 42116077874962 (mod 79164837199872), clock 43, endpoint 450761655302 + 847288609443 z. -/
def route2244 : Chain :=
  ⟨⟨42116077874962, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42116077874962 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 4462899 (mod 8388608): B = 42117200899858 (mod 79164837199872), clock 43, endpoint 450773674859 + 847288609443 z. -/
def route2245 : Chain :=
  ⟨⟨42117200899858, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42117200899858 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 4463409 (mod 8388608): B = 42122013863698 (mod 79164837199872), clock 43, endpoint 16697229158 + 31381059609 z. -/
def route2246 : Chain :=
  ⟨⟨42122013863698, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42122013863698 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 4464017 (mod 8388608): B = 42127751671570 (mod 79164837199872), clock 43, endpoint 450886598084 + 847288609443 z. -/
def route2247 : Chain :=
  ⟨⟨42127751671570, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42127751671570 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 4464616 (mod 8388608): B = 42133404544786 (mod 79164837199872), clock 43, endpoint 150315699962 + 282429536481 z. -/
def route2248 : Chain :=
  ⟨⟨42133404544786, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42133404544786 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 4464690 (mod 8388608): B = 42134102896402 (mod 79164837199872), clock 43, endpoint 450954574229 + 847288609443 z. -/
def route2249 : Chain :=
  ⟨⟨42134102896402, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42134102896402 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 4464859 (mod 8388608): B = 42135697780498 (mod 79164837199872), clock 43, endpoint 150323881340 + 282429536481 z. -/
def route2250 : Chain :=
  ⟨⟨42135697780498, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42135697780498 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 4465112 (mod 8388608): B = 42138085388050 (mod 79164837199872), clock 43, endpoint 16703599934 + 31381059609 z. -/
def route2251 : Chain :=
  ⟨⟨42138085388050, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42138085388050 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 4465297 (mod 8388608): B = 42139831267090 (mod 79164837199872), clock 43, endpoint 50112876008 + 94143178827 z. -/
def route2252 : Chain :=
  ⟨⟨42139831267090, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42139831267090 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 4465505 (mod 8388608): B = 42141794201362 (mod 79164837199872), clock 43, endpoint 50115210338 + 94143178827 z. -/
def route2253 : Chain :=
  ⟨⟨42141794201362, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42141794201362 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 4465889 (mod 8388608): B = 42145418080018 (mod 79164837199872), clock 43, endpoint 50119519871 + 94143178827 z. -/
def route2254 : Chain :=
  ⟨⟨42145418080018, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42145418080018 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 4465908 (mod 8388608): B = 42145597386514 (mod 79164837199872), clock 43, endpoint 451077597920 + 847288609443 z. -/
def route2255 : Chain :=
  ⟨⟨42145597386514, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42145597386514 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 4466063 (mod 8388608): B = 42147060150034 (mod 79164837199872), clock 43, endpoint 16707157544 + 31381059609 z. -/
def route2256 : Chain :=
  ⟨⟨42147060150034, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42147060150034 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 4466262 (mod 8388608): B = 42148938149650 (mod 79164837199872), clock 43, endpoint 1353340060724 + 2541865828329 z. -/
def route2257 : Chain :=
  ⟨⟨42148938149650, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42148938149650 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 4466376 (mod 8388608): B = 42150013988626 (mod 79164837199872), clock 43, endpoint 50124985346 + 94143178827 z. -/
def route2258 : Chain :=
  ⟨⟨42150013988626, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42150013988626 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 4466379 (mod 8388608): B = 42150042300178 (mod 79164837199872), clock 43, endpoint 50125019015 + 94143178827 z. -/
def route2259 : Chain :=
  ⟨⟨42150042300178, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42150042300178 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 4466576 (mod 8388608): B = 42151901425426 (mod 79164837199872), clock 43, endpoint 150381689681 + 282429536481 z. -/
def route2260 : Chain :=
  ⟨⟨42151901425426, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42151901425426 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 4466878 (mod 8388608): B = 42154751454994 (mod 79164837199872), clock 43, endpoint 150391857485 + 282429536481 z. -/
def route2261 : Chain :=
  ⟨⟨42154751454994, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42154751454994 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 4466990 (mod 8388608): B = 42155808419602 (mod 79164837199872), clock 43, endpoint 16710625370 + 31381059609 z. -/
def route2262 : Chain :=
  ⟨⟨42155808419602, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42155808419602 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 4467067 (mod 8388608): B = 42156535082770 (mod 79164837199872), clock 43, endpoint 150398220779 + 282429536481 z. -/
def route2263 : Chain :=
  ⟨⟨42156535082770, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42156535082770 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 4467114 (mod 8388608): B = 42156978630418 (mod 79164837199872), clock 43, endpoint 50133267731 + 94143178827 z. -/
def route2264 : Chain :=
  ⟨⟨42156978630418, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42156978630418 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 4467178 (mod 8388608): B = 42157582610194 (mod 79164837199872), clock 43, endpoint 50133985985 + 94143178827 z. -/
def route2265 : Chain :=
  ⟨⟨42157582610194, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42157582610194 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 4467353 (mod 8388608): B = 42159234117394 (mod 79164837199872), clock 43, endpoint 50135949965 + 94143178827 z. -/
def route2266 : Chain :=
  ⟨⟨42159234117394, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42159234117394 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 4468707 (mod 8388608): B = 42172012064530 (mod 79164837199872), clock 43, endpoint 50151145556 + 94143178827 z. -/
def route2267 : Chain :=
  ⟨⟨42172012064530, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42172012064530 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 4468720 (mod 8388608): B = 42172134747922 (mod 79164837199872), clock 43, endpoint 451361623061 + 847288609443 z. -/
def route2268 : Chain :=
  ⟨⟨42172134747922, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42172134747922 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 4468941 (mod 8388608): B = 42174220365586 (mod 79164837199872), clock 43, endpoint 16717923893 + 31381059609 z. -/
def route2269 : Chain :=
  ⟨⟨42174220365586, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42174220365586 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 4469218 (mod 8388608): B = 42176834465554 (mod 79164837199872), clock 43, endpoint 16718960126 + 31381059609 z. -/
def route2270 : Chain :=
  ⟨⟨42176834465554, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42176834465554 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 4469357 (mod 8388608): B = 42178146234130 (mod 79164837199872), clock 43, endpoint 5573160038 + 10460353203 z. -/
def route2271 : Chain :=
  ⟨⟨42178146234130, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42178146234130 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 4469508 (mod 8388608): B = 42179571248914 (mod 79164837199872), clock 43, endpoint 50160134972 + 94143178827 z. -/
def route2272 : Chain :=
  ⟨⟨42179571248914, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42179571248914 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 4469696 (mod 8388608): B = 42181345439506 (mod 79164837199872), clock 43, endpoint 451460203622 + 847288609443 z. -/
def route2273 : Chain :=
  ⟨⟨42181345439506, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42181345439506 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 4470685 (mod 8388608): B = 42190678814482 (mod 79164837199872), clock 43, endpoint 16724448047 + 31381059609 z. -/
def route2274 : Chain :=
  ⟨⟨42190678814482, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42190678814482 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 4470832 (mod 8388608): B = 42192066080530 (mod 79164837199872), clock 43, endpoint 451574944931 + 847288609443 z. -/
def route2275 : Chain :=
  ⟨⟨42192066080530, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42192066080530 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 4471145 (mod 8388608): B = 42195019919122 (mod 79164837199872), clock 43, endpoint 50178506600 + 94143178827 z. -/
def route2276 : Chain :=
  ⟨⟨42195019919122, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42195019919122 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 4471214 (mod 8388608): B = 42195671084818 (mod 79164837199872), clock 43, endpoint 50179280969 + 94143178827 z. -/
def route2277 : Chain :=
  ⟨⟨42195671084818, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42195671084818 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

/-- n = 4471369 (mod 8388608): B = 42197133848338 (mod 79164837199872), clock 43, endpoint 150543061481 + 282429536481 z. -/
def route2278 : Chain :=
  ⟨⟨42197133848338, 79164837199872⟩, 43, [], 43⟩

theorem line2278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42197133848338 79164837199872 :=
  path (face J) hinv route2278 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23H
