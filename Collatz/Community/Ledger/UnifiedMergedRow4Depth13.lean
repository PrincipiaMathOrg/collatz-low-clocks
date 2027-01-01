import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 13: forty-one merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 12 merged classes were formalized separately
(UnifiedMergedRow4, UnifiedMergedRow4Depth12); these are the minimal
equal-clock merged classes at depth 13: n = 9, 249, 489, 741, 1218, 1309, 1317, 1573, 1685, 1833, 2079, 2334, 2429, 2539, 2546, 2590, 2949, 3161, 3776, 4053, 4061, 4186, 4293, 4589, 4801, 4845, 4861, 4992, 5402, 5423, 5586, 6017, 6201, 6356, 6589, 6946, 7561, 7586, 7826, 7995, 8066 (mod 8192).
Arms `B` and `9B-1` meet at equal clock 23, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 41/8192 of row parameter,
pairwise disjoint, disjoint from depth <= 12 classes and from mali's
largest paid row-4 class `n = 239 (mod 256)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 9 (mod 8192): B = 89362 (mod 75497472), clock 23, endpoint 16985 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨89362, 75497472⟩, 23, [], 23⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89362 75497472 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 249 (mod 8192): B = 2301202 (mod 75497472), clock 23, endpoint 437363 + 14348907 z. -/
def route1 : Chain :=
  ⟨⟨2301202, 75497472⟩, 23, [], 23⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301202 75497472 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 489 (mod 8192): B = 4513042 (mod 75497472), clock 23, endpoint 285914 + 4782969 z. -/
def route2 : Chain :=
  ⟨⟨4513042, 75497472⟩, 23, [], 23⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4513042 75497472 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 741 (mod 8192): B = 6835474 (mod 75497472), clock 23, endpoint 3897416 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨6835474, 75497472⟩, 23, [], 23⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6835474 75497472 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1218 (mod 8192): B = 11231506 (mod 75497472), clock 23, endpoint 2134640 + 14348907 z. -/
def route4 : Chain :=
  ⟨⟨11231506, 75497472⟩, 23, [], 23⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11231506 75497472 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1309 (mod 8192): B = 12070162 (mod 75497472), clock 23, endpoint 764678 + 4782969 z. -/
def route5 : Chain :=
  ⟨⟨12070162, 75497472⟩, 23, [], 23⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12070162 75497472 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1317 (mod 8192): B = 12143890 (mod 75497472), clock 23, endpoint 769349 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨12143890, 75497472⟩, 23, [], 23⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12143890 75497472 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1573 (mod 8192): B = 14503186 (mod 75497472), clock 23, endpoint 2756450 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨14503186, 75497472⟩, 23, [], 23⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14503186 75497472 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1685 (mod 8192): B = 15535378 (mod 75497472), clock 23, endpoint 328070 + 1594323 z. -/
def route8 : Chain :=
  ⟨⟨15535378, 75497472⟩, 23, [], 23⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15535378 75497472 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1833 (mod 8192): B = 16899346 (mod 75497472), clock 23, endpoint 3211859 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨16899346, 75497472⟩, 23, [], 23⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16899346 75497472 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2079 (mod 8192): B = 19166482 (mod 75497472), clock 23, endpoint 404750 + 1594323 z. -/
def route10 : Chain :=
  ⟨⟨19166482, 75497472⟩, 23, [], 23⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19166482 75497472 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2334 (mod 8192): B = 21516562 (mod 75497472), clock 23, endpoint 1363133 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨21516562, 75497472⟩, 23, [], 23⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21516562 75497472 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2429 (mod 8192): B = 22392082 (mod 75497472), clock 23, endpoint 1418600 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨22392082, 75497472⟩, 23, [], 23⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22392082 75497472 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2539 (mod 8192): B = 23405842 (mod 75497472), clock 23, endpoint 1482824 + 4782969 z. -/
def route13 : Chain :=
  ⟨⟨23405842, 75497472⟩, 23, [], 23⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23405842 75497472 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2546 (mod 8192): B = 23470354 (mod 75497472), clock 23, endpoint 4460732 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨23470354, 75497472⟩, 23, [], 23⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23470354 75497472 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2590 (mod 8192): B = 23875858 (mod 75497472), clock 23, endpoint 4537802 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨23875858, 75497472⟩, 23, [], 23⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23875858 75497472 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2949 (mod 8192): B = 27184402 (mod 75497472), clock 23, endpoint 1722206 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨27184402, 75497472⟩, 23, [], 23⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27184402 75497472 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3161 (mod 8192): B = 29138194 (mod 75497472), clock 23, endpoint 5537951 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨29138194, 75497472⟩, 23, [], 23⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29138194 75497472 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3776 (mod 8192): B = 34806034 (mod 75497472), clock 23, endpoint 6615170 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨34806034, 75497472⟩, 23, [], 23⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34806034 75497472 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4053 (mod 8192): B = 37358866 (mod 75497472), clock 23, endpoint 2366786 + 4782969 z. -/
def route19 : Chain :=
  ⟨⟨37358866, 75497472⟩, 23, [], 23⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37358866 75497472 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4061 (mod 8192): B = 37432594 (mod 75497472), clock 23, endpoint 2371457 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨37432594, 75497472⟩, 23, [], 23⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37432594 75497472 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4186 (mod 8192): B = 38584594 (mod 75497472), clock 23, endpoint 7333316 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨38584594, 75497472⟩, 23, [], 23⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38584594 75497472 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4293 (mod 8192): B = 39570706 (mod 75497472), clock 23, endpoint 7520735 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨39570706, 75497472⟩, 23, [], 23⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39570706 75497472 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4589 (mod 8192): B = 42298642 (mod 75497472), clock 23, endpoint 2679734 + 4782969 z. -/
def route23 : Chain :=
  ⟨⟨42298642, 75497472⟩, 23, [], 23⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42298642 75497472 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4801 (mod 8192): B = 44252434 (mod 75497472), clock 23, endpoint 8410535 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨44252434, 75497472⟩, 23, [], 23⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44252434 75497472 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4845 (mod 8192): B = 44657938 (mod 75497472), clock 23, endpoint 8487605 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨44657938, 75497472⟩, 23, [], 23⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44657938 75497472 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4861 (mod 8192): B = 44805394 (mod 75497472), clock 23, endpoint 8515631 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨44805394, 75497472⟩, 23, [], 23⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44805394 75497472 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4992 (mod 8192): B = 46012690 (mod 75497472), clock 23, endpoint 8745086 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨46012690, 75497472⟩, 23, [], 23⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46012690 75497472 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5402 (mod 8192): B = 49791250 (mod 75497472), clock 23, endpoint 9463232 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨49791250, 75497472⟩, 23, [], 23⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49791250 75497472 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5423 (mod 8192): B = 49984786 (mod 75497472), clock 23, endpoint 1055558 + 1594323 z. -/
def route29 : Chain :=
  ⟨⟨49984786, 75497472⟩, 23, [], 23⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49984786 75497472 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5586 (mod 8192): B = 51486994 (mod 75497472), clock 23, endpoint 9785522 + 14348907 z. -/
def route30 : Chain :=
  ⟨⟨51486994, 75497472⟩, 23, [], 23⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51486994 75497472 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6017 (mod 8192): B = 55459090 (mod 75497472), clock 23, endpoint 10540451 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨55459090, 75497472⟩, 23, [], 23⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55459090 75497472 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 6201 (mod 8192): B = 57154834 (mod 75497472), clock 23, endpoint 10862741 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨57154834, 75497472⟩, 23, [], 23⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57154834 75497472 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 6356 (mod 8192): B = 58583314 (mod 75497472), clock 23, endpoint 11134235 + 14348907 z. -/
def route33 : Chain :=
  ⟨⟨58583314, 75497472⟩, 23, [], 23⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58583314 75497472 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 6589 (mod 8192): B = 60730642 (mod 75497472), clock 23, endpoint 1282484 + 1594323 z. -/
def route34 : Chain :=
  ⟨⟨60730642, 75497472⟩, 23, [], 23⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60730642 75497472 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6946 (mod 8192): B = 64020754 (mod 75497472), clock 23, endpoint 36502994 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨64020754, 75497472⟩, 23, [], 23⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64020754 75497472 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7561 (mod 8192): B = 69688594 (mod 75497472), clock 23, endpoint 39734651 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨69688594, 75497472⟩, 23, [], 23⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69688594 75497472 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7586 (mod 8192): B = 69918994 (mod 75497472), clock 23, endpoint 13288673 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨69918994, 75497472⟩, 23, [], 23⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69918994 75497472 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 7826 (mod 8192): B = 72130834 (mod 75497472), clock 23, endpoint 13709051 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨72130834, 75497472⟩, 23, [], 23⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72130834 75497472 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 7995 (mod 8192): B = 73688338 (mod 75497472), clock 23, endpoint 4668356 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨73688338, 75497472⟩, 23, [], 23⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73688338 75497472 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8066 (mod 8192): B = 74342674 (mod 75497472), clock 23, endpoint 4709810 + 4782969 z. -/
def route40 : Chain :=
  ⟨⟨74342674, 75497472⟩, 23, [], 23⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74342674 75497472 :=
  path (face J) hinv route40 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth13
