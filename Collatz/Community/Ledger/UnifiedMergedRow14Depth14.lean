import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 14: 53 merged classes

Row (2,14) is `B = 1863442 + 9437184 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately (credited, not
duplicated); these are the minimal equal-clock merged classes at
depth 14: n = 114, 290, 464, 590, 619, 930, 1629, 2145, 2308, 2436, 2785, 3502, 3561, 3715, 3926, 4528, 4711, 4765, 5266, 5577, 5743, 5855, 6640, 6768, 7721, 7969, 8050, 9065, 9309, 9491, 9898, 10194, 10831, 10985, 10994, 11438, 11453, 12416, 13038, 13407, 13586, 13597, 13970, 14281, 14319, 14382, 14808, 15273, 15471, 15804, 16059, 16126, 16363 mod 16384.
Arms `B` and `9B-1` meet at equal clock 34, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 53/16384 of row
parameter, pairwise disjoint, disjoint from depth <= 13 classes and
from mali's largest paid row-14 class `n = 5 (mod 16)` (10
further minimal depth-14 classes are subclasses of it and excluded).
Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow14Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 114 (mod 16384): B = 1077702418 (mod 154618822656), clock 34, endpoint 24303098 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨1077702418, 154618822656⟩, 34, [], 34⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1077702418 154618822656 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 290 (mod 16384): B = 2738646802 (mod 154618822656), clock 34, endpoint 6862088 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨2738646802, 154618822656⟩, 34, [], 34⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2738646802 154618822656 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 464 (mod 16384): B = 4380716818 (mod 154618822656), clock 34, endpoint 32929616 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨4380716818, 154618822656⟩, 34, [], 34⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4380716818 154618822656 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 590 (mod 16384): B = 5569802002 (mod 154618822656), clock 34, endpoint 13955969 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨5569802002, 154618822656⟩, 34, [], 34⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5569802002 154618822656 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 619 (mod 16384): B = 5843480338 (mod 154618822656), clock 34, endpoint 43925132 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨5843480338, 154618822656⟩, 34, [], 34⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5843480338 154618822656 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 930 (mod 16384): B = 8778444562 (mod 154618822656), clock 34, endpoint 65987102 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨8778444562, 154618822656⟩, 34, [], 34⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8778444562 154618822656 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1629 (mod 16384): B = 15375036178 (mod 154618822656), clock 34, endpoint 115573331 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨15375036178, 154618822656⟩, 34, [], 34⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15375036178 154618822656 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2145 (mod 16384): B = 20244623122 (mod 154618822656), clock 34, endpoint 50725919 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨20244623122, 154618822656⟩, 34, [], 34⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20244623122 154618822656 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2308 (mod 16384): B = 21782884114 (mod 154618822656), clock 34, endpoint 163740782 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨21782884114, 154618822656⟩, 34, [], 34⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21782884114 154618822656 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2436 (mod 16384): B = 22990843666 (mod 154618822656), clock 34, endpoint 518462849 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨22990843666, 154618822656⟩, 34, [], 34⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22990843666 154618822656 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2785 (mod 16384): B = 26284420882 (mod 154618822656), clock 34, endpoint 197578595 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨26284420882, 154618822656⟩, 34, [], 34⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26284420882 154618822656 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3502 (mod 16384): B = 33050881810 (mod 154618822656), clock 34, endpoint 745325165 + 3486784401 z. -/
def route11 : Chain :=
  ⟨⟨33050881810, 154618822656⟩, 34, [], 34⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33050881810 154618822656 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3561 (mod 16384): B = 33607675666 (mod 154618822656), clock 34, endpoint 252627113 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨33607675666, 154618822656⟩, 34, [], 34⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33607675666 154618822656 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3715 (mod 16384): B = 35061002002 (mod 154618822656), clock 34, endpoint 263551688 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨35061002002, 154618822656⟩, 34, [], 34⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35061002002 154618822656 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3926 (mod 16384): B = 37052247826 (mod 154618822656), clock 34, endpoint 278519777 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨37052247826, 154618822656⟩, 34, [], 34⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37052247826 154618822656 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4528 (mod 16384): B = 42733432594 (mod 154618822656), clock 34, endpoint 963674822 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨42733432594, 154618822656⟩, 34, [], 34⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42733432594 154618822656 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4711 (mod 16384): B = 44460437266 (mod 154618822656), clock 34, endpoint 37134083 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨44460437266, 154618822656⟩, 34, [], 34⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44460437266 154618822656 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4765 (mod 16384): B = 44970045202 (mod 154618822656), clock 34, endpoint 112679147 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨44970045202, 154618822656⟩, 34, [], 34⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44970045202 154618822656 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5266 (mod 16384): B = 49698074386 (mod 154618822656), clock 34, endpoint 124525928 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨49698074386, 154618822656⟩, 34, [], 34⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49698074386 154618822656 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5577 (mod 16384): B = 52633038610 (mod 154618822656), clock 34, endpoint 131879918 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨52633038610, 154618822656⟩, 34, [], 34⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52633038610 154618822656 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5743 (mod 16384): B = 54199611154 (mod 154618822656), clock 34, endpoint 45268400 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨54199611154, 154618822656⟩, 34, [], 34⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54199611154 154618822656 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5855 (mod 16384): B = 55256575762 (mod 154618822656), clock 34, endpoint 138453581 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨55256575762, 154618822656⟩, 34, [], 34⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55256575762 154618822656 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6640 (mod 16384): B = 62664765202 (mod 154618822656), clock 34, endpoint 471047708 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨62664765202, 154618822656⟩, 34, [], 34⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62664765202 154618822656 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6768 (mod 16384): B = 63872724754 (mod 154618822656), clock 34, endpoint 1440383627 + 3486784401 z. -/
def route23 : Chain :=
  ⟨⟨63872724754, 154618822656⟩, 34, [], 34⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63872724754 154618822656 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7721 (mod 16384): B = 72866361106 (mod 154618822656), clock 34, endpoint 182577521 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨72866361106, 154618822656⟩, 34, [], 34⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72866361106 154618822656 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7969 (mod 16384): B = 75206782738 (mod 154618822656), clock 34, endpoint 565325387 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨75206782738, 154618822656⟩, 34, [], 34⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75206782738 154618822656 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 8050 (mod 16384): B = 75971194642 (mod 154618822656), clock 34, endpoint 571071431 + 1162261467 z. -/
def route26 : Chain :=
  ⟨⟨75971194642, 154618822656⟩, 34, [], 34⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75971194642 154618822656 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 9065 (mod 16384): B = 85549936402 (mod 154618822656), clock 34, endpoint 71452703 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨85549936402, 154618822656⟩, 34, [], 34⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85549936402 154618822656 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 9309 (mod 16384): B = 87852609298 (mod 154618822656), clock 34, endpoint 220127798 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨87852609298, 154618822656⟩, 34, [], 34⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87852609298 154618822656 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 9491 (mod 16384): B = 89570176786 (mod 154618822656), clock 34, endpoint 673294256 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨89570176786, 154618822656⟩, 34, [], 34⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89570176786 154618822656 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 9898 (mod 16384): B = 93411110674 (mod 154618822656), clock 34, endpoint 234055451 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨93411110674, 154618822656⟩, 34, [], 34⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93411110674 154618822656 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 10194 (mod 16384): B = 96204517138 (mod 154618822656), clock 34, endpoint 723164240 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨96204517138, 154618822656⟩, 34, [], 34⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96204517138 154618822656 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 10831 (mod 16384): B = 102216003346 (mod 154618822656), clock 34, endpoint 256117421 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨102216003346, 154618822656⟩, 34, [], 34⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102216003346 154618822656 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 10985 (mod 16384): B = 103669329682 (mod 154618822656), clock 34, endpoint 259758947 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨103669329682, 154618822656⟩, 34, [], 34⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103669329682 154618822656 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 10994 (mod 16384): B = 103754264338 (mod 154618822656), clock 34, endpoint 779915288 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨103754264338, 154618822656⟩, 34, [], 34⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103754264338 154618822656 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 11438 (mod 16384): B = 107944374034 (mod 154618822656), clock 34, endpoint 811412120 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨107944374034, 154618822656⟩, 34, [], 34⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107944374034 154618822656 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 11453 (mod 16384): B = 108085931794 (mod 154618822656), clock 34, endpoint 270825401 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨108085931794, 154618822656⟩, 34, [], 34⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108085931794 154618822656 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 12416 (mod 16384): B = 117173939986 (mod 154618822656), clock 34, endpoint 880790276 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨117173939986, 154618822656⟩, 34, [], 34⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117173939986 154618822656 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 13038 (mod 16384): B = 123043868434 (mod 154618822656), clock 34, endpoint 924914216 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨123043868434, 154618822656⟩, 34, [], 34⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123043868434 154618822656 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 13407 (mod 16384): B = 126526189330 (mod 154618822656), clock 34, endpoint 317030213 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨126526189330, 154618822656⟩, 34, [], 34⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126526189330 154618822656 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 13586 (mod 16384): B = 128215445266 (mod 154618822656), clock 34, endpoint 321262895 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨128215445266, 154618822656⟩, 34, [], 34⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128215445266 154618822656 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 13597 (mod 16384): B = 128319254290 (mod 154618822656), clock 34, endpoint 321523004 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨128319254290, 154618822656⟩, 34, [], 34⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128319254290 154618822656 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 13970 (mod 16384): B = 131839323922 (mod 154618822656), clock 34, endpoint 991029188 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨131839323922, 154618822656⟩, 34, [], 34⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131839323922 154618822656 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 14281 (mod 16384): B = 134774288146 (mod 154618822656), clock 34, endpoint 1013091158 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨134774288146, 154618822656⟩, 34, [], 34⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134774288146 154618822656 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 14319 (mod 16384): B = 135132901138 (mod 154618822656), clock 34, endpoint 112865204 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨135132901138, 154618822656⟩, 34, [], 34⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135132901138 154618822656 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 14382 (mod 16384): B = 135727443730 (mod 154618822656), clock 34, endpoint 1020255977 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨135727443730, 154618822656⟩, 34, [], 34⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135727443730 154618822656 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 14808 (mod 16384): B = 139747684114 (mod 154618822656), clock 34, endpoint 350158637 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨139747684114, 154618822656⟩, 34, [], 34⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139747684114 154618822656 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 15273 (mod 16384): B = 144135974674 (mod 154618822656), clock 34, endpoint 361154153 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨144135974674, 154618822656⟩, 34, [], 34⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144135974674 154618822656 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 15471 (mod 16384): B = 146004537106 (mod 154618822656), clock 34, endpoint 365836115 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨146004537106, 154618822656⟩, 34, [], 34⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146004537106 154618822656 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 15804 (mod 16384): B = 149147119378 (mod 154618822656), clock 34, endpoint 1121130965 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨149147119378, 154618822656⟩, 34, [], 34⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149147119378 154618822656 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 16059 (mod 16384): B = 151553601298 (mod 154618822656), clock 34, endpoint 1139220362 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨151553601298, 154618822656⟩, 34, [], 34⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151553601298 154618822656 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 16126 (mod 16384): B = 152185892626 (mod 154618822656), clock 34, endpoint 1143973262 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨152185892626, 154618822656⟩, 34, [], 34⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152185892626 154618822656 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 16363 (mod 16384): B = 154422505234 (mod 154618822656), clock 34, endpoint 386928587 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨154422505234, 154618822656⟩, 34, [], 34⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154422505234 154618822656 :=
  path (face J) hinv route52 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth14
