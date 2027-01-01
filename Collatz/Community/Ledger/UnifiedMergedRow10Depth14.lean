import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10) depth 14: 132 merged classes

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately
(UnifiedMergedRow10, UnifiedMergedRow10Deep, UnifiedMergedRow10Depth11,
UnifiedMergedRow10Depth12, UnifiedMergedRow10Depth13, credited, not
duplicated); these are the minimal equal-clock merged classes at
depth 14: n = 152, 406, 415, 421, 669, 712, 775, 788, 1093, 1106, 1159, 1238, 1340, 1616, 2055, 2160, 2520, 2648, 2650, 2772, 2826, 2958, 3050, 3215, 3450, 3566, 3694, 3856, 4068, 4071, 4139, 4202, 4415, 4549, 4692, 4712, 4725, 4916, 4924, 4959, 5037, 5072, 5199, 5234, 5260, 5314, 5340, 5447, 5538, 5616, 5744, 5871, 5934, 5963, 6004, 6013, 6292, 6347, 6386, 6423, 6655, 6677, 6682, 6690, 6836, 7066, 7243, 7351, 7469, 7708, 7723, 7836, 7871, 7879, 8133, 8408, 8415, 8543, 8549, 8556, 8656, 9080, 9109, 9164, 9258, 9292, 9454, 9490, 9614, 10013, 10557, 10635, 10858, 10917, 10967, 11045, 11455, 11532, 11658, 11746, 11786, 11890, 12253, 12536, 12712, 13024, 13067, 13109, 13346, 13469, 13596, 14000, 14013, 14141, 14146, 14180, 14268, 14274, 14423, 14551, 14642, 14664, 14967, 15052, 15212, 15311, 15456, 15695, 15702, 16020, 16046, 16120 mod 16384.
Arms `B` and `9B-1` meet at equal clock 30, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 132/16384 of row
parameter, pairwise disjoint, disjoint from depth <= 13 classes and
from mali's largest paid row-10 class `n = 1 (mod 8)` (13
further minimal depth-14 classes are subclasses of it and excluded).
Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow10Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 152 (mod 16384): B = 90042130 (mod 9663676416), clock 30, endpoint 10829477 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨90042130, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90042130 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 406 (mod 16384): B = 239857426 (mod 9663676416), clock 30, endpoint 9615977 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨239857426, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239857426 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 415 (mod 16384): B = 245165842 (mod 9663676416), clock 30, endpoint 1092089 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨245165842, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245165842 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 421 (mod 16384): B = 248704786 (mod 9663676416), clock 30, endpoint 3323558 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨248704786, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248704786 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 669 (mod 16384): B = 394981138 (mod 9663676416), clock 30, endpoint 1759439 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨394981138, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394981138 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 712 (mod 16384): B = 420343570 (mod 9663676416), clock 30, endpoint 1872416 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨420343570, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420343570 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 775 (mod 16384): B = 457502482 (mod 9663676416), clock 30, endpoint 6113819 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨457502482, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457502482 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 788 (mod 16384): B = 465170194 (mod 9663676416), clock 30, endpoint 55946558 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨465170194, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 465170194 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1093 (mod 16384): B = 645066514 (mod 9663676416), clock 30, endpoint 2873441 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨645066514, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 645066514 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1106 (mod 16384): B = 652734226 (mod 9663676416), clock 30, endpoint 235515296 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨652734226, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 652734226 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1159 (mod 16384): B = 683994898 (mod 9663676416), clock 30, endpoint 1015616 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨683994898, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 683994898 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1238 (mod 16384): B = 730590994 (mod 9663676416), clock 30, endpoint 29289674 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨730590994, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730590994 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1340 (mod 16384): B = 790753042 (mod 9663676416), clock 30, endpoint 10567199 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨790753042, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 790753042 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1616 (mod 16384): B = 953544466 (mod 9663676416), clock 30, endpoint 4247552 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨953544466, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953544466 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2055 (mod 16384): B = 1212477202 (mod 9663676416), clock 30, endpoint 5400965 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨1212477202, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1212477202 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2160 (mod 16384): B = 1274408722 (mod 9663676416), clock 30, endpoint 17030513 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨1274408722, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1274408722 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2520 (mod 16384): B = 1486745362 (mod 9663676416), clock 30, endpoint 59604194 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨1486745362, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1486745362 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2648 (mod 16384): B = 1562242834 (mod 9663676416), clock 30, endpoint 6958991 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨1562242834, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1562242834 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2650 (mod 16384): B = 1563422482 (mod 9663676416), clock 30, endpoint 62678207 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨1563422482, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1563422482 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2772 (mod 16384): B = 1635381010 (mod 9663676416), clock 30, endpoint 21854351 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨1635381010, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1635381010 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2826 (mod 16384): B = 1667231506 (mod 9663676416), clock 30, endpoint 66839951 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨1667231506, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1667231506 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2958 (mod 16384): B = 1745088274 (mod 9663676416), clock 30, endpoint 69961259 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨1745088274, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1745088274 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3050 (mod 16384): B = 1799352082 (mod 9663676416), clock 30, endpoint 24045572 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨1799352082, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1799352082 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3215 (mod 16384): B = 1896673042 (mod 9663676416), clock 30, endpoint 25346117 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨1896673042, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1896673042 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3450 (mod 16384): B = 2035281682 (mod 9663676416), clock 30, endpoint 81595223 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨2035281682, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2035281682 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3566 (mod 16384): B = 2103701266 (mod 9663676416), clock 30, endpoint 84338192 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨2103701266, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2103701266 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3694 (mod 16384): B = 2179198738 (mod 9663676416), clock 30, endpoint 9707213 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨2179198738, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179198738 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3856 (mod 16384): B = 2274750226 (mod 9663676416), clock 30, endpoint 30398537 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨2274750226, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274750226 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4068 (mod 16384): B = 2399792914 (mod 9663676416), clock 30, endpoint 32069540 + 129140163 z. -/
def route28 : Chain :=
  ⟨⟨2399792914, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2399792914 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4071 (mod 16384): B = 2401562386 (mod 9663676416), clock 30, endpoint 3565910 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨2401562386, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401562386 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4139 (mod 16384): B = 2441670418 (mod 9663676416), clock 30, endpoint 32629169 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨2441670418, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441670418 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4202 (mod 16384): B = 2478829330 (mod 9663676416), clock 30, endpoint 99377219 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨2478829330, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2478829330 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4415 (mod 16384): B = 2604461842 (mod 9663676416), clock 30, endpoint 11601542 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨2604461842, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604461842 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4549 (mod 16384): B = 2683498258 (mod 9663676416), clock 30, endpoint 35860826 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨2683498258, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2683498258 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4692 (mod 16384): B = 2767843090 (mod 9663676416), clock 30, endpoint 110963891 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨2767843090, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2767843090 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4712 (mod 16384): B = 2779639570 (mod 9663676416), clock 30, endpoint 12381869 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨2779639570, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2779639570 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4725 (mod 16384): B = 2787307282 (mod 9663676416), clock 30, endpoint 1005697964 + 3486784401 z. -/
def route36 : Chain :=
  ⟨⟨2787307282, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2787307282 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4916 (mod 16384): B = 2899963666 (mod 9663676416), clock 30, endpoint 38753552 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨2899963666, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2899963666 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4924 (mod 16384): B = 2904682258 (mod 9663676416), clock 30, endpoint 12938870 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨2904682258, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2904682258 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4959 (mod 16384): B = 2925326098 (mod 9663676416), clock 30, endpoint 39092483 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨2925326098, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2925326098 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5037 (mod 16384): B = 2971332370 (mod 9663676416), clock 30, endpoint 13235762 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨2971332370, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2971332370 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5072 (mod 16384): B = 2991976210 (mod 9663676416), clock 30, endpoint 39983159 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨2991976210, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2991976210 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5199 (mod 16384): B = 3066883858 (mod 9663676416), clock 30, endpoint 40984184 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨3066883858, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3066883858 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5234 (mod 16384): B = 3087527698 (mod 9663676416), clock 30, endpoint 123780170 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨3087527698, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3087527698 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5260 (mod 16384): B = 3102863122 (mod 9663676416), clock 30, endpoint 41464991 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨3102863122, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3102863122 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5314 (mod 16384): B = 3134713618 (mod 9663676416), clock 30, endpoint 125671871 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨3134713618, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134713618 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5340 (mod 16384): B = 3150049042 (mod 9663676416), clock 30, endpoint 378860024 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨3150049042, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3150049042 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5447 (mod 16384): B = 3213160210 (mod 9663676416), clock 30, endpoint 14312981 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨3213160210, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3213160210 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5538 (mod 16384): B = 3266834194 (mod 9663676416), clock 30, endpoint 43656212 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨3266834194, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3266834194 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5616 (mod 16384): B = 3312840466 (mod 9663676416), clock 30, endpoint 132813047 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨3312840466, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312840466 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5744 (mod 16384): B = 3388337938 (mod 9663676416), clock 30, endpoint 15093308 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨3388337938, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3388337938 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5871 (mod 16384): B = 3463245586 (mod 9663676416), clock 30, endpoint 15426983 + 43046721 z. -/
def route51 : Chain :=
  ⟨⟨3463245586, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3463245586 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5934 (mod 16384): B = 3500404498 (mod 9663676416), clock 30, endpoint 46777520 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨3500404498, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3500404498 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5963 (mod 16384): B = 3517509394 (mod 9663676416), clock 30, endpoint 47006102 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨3517509394, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3517509394 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6004 (mod 16384): B = 3541692178 (mod 9663676416), clock 30, endpoint 141987797 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨3541692178, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3541692178 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6013 (mod 16384): B = 3547000594 (mod 9663676416), clock 30, endpoint 15800069 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨3547000594, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547000594 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 6292 (mod 16384): B = 3711561490 (mod 9663676416), clock 30, endpoint 49599308 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨3711561490, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3711561490 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6347 (mod 16384): B = 3744001810 (mod 9663676416), clock 30, endpoint 5559203 + 14348907 z. -/
def route57 : Chain :=
  ⟨⟨3744001810, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3744001810 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6386 (mod 16384): B = 3767004946 (mod 9663676416), clock 30, endpoint 453062018 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨3767004946, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3767004946 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6423 (mod 16384): B = 3788828434 (mod 9663676416), clock 30, endpoint 16877288 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨3788828434, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3788828434 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6655 (mod 16384): B = 3925667602 (mod 9663676416), clock 30, endpoint 52460507 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨3925667602, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3925667602 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6677 (mod 16384): B = 3938643730 (mod 9663676416), clock 30, endpoint 17544638 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨3938643730, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3938643730 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6682 (mod 16384): B = 3941592850 (mod 9663676416), clock 30, endpoint 158019968 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨3941592850, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3941592850 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6690 (mod 16384): B = 3946311442 (mod 9663676416), clock 30, endpoint 158209139 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨3946311442, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3946311442 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6836 (mod 16384): B = 4032425746 (mod 9663676416), clock 30, endpoint 161661494 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨4032425746, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4032425746 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7066 (mod 16384): B = 4168085266 (mod 9663676416), clock 30, endpoint 501300407 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨4168085266, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4168085266 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7243 (mod 16384): B = 4272484114 (mod 9663676416), clock 30, endpoint 19031726 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨4272484114, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4272484114 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7351 (mod 16384): B = 4336185106 (mod 9663676416), clock 30, endpoint 6438494 + 14348907 z. -/
def route67 : Chain :=
  ⟨⟨4336185106, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4336185106 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7469 (mod 16384): B = 4405784338 (mod 9663676416), clock 30, endpoint 19625510 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨4405784338, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4405784338 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7708 (mod 16384): B = 4546752274 (mod 9663676416), clock 30, endpoint 182281043 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨4546752274, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4546752274 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7723 (mod 16384): B = 4555599634 (mod 9663676416), clock 30, endpoint 20292860 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨4555599634, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4555599634 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7836 (mod 16384): B = 4622249746 (mod 9663676416), clock 30, endpoint 20589752 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨4622249746, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4622249746 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7871 (mod 16384): B = 4642893586 (mod 9663676416), clock 30, endpoint 62045129 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨4642893586, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4642893586 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7879 (mod 16384): B = 4647612178 (mod 9663676416), clock 30, endpoint 20702729 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨4647612178, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4647612178 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 8133 (mod 16384): B = 4797427474 (mod 9663676416), clock 30, endpoint 21370079 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨4797427474, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4797427474 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 8408 (mod 16384): B = 4959629074 (mod 9663676416), clock 30, endpoint 66277811 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨4959629074, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4959629074 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 8415 (mod 16384): B = 4963757842 (mod 9663676416), clock 30, endpoint 198998957 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨4963757842, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4963757842 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 8543 (mod 16384): B = 5039255314 (mod 9663676416), clock 30, endpoint 22447298 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨5039255314, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5039255314 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 8549 (mod 16384): B = 5042794258 (mod 9663676416), clock 30, endpoint 606502667 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨5042794258, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042794258 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 8556 (mod 16384): B = 5046923026 (mod 9663676416), clock 30, endpoint 202333079 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨5046923026, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5046923026 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 8656 (mod 16384): B = 5105905426 (mod 9663676416), clock 30, endpoint 22744190 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨5105905426, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5105905426 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 9080 (mod 16384): B = 5355990802 (mod 9663676416), clock 30, endpoint 23858192 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨5355990802, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5355990802 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 9109 (mod 16384): B = 5373095698 (mod 9663676416), clock 30, endpoint 23934386 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨5373095698, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5373095698 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 9164 (mod 16384): B = 5405536018 (mod 9663676416), clock 30, endpoint 216710012 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨5405536018, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5405536018 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 9258 (mod 16384): B = 5460979474 (mod 9663676416), clock 30, endpoint 218932760 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨5460979474, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5460979474 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 9292 (mod 16384): B = 5481033490 (mod 9663676416), clock 30, endpoint 24415193 + 43046721 z. -/
def route85 : Chain :=
  ⟨⟨5481033490, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5481033490 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 9454 (mod 16384): B = 5576584978 (mod 9663676416), clock 30, endpoint 74522477 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨5576584978, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5576584978 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 9490 (mod 16384): B = 5597818642 (mod 9663676416), clock 30, endpoint 24935411 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨5597818642, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5597818642 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 9614 (mod 16384): B = 5670956818 (mod 9663676416), clock 30, endpoint 75783611 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨5670956818, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5670956818 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 10013 (mod 16384): B = 5906296594 (mod 9663676416), clock 30, endpoint 26309522 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨5906296594, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5906296594 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 10557 (mod 16384): B = 6227160850 (mod 9663676416), clock 30, endpoint 83216423 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨6227160850, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227160850 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 10635 (mod 16384): B = 6273167122 (mod 9663676416), clock 30, endpoint 27943742 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨6273167122, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6273167122 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 10858 (mod 16384): B = 6404697874 (mod 9663676416), clock 30, endpoint 85588931 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨6404697874, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6404697874 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 10917 (mod 16384): B = 6439497490 (mod 9663676416), clock 30, endpoint 258161924 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨6439497490, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6439497490 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 10967 (mod 16384): B = 6468988690 (mod 9663676416), clock 30, endpoint 86448080 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨6468988690, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6468988690 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 11045 (mod 16384): B = 6514994962 (mod 9663676416), clock 30, endpoint 29020961 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨6514994962, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6514994962 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 11455 (mod 16384): B = 6756822802 (mod 9663676416), clock 30, endpoint 30098180 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨6756822802, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6756822802 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 11532 (mod 16384): B = 6802239250 (mod 9663676416), clock 30, endpoint 90901460 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨6802239250, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6802239250 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 11658 (mod 16384): B = 6876557074 (mod 9663676416), clock 30, endpoint 275683808 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨6876557074, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6876557074 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 11746 (mod 16384): B = 6928461586 (mod 9663676416), clock 30, endpoint 277764680 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨6928461586, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6928461586 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 11786 (mod 16384): B = 6952054546 (mod 9663676416), clock 30, endpoint 836131592 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨6952054546, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6952054546 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 11890 (mod 16384): B = 7013396242 (mod 9663676416), clock 30, endpoint 93723248 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨7013396242, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7013396242 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 12253 (mod 16384): B = 7227502354 (mod 9663676416), clock 30, endpoint 96584447 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨7227502354, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7227502354 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 12536 (mod 16384): B = 7394422546 (mod 9663676416), clock 30, endpoint 98815079 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨7394422546, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7394422546 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 12712 (mod 16384): B = 7498231570 (mod 9663676416), clock 30, endpoint 2705462795 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨7498231570, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7498231570 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 13024 (mod 16384): B = 7682256658 (mod 9663676416), clock 30, endpoint 34220513 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨7682256658, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7682256658 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 13067 (mod 16384): B = 7707619090 (mod 9663676416), clock 30, endpoint 34333490 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨7707619090, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7707619090 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 13109 (mod 16384): B = 7732391698 (mod 9663676416), clock 30, endpoint 34443839 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨7732391698, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7732391698 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 13346 (mod 16384): B = 7872179986 (mod 9663676416), clock 30, endpoint 105199571 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨7872179986, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7872179986 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 13469 (mod 16384): B = 7944728338 (mod 9663676416), clock 30, endpoint 106169069 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨7944728338, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7944728338 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 13596 (mod 16384): B = 8019635986 (mod 9663676416), clock 30, endpoint 107170094 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨8019635986, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8019635986 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 14000 (mod 16384): B = 8257924882 (mod 9663676416), clock 30, endpoint 36784820 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨8257924882, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8257924882 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 14013 (mod 16384): B = 8265592594 (mod 9663676416), clock 30, endpoint 331370777 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨8265592594, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8265592594 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 14141 (mod 16384): B = 8341090066 (mod 9663676416), clock 30, endpoint 37155278 + 43046721 z. -/
def route113 : Chain :=
  ⟨⟨8341090066, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8341090066 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 14146 (mod 16384): B = 8344039186 (mod 9663676416), clock 30, endpoint 334515728 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨8344039186, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8344039186 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 14180 (mod 16384): B = 8364093202 (mod 9663676416), clock 30, endpoint 111773234 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨8364093202, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8364093202 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 14268 (mod 16384): B = 8415997714 (mod 9663676416), clock 30, endpoint 37488953 + 43046721 z. -/
def route116 : Chain :=
  ⟨⟨8415997714, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8415997714 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 14274 (mod 16384): B = 8419536658 (mod 9663676416), clock 30, endpoint 1012627352 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨8419536658, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8419536658 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 14423 (mod 16384): B = 8507420434 (mod 9663676416), clock 30, endpoint 341065748 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨8507420434, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8507420434 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 14551 (mod 16384): B = 8582917906 (mod 9663676416), clock 30, endpoint 38232497 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨8582917906, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8582917906 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 14642 (mod 16384): B = 8636591890 (mod 9663676416), clock 30, endpoint 115414760 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨8636591890, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8636591890 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 14664 (mod 16384): B = 8649568018 (mod 9663676416), clock 30, endpoint 38529389 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨8649568018, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8649568018 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 14967 (mod 16384): B = 8828284690 (mod 9663676416), clock 30, endpoint 1061787953 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨8828284690, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8828284690 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 15052 (mod 16384): B = 8878419730 (mod 9663676416), clock 30, endpoint 118646417 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨8878419730, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8878419730 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 15212 (mod 16384): B = 8972791570 (mod 9663676416), clock 30, endpoint 119907551 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨8972791570, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8972791570 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 15311 (mod 16384): B = 9031184146 (mod 9663676416), clock 30, endpoint 120687878 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨9031184146, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9031184146 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 15456 (mod 16384): B = 9116708626 (mod 9663676416), clock 30, endpoint 40610261 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨9116708626, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116708626 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 15695 (mod 16384): B = 9257676562 (mod 9663676416), clock 30, endpoint 371143802 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨9257676562, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9257676562 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 15702 (mod 16384): B = 9261805330 (mod 9663676416), clock 30, endpoint 123769775 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨9261805330, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9261805330 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 16020 (mod 16384): B = 9449369362 (mod 9663676416), clock 30, endpoint 378828839 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨9449369362, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9449369362 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 16046 (mod 16384): B = 9464704786 (mod 9663676416), clock 30, endpoint 126481214 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨9464704786, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464704786 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 16120 (mod 16384): B = 9508351762 (mod 9663676416), clock 30, endpoint 42354830 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨9508351762, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9508351762 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10Depth14
