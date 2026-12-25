import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,12) depth 15: 229 merged classes

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately; these are the
minimal equal-clock merged classes at depth 15 that are not subclasses
of mali's largest paid row-12 class `n = 5 (mod 8)` (42 further
depth-15 minimal classes excluded as largest subclasses):
n = 49, 129, 139, 158, 294, 327, 398, 506, 553, 596, 648, 846, 992, 1248, 1274, 1468, 1574, 1812, 1841, 1996, 2009, 2068, 2075, 2113, 2264, 2622, 2712, 2716, 2801, 3070, 3126, 3305, 3426, 3671, 3692, 4073, 4328, 4359, 4380, 4681, 4874, 5374, 5728, 5732, 5756, 5914, 5996, 6350, 6444, 6470, 6632, 6778, 6817, 6907, 7158, 7224, 7480, 7513, 7714, 8210, 8216, 8220, 8414, 8423, 8456, 8647, 8668, 8712, 8932, 9143, 9156, 9335, 9577, 9595, 9706, 9851, 10017, 10265, 10279, 10402, 10510, 10513, 10972, 11201, 11222, 11335, 11446, 11482, 11793, 11942, 11948, 12134, 12376, 12379, 12394, 12650, 12705, 12768, 12840, 13001, 13078, 13088, 13135, 13192, 13588, 13681, 13710, 13908, 14012, 14134, 14242, 14266, 14393, 15175, 15178, 15489, 15576, 15689, 15770, 15866, 16004, 16081, 16108, 16414, 16622, 17065, 17370, 17640, 17889, 17911, 17947, 17974, 18363, 18665, 18686, 18775, 19191, 19308, 19529, 19569, 19623, 19977, 20232, 20302, 20465, 20542, 20710, 20746, 20834, 20881, 21162, 21287, 21391, 21508, 21574, 21576, 21767, 21969, 21990, 22012, 22168, 22220, 22235, 22328, 22422, 22554, 22606, 22776, 22818, 23144, 23322, 23713, 23751, 23835, 24086, 24260, 24284, 24472, 24505, 24566, 24913, 25034, 25127, 25345, 25575, 25900, 25952, 26140, 26550, 26634, 26743, 27511, 27705, 27879, 27926, 27929, 28105, 28204, 28374, 28378, 28388, 28609, 28638, 28689, 28840, 29019, 29166, 29330, 29377, 29542, 29787, 29886, 30033, 30263, 30310, 30522, 30610, 30678, 30862, 31060, 31543, 31550, 31818, 31928, 32129, 32162, 32544, 32586, 32728 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 33, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 229/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 49 (mod 32768): B = 116289298 (mod 77309411328), clock 33, endpoint 582761 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨116289298, 77309411328⟩, 33, [], 33⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116289298 77309411328 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 129 (mod 32768): B = 305032978 (mod 77309411328), clock 33, endpoint 4585835 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨305032978, 77309411328⟩, 33, [], 33⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305032978 77309411328 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 139 (mod 32768): B = 328625938 (mod 77309411328), clock 33, endpoint 548948 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨328625938, 77309411328⟩, 33, [], 33⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328625938 77309411328 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 158 (mod 32768): B = 373452562 (mod 77309411328), clock 33, endpoint 623828 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨373452562, 77309411328⟩, 33, [], 33⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373452562 77309411328 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 294 (mod 32768): B = 694316818 (mod 77309411328), clock 33, endpoint 3479429 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨694316818, 77309411328⟩, 33, [], 33⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694316818 77309411328 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 327 (mod 32768): B = 772173586 (mod 77309411328), clock 33, endpoint 11608778 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨772173586, 77309411328⟩, 33, [], 33⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772173586 77309411328 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 398 (mod 32768): B = 939683602 (mod 77309411328), clock 33, endpoint 4709036 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨939683602, 77309411328⟩, 33, [], 33⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 939683602 77309411328 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 506 (mod 32768): B = 1194487570 (mod 77309411328), clock 33, endpoint 17957801 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨1194487570, 77309411328⟩, 33, [], 33⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194487570 77309411328 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 553 (mod 32768): B = 1305374482 (mod 77309411328), clock 33, endpoint 176623760 + 10460353203 z. -/
def route8 : Chain :=
  ⟨⟨1305374482, 77309411328⟩, 33, [], 33⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1305374482 77309411328 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 596 (mod 32768): B = 1406824210 (mod 77309411328), clock 33, endpoint 7050017 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨1406824210, 77309411328⟩, 33, [], 33⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1406824210 77309411328 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 648 (mod 32768): B = 1529507602 (mod 77309411328), clock 33, endpoint 2554940 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨1529507602, 77309411328⟩, 33, [], 33⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1529507602 77309411328 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 846 (mod 32768): B = 1996648210 (mod 77309411328), clock 33, endpoint 3335267 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨1996648210, 77309411328⟩, 33, [], 33⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996648210 77309411328 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 992 (mod 32768): B = 2341105426 (mod 77309411328), clock 33, endpoint 11731979 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨2341105426, 77309411328⟩, 33, [], 33⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2341105426 77309411328 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1248 (mod 32768): B = 2945085202 (mod 77309411328), clock 33, endpoint 1639856 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨2945085202, 77309411328⟩, 33, [], 33⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2945085202 77309411328 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1274 (mod 32768): B = 3006426898 (mod 77309411328), clock 33, endpoint 135594911 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨3006426898, 77309411328⟩, 33, [], 33⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3006426898 77309411328 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1468 (mod 32768): B = 3464130322 (mod 77309411328), clock 33, endpoint 5786597 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨3464130322, 77309411328⟩, 33, [], 33⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464130322 77309411328 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1574 (mod 32768): B = 3714215698 (mod 77309411328), clock 33, endpoint 55839125 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨3714215698, 77309411328⟩, 33, [], 33⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714215698 77309411328 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1812 (mod 32768): B = 4275728146 (mod 77309411328), clock 33, endpoint 21426950 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨4275728146, 77309411328⟩, 33, [], 33⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4275728146 77309411328 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1841 (mod 32768): B = 4344147730 (mod 77309411328), clock 33, endpoint 65309456 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨4344147730, 77309411328⟩, 33, [], 33⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4344147730 77309411328 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1996 (mod 32768): B = 4709838610 (mod 77309411328), clock 33, endpoint 7867469 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨4709838610, 77309411328⟩, 33, [], 33⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4709838610 77309411328 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2009 (mod 32768): B = 4740509458 (mod 77309411328), clock 33, endpoint 1924244525 + 31381059609 z. -/
def route20 : Chain :=
  ⟨⟨4740509458, 77309411328⟩, 33, [], 33⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4740509458 77309411328 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2068 (mod 32768): B = 4879707922 (mod 77309411328), clock 33, endpoint 2717075 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨4879707922, 77309411328⟩, 33, [], 33⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4879707922 77309411328 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2075 (mod 32768): B = 4896222994 (mod 77309411328), clock 33, endpoint 220827890 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨4896222994, 77309411328⟩, 33, [], 33⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896222994 77309411328 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2113 (mod 32768): B = 4985876242 (mod 77309411328), clock 33, endpoint 24985712 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨4985876242, 77309411328⟩, 33, [], 33⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4985876242 77309411328 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2264 (mod 32768): B = 5342129938 (mod 77309411328), clock 33, endpoint 26771006 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨5342129938, 77309411328⟩, 33, [], 33⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5342129938 77309411328 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2622 (mod 32768): B = 6186757906 (mod 77309411328), clock 33, endpoint 31003688 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨6186757906, 77309411328⟩, 33, [], 33⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6186757906 77309411328 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2712 (mod 32768): B = 6399094546 (mod 77309411328), clock 33, endpoint 10689257 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨6399094546, 77309411328⟩, 33, [], 33⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399094546 77309411328 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2716 (mod 32768): B = 6408531730 (mod 77309411328), clock 33, endpoint 289035560 + 3486784401 z. -/
def route27 : Chain :=
  ⟨⟨6408531730, 77309411328⟩, 33, [], 33⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6408531730 77309411328 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 2801 (mod 32768): B = 6609071890 (mod 77309411328), clock 33, endpoint 33120029 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨6609071890, 77309411328⟩, 33, [], 33⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6609071890 77309411328 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3070 (mod 32768): B = 7243722514 (mod 77309411328), clock 33, endpoint 12100151 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨7243722514, 77309411328⟩, 33, [], 33⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7243722514 77309411328 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3126 (mod 32768): B = 7375843090 (mod 77309411328), clock 33, endpoint 110887643 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨7375843090, 77309411328⟩, 33, [], 33⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7375843090 77309411328 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3305 (mod 32768): B = 7798157074 (mod 77309411328), clock 33, endpoint 117236666 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨7798157074, 77309411328⟩, 33, [], 33⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7798157074 77309411328 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3426 (mod 32768): B = 8083631890 (mod 77309411328), clock 33, endpoint 40509488 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨8083631890, 77309411328⟩, 33, [], 33⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8083631890 77309411328 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3671 (mod 32768): B = 8661659410 (mod 77309411328), clock 33, endpoint 43406156 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨8661659410, 77309411328⟩, 33, [], 33⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8661659410 77309411328 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3692 (mod 32768): B = 8711204626 (mod 77309411328), clock 33, endpoint 14551481 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨8711204626, 77309411328⟩, 33, [], 33⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8711204626 77309411328 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4073 (mod 32768): B = 9610096402 (mod 77309411328), clock 33, endpoint 433431506 + 3486784401 z. -/
def route35 : Chain :=
  ⟨⟨9610096402, 77309411328⟩, 33, [], 33⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9610096402 77309411328 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4328 (mod 32768): B = 10211716882 (mod 77309411328), clock 33, endpoint 51173957 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨10211716882, 77309411328⟩, 33, [], 33⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10211716882 77309411328 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4359 (mod 32768): B = 10284855058 (mod 77309411328), clock 33, endpoint 51540473 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨10284855058, 77309411328⟩, 33, [], 33⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10284855058 77309411328 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4380 (mod 32768): B = 10334400274 (mod 77309411328), clock 33, endpoint 17262920 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨10334400274, 77309411328⟩, 33, [], 33⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10334400274 77309411328 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4681 (mod 32768): B = 11044548370 (mod 77309411328), clock 33, endpoint 166042568 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨11044548370, 77309411328⟩, 33, [], 33⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11044548370 77309411328 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4874 (mod 32768): B = 11499892498 (mod 77309411328), clock 33, endpoint 518664485 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨11499892498, 77309411328⟩, 33, [], 33⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11499892498 77309411328 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5374 (mod 32768): B = 12679540498 (mod 77309411328), clock 33, endpoint 63540956 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨12679540498, 77309411328⟩, 33, [], 33⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12679540498 77309411328 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5728 (mod 32768): B = 13514731282 (mod 77309411328), clock 33, endpoint 22575449 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨13514731282, 77309411328⟩, 33, [], 33⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13514731282 77309411328 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5732 (mod 32768): B = 13524168466 (mod 77309411328), clock 33, endpoint 67773638 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨13524168466, 77309411328⟩, 33, [], 33⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13524168466 77309411328 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5756 (mod 32768): B = 13580791570 (mod 77309411328), clock 33, endpoint 22685798 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨13580791570, 77309411328⟩, 33, [], 33⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13580791570 77309411328 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5914 (mod 32768): B = 13953560338 (mod 77309411328), clock 33, endpoint 69925448 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨13953560338, 77309411328⟩, 33, [], 33⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13953560338 77309411328 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5996 (mod 32768): B = 14147022610 (mod 77309411328), clock 33, endpoint 70894946 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨14147022610, 77309411328⟩, 33, [], 33⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14147022610 77309411328 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6350 (mod 32768): B = 14982213394 (mod 77309411328), clock 33, endpoint 25026779 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨14982213394, 77309411328⟩, 33, [], 33⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14982213394 77309411328 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 6444 (mod 32768): B = 15203987218 (mod 77309411328), clock 33, endpoint 25397237 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨15203987218, 77309411328⟩, 33, [], 33⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15203987218 77309411328 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 6470 (mod 32768): B = 15265328914 (mod 77309411328), clock 33, endpoint 76499111 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨15265328914, 77309411328⟩, 33, [], 33⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15265328914 77309411328 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 6632 (mod 32768): B = 15647534866 (mod 77309411328), clock 33, endpoint 235243379 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨15647534866, 77309411328⟩, 33, [], 33⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15647534866 77309411328 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6778 (mod 32768): B = 15991992082 (mod 77309411328), clock 33, endpoint 80140637 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨15991992082, 77309411328⟩, 33, [], 33⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15991992082 77309411328 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 6817 (mod 32768): B = 16084004626 (mod 77309411328), clock 33, endpoint 241805216 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨16084004626, 77309411328⟩, 33, [], 33⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16084004626 77309411328 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6907 (mod 32768): B = 16296341266 (mod 77309411328), clock 33, endpoint 244997462 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨16296341266, 77309411328⟩, 33, [], 33⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16296341266 77309411328 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7158 (mod 32768): B = 16888524562 (mod 77309411328), clock 33, endpoint 84633428 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨16888524562, 77309411328⟩, 33, [], 33⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16888524562 77309411328 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7224 (mod 32768): B = 17044238098 (mod 77309411328), clock 33, endpoint 85413755 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨17044238098, 77309411328⟩, 33, [], 33⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17044238098 77309411328 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7480 (mod 32768): B = 17648217874 (mod 77309411328), clock 33, endpoint 265321433 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨17648217874, 77309411328⟩, 33, [], 33⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17648217874 77309411328 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7513 (mod 32768): B = 17726074642 (mod 77309411328), clock 33, endpoint 88830641 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨17726074642, 77309411328⟩, 33, [], 33⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17726074642 77309411328 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7714 (mod 32768): B = 18200293138 (mod 77309411328), clock 33, endpoint 91207091 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨18200293138, 77309411328⟩, 33, [], 33⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18200293138 77309411328 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 8210 (mod 32768): B = 19370503954 (mod 77309411328), clock 33, endpoint 291214097 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨19370503954, 77309411328⟩, 33, [], 33⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19370503954 77309411328 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 8216 (mod 32768): B = 19384659730 (mod 77309411328), clock 33, endpoint 32380769 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨19384659730, 77309411328⟩, 33, [], 33⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19384659730 77309411328 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 8220 (mod 32768): B = 19394096914 (mod 77309411328), clock 33, endpoint 97189598 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨19394096914, 77309411328⟩, 33, [], 33⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19394096914 77309411328 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 8414 (mod 32768): B = 19851800338 (mod 77309411328), clock 33, endpoint 33161096 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨19851800338, 77309411328⟩, 33, [], 33⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19851800338 77309411328 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 8423 (mod 32768): B = 19873034002 (mod 77309411328), clock 33, endpoint 33196565 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨19873034002, 77309411328⟩, 33, [], 33⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19873034002 77309411328 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 8456 (mod 32768): B = 19950890770 (mod 77309411328), clock 33, endpoint 99979859 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨19950890770, 77309411328⟩, 33, [], 33⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19950890770 77309411328 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 8647 (mod 32768): B = 20401516306 (mod 77309411328), clock 33, endpoint 102238076 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨20401516306, 77309411328⟩, 33, [], 33⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20401516306 77309411328 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 8668 (mod 32768): B = 20451061522 (mod 77309411328), clock 33, endpoint 34162121 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨20451061522, 77309411328⟩, 33, [], 33⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20451061522 77309411328 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 8712 (mod 32768): B = 20554870546 (mod 77309411328), clock 33, endpoint 11445176 + 43046721 z. -/
def route67 : Chain :=
  ⟨⟨20554870546, 77309411328⟩, 33, [], 33⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20554870546 77309411328 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 8932 (mod 32768): B = 21073915666 (mod 77309411328), clock 33, endpoint 35202557 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨21073915666, 77309411328⟩, 33, [], 33⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21073915666 77309411328 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 9143 (mod 32768): B = 21571727122 (mod 77309411328), clock 33, endpoint 324307052 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨21571727122, 77309411328⟩, 33, [], 33⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21571727122 77309411328 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 9156 (mod 32768): B = 21602397970 (mod 77309411328), clock 33, endpoint 108256052 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨21602397970, 77309411328⟩, 33, [], 33⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21602397970 77309411328 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 9335 (mod 32768): B = 22024711954 (mod 77309411328), clock 33, endpoint 110372393 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨22024711954, 77309411328⟩, 33, [], 33⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22024711954 77309411328 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 9577 (mod 32768): B = 22595661586 (mod 77309411328), clock 33, endpoint 113233592 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨22595661586, 77309411328⟩, 33, [], 33⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22595661586 77309411328 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 9595 (mod 32768): B = 22638128914 (mod 77309411328), clock 33, endpoint 340339223 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨22638128914, 77309411328⟩, 33, [], 33⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22638128914 77309411328 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 9706 (mod 32768): B = 22900010770 (mod 77309411328), clock 33, endpoint 344276327 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨22900010770, 77309411328⟩, 33, [], 33⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22900010770 77309411328 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 9851 (mod 32768): B = 23242108690 (mod 77309411328), clock 33, endpoint 1048258172 + 3486784401 z. -/
def route75 : Chain :=
  ⟨⟨23242108690, 77309411328⟩, 33, [], 33⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23242108690 77309411328 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 10017 (mod 32768): B = 23633751826 (mod 77309411328), clock 33, endpoint 355307312 + 1162261467 z. -/
def route76 : Chain :=
  ⟨⟨23633751826, 77309411328⟩, 33, [], 33⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23633751826 77309411328 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 10265 (mod 32768): B = 24218857234 (mod 77309411328), clock 33, endpoint 121367909 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨24218857234, 77309411328⟩, 33, [], 33⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24218857234 77309411328 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 10279 (mod 32768): B = 24251887378 (mod 77309411328), clock 33, endpoint 364600298 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨24251887378, 77309411328⟩, 33, [], 33⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24251887378 77309411328 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 10402 (mod 32768): B = 24542080786 (mod 77309411328), clock 33, endpoint 40995893 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨24542080786, 77309411328⟩, 33, [], 33⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24542080786 77309411328 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 10510 (mod 32768): B = 24796884754 (mod 77309411328), clock 33, endpoint 124264577 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨24796884754, 77309411328⟩, 33, [], 33⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24796884754 77309411328 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 10513 (mod 32768): B = 24803962642 (mod 77309411328), clock 33, endpoint 124300046 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨24803962642, 77309411328⟩, 33, [], 33⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24803962642 77309411328 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 10972 (mod 32768): B = 25886879506 (mod 77309411328), clock 33, endpoint 129726866 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨25886879506, 77309411328⟩, 33, [], 33⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25886879506 77309411328 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 11201 (mod 32768): B = 26427158290 (mod 77309411328), clock 33, endpoint 132434363 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨26427158290, 77309411328⟩, 33, [], 33⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26427158290 77309411328 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 11222 (mod 32768): B = 26476703506 (mod 77309411328), clock 33, endpoint 44227550 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨26476703506, 77309411328⟩, 33, [], 33⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26476703506 77309411328 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 11335 (mod 32768): B = 26743303954 (mod 77309411328), clock 33, endpoint 44672888 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨26743303954, 77309411328⟩, 33, [], 33⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26743303954 77309411328 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 11446 (mod 32768): B = 27005185810 (mod 77309411328), clock 33, endpoint 135331031 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨27005185810, 77309411328⟩, 33, [], 33⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27005185810 77309411328 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 11482 (mod 32768): B = 27090120466 (mod 77309411328), clock 33, endpoint 407269991 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨27090120466, 77309411328⟩, 33, [], 33⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27090120466 77309411328 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 11793 (mod 32768): B = 27823861522 (mod 77309411328), clock 33, endpoint 418300976 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨27823861522, 77309411328⟩, 33, [], 33⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27823861522 77309411328 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 11942 (mod 32768): B = 28175396626 (mod 77309411328), clock 33, endpoint 423585917 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨28175396626, 77309411328⟩, 33, [], 33⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28175396626 77309411328 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 11948 (mod 32768): B = 28189552402 (mod 77309411328), clock 33, endpoint 47088749 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨28189552402, 77309411328⟩, 33, [], 33⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28189552402 77309411328 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 12134 (mod 32768): B = 28628381458 (mod 77309411328), clock 33, endpoint 143465348 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨28628381458, 77309411328⟩, 33, [], 33⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28628381458 77309411328 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 12376 (mod 32768): B = 29199331090 (mod 77309411328), clock 33, endpoint 146326547 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨29199331090, 77309411328⟩, 33, [], 33⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29199331090 77309411328 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 12379 (mod 32768): B = 29206408978 (mod 77309411328), clock 33, endpoint 146362016 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨29206408978, 77309411328⟩, 33, [], 33⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29206408978 77309411328 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 12394 (mod 32768): B = 29241798418 (mod 77309411328), clock 33, endpoint 439618088 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨29241798418, 77309411328⟩, 33, [], 33⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29241798418 77309411328 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 12650 (mod 32768): B = 29845778194 (mod 77309411328), clock 33, endpoint 1346094767 + 3486784401 z. -/
def route95 : Chain :=
  ⟨⟨29845778194, 77309411328⟩, 33, [], 33⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29845778194 77309411328 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 12705 (mod 32768): B = 29975539474 (mod 77309411328), clock 33, endpoint 450649073 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨29975539474, 77309411328⟩, 33, [], 33⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29975539474 77309411328 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 12768 (mod 32768): B = 30124175122 (mod 77309411328), clock 33, endpoint 50320406 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨30124175122, 77309411328⟩, 33, [], 33⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30124175122 77309411328 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 12840 (mod 32768): B = 30294044434 (mod 77309411328), clock 33, endpoint 16868054 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨30294044434, 77309411328⟩, 33, [], 33⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30294044434 77309411328 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 13001 (mod 32768): B = 30673891090 (mod 77309411328), clock 33, endpoint 153716006 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨30673891090, 77309411328⟩, 33, [], 33⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30673891090 77309411328 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 13078 (mod 32768): B = 30855556882 (mod 77309411328), clock 33, endpoint 463879163 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨30855556882, 77309411328⟩, 33, [], 33⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30855556882 77309411328 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 13088 (mod 32768): B = 30879149842 (mod 77309411328), clock 33, endpoint 51581540 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨30879149842, 77309411328⟩, 33, [], 33⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30879149842 77309411328 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 13135 (mod 32768): B = 30990036754 (mod 77309411328), clock 33, endpoint 51766769 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨30990036754, 77309411328⟩, 33, [], 33⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30990036754 77309411328 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 13192 (mod 32768): B = 31124516626 (mod 77309411328), clock 33, endpoint 51991409 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨31124516626, 77309411328⟩, 33, [], 33⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31124516626 77309411328 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 13588 (mod 32768): B = 32058797842 (mod 77309411328), clock 33, endpoint 53552063 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨32058797842, 77309411328⟩, 33, [], 33⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32058797842 77309411328 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 13681 (mod 32768): B = 32278212370 (mod 77309411328), clock 33, endpoint 485267213 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨32278212370, 77309411328⟩, 33, [], 33⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32278212370 77309411328 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 13710 (mod 32768): B = 32346631954 (mod 77309411328), clock 33, endpoint 54032870 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨32346631954, 77309411328⟩, 33, [], 33⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32346631954 77309411328 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 13908 (mod 32768): B = 32813772562 (mod 77309411328), clock 33, endpoint 54813197 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨32813772562, 77309411328⟩, 33, [], 33⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32813772562 77309411328 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 14012 (mod 32768): B = 33059139346 (mod 77309411328), clock 33, endpoint 55223066 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨33059139346, 77309411328⟩, 33, [], 33⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33059139346 77309411328 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 14134 (mod 32768): B = 33346973458 (mod 77309411328), clock 33, endpoint 55703873 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨33346973458, 77309411328⟩, 33, [], 33⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33346973458 77309411328 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 14242 (mod 32768): B = 33601777426 (mod 77309411328), clock 33, endpoint 168388517 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨33601777426, 77309411328⟩, 33, [], 33⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33601777426 77309411328 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 14266 (mod 32768): B = 33658400530 (mod 77309411328), clock 33, endpoint 56224091 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨33658400530, 77309411328⟩, 33, [], 33⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33658400530 77309411328 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 14393 (mod 32768): B = 33958031122 (mod 77309411328), clock 33, endpoint 170173811 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨33958031122, 77309411328⟩, 33, [], 33⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33958031122 77309411328 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 15175 (mod 32768): B = 35803000594 (mod 77309411328), clock 33, endpoint 179419502 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨35803000594, 77309411328⟩, 33, [], 33⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35803000594 77309411328 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 15178 (mod 32768): B = 35810078482 (mod 77309411328), clock 33, endpoint 179454971 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨35810078482, 77309411328⟩, 33, [], 33⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35810078482 77309411328 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 15489 (mod 32768): B = 36543819538 (mod 77309411328), clock 33, endpoint 183131966 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨36543819538, 77309411328⟩, 33, [], 33⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36543819538 77309411328 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 15576 (mod 32768): B = 36749078290 (mod 77309411328), clock 33, endpoint 61386860 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨36749078290, 77309411328⟩, 33, [], 33⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36749078290 77309411328 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 15689 (mod 32768): B = 37015678738 (mod 77309411328), clock 33, endpoint 61832198 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨37015678738, 77309411328⟩, 33, [], 33⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37015678738 77309411328 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 15770 (mod 32768): B = 37206781714 (mod 77309411328), clock 33, endpoint 559362800 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨37206781714, 77309411328⟩, 33, [], 33⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37206781714 77309411328 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 15866 (mod 32768): B = 37433274130 (mod 77309411328), clock 33, endpoint 187589288 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨37433274130, 77309411328⟩, 33, [], 33⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37433274130 77309411328 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 16004 (mod 32768): B = 37758856978 (mod 77309411328), clock 33, endpoint 15326891300 + 31381059609 z. -/
def route120 : Chain :=
  ⟨⟨37758856978, 77309411328⟩, 33, [], 33⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37758856978 77309411328 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 16081 (mod 32768): B = 37940522770 (mod 77309411328), clock 33, endpoint 570393785 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨37940522770, 77309411328⟩, 33, [], 33⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37940522770 77309411328 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 16108 (mod 32768): B = 38004223762 (mod 77309411328), clock 33, endpoint 190450487 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨38004223762, 77309411328⟩, 33, [], 33⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38004223762 77309411328 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 16414 (mod 32768): B = 38726168338 (mod 77309411328), clock 33, endpoint 5239845875 + 10460353203 z. -/
def route123 : Chain :=
  ⟨⟨38726168338, 77309411328⟩, 33, [], 33⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38726168338 77309411328 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 16622 (mod 32768): B = 39216901906 (mod 77309411328), clock 33, endpoint 65509193 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨39216901906, 77309411328⟩, 33, [], 33⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39216901906 77309411328 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 17065 (mod 32768): B = 40262070034 (mod 77309411328), clock 33, endpoint 67255076 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨40262070034, 77309411328⟩, 33, [], 33⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40262070034 77309411328 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 17370 (mod 32768): B = 40981655314 (mod 77309411328), clock 33, endpoint 616113848 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨40981655314, 77309411328⟩, 33, [], 33⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40981655314 77309411328 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 17640 (mod 32768): B = 41618665234 (mod 77309411328), clock 33, endpoint 69521177 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨41618665234, 77309411328⟩, 33, [], 33⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41618665234 77309411328 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 17889 (mod 32768): B = 42206129938 (mod 77309411328), clock 33, endpoint 211507490 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨42206129938, 77309411328⟩, 33, [], 33⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42206129938 77309411328 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 17911 (mod 32768): B = 42258034450 (mod 77309411328), clock 33, endpoint 211767599 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨42258034450, 77309411328⟩, 33, [], 33⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42258034450 77309411328 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 17947 (mod 32768): B = 42342969106 (mod 77309411328), clock 33, endpoint 636579695 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨42342969106, 77309411328⟩, 33, [], 33⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42342969106 77309411328 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 17974 (mod 32768): B = 42406670098 (mod 77309411328), clock 33, endpoint 212512457 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨42406670098, 77309411328⟩, 33, [], 33⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42406670098 77309411328 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 18363 (mod 32768): B = 43324436242 (mod 77309411328), clock 33, endpoint 651334967 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨43324436242, 77309411328⟩, 33, [], 33⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43324436242 77309411328 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 18665 (mod 32768): B = 44036943634 (mod 77309411328), clock 33, endpoint 220682243 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨44036943634, 77309411328⟩, 33, [], 33⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44036943634 77309411328 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 18686 (mod 32768): B = 44086488850 (mod 77309411328), clock 33, endpoint 73643510 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨44086488850, 77309411328⟩, 33, [], 33⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44086488850 77309411328 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 18775 (mod 32768): B = 44296466194 (mod 77309411328), clock 33, endpoint 221982788 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨44296466194, 77309411328⟩, 33, [], 33⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44296466194 77309411328 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 19191 (mod 32768): B = 45277933330 (mod 77309411328), clock 33, endpoint 680703635 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨45277933330, 77309411328⟩, 33, [], 33⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45277933330 77309411328 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 19308 (mod 32768): B = 45553970962 (mod 77309411328), clock 33, endpoint 76094840 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨45553970962, 77309411328⟩, 33, [], 33⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45553970962 77309411328 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 19529 (mod 32768): B = 46075375378 (mod 77309411328), clock 33, endpoint 230897432 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨46075375378, 77309411328⟩, 33, [], 33⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46075375378 77309411328 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 19569 (mod 32768): B = 46169747218 (mod 77309411328), clock 33, endpoint 694111070 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨46169747218, 77309411328⟩, 33, [], 33⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46169747218 77309411328 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 19623 (mod 32768): B = 46297149202 (mod 77309411328), clock 33, endpoint 2088079256 + 3486784401 z. -/
def route140 : Chain :=
  ⟨⟨46297149202, 77309411328⟩, 33, [], 33⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46297149202 77309411328 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 19977 (mod 32768): B = 47132339986 (mod 77309411328), clock 33, endpoint 78731399 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨47132339986, 77309411328⟩, 33, [], 33⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47132339986 77309411328 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 20232 (mod 32768): B = 47733960466 (mod 77309411328), clock 33, endpoint 79736366 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨47733960466, 77309411328⟩, 33, [], 33⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47733960466 77309411328 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 20302 (mod 32768): B = 47899111186 (mod 77309411328), clock 33, endpoint 240036716 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨47899111186, 77309411328⟩, 33, [], 33⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47899111186 77309411328 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 20465 (mod 32768): B = 48283676434 (mod 77309411328), clock 33, endpoint 241963886 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨48283676434, 77309411328⟩, 33, [], 33⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48283676434 77309411328 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 20542 (mod 32768): B = 48465342226 (mod 77309411328), clock 33, endpoint 728622803 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨48465342226, 77309411328⟩, 33, [], 33⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48465342226 77309411328 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 20710 (mod 32768): B = 48861703954 (mod 77309411328), clock 33, endpoint 244860554 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨48861703954, 77309411328⟩, 33, [], 33⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48861703954 77309411328 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 20746 (mod 32768): B = 48946638610 (mod 77309411328), clock 33, endpoint 735858560 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨48946638610, 77309411328⟩, 33, [], 33⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48946638610 77309411328 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 20834 (mod 32768): B = 49154256658 (mod 77309411328), clock 33, endpoint 738979868 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨49154256658, 77309411328⟩, 33, [], 33⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49154256658 77309411328 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 20881 (mod 32768): B = 49265143570 (mod 77309411328), clock 33, endpoint 6665822363 + 10460353203 z. -/
def route149 : Chain :=
  ⟨⟨49265143570, 77309411328⟩, 33, [], 33⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49265143570 77309411328 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 21162 (mod 32768): B = 49928105746 (mod 77309411328), clock 33, endpoint 750613832 + 1162261467 z. -/
def route150 : Chain :=
  ⟨⟨49928105746, 77309411328⟩, 33, [], 33⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49928105746 77309411328 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 21287 (mod 32768): B = 50223017746 (mod 77309411328), clock 33, endpoint 83894168 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨50223017746, 77309411328⟩, 33, [], 33⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50223017746 77309411328 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 21391 (mod 32768): B = 50468384530 (mod 77309411328), clock 33, endpoint 84304037 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨50468384530, 77309411328⟩, 33, [], 33⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50468384530 77309411328 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 21508 (mod 32768): B = 50744422162 (mod 77309411328), clock 33, endpoint 254295416 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨50744422162, 77309411328⟩, 33, [], 33⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50744422162 77309411328 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 21574 (mod 32768): B = 50900135698 (mod 77309411328), clock 33, endpoint 255075743 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨50900135698, 77309411328⟩, 33, [], 33⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50900135698 77309411328 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 21576 (mod 32768): B = 50904854290 (mod 77309411328), clock 33, endpoint 28344377 + 43046721 z. -/
def route155 : Chain :=
  ⟨⟨50904854290, 77309411328⟩, 33, [], 33⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50904854290 77309411328 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 21767 (mod 32768): B = 51355479826 (mod 77309411328), clock 33, endpoint 772072823 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨51355479826, 77309411328⟩, 33, [], 33⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51355479826 77309411328 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 21969 (mod 32768): B = 51832057618 (mod 77309411328), clock 33, endpoint 779237642 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨51832057618, 77309411328⟩, 33, [], 33⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51832057618 77309411328 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 21990 (mod 32768): B = 51881602834 (mod 77309411328), clock 33, endpoint 779982500 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨51881602834, 77309411328⟩, 33, [], 33⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51881602834 77309411328 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 22012 (mod 32768): B = 51933507346 (mod 77309411328), clock 33, endpoint 7026865445 + 10460353203 z. -/
def route159 : Chain :=
  ⟨⟨51933507346, 77309411328⟩, 33, [], 33⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51933507346 77309411328 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 22168 (mod 32768): B = 52301557522 (mod 77309411328), clock 33, endpoint 262098686 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨52301557522, 77309411328⟩, 33, [], 33⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52301557522 77309411328 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 22220 (mod 32768): B = 52424240914 (mod 77309411328), clock 33, endpoint 87571163 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨52424240914, 77309411328⟩, 33, [], 33⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52424240914 77309411328 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 22235 (mod 32768): B = 52459630354 (mod 77309411328), clock 33, endpoint 788672504 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨52459630354, 77309411328⟩, 33, [], 33⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52459630354 77309411328 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 22328 (mod 32768): B = 52679044882 (mod 77309411328), clock 33, endpoint 263990387 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨52679044882, 77309411328⟩, 33, [], 33⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52679044882 77309411328 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 22422 (mod 32768): B = 52900818706 (mod 77309411328), clock 33, endpoint 2385915851 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨52900818706, 77309411328⟩, 33, [], 33⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52900818706 77309411328 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 22554 (mod 32768): B = 53212245778 (mod 77309411328), clock 33, endpoint 266662415 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨53212245778, 77309411328⟩, 33, [], 33⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53212245778 77309411328 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 22606 (mod 32768): B = 53334929170 (mod 77309411328), clock 33, endpoint 801831656 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨53334929170, 77309411328⟩, 33, [], 33⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53334929170 77309411328 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 22776 (mod 32768): B = 53736009490 (mod 77309411328), clock 33, endpoint 89762384 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨53736009490, 77309411328⟩, 33, [], 33⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53736009490 77309411328 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 22818 (mod 32768): B = 53835099922 (mod 77309411328), clock 33, endpoint 269783723 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨53835099922, 77309411328⟩, 33, [], 33⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53835099922 77309411328 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 23144 (mod 32768): B = 54604230418 (mod 77309411328), clock 33, endpoint 91212689 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨54604230418, 77309411328⟩, 33, [], 33⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54604230418 77309411328 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 23322 (mod 32768): B = 55024185106 (mod 77309411328), clock 33, endpoint 827227748 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨55024185106, 77309411328⟩, 33, [], 33⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55024185106 77309411328 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 23713 (mod 32768): B = 55946669842 (mod 77309411328), clock 33, endpoint 2523288854 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨55946669842, 77309411328⟩, 33, [], 33⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55946669842 77309411328 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 23751 (mod 32768): B = 56036323090 (mod 77309411328), clock 33, endpoint 280814708 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨56036323090, 77309411328⟩, 33, [], 33⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56036323090 77309411328 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 23835 (mod 32768): B = 56234503954 (mod 77309411328), clock 33, endpoint 845423552 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨56234503954, 77309411328⟩, 33, [], 33⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56234503954 77309411328 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 24086 (mod 32768): B = 56826687250 (mod 77309411328), clock 33, endpoint 94925153 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨56826687250, 77309411328⟩, 33, [], 33⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56826687250 77309411328 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 24260 (mod 32768): B = 57237204754 (mod 77309411328), clock 33, endpoint 286832684 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨57237204754, 77309411328⟩, 33, [], 33⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57237204754 77309411328 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 24284 (mod 32768): B = 57293827858 (mod 77309411328), clock 33, endpoint 95705480 + 129140163 z. -/
def route176 : Chain :=
  ⟨⟨57293827858, 77309411328⟩, 33, [], 33⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57293827858 77309411328 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 24472 (mod 32768): B = 57737375506 (mod 77309411328), clock 33, endpoint 868017566 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨57737375506, 77309411328⟩, 33, [], 33⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57737375506 77309411328 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 24505 (mod 32768): B = 57815232274 (mod 77309411328), clock 33, endpoint 289729352 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨57815232274, 77309411328⟩, 33, [], 33⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57815232274 77309411328 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 24566 (mod 32768): B = 57959149330 (mod 77309411328), clock 33, endpoint 871351688 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨57959149330, 77309411328⟩, 33, [], 33⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57959149330 77309411328 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 24913 (mod 32768): B = 58777825042 (mod 77309411328), clock 33, endpoint 2650978712 + 3486784401 z. -/
def route180 : Chain :=
  ⟨⟨58777825042, 77309411328⟩, 33, [], 33⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58777825042 77309411328 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 25034 (mod 32768): B = 59063299858 (mod 77309411328), clock 33, endpoint 887951369 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨59063299858, 77309411328⟩, 33, [], 33⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59063299858 77309411328 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 25127 (mod 32768): B = 59282714386 (mod 77309411328), clock 33, endpoint 297083342 + 387420489 z. -/
def route182 : Chain :=
  ⟨⟨59282714386, 77309411328⟩, 33, [], 33⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59282714386 77309411328 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 25345 (mod 32768): B = 59797040914 (mod 77309411328), clock 33, endpoint 898982354 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨59797040914, 77309411328⟩, 33, [], 33⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59797040914 77309411328 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 25575 (mod 32768): B = 60339678994 (mod 77309411328), clock 33, endpoint 100793369 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨60339678994, 77309411328⟩, 33, [], 33⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60339678994 77309411328 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 25900 (mod 32768): B = 61106450194 (mod 77309411328), clock 33, endpoint 306222626 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨61106450194, 77309411328⟩, 33, [], 33⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61106450194 77309411328 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 25952 (mod 32768): B = 61229133586 (mod 77309411328), clock 33, endpoint 102279143 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨61229133586, 77309411328⟩, 33, [], 33⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61229133586 77309411328 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 26140 (mod 32768): B = 61672681234 (mod 77309411328), clock 33, endpoint 927180533 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨61672681234, 77309411328⟩, 33, [], 33⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61672681234 77309411328 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 26550 (mod 32768): B = 62639992594 (mod 77309411328), clock 33, endpoint 313907663 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨62639992594, 77309411328⟩, 33, [], 33⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62639992594 77309411328 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 26634 (mod 32768): B = 62838173458 (mod 77309411328), clock 33, endpoint 944702417 + 1162261467 z. -/
def route189 : Chain :=
  ⟨⟨62838173458, 77309411328⟩, 33, [], 33⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62838173458 77309411328 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 26743 (mod 32768): B = 63095336722 (mod 77309411328), clock 33, endpoint 948568583 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨63095336722, 77309411328⟩, 33, [], 33⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63095336722 77309411328 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 27511 (mod 32768): B = 64907276050 (mod 77309411328), clock 33, endpoint 2927427257 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨64907276050, 77309411328⟩, 33, [], 33⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64907276050 77309411328 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 27705 (mod 32768): B = 65364979474 (mod 77309411328), clock 33, endpoint 109187795 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨65364979474, 77309411328⟩, 33, [], 33⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65364979474 77309411328 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 27879 (mod 32768): B = 65775496978 (mod 77309411328), clock 33, endpoint 329620610 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨65775496978, 77309411328⟩, 33, [], 33⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65775496978 77309411328 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 27926 (mod 32768): B = 65886383890 (mod 77309411328), clock 33, endpoint 330176297 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨65886383890, 77309411328⟩, 33, [], 33⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65886383890 77309411328 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 27929 (mod 32768): B = 65893461778 (mod 77309411328), clock 33, endpoint 330211766 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨65893461778, 77309411328⟩, 33, [], 33⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65893461778 77309411328 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 28105 (mod 32768): B = 66308697874 (mod 77309411328), clock 33, endpoint 332292638 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨66308697874, 77309411328⟩, 33, [], 33⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66308697874 77309411328 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 28204 (mod 32768): B = 66542268178 (mod 77309411328), clock 33, endpoint 1000389386 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨66542268178, 77309411328⟩, 33, [], 33⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66542268178 77309411328 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 28374 (mod 32768): B = 66943348498 (mod 77309411328), clock 33, endpoint 111824354 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨66943348498, 77309411328⟩, 33, [], 33⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66943348498 77309411328 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 28378 (mod 32768): B = 66952785682 (mod 77309411328), clock 33, endpoint 3019683179 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨66952785682, 77309411328⟩, 33, [], 33⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66952785682 77309411328 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 28388 (mod 32768): B = 66976378642 (mod 77309411328), clock 33, endpoint 335638586 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨66976378642, 77309411328⟩, 33, [], 33⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66976378642 77309411328 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 28609 (mod 32768): B = 67497783058 (mod 77309411328), clock 33, endpoint 1014754493 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨67497783058, 77309411328⟩, 33, [], 33⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67497783058 77309411328 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 28638 (mod 32768): B = 67566202642 (mod 77309411328), clock 33, endpoint 112864790 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨67566202642, 77309411328⟩, 33, [], 33⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67566202642 77309411328 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 28689 (mod 32768): B = 67686526738 (mod 77309411328), clock 33, endpoint 3052776134 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨67686526738, 77309411328⟩, 33, [], 33⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67686526738 77309411328 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 28840 (mod 32768): B = 68042780434 (mod 77309411328), clock 33, endpoint 3068843780 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨68042780434, 77309411328⟩, 33, [], 33⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68042780434 77309411328 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 29019 (mod 32768): B = 68465094418 (mod 77309411328), clock 33, endpoint 343098983 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨68465094418, 77309411328⟩, 33, [], 33⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68465094418 77309411328 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 29166 (mod 32768): B = 68811910930 (mod 77309411328), clock 33, endpoint 114945662 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨68811910930, 77309411328⟩, 33, [], 33⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68811910930 77309411328 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 29330 (mod 32768): B = 69198835474 (mod 77309411328), clock 33, endpoint 346775978 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨69198835474, 77309411328⟩, 33, [], 33⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69198835474 77309411328 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 29377 (mod 32768): B = 69309722386 (mod 77309411328), clock 33, endpoint 3125984987 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨69309722386, 77309411328⟩, 33, [], 33⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69309722386 77309411328 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 29542 (mod 32768): B = 69699006226 (mod 77309411328), clock 33, endpoint 1047847448 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨69699006226, 77309411328⟩, 33, [], 33⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69699006226 77309411328 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 29787 (mod 32768): B = 70277033746 (mod 77309411328), clock 33, endpoint 1056537452 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨70277033746, 77309411328⟩, 33, [], 33⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70277033746 77309411328 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 29886 (mod 32768): B = 70510604050 (mod 77309411328), clock 33, endpoint 3180146771 + 3486784401 z. -/
def route211 : Chain :=
  ⟨⟨70510604050, 77309411328⟩, 33, [], 33⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70510604050 77309411328 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 30033 (mod 32768): B = 70857420562 (mod 77309411328), clock 33, endpoint 1065262925 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨70857420562, 77309411328⟩, 33, [], 33⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70857420562 77309411328 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 30263 (mod 32768): B = 71400058642 (mod 77309411328), clock 33, endpoint 357806963 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨71400058642, 77309411328⟩, 33, [], 33⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71400058642 77309411328 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 30310 (mod 32768): B = 71510945554 (mod 77309411328), clock 33, endpoint 3225263852 + 3486784401 z. -/
def route214 : Chain :=
  ⟨⟨71510945554, 77309411328⟩, 33, [], 33⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71510945554 77309411328 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 30522 (mod 32768): B = 72011116306 (mod 77309411328), clock 33, endpoint 9743467178 + 10460353203 z. -/
def route215 : Chain :=
  ⟨⟨72011116306, 77309411328⟩, 33, [], 33⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72011116306 77309411328 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 30610 (mod 32768): B = 72218734354 (mod 77309411328), clock 33, endpoint 1085728772 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨72218734354, 77309411328⟩, 33, [], 33⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72218734354 77309411328 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 30678 (mod 32768): B = 72379166482 (mod 77309411328), clock 33, endpoint 362713565 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨72379166482, 77309411328⟩, 33, [], 33⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72379166482 77309411328 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 30862 (mod 32768): B = 72813276946 (mod 77309411328), clock 33, endpoint 121629674 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨72813276946, 77309411328⟩, 33, [], 33⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72813276946 77309411328 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 31060 (mod 32768): B = 73280417554 (mod 77309411328), clock 33, endpoint 122410001 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨73280417554, 77309411328⟩, 33, [], 33⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73280417554 77309411328 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 31543 (mod 32768): B = 74419957522 (mod 77309411328), clock 33, endpoint 1118821727 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨74419957522, 77309411328⟩, 33, [], 33⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74419957522 77309411328 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 31550 (mod 32768): B = 74436472594 (mod 77309411328), clock 33, endpoint 124341113 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨74436472594, 77309411328⟩, 33, [], 33⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74436472594 77309411328 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 31818 (mod 32768): B = 75068763922 (mod 77309411328), clock 33, endpoint 376191938 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨75068763922, 77309411328⟩, 33, [], 33⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75068763922 77309411328 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 31928 (mod 32768): B = 75328286482 (mod 77309411328), clock 33, endpoint 377492483 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨75328286482, 77309411328⟩, 33, [], 33⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75328286482 77309411328 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 32129 (mod 32768): B = 75802504978 (mod 77309411328), clock 33, endpoint 379868933 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨75802504978, 77309411328⟩, 33, [], 33⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75802504978 77309411328 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 32162 (mod 32768): B = 75880361746 (mod 77309411328), clock 33, endpoint 1140777290 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨75880361746, 77309411328⟩, 33, [], 33⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75880361746 77309411328 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 32544 (mod 32768): B = 76781612818 (mod 77309411328), clock 33, endpoint 384775535 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨76781612818, 77309411328⟩, 33, [], 33⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76781612818 77309411328 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 32586 (mod 32768): B = 76880703250 (mod 77309411328), clock 33, endpoint 1155816317 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨76880703250, 77309411328⟩, 33, [], 33⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76880703250 77309411328 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 32728 (mod 32768): B = 77215723282 (mod 77309411328), clock 33, endpoint 128983664 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨77215723282, 77309411328⟩, 33, [], 33⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77215723282 77309411328 :=
  path (face J) hinv route228 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12Depth15
