import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,3) depth 15: 81 merged classes

Row (2,3) is `B = 4114 + 4608 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately
(UnifiedMergedRow3, UnifiedMergedRow3Depth12, UnifiedMergedRow3Depth13,
UnifiedMergedRow3Depth14);
these are the minimal equal-clock merged classes at depth 15:
n = 263, 420, 452, 679, 1476, 3729, 3911, 4123, 4236, 4363, 4721, 4779, 5599, 5707, 6980, 9071, 10063, 10880, 11087, 11428, 12295, 12356, 12523, 12775, 13343, 13399, 13547, 14273, 14367, 14388, 14415, 15377, 15575, 16395, 16875, 17668, 17695, 17783, 18185, 18855, 19857, 21015, 21172, 21967, 22471, 22588, 22645, 22955, 23124, 23607, 23775, 24427, 24452, 24663, 25217, 25247, 25415, 25583, 25767, 25808, 26385, 26431, 26548, 27279, 27452, 27927, 28043, 28497, 29521, 29585, 29828, 29867, 30109, 30167, 30503, 30599, 30687, 30916, 31807, 32375, 32625 mod 32768.
Arms `B` and `9B-1` meet at equal clock 24, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 81/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from mali's
largest paid row-3 class `n = 499 (mod 512)` (none of the 81 is a
largest subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow3Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 263 (mod 32768): B = 1216018 (mod 150994944), clock 24, endpoint 346673 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨1216018, 150994944⟩, 24, [], 24⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1216018 150994944 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 420 (mod 32768): B = 1939474 (mod 150994944), clock 24, endpoint 61436 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨1939474, 150994944⟩, 24, [], 24⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939474 150994944 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 452 (mod 32768): B = 2086930 (mod 150994944), clock 24, endpoint 66107 + 4782969 z. -/
def route2 : Chain :=
  ⟨⟨2086930, 150994944⟩, 24, [], 24⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2086930 150994944 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 679 (mod 32768): B = 3132946 (mod 150994944), clock 24, endpoint 297722 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨3132946, 150994944⟩, 24, [], 24⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3132946 150994944 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1476 (mod 32768): B = 6805522 (mod 150994944), clock 24, endpoint 646724 + 14348907 z. -/
def route4 : Chain :=
  ⟨⟨6805522, 150994944⟩, 24, [], 24⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6805522 150994944 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3729 (mod 32768): B = 17187346 (mod 150994944), clock 24, endpoint 181478 + 1594323 z. -/
def route5 : Chain :=
  ⟨⟨17187346, 150994944⟩, 24, [], 24⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17187346 150994944 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3911 (mod 32768): B = 18026002 (mod 150994944), clock 24, endpoint 5138984 + 43046721 z. -/
def route6 : Chain :=
  ⟨⟨18026002, 150994944⟩, 24, [], 24⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18026002 150994944 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 4123 (mod 32768): B = 19002898 (mod 150994944), clock 24, endpoint 200648 + 1594323 z. -/
def route7 : Chain :=
  ⟨⟨19002898, 150994944⟩, 24, [], 24⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19002898 150994944 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 4236 (mod 32768): B = 19523602 (mod 150994944), clock 24, endpoint 618437 + 4782969 z. -/
def route8 : Chain :=
  ⟨⟨19523602, 150994944⟩, 24, [], 24⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19523602 150994944 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4363 (mod 32768): B = 20108818 (mod 150994944), clock 24, endpoint 5732768 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨20108818, 150994944⟩, 24, [], 24⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20108818 150994944 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4721 (mod 32768): B = 21758482 (mod 150994944), clock 24, endpoint 2067689 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨21758482, 150994944⟩, 24, [], 24⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21758482 150994944 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4779 (mod 32768): B = 22025746 (mod 150994944), clock 24, endpoint 2093087 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨22025746, 150994944⟩, 24, [], 24⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22025746 150994944 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 5599 (mod 32768): B = 25804306 (mod 150994944), clock 24, endpoint 2452160 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨25804306, 150994944⟩, 24, [], 24⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25804306 150994944 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5707 (mod 32768): B = 26301970 (mod 150994944), clock 24, endpoint 2499452 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨26301970, 150994944⟩, 24, [], 24⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26301970 150994944 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6980 (mod 32768): B = 32167954 (mod 150994944), clock 24, endpoint 1018964 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨32167954, 150994944⟩, 24, [], 24⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32167954 150994944 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 9071 (mod 32768): B = 41803282 (mod 150994944), clock 24, endpoint 3972527 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨41803282, 150994944⟩, 24, [], 24⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41803282 150994944 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 10063 (mod 32768): B = 46374418 (mod 150994944), clock 24, endpoint 1468973 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨46374418, 150994944⟩, 24, [], 24⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46374418 150994944 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 10880 (mod 32768): B = 50139154 (mod 150994944), clock 24, endpoint 529409 + 1594323 z. -/
def route17 : Chain :=
  ⟨⟨50139154, 150994944⟩, 24, [], 24⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50139154 150994944 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 11087 (mod 32768): B = 51093010 (mod 150994944), clock 24, endpoint 4855322 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨51093010, 150994944⟩, 24, [], 24⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51093010 150994944 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 11428 (mod 32768): B = 52664338 (mod 150994944), clock 24, endpoint 1668215 + 4782969 z. -/
def route19 : Chain :=
  ⟨⟨52664338, 150994944⟩, 24, [], 24⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52664338 150994944 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 12295 (mod 32768): B = 56659474 (mod 150994944), clock 24, endpoint 5384297 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨56659474, 150994944⟩, 24, [], 24⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56659474 150994944 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 12356 (mod 32768): B = 56940562 (mod 150994944), clock 24, endpoint 5411009 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨56940562, 150994944⟩, 24, [], 24⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56940562 150994944 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 12523 (mod 32768): B = 57710098 (mod 150994944), clock 24, endpoint 1828046 + 4782969 z. -/
def route22 : Chain :=
  ⟨⟨57710098, 150994944⟩, 24, [], 24⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57710098 150994944 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 12775 (mod 32768): B = 58871314 (mod 150994944), clock 24, endpoint 1864829 + 4782969 z. -/
def route23 : Chain :=
  ⟨⟨58871314, 150994944⟩, 24, [], 24⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58871314 150994944 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 13343 (mod 32768): B = 61488658 (mod 150994944), clock 24, endpoint 1947737 + 4782969 z. -/
def route24 : Chain :=
  ⟨⟨61488658, 150994944⟩, 24, [], 24⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61488658 150994944 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 13399 (mod 32768): B = 61746706 (mod 150994944), clock 24, endpoint 5867732 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨61746706, 150994944⟩, 24, [], 24⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61746706 150994944 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 13547 (mod 32768): B = 62428690 (mod 150994944), clock 24, endpoint 5932541 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨62428690, 150994944⟩, 24, [], 24⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62428690 150994944 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 14273 (mod 32768): B = 65774098 (mod 150994944), clock 24, endpoint 2083484 + 4782969 z. -/
def route27 : Chain :=
  ⟨⟨65774098, 150994944⟩, 24, [], 24⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65774098 150994944 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 14367 (mod 32768): B = 66207250 (mod 150994944), clock 24, endpoint 6291614 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨66207250, 150994944⟩, 24, [], 24⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66207250 150994944 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 14388 (mod 32768): B = 66304018 (mod 150994944), clock 24, endpoint 6300809 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨66304018, 150994944⟩, 24, [], 24⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66304018 150994944 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 14415 (mod 32768): B = 66428434 (mod 150994944), clock 24, endpoint 2104211 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨66428434, 150994944⟩, 24, [], 24⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66428434 150994944 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 15377 (mod 32768): B = 70861330 (mod 150994944), clock 24, endpoint 2244629 + 4782969 z. -/
def route31 : Chain :=
  ⟨⟨70861330, 150994944⟩, 24, [], 24⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70861330 150994944 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 15575 (mod 32768): B = 71773714 (mod 150994944), clock 24, endpoint 6820589 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨71773714, 150994944⟩, 24, [], 24⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71773714 150994944 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 16395 (mod 32768): B = 75552274 (mod 150994944), clock 24, endpoint 7179662 + 14348907 z. -/
def route33 : Chain :=
  ⟨⟨75552274, 150994944⟩, 24, [], 24⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75552274 150994944 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 16875 (mod 32768): B = 77764114 (mod 150994944), clock 24, endpoint 2463284 + 4782969 z. -/
def route34 : Chain :=
  ⟨⟨77764114, 150994944⟩, 24, [], 24⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77764114 150994944 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 17668 (mod 32768): B = 81418258 (mod 150994944), clock 24, endpoint 7737101 + 14348907 z. -/
def route35 : Chain :=
  ⟨⟨81418258, 150994944⟩, 24, [], 24⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81418258 150994944 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 17695 (mod 32768): B = 81542674 (mod 150994944), clock 24, endpoint 2582975 + 4782969 z. -/
def route36 : Chain :=
  ⟨⟨81542674, 150994944⟩, 24, [], 24⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81542674 150994944 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 17783 (mod 32768): B = 81948178 (mod 150994944), clock 24, endpoint 7787459 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨81948178, 150994944⟩, 24, [], 24⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81948178 150994944 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 18185 (mod 32768): B = 83800594 (mod 150994944), clock 24, endpoint 2654498 + 4782969 z. -/
def route38 : Chain :=
  ⟨⟨83800594, 150994944⟩, 24, [], 24⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83800594 150994944 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 18855 (mod 32768): B = 86887954 (mod 150994944), clock 24, endpoint 8256881 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨86887954, 150994944⟩, 24, [], 24⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86887954 150994944 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 19857 (mod 32768): B = 91505170 (mod 150994944), clock 24, endpoint 2898551 + 4782969 z. -/
def route40 : Chain :=
  ⟨⟨91505170, 150994944⟩, 24, [], 24⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91505170 150994944 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 21015 (mod 32768): B = 96841234 (mod 150994944), clock 24, endpoint 27608195 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨96841234, 150994944⟩, 24, [], 24⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96841234 150994944 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 21172 (mod 32768): B = 97564690 (mod 150994944), clock 24, endpoint 3090494 + 4782969 z. -/
def route42 : Chain :=
  ⟨⟨97564690, 150994944⟩, 24, [], 24⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97564690 150994944 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 21967 (mod 32768): B = 101228050 (mod 150994944), clock 24, endpoint 9619607 + 14348907 z. -/
def route43 : Chain :=
  ⟨⟨101228050, 150994944⟩, 24, [], 24⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101228050 150994944 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 22471 (mod 32768): B = 103550482 (mod 150994944), clock 24, endpoint 88562747 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨103550482, 150994944⟩, 24, [], 24⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103550482 150994944 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 22588 (mod 32768): B = 104089618 (mod 150994944), clock 24, endpoint 9891539 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨104089618, 150994944⟩, 24, [], 24⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104089618 150994944 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 22645 (mod 32768): B = 104352274 (mod 150994944), clock 24, endpoint 9916499 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨104352274, 150994944⟩, 24, [], 24⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104352274 150994944 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 22955 (mod 32768): B = 105780754 (mod 150994944), clock 24, endpoint 10052246 + 14348907 z. -/
def route47 : Chain :=
  ⟨⟨105780754, 150994944⟩, 24, [], 24⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105780754 150994944 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 23124 (mod 32768): B = 106559506 (mod 150994944), clock 24, endpoint 10126250 + 14348907 z. -/
def route48 : Chain :=
  ⟨⟨106559506, 150994944⟩, 24, [], 24⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106559506 150994944 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 23607 (mod 32768): B = 108785170 (mod 150994944), clock 24, endpoint 10337753 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨108785170, 150994944⟩, 24, [], 24⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108785170 150994944 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 23775 (mod 32768): B = 109559314 (mod 150994944), clock 24, endpoint 10411319 + 14348907 z. -/
def route50 : Chain :=
  ⟨⟨109559314, 150994944⟩, 24, [], 24⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109559314 150994944 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 24427 (mod 32768): B = 112563730 (mod 150994944), clock 24, endpoint 10696826 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨112563730, 150994944⟩, 24, [], 24⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112563730 150994944 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 24452 (mod 32768): B = 112678930 (mod 150994944), clock 24, endpoint 3569258 + 4782969 z. -/
def route52 : Chain :=
  ⟨⟨112678930, 150994944⟩, 24, [], 24⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112678930 150994944 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 24663 (mod 32768): B = 113651218 (mod 150994944), clock 24, endpoint 32400506 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨113651218, 150994944⟩, 24, [], 24⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113651218 150994944 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 25217 (mod 32768): B = 116204050 (mod 150994944), clock 24, endpoint 3680921 + 4782969 z. -/
def route54 : Chain :=
  ⟨⟨116204050, 150994944⟩, 24, [], 24⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116204050 150994944 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 25247 (mod 32768): B = 116342290 (mod 150994944), clock 24, endpoint 11055899 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨116342290, 150994944⟩, 24, [], 24⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116342290 150994944 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 25415 (mod 32768): B = 117116434 (mod 150994944), clock 24, endpoint 11129465 + 14348907 z. -/
def route56 : Chain :=
  ⟨⟨117116434, 150994944⟩, 24, [], 24⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117116434 150994944 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 25583 (mod 32768): B = 117890578 (mod 150994944), clock 24, endpoint 11203031 + 14348907 z. -/
def route57 : Chain :=
  ⟨⟨117890578, 150994944⟩, 24, [], 24⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117890578 150994944 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 25767 (mod 32768): B = 118738450 (mod 150994944), clock 24, endpoint 33850811 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨118738450, 150994944⟩, 24, [], 24⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118738450 150994944 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 25808 (mod 32768): B = 118927378 (mod 150994944), clock 24, endpoint 3767186 + 4782969 z. -/
def route59 : Chain :=
  ⟨⟨118927378, 150994944⟩, 24, [], 24⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118927378 150994944 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 26385 (mod 32768): B = 121586194 (mod 150994944), clock 24, endpoint 3851408 + 4782969 z. -/
def route60 : Chain :=
  ⟨⟨121586194, 150994944⟩, 24, [], 24⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121586194 150994944 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 26431 (mod 32768): B = 121798162 (mod 150994944), clock 24, endpoint 3858122 + 4782969 z. -/
def route61 : Chain :=
  ⟨⟨121798162, 150994944⟩, 24, [], 24⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121798162 150994944 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 26548 (mod 32768): B = 122337298 (mod 150994944), clock 24, endpoint 11625599 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨122337298, 150994944⟩, 24, [], 24⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122337298 150994944 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 27279 (mod 32768): B = 125705746 (mod 150994944), clock 24, endpoint 11945699 + 14348907 z. -/
def route63 : Chain :=
  ⟨⟨125705746, 150994944⟩, 24, [], 24⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125705746 150994944 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 27452 (mod 32768): B = 126502930 (mod 150994944), clock 24, endpoint 12021455 + 14348907 z. -/
def route64 : Chain :=
  ⟨⟨126502930, 150994944⟩, 24, [], 24⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126502930 150994944 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 27927 (mod 32768): B = 128691730 (mod 150994944), clock 24, endpoint 110065088 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨128691730, 150994944⟩, 24, [], 24⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128691730 150994944 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 28043 (mod 32768): B = 129226258 (mod 150994944), clock 24, endpoint 12280250 + 14348907 z. -/
def route66 : Chain :=
  ⟨⟨129226258, 150994944⟩, 24, [], 24⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129226258 150994944 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 28497 (mod 32768): B = 131318290 (mod 150994944), clock 24, endpoint 4159685 + 4782969 z. -/
def route67 : Chain :=
  ⟨⟨131318290, 150994944⟩, 24, [], 24⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131318290 150994944 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 29521 (mod 32768): B = 136036882 (mod 150994944), clock 24, endpoint 12927458 + 14348907 z. -/
def route68 : Chain :=
  ⟨⟨136036882, 150994944⟩, 24, [], 24⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136036882 150994944 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 29585 (mod 32768): B = 136331794 (mod 150994944), clock 24, endpoint 12955484 + 14348907 z. -/
def route69 : Chain :=
  ⟨⟨136331794, 150994944⟩, 24, [], 24⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136331794 150994944 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 29828 (mod 32768): B = 137451538 (mod 150994944), clock 24, endpoint 13061891 + 14348907 z. -/
def route70 : Chain :=
  ⟨⟨137451538, 150994944⟩, 24, [], 24⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137451538 150994944 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 29867 (mod 32768): B = 137631250 (mod 150994944), clock 24, endpoint 39236906 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨137631250, 150994944⟩, 24, [], 24⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137631250 150994944 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 30109 (mod 32768): B = 138746386 (mod 150994944), clock 24, endpoint 13184939 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨138746386, 150994944⟩, 24, [], 24⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138746386 150994944 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 30167 (mod 32768): B = 139013650 (mod 150994944), clock 24, endpoint 13210337 + 14348907 z. -/
def route73 : Chain :=
  ⟨⟨139013650, 150994944⟩, 24, [], 24⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139013650 150994944 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 30503 (mod 32768): B = 140561938 (mod 150994944), clock 24, endpoint 13357469 + 14348907 z. -/
def route74 : Chain :=
  ⟨⟨140561938, 150994944⟩, 24, [], 24⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140561938 150994944 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 30599 (mod 32768): B = 141004306 (mod 150994944), clock 24, endpoint 40198520 + 43046721 z. -/
def route75 : Chain :=
  ⟨⟨141004306, 150994944⟩, 24, [], 24⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141004306 150994944 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 30687 (mod 32768): B = 141409810 (mod 150994944), clock 24, endpoint 40314125 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨141409810, 150994944⟩, 24, [], 24⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141409810 150994944 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 30916 (mod 32768): B = 142465042 (mod 150994944), clock 24, endpoint 40614959 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨142465042, 150994944⟩, 24, [], 24⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142465042 150994944 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 31807 (mod 32768): B = 146570770 (mod 150994944), clock 24, endpoint 13928483 + 14348907 z. -/
def route78 : Chain :=
  ⟨⟨146570770, 150994944⟩, 24, [], 24⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146570770 150994944 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 32375 (mod 32768): B = 149188114 (mod 150994944), clock 24, endpoint 14177207 + 14348907 z. -/
def route79 : Chain :=
  ⟨⟨149188114, 150994944⟩, 24, [], 24⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149188114 150994944 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 32625 (mod 32768): B = 150340114 (mod 150994944), clock 24, endpoint 14286680 + 14348907 z. -/
def route80 : Chain :=
  ⟨⟨150340114, 150994944⟩, 24, [], 24⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150340114 150994944 :=
  path (face J) hinv route80 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow3Depth15
