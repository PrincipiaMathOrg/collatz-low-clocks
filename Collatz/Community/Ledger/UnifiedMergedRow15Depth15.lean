import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15) depth 15: 139 merged classes

Row (2,15) is `B = 6582034 + 18874368 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately
(UnifiedMergedRow15Depth11..14 and earlier); these are the minimal
equal-clock merged classes at depth 15 that are not subclasses of
mali's largest paid row-15 class `n = 2 (mod 4)` (18 further
depth-15 minimal classes excluded as largest subclasses):
n = 373, 1624, 2844, 3105, 3133, 3461, 3713, 4039, 4108, 4384, 4481, 4528, 4572, 4660, 4813, 4828, 4873, 5821, 5904, 5932, 6173, 6221, 6512, 6600, 6776, 7016, 7228, 7280, 7349, 7605, 7660, 7901, 7916, 8023, 8993, 9000, 9768, 9948, 10236, 10548, 10901, 11005, 11212, 11417, 11444, 11480, 11493, 11792, 11797, 11804, 12093, 12108, 12336, 12355, 12688, 12724, 12725, 12732, 13036, 13448, 13525, 13968, 14085, 14744, 14824, 14880, 14885, 14892, 15037, 15107, 15168, 15512, 16425, 17125, 17229, 17323, 17436, 17573, 17824, 18080, 18180, 18264, 18489, 18501, 18952, 19032, 19068, 19153, 19189, 19324, 19424, 19841, 20524, 20757, 21016, 21056, 21636, 21704, 21989, 22640, 22880, 22944, 23045, 23116, 23211, 23233, 23845, 23949, 24156, 24188, 24440, 24733, 25128, 25445, 25844, 26389, 26789, 26921, 26928, 26933, 27088, 27244, 28021, 28208, 28277, 28676, 29181, 29416, 29620, 29725, 29920, 30021, 30104, 30341, 30696, 30864, 30964, 31917, 32208 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 36, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 139/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow15Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 373 (mod 32768): B = 7046721298 (mod 618475290624), clock 36, endpoint 13242458 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨7046721298, 618475290624⟩, 36, [], 36⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7046721298 618475290624 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1624 (mod 32768): B = 30658555666 (mod 618475290624), clock 36, endpoint 19204895 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨30658555666, 618475290624⟩, 36, [], 36⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30658555666 618475290624 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2844 (mod 32768): B = 53685284626 (mod 618475290624), clock 36, endpoint 302662073 + 3486784401 z. -/
def route2 : Chain :=
  ⟨⟨53685284626, 618475290624⟩, 36, [], 36⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53685284626 618475290624 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 3105 (mod 32768): B = 58611494674 (mod 618475290624), clock 36, endpoint 110144873 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨58611494674, 618475290624⟩, 36, [], 36⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58611494674 618475290624 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 3133 (mod 32768): B = 59139976978 (mod 618475290624), clock 36, endpoint 333414047 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨59139976978, 618475290624⟩, 36, [], 36⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59139976978 618475290624 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3461 (mod 32768): B = 65330769682 (mod 618475290624), clock 36, endpoint 122771981 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨65330769682, 618475290624⟩, 36, [], 36⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65330769682 618475290624 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3713 (mod 32768): B = 70087110418 (mod 618475290624), clock 36, endpoint 43903424 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨70087110418, 618475290624⟩, 36, [], 36⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70087110418 618475290624 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 4039 (mod 32768): B = 76240154386 (mod 618475290624), clock 36, endpoint 143273297 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨76240154386, 618475290624⟩, 36, [], 36⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76240154386 618475290624 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 4108 (mod 32768): B = 77542485778 (mod 618475290624), clock 36, endpoint 437162057 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨77542485778, 618475290624⟩, 36, [], 36⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77542485778 618475290624 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4384 (mod 32768): B = 82751811346 (mod 618475290624), clock 36, endpoint 466530725 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨82751811346, 618475290624⟩, 36, [], 36⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82751811346 618475290624 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4481 (mod 32768): B = 84582625042 (mod 618475290624), clock 36, endpoint 158950775 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨84582625042, 618475290624⟩, 36, [], 36⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84582625042 618475290624 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4528 (mod 32768): B = 85469720338 (mod 618475290624), clock 36, endpoint 1445560526 + 10460353203 z. -/
def route11 : Chain :=
  ⟨⟨85469720338, 618475290624⟩, 36, [], 36⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85469720338 618475290624 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4572 (mod 32768): B = 86300192530 (mod 618475290624), clock 36, endpoint 162178490 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨86300192530, 618475290624⟩, 36, [], 36⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86300192530 618475290624 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4660 (mod 32768): B = 87961136914 (mod 618475290624), clock 36, endpoint 165299798 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨87961136914, 618475290624⟩, 36, [], 36⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87961136914 618475290624 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4813 (mod 32768): B = 90848915218 (mod 618475290624), clock 36, endpoint 1536539546 + 10460353203 z. -/
def route14 : Chain :=
  ⟨⟨90848915218, 618475290624⟩, 36, [], 36⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90848915218 618475290624 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4828 (mod 32768): B = 91132030738 (mod 618475290624), clock 36, endpoint 513775973 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨91132030738, 618475290624⟩, 36, [], 36⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91132030738 618475290624 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4873 (mod 32768): B = 91981377298 (mod 618475290624), clock 36, endpoint 518564342 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨91981377298, 618475290624⟩, 36, [], 36⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91981377298 618475290624 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5821 (mod 32768): B = 109874278162 (mod 618475290624), clock 36, endpoint 619439330 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨109874278162, 618475290624⟩, 36, [], 36⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109874278162 618475290624 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5904 (mod 32768): B = 111440850706 (mod 618475290624), clock 36, endpoint 209423738 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨111440850706, 618475290624⟩, 36, [], 36⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111440850706 618475290624 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5932 (mod 32768): B = 111969333010 (mod 618475290624), clock 36, endpoint 631250642 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨111969333010, 618475290624⟩, 36, [], 36⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111969333010 618475290624 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 6173 (mod 32768): B = 116518055698 (mod 618475290624), clock 36, endpoint 1970685065 + 10460353203 z. -/
def route20 : Chain :=
  ⟨⟨116518055698, 618475290624⟩, 36, [], 36⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116518055698 618475290624 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 6221 (mod 32768): B = 117424025362 (mod 618475290624), clock 36, endpoint 662002616 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨117424025362, 618475290624⟩, 36, [], 36⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117424025362 618475290624 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 6512 (mod 32768): B = 122916466450 (mod 618475290624), clock 36, endpoint 76996379 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨122916466450, 618475290624⟩, 36, [], 36⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122916466450 618475290624 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6600 (mod 32768): B = 124577410834 (mod 618475290624), clock 36, endpoint 78036815 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨124577410834, 618475290624⟩, 36, [], 36⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124577410834 618475290624 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6776 (mod 32768): B = 127899299602 (mod 618475290624), clock 36, endpoint 80117687 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨127899299602, 618475290624⟩, 36, [], 36⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127899299602 618475290624 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7016 (mod 32768): B = 132429147922 (mod 618475290624), clock 36, endpoint 2239791446 + 10460353203 z. -/
def route25 : Chain :=
  ⟨⟨132429147922, 618475290624⟩, 36, [], 36⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132429147922 618475290624 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 7228 (mod 32768): B = 136430513938 (mod 618475290624), clock 36, endpoint 6922401203 + 31381059609 z. -/
def route26 : Chain :=
  ⟨⟨136430513938, 618475290624⟩, 36, [], 36⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136430513938 618475290624 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 7280 (mod 32768): B = 137411981074 (mod 618475290624), clock 36, endpoint 258229640 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨137411981074, 618475290624⟩, 36, [], 36⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137411981074 618475290624 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7349 (mod 32768): B = 138714312466 (mod 618475290624), clock 36, endpoint 260677028 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨138714312466, 618475290624⟩, 36, [], 36⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138714312466 618475290624 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7605 (mod 32768): B = 143546150674 (mod 618475290624), clock 36, endpoint 809271587 + 3486784401 z. -/
def route29 : Chain :=
  ⟨⟨143546150674, 618475290624⟩, 36, [], 36⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143546150674 618475290624 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7660 (mod 32768): B = 144584240914 (mod 618475290624), clock 36, endpoint 271708013 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨144584240914, 618475290624⟩, 36, [], 36⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144584240914 618475290624 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7901 (mod 32768): B = 149132963602 (mod 618475290624), clock 36, endpoint 2522305253 + 10460353203 z. -/
def route31 : Chain :=
  ⟨⟨149132963602, 618475290624⟩, 36, [], 36⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149132963602 618475290624 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7916 (mod 32768): B = 149416079122 (mod 618475290624), clock 36, endpoint 842364542 + 3486784401 z. -/
def route32 : Chain :=
  ⟨⟨149416079122, 618475290624⟩, 36, [], 36⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149416079122 618475290624 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8023 (mod 32768): B = 151435636498 (mod 618475290624), clock 36, endpoint 94861136 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨151435636498, 618475290624⟩, 36, [], 36⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151435636498 618475290624 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8993 (mod 32768): B = 169743773458 (mod 618475290624), clock 36, endpoint 318988730 + 1162261467 z. -/
def route34 : Chain :=
  ⟨⟨169743773458, 618475290624⟩, 36, [], 36⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169743773458 618475290624 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 9000 (mod 32768): B = 169875894034 (mod 618475290624), clock 36, endpoint 106412339 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨169875894034, 618475290624⟩, 36, [], 36⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169875894034 618475290624 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 9768 (mod 32768): B = 184371408658 (mod 618475290624), clock 36, endpoint 346477520 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨184371408658, 618475290624⟩, 36, [], 36⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184371408658 618475290624 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 9948 (mod 32768): B = 187768794898 (mod 618475290624), clock 36, endpoint 352862012 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨187768794898, 618475290624⟩, 36, [], 36⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187768794898 618475290624 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 10236 (mod 32768): B = 193204612882 (mod 618475290624), clock 36, endpoint 363077201 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨193204612882, 618475290624⟩, 36, [], 36⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193204612882 618475290624 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 10548 (mod 32768): B = 199093415698 (mod 618475290624), clock 36, endpoint 374143655 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨199093415698, 618475290624⟩, 36, [], 36⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199093415698 618475290624 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 10901 (mod 32768): B = 205756067602 (mod 618475290624), clock 36, endpoint 1159993064 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨205756067602, 618475290624⟩, 36, [], 36⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205756067602 618475290624 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 11005 (mod 32768): B = 207719001874 (mod 618475290624), clock 36, endpoint 10539535664 + 31381059609 z. -/
def route41 : Chain :=
  ⟨⟨207719001874, 618475290624⟩, 36, [], 36⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207719001874 618475290624 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 11212 (mod 32768): B = 211625996050 (mod 618475290624), clock 36, endpoint 1193086019 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨211625996050, 618475290624⟩, 36, [], 36⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 211625996050 618475290624 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 11417 (mod 32768): B = 215495241490 (mod 618475290624), clock 36, endpoint 1214899703 + 3486784401 z. -/
def route43 : Chain :=
  ⟨⟨215495241490, 618475290624⟩, 36, [], 36⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 215495241490 618475290624 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 11444 (mod 32768): B = 216004849426 (mod 618475290624), clock 36, endpoint 135308081 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨216004849426, 618475290624⟩, 36, [], 36⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216004849426 618475290624 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 11480 (mod 32768): B = 216684326674 (mod 618475290624), clock 36, endpoint 407201141 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨216684326674, 618475290624⟩, 36, [], 36⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216684326674 618475290624 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 11493 (mod 32768): B = 216929693458 (mod 618475290624), clock 36, endpoint 1222986728 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨216929693458, 618475290624⟩, 36, [], 36⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216929693458 618475290624 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 11792 (mod 32768): B = 222573129490 (mod 618475290624), clock 36, endpoint 418267595 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨222573129490, 618475290624⟩, 36, [], 36⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222573129490 618475290624 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 11797 (mod 32768): B = 222667501330 (mod 618475290624), clock 36, endpoint 1255334825 + 3486784401 z. -/
def route48 : Chain :=
  ⟨⟨222667501330, 618475290624⟩, 36, [], 36⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222667501330 618475290624 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 11804 (mod 32768): B = 222799621906 (mod 618475290624), clock 36, endpoint 1256079683 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨222799621906, 618475290624⟩, 36, [], 36⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222799621906 618475290624 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 12093 (mod 32768): B = 228254314258 (mod 618475290624), clock 36, endpoint 1286831657 + 3486784401 z. -/
def route50 : Chain :=
  ⟨⟨228254314258, 618475290624⟩, 36, [], 36⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228254314258 618475290624 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 12108 (mod 32768): B = 228537429778 (mod 618475290624), clock 36, endpoint 1288427780 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨228537429778, 618475290624⟩, 36, [], 36⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228537429778 618475290624 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 12336 (mod 32768): B = 232840785682 (mod 618475290624), clock 36, endpoint 1312688855 + 3486784401 z. -/
def route52 : Chain :=
  ⟨⟨232840785682, 618475290624⟩, 36, [], 36⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 232840785682 618475290624 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 12355 (mod 32768): B = 233199398674 (mod 618475290624), clock 36, endpoint 146078957 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨233199398674, 618475290624⟩, 36, [], 36⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233199398674 618475290624 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 12688 (mod 32768): B = 239484563218 (mod 618475290624), clock 36, endpoint 150016061 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨239484563218, 618475290624⟩, 36, [], 36⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239484563218 618475290624 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 12724 (mod 32768): B = 240164040466 (mod 618475290624), clock 36, endpoint 451325081 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨240164040466, 618475290624⟩, 36, [], 36⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240164040466 618475290624 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 12725 (mod 32768): B = 240182914834 (mod 618475290624), clock 36, endpoint 451360550 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨240182914834, 618475290624⟩, 36, [], 36⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240182914834 618475290624 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 12732 (mod 32768): B = 240315035410 (mod 618475290624), clock 36, endpoint 150536279 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨240315035410, 618475290624⟩, 36, [], 36⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240315035410 618475290624 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 13036 (mod 32768): B = 246052843282 (mod 618475290624), clock 36, endpoint 462391535 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨246052843282, 618475290624⟩, 36, [], 36⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246052843282 618475290624 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 13448 (mod 32768): B = 253829082898 (mod 618475290624), clock 36, endpoint 12879133103 + 31381059609 z. -/
def route59 : Chain :=
  ⟨⟨253829082898, 618475290624⟩, 36, [], 36⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253829082898 618475290624 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 13525 (mod 32768): B = 255282409234 (mod 618475290624), clock 36, endpoint 479736074 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨255282409234, 618475290624⟩, 36, [], 36⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255282409234 618475290624 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 13968 (mod 32768): B = 263643754258 (mod 618475290624), clock 36, endpoint 495449021 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨263643754258, 618475290624⟩, 36, [], 36⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263643754258 618475290624 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 14085 (mod 32768): B = 265852055314 (mod 618475290624), clock 36, endpoint 1498796822 + 3486784401 z. -/
def route62 : Chain :=
  ⟨⟨265852055314, 618475290624⟩, 36, [], 36⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265852055314 618475290624 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 14744 (mod 32768): B = 278290263826 (mod 618475290624), clock 36, endpoint 522973280 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨278290263826, 618475290624⟩, 36, [], 36⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278290263826 618475290624 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 14824 (mod 32768): B = 279800213266 (mod 618475290624), clock 36, endpoint 1577432495 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨279800213266, 618475290624⟩, 36, [], 36⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279800213266 618475290624 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 14880 (mod 32768): B = 280857177874 (mod 618475290624), clock 36, endpoint 527797118 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨280857177874, 618475290624⟩, 36, [], 36⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280857177874 618475290624 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 14885 (mod 32768): B = 280951549714 (mod 618475290624), clock 36, endpoint 1583923394 + 3486784401 z. -/
def route66 : Chain :=
  ⟨⟨280951549714, 618475290624⟩, 36, [], 36⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280951549714 618475290624 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 14892 (mod 32768): B = 281083670290 (mod 618475290624), clock 36, endpoint 1584668252 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨281083670290, 618475290624⟩, 36, [], 36⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281083670290 618475290624 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 15037 (mod 32768): B = 283820453650 (mod 618475290624), clock 36, endpoint 4800292328 + 10460353203 z. -/
def route68 : Chain :=
  ⟨⟨283820453650, 618475290624⟩, 36, [], 36⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283820453650 618475290624 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 15107 (mod 32768): B = 285141659410 (mod 618475290624), clock 36, endpoint 178616225 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨285141659410, 618475290624⟩, 36, [], 36⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285141659410 618475290624 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 15168 (mod 32768): B = 286292995858 (mod 618475290624), clock 36, endpoint 538012307 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨286292995858, 618475290624⟩, 36, [], 36⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286292995858 618475290624 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 15512 (mod 32768): B = 292785778450 (mod 618475290624), clock 36, endpoint 1650641348 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨292785778450, 618475290624⟩, 36, [], 36⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292785778450 618475290624 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 16425 (mod 32768): B = 310018076434 (mod 618475290624), clock 36, endpoint 1747792046 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨310018076434, 618475290624⟩, 36, [], 36⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310018076434 618475290624 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 17125 (mod 32768): B = 323230134034 (mod 618475290624), clock 36, endpoint 5466833390 + 10460353203 z. -/
def route73 : Chain :=
  ⟨⟨323230134034, 618475290624⟩, 36, [], 36⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323230134034 618475290624 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 17229 (mod 32768): B = 325193068306 (mod 618475290624), clock 36, endpoint 5500032752 + 10460353203 z. -/
def route74 : Chain :=
  ⟨⟨325193068306, 618475290624⟩, 36, [], 36⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325193068306 618475290624 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 17323 (mod 32768): B = 326967258898 (mod 618475290624), clock 36, endpoint 614448875 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨326967258898, 618475290624⟩, 36, [], 36⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 326967258898 618475290624 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 17436 (mod 32768): B = 329100062482 (mod 618475290624), clock 36, endpoint 5566112255 + 10460353203 z. -/
def route76 : Chain :=
  ⟨⟨329100062482, 618475290624⟩, 36, [], 36⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329100062482 618475290624 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 17573 (mod 32768): B = 331685850898 (mod 618475290624), clock 36, endpoint 1869948677 + 3486784401 z. -/
def route77 : Chain :=
  ⟨⟨331685850898, 618475290624⟩, 36, [], 36⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331685850898 618475290624 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 17824 (mod 32768): B = 336423317266 (mod 618475290624), clock 36, endpoint 1896657140 + 3486784401 z. -/
def route78 : Chain :=
  ⟨⟨336423317266, 618475290624⟩, 36, [], 36⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 336423317266 618475290624 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 18080 (mod 32768): B = 341255155474 (mod 618475290624), clock 36, endpoint 5771692928 + 10460353203 z. -/
def route79 : Chain :=
  ⟨⟨341255155474, 618475290624⟩, 36, [], 36⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341255155474 618475290624 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 18180 (mod 32768): B = 343142592274 (mod 618475290624), clock 36, endpoint 1934538464 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨343142592274, 618475290624⟩, 36, [], 36⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343142592274 618475290624 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 18264 (mod 32768): B = 344728039186 (mod 618475290624), clock 36, endpoint 215941862 + 387420489 z. -/
def route81 : Chain :=
  ⟨⟨344728039186, 618475290624⟩, 36, [], 36⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 344728039186 618475290624 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 18489 (mod 32768): B = 348974771986 (mod 618475290624), clock 36, endpoint 1967418602 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨348974771986, 618475290624⟩, 36, [], 36⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348974771986 618475290624 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 18501 (mod 32768): B = 349201264402 (mod 618475290624), clock 36, endpoint 656231834 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨349201264402, 618475290624⟩, 36, [], 36⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349201264402 618475290624 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 18952 (mod 32768): B = 357713604370 (mod 618475290624), clock 36, endpoint 224076179 + 387420489 z. -/
def route84 : Chain :=
  ⟨⟨357713604370, 618475290624⟩, 36, [], 36⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357713604370 618475290624 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 19032 (mod 32768): B = 359223553810 (mod 618475290624), clock 36, endpoint 675066089 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨359223553810, 618475290624⟩, 36, [], 36⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359223553810 618475290624 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 19068 (mod 32768): B = 359903031058 (mod 618475290624), clock 36, endpoint 2029028960 + 3486784401 z. -/
def route86 : Chain :=
  ⟨⟨359903031058, 618475290624⟩, 36, [], 36⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 359903031058 618475290624 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 19153 (mod 32768): B = 361507352338 (mod 618475290624), clock 36, endpoint 226452629 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨361507352338, 618475290624⟩, 36, [], 36⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361507352338 618475290624 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 19189 (mod 32768): B = 362186829586 (mod 618475290624), clock 36, endpoint 680634785 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨362186829586, 618475290624⟩, 36, [], 36⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 362186829586 618475290624 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 19324 (mod 32768): B = 364734869266 (mod 618475290624), clock 36, endpoint 6168808388 + 10460353203 z. -/
def route89 : Chain :=
  ⟨⟨364734869266, 618475290624⟩, 36, [], 36⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364734869266 618475290624 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 19424 (mod 32768): B = 366622306066 (mod 618475290624), clock 36, endpoint 2066910284 + 3486784401 z. -/
def route90 : Chain :=
  ⟨⟨366622306066, 618475290624⟩, 36, [], 36⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 366622306066 618475290624 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 19841 (mod 32768): B = 374492917522 (mod 618475290624), clock 36, endpoint 234586946 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨374492917522, 618475290624⟩, 36, [], 36⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374492917522 618475290624 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 20524 (mod 32768): B = 387384110866 (mod 618475290624), clock 36, endpoint 6551877962 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨387384110866, 618475290624⟩, 36, [], 36⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387384110866 618475290624 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 20757 (mod 32768): B = 391781838610 (mod 618475290624), clock 36, endpoint 2208752435 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨391781838610, 618475290624⟩, 36, [], 36⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 391781838610 618475290624 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 21016 (mod 32768): B = 396670299922 (mod 618475290624), clock 36, endpoint 248479130 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨396670299922, 618475290624⟩, 36, [], 36⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396670299922 618475290624 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 21056 (mod 32768): B = 397425274642 (mod 618475290624), clock 36, endpoint 746856164 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨397425274642, 618475290624⟩, 36, [], 36⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397425274642 618475290624 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 21636 (mod 32768): B = 408372408082 (mod 618475290624), clock 36, endpoint 2302285256 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨408372408082, 618475290624⟩, 36, [], 36⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408372408082 618475290624 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 21704 (mod 32768): B = 409655865106 (mod 618475290624), clock 36, endpoint 256613447 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨409655865106, 618475290624⟩, 36, [], 36⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409655865106 618475290624 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 21989 (mod 32768): B = 415035059986 (mod 618475290624), clock 36, endpoint 779949119 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨415035059986, 618475290624⟩, 36, [], 36⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415035059986 618475290624 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 22640 (mod 32768): B = 427322273554 (mod 618475290624), clock 36, endpoint 267679901 + 387420489 z. -/
def route99 : Chain :=
  ⟨⟨427322273554, 618475290624⟩, 36, [], 36⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427322273554 618475290624 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 22880 (mod 32768): B = 431852121874 (mod 618475290624), clock 36, endpoint 2434657076 + 3486784401 z. -/
def route100 : Chain :=
  ⟨⟨431852121874, 618475290624⟩, 36, [], 36⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431852121874 618475290624 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 22944 (mod 32768): B = 433060081426 (mod 618475290624), clock 36, endpoint 813822401 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨433060081426, 618475290624⟩, 36, [], 36⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433060081426 618475290624 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 23045 (mod 32768): B = 434966392594 (mod 618475290624), clock 36, endpoint 2452214432 + 3486784401 z. -/
def route102 : Chain :=
  ⟨⟨434966392594, 618475290624⟩, 36, [], 36⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434966392594 618475290624 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 23116 (mod 32768): B = 436306472722 (mod 618475290624), clock 36, endpoint 7379308244 + 10460353203 z. -/
def route103 : Chain :=
  ⟨⟨436306472722, 618475290624⟩, 36, [], 36⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436306472722 618475290624 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 23211 (mod 32768): B = 438099537682 (mod 618475290624), clock 36, endpoint 823292732 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨438099537682, 618475290624⟩, 36, [], 36⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438099537682 618475290624 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 23233 (mod 32768): B = 438514773778 (mod 618475290624), clock 36, endpoint 824073059 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨438514773778, 618475290624⟩, 36, [], 36⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438514773778 618475290624 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 23845 (mod 32768): B = 450065886994 (mod 618475290624), clock 36, endpoint 2537341004 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨450065886994, 618475290624⟩, 36, [], 36⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450065886994 618475290624 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 23949 (mod 32768): B = 452028821266 (mod 618475290624), clock 36, endpoint 2548407458 + 3486784401 z. -/
def route107 : Chain :=
  ⟨⟨452028821266, 618475290624⟩, 36, [], 36⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452028821266 618475290624 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 24156 (mod 32768): B = 455935815442 (mod 618475290624), clock 36, endpoint 2570433959 + 3486784401 z. -/
def route108 : Chain :=
  ⟨⟨455935815442, 618475290624⟩, 36, [], 36⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 455935815442 618475290624 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 24188 (mod 32768): B = 456539795218 (mod 618475290624), clock 36, endpoint 857946341 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨456539795218, 618475290624⟩, 36, [], 36⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456539795218 618475290624 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 24440 (mod 32768): B = 461296135954 (mod 618475290624), clock 36, endpoint 288961544 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨461296135954, 618475290624⟩, 36, [], 36⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461296135954 618475290624 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 24733 (mod 32768): B = 466826325778 (mod 618475290624), clock 36, endpoint 7895494496 + 10460353203 z. -/
def route111 : Chain :=
  ⟨⟨466826325778, 618475290624⟩, 36, [], 36⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466826325778 618475290624 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 25128 (mod 32768): B = 474281701138 (mod 618475290624), clock 36, endpoint 297095861 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨474281701138, 618475290624⟩, 36, [], 36⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474281701138 618475290624 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 25445 (mod 32768): B = 480264875794 (mod 618475290624), clock 36, endpoint 24368347334 + 31381059609 z. -/
def route113 : Chain :=
  ⟨⟨480264875794, 618475290624⟩, 36, [], 36⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480264875794 618475290624 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 25844 (mod 32768): B = 487795748626 (mod 618475290624), clock 36, endpoint 2750051027 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨487795748626, 618475290624⟩, 36, [], 36⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487795748626 618475290624 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 26389 (mod 32768): B = 498082279186 (mod 618475290624), clock 36, endpoint 8424130511 + 10460353203 z. -/
def route115 : Chain :=
  ⟨⟨498082279186, 618475290624⟩, 36, [], 36⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498082279186 618475290624 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 26789 (mod 32768): B = 505632026386 (mod 618475290624), clock 36, endpoint 8551820369 + 10460353203 z. -/
def route116 : Chain :=
  ⟨⟨505632026386, 618475290624⟩, 36, [], 36⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 505632026386 618475290624 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 26921 (mod 32768): B = 508123442962 (mod 618475290624), clock 36, endpoint 954884225 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨508123442962, 618475290624⟩, 36, [], 36⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508123442962 618475290624 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 26928 (mod 32768): B = 508255563538 (mod 618475290624), clock 36, endpoint 318377504 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨508255563538, 618475290624⟩, 36, [], 36⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508255563538 618475290624 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 26933 (mod 32768): B = 508349935378 (mod 618475290624), clock 36, endpoint 2865929573 + 3486784401 z. -/
def route119 : Chain :=
  ⟨⟨508349935378, 618475290624⟩, 36, [], 36⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508349935378 618475290624 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 27088 (mod 32768): B = 511275462418 (mod 618475290624), clock 36, endpoint 2882422847 + 3486784401 z. -/
def route120 : Chain :=
  ⟨⟨511275462418, 618475290624⟩, 36, [], 36⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 511275462418 618475290624 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 27244 (mod 32768): B = 514219863826 (mod 618475290624), clock 36, endpoint 2899022528 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨514219863826, 618475290624⟩, 36, [], 36⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514219863826 618475290624 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 28021 (mod 32768): B = 528885247762 (mod 618475290624), clock 36, endpoint 2981701712 + 3486784401 z. -/
def route122 : Chain :=
  ⟨⟨528885247762, 618475290624⟩, 36, [], 36⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528885247762 618475290624 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 28208 (mod 32768): B = 532414754578 (mod 618475290624), clock 36, endpoint 1000533350 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨532414754578, 618475290624⟩, 36, [], 36⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 532414754578 618475290624 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 28277 (mod 32768): B = 533717085970 (mod 618475290624), clock 36, endpoint 9026826644 + 10460353203 z. -/
def route124 : Chain :=
  ⟨⟨533717085970, 618475290624⟩, 36, [], 36⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 533717085970 618475290624 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 28676 (mod 32768): B = 541247958802 (mod 618475290624), clock 36, endpoint 1017133031 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨541247958802, 618475290624⟩, 36, [], 36⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541247958802 618475290624 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 29181 (mod 32768): B = 550779514642 (mod 618475290624), clock 36, endpoint 9315405722 + 10460353203 z. -/
def route126 : Chain :=
  ⟨⟨550779514642, 618475290624⟩, 36, [], 36⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550779514642 618475290624 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 29416 (mod 32768): B = 555214991122 (mod 618475290624), clock 36, endpoint 347793464 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨555214991122, 618475290624⟩, 36, [], 36⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555214991122 618475290624 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 29620 (mod 32768): B = 559065362194 (mod 618475290624), clock 36, endpoint 3151848449 + 3486784401 z. -/
def route128 : Chain :=
  ⟨⟨559065362194, 618475290624⟩, 36, [], 36⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 559065362194 618475290624 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 29725 (mod 32768): B = 561047170834 (mod 618475290624), clock 36, endpoint 3163021310 + 3486784401 z. -/
def route129 : Chain :=
  ⟨⟨561047170834, 618475290624⟩, 36, [], 36⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561047170834 618475290624 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 29920 (mod 32768): B = 564727672594 (mod 618475290624), clock 36, endpoint 1061256971 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨564727672594, 618475290624⟩, 36, [], 36⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 564727672594 618475290624 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 30021 (mod 32768): B = 566633983762 (mod 618475290624), clock 36, endpoint 3194518142 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨566633983762, 618475290624⟩, 36, [], 36⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566633983762 618475290624 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 30104 (mod 32768): B = 568200556306 (mod 618475290624), clock 36, endpoint 355927781 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨568200556306, 618475290624⟩, 36, [], 36⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568200556306 618475290624 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 30341 (mod 32768): B = 572673781522 (mod 618475290624), clock 36, endpoint 1076189591 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨572673781522, 618475290624⟩, 36, [], 36⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 572673781522 618475290624 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 30696 (mod 32768): B = 579374182162 (mod 618475290624), clock 36, endpoint 1088781230 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨579374182162, 618475290624⟩, 36, [], 36⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579374182162 618475290624 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 30864 (mod 32768): B = 582545075986 (mod 618475290624), clock 36, endpoint 3284220269 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨582545075986, 618475290624⟩, 36, [], 36⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582545075986 618475290624 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 30964 (mod 32768): B = 584432512786 (mod 618475290624), clock 36, endpoint 1098287030 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨584432512786, 618475290624⟩, 36, [], 36⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584432512786 618475290624 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 31917 (mod 32768): B = 602419785490 (mod 618475290624), clock 36, endpoint 3396268118 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨602419785490, 618475290624⟩, 36, [], 36⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602419785490 618475290624 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 32208 (mod 32768): B = 607912226578 (mod 618475290624), clock 36, endpoint 1142410970 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨607912226578, 618475290624⟩, 36, [], 36⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607912226578 618475290624 :=
  path (face J) hinv route138 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow15Depth15
