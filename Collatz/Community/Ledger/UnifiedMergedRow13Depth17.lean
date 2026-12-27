import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,13) depth 17: 161 merged classes

Row (2,13) is `B = 4222738 + 4718592 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow13Depth17 n-f96a962730 and earlier batches); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 235, 286, 334, 515, 907, 1531, 1614, 2331, 3634, 3971, 4489, 5323, 7000, 9115, 9206, 9795, 9858, 9974, 10507, 12235, 12342, 12699, 13259, 13831, 17174, 17410, 17438, 18742, 19266, 19971, 21050, 21387, 22294, 22539, 23123, 23619, 23787, 26443, 27371, 28507, 28811, 30027, 30770, 32491, 32515, 32523, 32870, 33314, 33739, 33842, 33850, 33986, 34590, 36569, 37186, 39478, 40059, 40967, 41163, 42550, 43603, 44039, 44602, 47355, 49398, 51339, 51779, 52131, 53070, 54267, 54315, 54466, 54494, 54722, 55291, 56731, 56795, 56866, 57867, 58281, 58440, 58554, 58891, 59451, 62774, 63691, 64131, 64182, 64905, 65338, 65736, 66582, 66818, 68139, 68475, 68642, 69302, 69648, 69918, 70466, 72059, 72642, 72770, 73769, 74059, 75683, 75771, 76534, 76547, 78219, 78347, 79170, 79438, 79606, 81096, 83195, 83591, 84302, 84562, 84971, 85326, 86466, 88634, 89122, 89378, 90571, 92026, 92530, 92674, 93059, 94070, 94514, 94685, 95006, 95282, 95407, 96299, 99843, 100075, 100498, 100526, 103246, 103990, 105451, 105479, 105723, 110695, 111771, 116091, 116226, 116674, 116920, 117378, 117763, 119158, 124043, 124126, 126262, 128002, 129099, 130955 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 36, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 161/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from
mali's largest paid row-13 class `n = 23 (mod 32)` (further
depth-17 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow13Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 235 (mod 131072): B = 1113091858 (mod 618475290624), clock 36, endpoint 2091764 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨1113091858, 618475290624⟩, 36, [], 36⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1113091858 618475290624 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 286 (mod 131072): B = 1353740050 (mod 618475290624), clock 36, endpoint 848000 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨1353740050, 618475290624⟩, 36, [], 36⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1353740050 618475290624 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 334 (mod 131072): B = 1580232466 (mod 618475290624), clock 36, endpoint 329960 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨1580232466, 618475290624⟩, 36, [], 36⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580232466 618475290624 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 515 (mod 131072): B = 2434297618 (mod 618475290624), clock 36, endpoint 13723865 + 3486784401 z. -/
def route3 : Chain :=
  ⟨⟨2434297618, 618475290624⟩, 36, [], 36⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2434297618 618475290624 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 907 (mod 131072): B = 4283985682 (mod 618475290624), clock 36, endpoint 24151871 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨4283985682, 618475290624⟩, 36, [], 36⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4283985682 618475290624 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1531 (mod 131072): B = 7228387090 (mod 618475290624), clock 36, endpoint 40751552 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨7228387090, 618475290624⟩, 36, [], 36⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7228387090 618475290624 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1614 (mod 131072): B = 7620030226 (mod 618475290624), clock 36, endpoint 1591094 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨7620030226, 618475290624⟩, 36, [], 36⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7620030226 618475290624 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2331 (mod 131072): B = 11003260690 (mod 618475290624), clock 36, endpoint 62033195 + 3486784401 z. -/
def route7 : Chain :=
  ⟨⟨11003260690, 618475290624⟩, 36, [], 36⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11003260690 618475290624 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3634 (mod 131072): B = 17151586066 (mod 618475290624), clock 36, endpoint 32231891 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨17151586066, 618475290624⟩, 36, [], 36⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17151586066 618475290624 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3971 (mod 131072): B = 18741751570 (mod 618475290624), clock 36, endpoint 35220188 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨18741751570, 618475290624⟩, 36, [], 36⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18741751570 618475290624 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4489 (mod 131072): B = 21185982226 (mod 618475290624), clock 36, endpoint 13271159 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨21185982226, 618475290624⟩, 36, [], 36⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21185982226 618475290624 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5323 (mod 131072): B = 25121287954 (mod 618475290624), clock 36, endpoint 141626540 + 3486784401 z. -/
def route11 : Chain :=
  ⟨⟨25121287954, 618475290624⟩, 36, [], 36⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25121287954 618475290624 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 7000 (mod 131072): B = 33034366738 (mod 618475290624), clock 36, endpoint 20693132 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨33034366738, 618475290624⟩, 36, [], 36⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33034366738 618475290624 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 9115 (mod 131072): B = 43014188818 (mod 618475290624), clock 36, endpoint 242501528 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨43014188818, 618475290624⟩, 36, [], 36⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43014188818 618475290624 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 9206 (mod 131072): B = 43443580690 (mod 618475290624), clock 36, endpoint 81640772 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨43443580690, 618475290624⟩, 36, [], 36⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43443580690 618475290624 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 9795 (mod 131072): B = 46222831378 (mod 618475290624), clock 36, endpoint 260590925 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨46222831378, 618475290624⟩, 36, [], 36⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46222831378 618475290624 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 9858 (mod 131072): B = 46520102674 (mod 618475290624), clock 36, endpoint 87422285 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨46520102674, 618475290624⟩, 36, [], 36⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46520102674 618475290624 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 9974 (mod 131072): B = 47067459346 (mod 618475290624), clock 36, endpoint 29483633 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨47067459346, 618475290624⟩, 36, [], 36⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47067459346 618475290624 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 10507 (mod 131072): B = 49582468882 (mod 618475290624), clock 36, endpoint 2515784285 + 31381059609 z. -/
def route18 : Chain :=
  ⟨⟨49582468882, 618475290624⟩, 36, [], 36⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49582468882 618475290624 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 12235 (mod 131072): B = 57736195858 (mod 618475290624), clock 36, endpoint 108499979 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨57736195858, 618475290624⟩, 36, [], 36⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57736195858 618475290624 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 12342 (mod 131072): B = 58241085202 (mod 618475290624), clock 36, endpoint 109448786 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨58241085202, 618475290624⟩, 36, [], 36⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58241085202 618475290624 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 12699 (mod 131072): B = 59925622546 (mod 618475290624), clock 36, endpoint 337843289 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨59925622546, 618475290624⟩, 36, [], 36⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59925622546 618475290624 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 13259 (mod 131072): B = 62568034066 (mod 618475290624), clock 36, endpoint 352740440 + 3486784401 z. -/
def route22 : Chain :=
  ⟨⟨62568034066, 618475290624⟩, 36, [], 36⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62568034066 618475290624 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 13831 (mod 131072): B = 65267068690 (mod 618475290624), clock 36, endpoint 122652272 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨65267068690, 618475290624⟩, 36, [], 36⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65267068690 618475290624 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 17174 (mod 131072): B = 81041321746 (mod 618475290624), clock 36, endpoint 50765276 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨81041321746, 618475290624⟩, 36, [], 36⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81041321746 618475290624 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 17410 (mod 131072): B = 82154909458 (mod 618475290624), clock 36, endpoint 154388522 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨82154909458, 618475290624⟩, 36, [], 36⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82154909458 618475290624 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 17438 (mod 131072): B = 82287030034 (mod 618475290624), clock 36, endpoint 51545603 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨82287030034, 618475290624⟩, 36, [], 36⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82287030034 618475290624 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 18742 (mod 131072): B = 88440074002 (mod 618475290624), clock 36, endpoint 166199834 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨88440074002, 618475290624⟩, 36, [], 36⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88440074002 618475290624 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 19266 (mod 131072): B = 90912616210 (mod 618475290624), clock 36, endpoint 512538977 + 3486784401 z. -/
def route28 : Chain :=
  ⟨⟨90912616210, 618475290624⟩, 36, [], 36⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90912616210 618475290624 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 19971 (mod 131072): B = 94239223570 (mod 618475290624), clock 36, endpoint 1593880274 + 10460353203 z. -/
def route29 : Chain :=
  ⟨⟨94239223570, 618475290624⟩, 36, [], 36⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94239223570 618475290624 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 21050 (mod 131072): B = 99330584338 (mod 618475290624), clock 36, endpoint 186665681 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨99330584338, 618475290624⟩, 36, [], 36⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99330584338 618475290624 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 21387 (mod 131072): B = 100920749842 (mod 618475290624), clock 36, endpoint 189653978 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨100920749842, 618475290624⟩, 36, [], 36⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100920749842 618475290624 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 22294 (mod 131072): B = 105200512786 (mod 618475290624), clock 36, endpoint 197696666 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨105200512786, 618475290624⟩, 36, [], 36⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105200512786 618475290624 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 22539 (mod 131072): B = 106356567826 (mod 618475290624), clock 36, endpoint 199869167 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨106356567826, 618475290624⟩, 36, [], 36⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106356567826 618475290624 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 23123 (mod 131072): B = 109112225554 (mod 618475290624), clock 36, endpoint 615143099 + 3486784401 z. -/
def route34 : Chain :=
  ⟨⟨109112225554, 618475290624⟩, 36, [], 36⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109112225554 618475290624 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 23619 (mod 131072): B = 111452647186 (mod 618475290624), clock 36, endpoint 628337717 + 3486784401 z. -/
def route35 : Chain :=
  ⟨⟨111452647186, 618475290624⟩, 36, [], 36⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111452647186 618475290624 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 23787 (mod 131072): B = 112245370642 (mod 618475290624), clock 36, endpoint 210935621 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨112245370642, 618475290624⟩, 36, [], 36⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112245370642 618475290624 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 26443 (mod 131072): B = 124777950994 (mod 618475290624), clock 36, endpoint 703461917 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨124777950994, 618475290624⟩, 36, [], 36⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124777950994 618475290624 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 27371 (mod 131072): B = 129156804370 (mod 618475290624), clock 36, endpoint 80905403 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨129156804370, 618475290624⟩, 36, [], 36⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129156804370 618475290624 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 28507 (mod 131072): B = 134517124882 (mod 618475290624), clock 36, endpoint 758368556 + 3486784401 z. -/
def route39 : Chain :=
  ⟨⟨134517124882, 618475290624⟩, 36, [], 36⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134517124882 618475290624 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 28811 (mod 131072): B = 135951576850 (mod 618475290624), clock 36, endpoint 766455581 + 3486784401 z. -/
def route40 : Chain :=
  ⟨⟨135951576850, 618475290624⟩, 36, [], 36⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135951576850 618475290624 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 30027 (mod 131072): B = 141689384722 (mod 618475290624), clock 36, endpoint 798803678 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨141689384722, 618475290624⟩, 36, [], 36⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141689384722 618475290624 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 30770 (mod 131072): B = 145195298578 (mod 618475290624), clock 36, endpoint 90952112 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨145195298578, 618475290624⟩, 36, [], 36⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145195298578 618475290624 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 32491 (mod 131072): B = 153315995410 (mod 618475290624), clock 36, endpoint 288117047 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨153315995410, 618475290624⟩, 36, [], 36⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153315995410 618475290624 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 32515 (mod 131072): B = 153429241618 (mod 618475290624), clock 36, endpoint 864989588 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨153429241618, 618475290624⟩, 36, [], 36⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153429241618 618475290624 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 32523 (mod 131072): B = 153466990354 (mod 618475290624), clock 36, endpoint 96133601 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨153466990354, 618475290624⟩, 36, [], 36⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153466990354 618475290624 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 32870 (mod 131072): B = 155104341778 (mod 618475290624), clock 36, endpoint 291477773 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨155104341778, 618475290624⟩, 36, [], 36⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155104341778 618475290624 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 33314 (mod 131072): B = 157199396626 (mod 618475290624), clock 36, endpoint 295414877 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨157199396626, 618475290624⟩, 36, [], 36⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157199396626 618475290624 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 33739 (mod 131072): B = 159204798226 (mod 618475290624), clock 36, endpoint 299183501 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨159204798226, 618475290624⟩, 36, [], 36⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159204798226 618475290624 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 33842 (mod 131072): B = 159690813202 (mod 618475290624), clock 36, endpoint 300096839 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨159690813202, 618475290624⟩, 36, [], 36⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159690813202 618475290624 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 33850 (mod 131072): B = 159728561938 (mod 618475290624), clock 36, endpoint 300167777 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨159728561938, 618475290624⟩, 36, [], 36⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159728561938 618475290624 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 33986 (mod 131072): B = 160370290450 (mod 618475290624), clock 36, endpoint 904121210 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨160370290450, 618475290624⟩, 36, [], 36⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160370290450 618475290624 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 34590 (mod 131072): B = 163220320018 (mod 618475290624), clock 36, endpoint 102243206 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨163220320018, 618475290624⟩, 36, [], 36⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163220320018 618475290624 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 36569 (mod 131072): B = 172558413586 (mod 618475290624), clock 36, endpoint 108092702 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨172558413586, 618475290624⟩, 36, [], 36⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172558413586 618475290624 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 37186 (mod 131072): B = 175469784850 (mod 618475290624), clock 36, endpoint 989247782 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨175469784850, 618475290624⟩, 36, [], 36⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175469784850 618475290624 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 39478 (mod 131072): B = 186284797714 (mod 618475290624), clock 36, endpoint 116691077 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨186284797714, 618475290624⟩, 36, [], 36⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186284797714 618475290624 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 40059 (mod 131072): B = 189026299666 (mod 618475290624), clock 36, endpoint 1065675482 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨189026299666, 618475290624⟩, 36, [], 36⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189026299666 618475290624 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 40967 (mod 131072): B = 193310781202 (mod 618475290624), clock 36, endpoint 121092239 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨193310781202, 618475290624⟩, 36, [], 36⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 193310781202 618475290624 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 41163 (mod 131072): B = 194235625234 (mod 618475290624), clock 36, endpoint 1095044150 + 3486784401 z. -/
def route58 : Chain :=
  ⟨⟨194235625234, 618475290624⟩, 36, [], 36⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194235625234 618475290624 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 42550 (mod 131072): B = 200780312338 (mod 618475290624), clock 36, endpoint 377313734 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨200780312338, 618475290624⟩, 36, [], 36⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200780312338 618475290624 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 43603 (mod 131072): B = 205748989714 (mod 618475290624), clock 36, endpoint 386651054 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨205748989714, 618475290624⟩, 36, [], 36⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205748989714 618475290624 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 44039 (mod 131072): B = 207806295826 (mod 618475290624), clock 36, endpoint 390517220 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨207806295826, 618475290624⟩, 36, [], 36⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207806295826 618475290624 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 44602 (mod 131072): B = 210462863122 (mod 618475290624), clock 36, endpoint 395509538 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨210462863122, 618475290624⟩, 36, [], 36⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210462863122 618475290624 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 47355 (mod 131072): B = 223453146898 (mod 618475290624), clock 36, endpoint 1259764067 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨223453146898, 618475290624⟩, 36, [], 36⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223453146898 618475290624 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 49398 (mod 131072): B = 233093230354 (mod 618475290624), clock 36, endpoint 438037355 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨233093230354, 618475290624⟩, 36, [], 36⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233093230354 618475290624 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 51339 (mod 131072): B = 242252017426 (mod 618475290624), clock 36, endpoint 4097239949 + 10460353203 z. -/
def route65 : Chain :=
  ⟨⟨242252017426, 618475290624⟩, 36, [], 36⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 242252017426 618475290624 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 51779 (mod 131072): B = 244328197906 (mod 618475290624), clock 36, endpoint 459150518 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨244328197906, 618475290624⟩, 36, [], 36⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 244328197906 618475290624 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 52131 (mod 131072): B = 245989142290 (mod 618475290624), clock 36, endpoint 462271826 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨245989142290, 618475290624⟩, 36, [], 36⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245989142290 618475290624 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 53070 (mod 131072): B = 250419900178 (mod 618475290624), clock 36, endpoint 52288697 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨250419900178, 618475290624⟩, 36, [], 36⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250419900178 618475290624 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 54267 (mod 131072): B = 256068054802 (mod 618475290624), clock 36, endpoint 481212488 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨256068054802, 618475290624⟩, 36, [], 36⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256068054802 618475290624 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 54315 (mod 131072): B = 256294547218 (mod 618475290624), clock 36, endpoint 1444914362 + 3486784401 z. -/
def route70 : Chain :=
  ⟨⟨256294547218, 618475290624⟩, 36, [], 36⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256294547218 618475290624 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 54466 (mod 131072): B = 257007054610 (mod 618475290624), clock 36, endpoint 482977091 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨257007054610, 618475290624⟩, 36, [], 36⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257007054610 618475290624 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 54494 (mod 131072): B = 257139175186 (mod 618475290624), clock 36, endpoint 161075126 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨257139175186, 618475290624⟩, 36, [], 36⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 257139175186 618475290624 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 54722 (mod 131072): B = 258215014162 (mod 618475290624), clock 36, endpoint 1455741398 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨258215014162, 618475290624⟩, 36, [], 36⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258215014162 618475290624 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 55291 (mod 131072): B = 260899893010 (mod 618475290624), clock 36, endpoint 1470877967 + 3486784401 z. -/
def route74 : Chain :=
  ⟨⟨260899893010, 618475290624⟩, 36, [], 36⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260899893010 618475290624 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 56731 (mod 131072): B = 267694665490 (mod 618475290624), clock 36, endpoint 4527554771 + 10460353203 z. -/
def route75 : Chain :=
  ⟨⟨267694665490, 618475290624⟩, 36, [], 36⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267694665490 618475290624 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 56795 (mod 131072): B = 267996655378 (mod 618475290624), clock 36, endpoint 1510887455 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨267996655378, 618475290624⟩, 36, [], 36⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267996655378 618475290624 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 56866 (mod 131072): B = 268331675410 (mod 618475290624), clock 36, endpoint 504258734 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨268331675410, 618475290624⟩, 36, [], 36⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268331675410 618475290624 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 57867 (mod 131072): B = 273054986002 (mod 618475290624), clock 36, endpoint 1539404858 + 3486784401 z. -/
def route78 : Chain :=
  ⟨⟨273054986002, 618475290624⟩, 36, [], 36⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273054986002 618475290624 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 58281 (mod 131072): B = 275008483090 (mod 618475290624), clock 36, endpoint 516806036 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨275008483090, 618475290624⟩, 36, [], 36⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275008483090 618475290624 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 58440 (mod 131072): B = 275758739218 (mod 618475290624), clock 36, endpoint 172738649 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨275758739218, 618475290624⟩, 36, [], 36⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275758739218 618475290624 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 58554 (mod 131072): B = 276296658706 (mod 618475290624), clock 36, endpoint 519226823 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨276296658706, 618475290624⟩, 36, [], 36⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276296658706 618475290624 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 58891 (mod 131072): B = 277886824210 (mod 618475290624), clock 36, endpoint 4699936082 + 10460353203 z. -/
def route82 : Chain :=
  ⟨⟨277886824210, 618475290624⟩, 36, [], 36⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277886824210 618475290624 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 59451 (mod 131072): B = 280529235730 (mod 618475290624), clock 36, endpoint 175726946 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨280529235730, 618475290624⟩, 36, [], 36⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280529235730 618475290624 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 62774 (mod 131072): B = 296209116946 (mod 618475290624), clock 36, endpoint 1669941137 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨296209116946, 618475290624⟩, 36, [], 36⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296209116946 618475290624 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 63691 (mod 131072): B = 300536065810 (mod 618475290624), clock 36, endpoint 5083005656 + 10460353203 z. -/
def route85 : Chain :=
  ⟨⟨300536065810, 618475290624⟩, 36, [], 36⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300536065810 618475290624 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 64131 (mod 131072): B = 302612246290 (mod 618475290624), clock 36, endpoint 568680041 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨302612246290, 618475290624⟩, 36, [], 36⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302612246290 618475290624 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 64182 (mod 131072): B = 302852894482 (mod 618475290624), clock 36, endpoint 189710759 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨302852894482, 618475290624⟩, 36, [], 36⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302852894482 618475290624 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 64905 (mod 131072): B = 306264436498 (mod 618475290624), clock 36, endpoint 191847791 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨306264436498, 618475290624⟩, 36, [], 36⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306264436498 618475290624 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 65338 (mod 131072): B = 308307586834 (mod 618475290624), clock 36, endpoint 193127645 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨308307586834, 618475290624⟩, 36, [], 36⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308307586834 618475290624 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 65736 (mod 131072): B = 310185586450 (mod 618475290624), clock 36, endpoint 64768016 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨310185586450, 618475290624⟩, 36, [], 36⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 310185586450 618475290624 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 66582 (mod 131072): B = 314177515282 (mod 618475290624), clock 36, endpoint 196804640 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨314177515282, 618475290624⟩, 36, [], 36⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314177515282 618475290624 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 66818 (mod 131072): B = 315291102994 (mod 618475290624), clock 36, endpoint 592506614 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨315291102994, 618475290624⟩, 36, [], 36⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 315291102994 618475290624 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 68139 (mod 131072): B = 321524363026 (mod 618475290624), clock 36, endpoint 1812661154 + 3486784401 z. -/
def route93 : Chain :=
  ⟨⟨321524363026, 618475290624⟩, 36, [], 36⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321524363026 618475290624 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 68475 (mod 131072): B = 323109809938 (mod 618475290624), clock 36, endpoint 1821599444 + 3486784401 z. -/
def route94 : Chain :=
  ⟨⟨323109809938, 618475290624⟩, 36, [], 36⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323109809938 618475290624 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 68642 (mod 131072): B = 323897814802 (mod 618475290624), clock 36, endpoint 1826041988 + 3486784401 z. -/
def route95 : Chain :=
  ⟨⟨323897814802, 618475290624⟩, 36, [], 36⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323897814802 618475290624 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 69302 (mod 131072): B = 327012085522 (mod 618475290624), clock 36, endpoint 614533115 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨327012085522, 618475290624⟩, 36, [], 36⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 327012085522 618475290624 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 69648 (mod 131072): B = 328644718354 (mod 618475290624), clock 36, endpoint 205867073 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨328644718354, 618475290624⟩, 36, [], 36⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328644718354 618475290624 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 69918 (mod 131072): B = 329918738194 (mod 618475290624), clock 36, endpoint 619995404 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨329918738194, 618475290624⟩, 36, [], 36⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329918738194 618475290624 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 70466 (mod 131072): B = 332504526610 (mod 618475290624), clock 36, endpoint 5623692401 + 10460353203 z. -/
def route99 : Chain :=
  ⟨⟨332504526610, 618475290624⟩, 36, [], 36⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332504526610 618475290624 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 72059 (mod 131072): B = 340021243666 (mod 618475290624), clock 36, endpoint 1916941205 + 3486784401 z. -/
def route100 : Chain :=
  ⟨⟨340021243666, 618475290624⟩, 36, [], 36⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340021243666 618475290624 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 72642 (mod 131072): B = 342772182802 (mod 618475290624), clock 36, endpoint 1932450203 + 3486784401 z. -/
def route101 : Chain :=
  ⟨⟨342772182802, 618475290624⟩, 36, [], 36⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 342772182802 618475290624 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 72770 (mod 131072): B = 343376162578 (mod 618475290624), clock 36, endpoint 645285089 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨343376162578, 618475290624⟩, 36, [], 36⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 343376162578 618475290624 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 73769 (mod 131072): B = 348090035986 (mod 618475290624), clock 36, endpoint 654143573 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨348090035986, 618475290624⟩, 36, [], 36⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348090035986 618475290624 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 74059 (mod 131072): B = 349458427666 (mod 618475290624), clock 36, endpoint 5910435938 + 10460353203 z. -/
def route104 : Chain :=
  ⟨⟨349458427666, 618475290624⟩, 36, [], 36⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 349458427666 618475290624 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 75683 (mod 131072): B = 357121421074 (mod 618475290624), clock 36, endpoint 671115683 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨357121421074, 618475290624⟩, 36, [], 36⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357121421074 618475290624 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 75771 (mod 131072): B = 357536657170 (mod 618475290624), clock 36, endpoint 671896010 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨357536657170, 618475290624⟩, 36, [], 36⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357536657170 618475290624 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 76534 (mod 131072): B = 361136942866 (mod 618475290624), clock 36, endpoint 226220600 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨361136942866, 618475290624⟩, 36, [], 36⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361136942866 618475290624 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 76547 (mod 131072): B = 361198284562 (mod 618475290624), clock 36, endpoint 6108993668 + 10460353203 z. -/
def route108 : Chain :=
  ⟨⟨361198284562, 618475290624⟩, 36, [], 36⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361198284562 618475290624 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 78219 (mod 131072): B = 369087770386 (mod 618475290624), clock 36, endpoint 2080809857 + 3486784401 z. -/
def route109 : Chain :=
  ⟨⟨369087770386, 618475290624⟩, 36, [], 36⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369087770386 618475290624 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 78347 (mod 131072): B = 369691750162 (mod 618475290624), clock 36, endpoint 694738307 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨369691750162, 618475290624⟩, 36, [], 36⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369691750162 618475290624 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 79170 (mod 131072): B = 373575151378 (mod 618475290624), clock 36, endpoint 702036137 + 1162261467 z. -/
def route111 : Chain :=
  ⟨⟨373575151378, 618475290624⟩, 36, [], 36⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 373575151378 618475290624 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 79438 (mod 131072): B = 374839734034 (mod 618475290624), clock 36, endpoint 234804197 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨374839734034, 618475290624⟩, 36, [], 36⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 374839734034 618475290624 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 79606 (mod 131072): B = 375632457490 (mod 618475290624), clock 36, endpoint 705902303 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨375632457490, 618475290624⟩, 36, [], 36⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375632457490 618475290624 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 81096 (mod 131072): B = 382663159570 (mod 618475290624), clock 36, endpoint 239704886 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨382663159570, 618475290624⟩, 36, [], 36⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382663159570 618475290624 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 83195 (mod 131072): B = 392567484178 (mod 618475290624), clock 36, endpoint 2213181677 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨392567484178, 618475290624⟩, 36, [], 36⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 392567484178 618475290624 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 83591 (mod 131072): B = 394436046610 (mod 618475290624), clock 36, endpoint 741238697 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨394436046610, 618475290624⟩, 36, [], 36⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394436046610 618475290624 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 84302 (mod 131072): B = 397790965522 (mod 618475290624), clock 36, endpoint 249181130 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨397790965522, 618475290624⟩, 36, [], 36⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397790965522 618475290624 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 84562 (mod 131072): B = 399017799442 (mod 618475290624), clock 36, endpoint 749848895 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨399017799442, 618475290624⟩, 36, [], 36⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 399017799442 618475290624 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 84971 (mod 131072): B = 400947703570 (mod 618475290624), clock 36, endpoint 2260426925 + 3486784401 z. -/
def route119 : Chain :=
  ⟨⟨400947703570, 618475290624⟩, 36, [], 36⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400947703570 618475290624 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 85326 (mod 131072): B = 402622803730 (mod 618475290624), clock 36, endpoint 28023095 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨402622803730, 618475290624⟩, 36, [], 36⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 402622803730 618475290624 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 86466 (mod 131072): B = 408001998610 (mod 618475290624), clock 36, endpoint 2300196995 + 3486784401 z. -/
def route121 : Chain :=
  ⟨⟨408001998610, 618475290624⟩, 36, [], 36⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408001998610 618475290624 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 88634 (mod 131072): B = 418231906066 (mod 618475290624), clock 36, endpoint 2357870249 + 3486784401 z. -/
def route122 : Chain :=
  ⟨⟨418231906066, 618475290624⟩, 36, [], 36⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418231906066 618475290624 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 89122 (mod 131072): B = 420534578962 (mod 618475290624), clock 36, endpoint 790284017 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨420534578962, 618475290624⟩, 36, [], 36⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420534578962 618475290624 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 89378 (mod 131072): B = 421742538514 (mod 618475290624), clock 36, endpoint 2377662176 + 3486784401 z. -/
def route124 : Chain :=
  ⟨⟨421742538514, 618475290624⟩, 36, [], 36⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421742538514 618475290624 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 90571 (mod 131072): B = 427371818770 (mod 618475290624), clock 36, endpoint 2409398426 + 3486784401 z. -/
def route125 : Chain :=
  ⟨⟨427371818770, 618475290624⟩, 36, [], 36⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 427371818770 618475290624 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 92026 (mod 131072): B = 434237370130 (mod 618475290624), clock 36, endpoint 816034805 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨434237370130, 618475290624⟩, 36, [], 36⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434237370130 618475290624 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 92530 (mod 131072): B = 436615540498 (mod 618475290624), clock 36, endpoint 273501317 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨436615540498, 618475290624⟩, 36, [], 36⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436615540498 618475290624 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 92674 (mod 131072): B = 437295017746 (mod 618475290624), clock 36, endpoint 821780849 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨437295017746, 618475290624⟩, 36, [], 36⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437295017746 618475290624 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 93059 (mod 131072): B = 439111675666 (mod 618475290624), clock 36, endpoint 2475584336 + 3486784401 z. -/
def route129 : Chain :=
  ⟨⟨439111675666, 618475290624⟩, 36, [], 36⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 439111675666 618475290624 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 94070 (mod 131072): B = 443882172178 (mod 618475290624), clock 36, endpoint 834159671 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨443882172178, 618475290624⟩, 36, [], 36⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 443882172178 618475290624 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 94514 (mod 131072): B = 445977227026 (mod 618475290624), clock 36, endpoint 838096775 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨445977227026, 618475290624⟩, 36, [], 36⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 445977227026 618475290624 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 94685 (mod 131072): B = 446784106258 (mod 618475290624), clock 36, endpoint 279871031 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨446784106258, 618475290624⟩, 36, [], 36⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446784106258 618475290624 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 95006 (mod 131072): B = 448298774290 (mod 618475290624), clock 36, endpoint 280819838 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨448298774290, 618475290624⟩, 36, [], 36⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448298774290 618475290624 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 95282 (mod 131072): B = 449601105682 (mod 618475290624), clock 36, endpoint 281635634 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨449601105682, 618475290624⟩, 36, [], 36⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449601105682 618475290624 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 95407 (mod 131072): B = 450190929682 (mod 618475290624), clock 36, endpoint 846015320 + 1162261467 z. -/
def route135 : Chain :=
  ⟨⟨450190929682, 618475290624⟩, 36, [], 36⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 450190929682 618475290624 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 96299 (mod 131072): B = 454399913746 (mod 618475290624), clock 36, endpoint 853924997 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨454399913746, 618475290624⟩, 36, [], 36⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 454399913746 618475290624 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 99843 (mod 131072): B = 471122603794 (mod 618475290624), clock 36, endpoint 2656052669 + 3486784401 z. -/
def route137 : Chain :=
  ⟨⟨471122603794, 618475290624⟩, 36, [], 36⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471122603794 618475290624 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 100075 (mod 131072): B = 472217317138 (mod 618475290624), clock 36, endpoint 2662224347 + 3486784401 z. -/
def route138 : Chain :=
  ⟨⟨472217317138, 618475290624⟩, 36, [], 36⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472217317138 618475290624 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 100498 (mod 131072): B = 474213281554 (mod 618475290624), clock 36, endpoint 891159005 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨474213281554, 618475290624⟩, 36, [], 36⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474213281554 618475290624 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 100526 (mod 131072): B = 474345402130 (mod 618475290624), clock 36, endpoint 297135764 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨474345402130, 618475290624⟩, 36, [], 36⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474345402130 618475290624 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 103246 (mod 131072): B = 487179972370 (mod 618475290624), clock 36, endpoint 101725166 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨487179972370, 618475290624⟩, 36, [], 36⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 487179972370 618475290624 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 103990 (mod 131072): B = 490690604818 (mod 618475290624), clock 36, endpoint 307374599 + 387420489 z. -/
def route142 : Chain :=
  ⟨⟨490690604818, 618475290624⟩, 36, [], 36⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490690604818 618475290624 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 105451 (mod 131072): B = 497584467730 (mod 618475290624), clock 36, endpoint 935078996 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨497584467730, 618475290624⟩, 36, [], 36⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497584467730 618475290624 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 105479 (mod 131072): B = 497716588306 (mod 618475290624), clock 36, endpoint 311775761 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨497716588306, 618475290624⟩, 36, [], 36⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 497716588306 618475290624 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 105723 (mod 131072): B = 498867924754 (mod 618475290624), clock 36, endpoint 8437418237 + 10460353203 z. -/
def route145 : Chain :=
  ⟨⟨498867924754, 618475290624⟩, 36, [], 36⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 498867924754 618475290624 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 110695 (mod 131072): B = 522328764178 (mod 618475290624), clock 36, endpoint 981579386 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨522328764178, 618475290624⟩, 36, [], 36⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522328764178 618475290624 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 111771 (mod 131072): B = 527405969170 (mod 618475290624), clock 36, endpoint 2973361967 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨527405969170, 618475290624⟩, 36, [], 36⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527405969170 618475290624 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 116091 (mod 131072): B = 547790286610 (mod 618475290624), clock 36, endpoint 9264848519 + 10460353203 z. -/
def route148 : Chain :=
  ⟨⟨547790286610, 618475290624⟩, 36, [], 36⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547790286610 618475290624 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 116226 (mod 131072): B = 548427296530 (mod 618475290624), clock 36, endpoint 1030624706 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨548427296530, 618475290624⟩, 36, [], 36⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548427296530 618475290624 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 116674 (mod 131072): B = 550541225746 (mod 618475290624), clock 36, endpoint 9311375513 + 10460353203 z. -/
def route150 : Chain :=
  ⟨⟨550541225746, 618475290624⟩, 36, [], 36⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550541225746 618475290624 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 116920 (mod 131072): B = 551701999378 (mod 618475290624), clock 36, endpoint 345592883 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨551701999378, 618475290624⟩, 36, [], 36⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551701999378 618475290624 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 117378 (mod 131072): B = 553863114514 (mod 618475290624), clock 36, endpoint 1040839895 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨553863114514, 618475290624⟩, 36, [], 36⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553863114514 618475290624 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 117763 (mod 131072): B = 555679772434 (mod 618475290624), clock 36, endpoint 3132761474 + 3486784401 z. -/
def route153 : Chain :=
  ⟨⟨555679772434, 618475290624⟩, 36, [], 36⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555679772434 618475290624 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 119158 (mod 131072): B = 562262208274 (mod 618475290624), clock 36, endpoint 1056623780 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨562262208274, 618475290624⟩, 36, [], 36⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 562262208274 618475290624 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 124043 (mod 131072): B = 585312530194 (mod 618475290624), clock 36, endpoint 3299822372 + 3486784401 z. -/
def route155 : Chain :=
  ⟨⟨585312530194, 618475290624⟩, 36, [], 36⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585312530194 618475290624 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 124126 (mod 131072): B = 585704173330 (mod 618475290624), clock 36, endpoint 1100676782 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨585704173330, 618475290624⟩, 36, [], 36⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585704173330 618475290624 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 126262 (mod 131072): B = 595783085842 (mod 618475290624), clock 36, endpoint 1119617444 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨595783085842, 618475290624⟩, 36, [], 36⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595783085842 618475290624 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 128002 (mod 131072): B = 603993435922 (mod 618475290624), clock 36, endpoint 3405139904 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨603993435922, 618475290624⟩, 36, [], 36⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603993435922 618475290624 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 129099 (mod 131072): B = 609169731346 (mod 618475290624), clock 36, endpoint 3434322356 + 3486784401 z. -/
def route159 : Chain :=
  ⟨⟨609169731346, 618475290624⟩, 36, [], 36⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609169731346 618475290624 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 130955 (mod 131072): B = 617927438098 (mod 618475290624), clock 36, endpoint 1161231923 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨617927438098, 618475290624⟩, 36, [], 36⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 617927438098 618475290624 :=
  path (face J) hinv route160 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow13Depth17
