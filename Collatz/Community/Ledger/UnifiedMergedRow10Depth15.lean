import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10) depth 15: 243 merged classes

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately; these are the
minimal equal-clock merged classes at depth 15 that are not subclasses
of mali's largest paid row-10 class `n = 1 (mod 8)` (23 further
depth-15 minimal classes excluded as largest subclasses):
n = 453, 552, 578, 709, 779, 820, 1042, 1103, 1240, 1244, 1303, 1442, 1712, 1838, 1853, 1858, 1867, 2123, 2135, 2196, 2286, 2290, 2349, 3197, 3255, 3407, 3832, 3954, 3989, 4310, 4332, 4502, 4511, 4661, 4765, 4837, 5063, 5085, 5132, 5176, 5189, 5330, 5820, 6151, 6744, 6746, 6798, 6871, 6922, 7054, 7127, 7375, 7436, 7546, 7690, 7790, 7794, 7884, 7947, 8242, 8298, 8788, 8808, 8880, 8949, 9410, 9500, 9543, 9552, 9637, 9712, 9908, 9967, 10084, 10100, 10109, 10178, 10546, 10786, 11198, 11215, 11255, 11663, 11679, 11804, 11950, 11975, 12229, 12330, 12351, 12396, 12440, 12511, 12640, 12652, 12886, 13063, 13284, 13319, 13388, 13573, 13586, 13628, 13722, 13839, 13884, 14415, 14448, 14704, 14818, 15060, 15141, 15150, 15503, 15659, 16144, 16427, 16618, 16808, 17016, 17114, 17120, 17205, 17247, 17277, 17360, 17503, 17548, 17616, 17949, 18012, 18109, 18364, 18484, 18635, 18647, 18760, 18943, 19106, 19143, 19306, 19354, 19552, 19802, 19991, 20116, 20159, 20415, 20682, 20696, 20748, 20837, 21037, 21192, 21586, 21718, 21742, 21794, 21902, 22096, 22282, 22350, 22812, 22845, 23000, 23101, 23146, 23170, 23858, 24046, 24148, 24235, 24541, 24770, 24824, 24895, 25080, 25205, 25404, 25413, 25517, 25634, 25714, 25757, 25882, 26013, 26058, 26224, 26635, 26720, 26748, 26903, 27157, 27162, 27255, 27316, 27340, 27500, 27568, 27723, 27879, 27948, 27949, 27990, 28203, 28316, 28360, 28546, 28859, 29023, 29032, 29093, 29136, 29208, 29456, 29460, 29547, 29560, 29589, 29636, 29644, 29738, 29831, 30191, 30367, 30436, 30493, 30858, 31115, 31124, 31159, 31354, 31397, 31502, 31722, 31935, 32138, 32226, 32255, 32302, 32724, 32740, 32743 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 31, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 243/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow10Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 453 (mod 32768): B = 267579154 (mod 19327352832), clock 31, endpoint 5363678 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨267579154, 19327352832⟩, 31, [], 31⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267579154 19327352832 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 552 (mod 32768): B = 325971730 (mod 19327352832), clock 31, endpoint 2178056 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨325971730, 19327352832⟩, 31, [], 31⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325971730 19327352832 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 578 (mod 32768): B = 341307154 (mod 19327352832), clock 31, endpoint 6841568 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨341307154, 19327352832⟩, 31, [], 31⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 341307154 19327352832 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 709 (mod 32768): B = 418574098 (mod 19327352832), clock 31, endpoint 932267 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨418574098, 19327352832⟩, 31, [], 31⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418574098 19327352832 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 779 (mod 32768): B = 459861778 (mod 19327352832), clock 31, endpoint 3072674 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨459861778, 19327352832⟩, 31, [], 31⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 459861778 19327352832 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 820 (mod 32768): B = 484044562 (mod 19327352832), clock 31, endpoint 9702767 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨484044562, 19327352832⟩, 31, [], 31⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484044562 19327352832 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1042 (mod 32768): B = 614985490 (mod 19327352832), clock 31, endpoint 4109168 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨614985490, 19327352832⟩, 31, [], 31⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 614985490 19327352832 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1103 (mod 32768): B = 650964754 (mod 19327352832), clock 31, endpoint 13048715 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨650964754, 19327352832⟩, 31, [], 31⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 650964754 19327352832 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1240 (mod 32768): B = 731770642 (mod 19327352832), clock 31, endpoint 4889495 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨731770642, 19327352832⟩, 31, [], 31⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 731770642 19327352832 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1244 (mod 32768): B = 734129938 (mod 19327352832), clock 31, endpoint 132441986 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨734129938, 19327352832⟩, 31, [], 31⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 734129938 19327352832 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1303 (mod 32768): B = 768929554 (mod 19327352832), clock 31, endpoint 1712594 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨768929554, 19327352832⟩, 31, [], 31⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 768929554 19327352832 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1442 (mod 32768): B = 850915090 (mod 19327352832), clock 31, endpoint 17056757 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨850915090, 19327352832⟩, 31, [], 31⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 850915090 19327352832 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1712 (mod 32768): B = 1010167570 (mod 19327352832), clock 31, endpoint 6749669 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨1010167570, 19327352832⟩, 31, [], 31⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010167570 19327352832 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1838 (mod 32768): B = 1084485394 (mod 19327352832), clock 31, endpoint 21738719 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨1084485394, 19327352832⟩, 31, [], 31⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084485394 19327352832 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1853 (mod 32768): B = 1093332754 (mod 19327352832), clock 31, endpoint 7305356 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨1093332754, 19327352832⟩, 31, [], 31⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1093332754 19327352832 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1858 (mod 32768): B = 1096281874 (mod 19327352832), clock 31, endpoint 65925542 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨1096281874, 19327352832⟩, 31, [], 31⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1096281874 19327352832 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1867 (mod 32768): B = 1101590290 (mod 19327352832), clock 31, endpoint 22081592 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨1101590290, 19327352832⟩, 31, [], 31⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1101590290 19327352832 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2123 (mod 32768): B = 1252585234 (mod 19327352832), clock 31, endpoint 2789813 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨1252585234, 19327352832⟩, 31, [], 31⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1252585234 19327352832 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2135 (mod 32768): B = 1259663122 (mod 19327352832), clock 31, endpoint 75750572 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨1259663122, 19327352832⟩, 31, [], 31⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1259663122 19327352832 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2196 (mod 32768): B = 1295642386 (mod 19327352832), clock 31, endpoint 25971401 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨1295642386, 19327352832⟩, 31, [], 31⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1295642386 19327352832 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2286 (mod 32768): B = 1348726546 (mod 19327352832), clock 31, endpoint 9011828 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨1348726546, 19327352832⟩, 31, [], 31⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1348726546 19327352832 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2290 (mod 32768): B = 1351085842 (mod 19327352832), clock 31, endpoint 243744977 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨1351085842, 19327352832⟩, 31, [], 31⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1351085842 19327352832 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2349 (mod 32768): B = 1385885458 (mod 19327352832), clock 31, endpoint 3086705 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨1385885458, 19327352832⟩, 31, [], 31⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385885458 19327352832 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3197 (mod 32768): B = 1886056210 (mod 19327352832), clock 31, endpoint 4200707 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨1886056210, 19327352832⟩, 31, [], 31⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886056210 19327352832 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3255 (mod 32768): B = 1920266002 (mod 19327352832), clock 31, endpoint 4276901 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨1920266002, 19327352832⟩, 31, [], 31⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1920266002 19327352832 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3407 (mod 32768): B = 2009919250 (mod 19327352832), clock 31, endpoint 120867653 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨2009919250, 19327352832⟩, 31, [], 31⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2009919250 19327352832 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3832 (mod 32768): B = 2260594450 (mod 19327352832), clock 31, endpoint 15104684 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨2260594450, 19327352832⟩, 31, [], 31⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2260594450 19327352832 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3954 (mod 32768): B = 2332552978 (mod 19327352832), clock 31, endpoint 15585491 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨2332552978, 19327352832⟩, 31, [], 31⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2332552978 19327352832 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3989 (mod 32768): B = 2353196818 (mod 19327352832), clock 31, endpoint 5241143 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨2353196818, 19327352832⟩, 31, [], 31⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353196818 19327352832 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4310 (mod 32768): B = 2542530322 (mod 19327352832), clock 31, endpoint 50965508 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨2542530322, 19327352832⟩, 31, [], 31⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2542530322 19327352832 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4332 (mod 32768): B = 2555506450 (mod 19327352832), clock 31, endpoint 51225617 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨2555506450, 19327352832⟩, 31, [], 31⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2555506450 19327352832 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4502 (mod 32768): B = 2655776530 (mod 19327352832), clock 31, endpoint 159706649 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨2655776530, 19327352832⟩, 31, [], 31⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2655776530 19327352832 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4511 (mod 32768): B = 2661084946 (mod 19327352832), clock 31, endpoint 17780654 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨2661084946, 19327352832⟩, 31, [], 31⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2661084946 19327352832 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4661 (mod 32768): B = 2749558546 (mod 19327352832), clock 31, endpoint 18371810 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨2749558546, 19327352832⟩, 31, [], 31⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2749558546 19327352832 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4765 (mod 32768): B = 2810900242 (mod 19327352832), clock 31, endpoint 18781679 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨2810900242, 19327352832⟩, 31, [], 31⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2810900242 19327352832 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4837 (mod 32768): B = 2853367570 (mod 19327352832), clock 31, endpoint 6355145 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨2853367570, 19327352832⟩, 31, [], 31⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2853367570 19327352832 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5063 (mod 32768): B = 2986667794 (mod 19327352832), clock 31, endpoint 6652037 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨2986667794, 19327352832⟩, 31, [], 31⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2986667794 19327352832 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5085 (mod 32768): B = 2999643922 (mod 19327352832), clock 31, endpoint 20042813 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨2999643922, 19327352832⟩, 31, [], 31⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2999643922 19327352832 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5132 (mod 32768): B = 3027365650 (mod 19327352832), clock 31, endpoint 20228042 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨3027365650, 19327352832⟩, 31, [], 31⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3027365650 19327352832 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5176 (mod 32768): B = 3053317906 (mod 19327352832), clock 31, endpoint 6800483 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨3053317906, 19327352832⟩, 31, [], 31⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3053317906 19327352832 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5189 (mod 32768): B = 3060985618 (mod 19327352832), clock 31, endpoint 20452682 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨3060985618, 19327352832⟩, 31, [], 31⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3060985618 19327352832 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5330 (mod 32768): B = 3144150802 (mod 19327352832), clock 31, endpoint 21008369 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨3144150802, 19327352832⟩, 31, [], 31⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3144150802 19327352832 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5820 (mod 32768): B = 3433164562 (mod 19327352832), clock 31, endpoint 22939481 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨3433164562, 19327352832⟩, 31, [], 31⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3433164562 19327352832 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 6151 (mod 32768): B = 3628396306 (mod 19327352832), clock 31, endpoint 24243968 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨3628396306, 19327352832⟩, 31, [], 31⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628396306 19327352832 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 6744 (mod 32768): B = 3978161938 (mod 19327352832), clock 31, endpoint 26581007 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨3978161938, 19327352832⟩, 31, [], 31⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3978161938 19327352832 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 6746 (mod 32768): B = 3979341586 (mod 19327352832), clock 31, endpoint 239299994 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨3979341586, 19327352832⟩, 31, [], 31⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3979341586 19327352832 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6798 (mod 32768): B = 4010012434 (mod 19327352832), clock 31, endpoint 80381468 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨4010012434, 19327352832⟩, 31, [], 31⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4010012434 19327352832 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6871 (mod 32768): B = 4053069586 (mod 19327352832), clock 31, endpoint 81244559 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨4053069586, 19327352832⟩, 31, [], 31⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4053069586 19327352832 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 6922 (mod 32768): B = 4083150610 (mod 19327352832), clock 31, endpoint 245542610 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨4083150610, 19327352832⟩, 31, [], 31⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083150610 19327352832 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 7054 (mod 32768): B = 4161007378 (mod 19327352832), clock 31, endpoint 250224572 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨4161007378, 19327352832⟩, 31, [], 31⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4161007378 19327352832 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 7127 (mod 32768): B = 4204064530 (mod 19327352832), clock 31, endpoint 9363476 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨4204064530, 19327352832⟩, 31, [], 31⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4204064530 19327352832 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 7375 (mod 32768): B = 4350340882 (mod 19327352832), clock 31, endpoint 29067806 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨4350340882, 19327352832⟩, 31, [], 31⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4350340882 19327352832 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7436 (mod 32768): B = 4386320146 (mod 19327352832), clock 31, endpoint 87924629 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨4386320146, 19327352832⟩, 31, [], 31⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4386320146 19327352832 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 7546 (mod 32768): B = 4451200786 (mod 19327352832), clock 31, endpoint 267675518 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨4451200786, 19327352832⟩, 31, [], 31⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4451200786 19327352832 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7690 (mod 32768): B = 4536135442 (mod 19327352832), clock 31, endpoint 818349338 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨4536135442, 19327352832⟩, 31, [], 31⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4536135442 19327352832 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 7790 (mod 32768): B = 4595117842 (mod 19327352832), clock 31, endpoint 30703340 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨4595117842, 19327352832⟩, 31, [], 31⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595117842 19327352832 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7794 (mod 32768): B = 4597477138 (mod 19327352832), clock 31, endpoint 92157311 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨4597477138, 19327352832⟩, 31, [], 31⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4597477138 19327352832 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7884 (mod 32768): B = 4650561298 (mod 19327352832), clock 31, endpoint 31073798 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨4650561298, 19327352832⟩, 31, [], 31⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4650561298 19327352832 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7947 (mod 32768): B = 4687720210 (mod 19327352832), clock 31, endpoint 10440695 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨4687720210, 19327352832⟩, 31, [], 31⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4687720210 19327352832 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 8242 (mod 32768): B = 4861718290 (mod 19327352832), clock 31, endpoint 32484692 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨4861718290, 19327352832⟩, 31, [], 31⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4861718290 19327352832 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 8298 (mod 32768): B = 4894748434 (mod 19327352832), clock 31, endpoint 294348512 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨4894748434, 19327352832⟩, 31, [], 31⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4894748434 19327352832 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 8788 (mod 32768): B = 5183762194 (mod 19327352832), clock 31, endpoint 311728520 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨5183762194, 19327352832⟩, 31, [], 31⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5183762194 19327352832 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 8808 (mod 32768): B = 5195558674 (mod 19327352832), clock 31, endpoint 34715324 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨5195558674, 19327352832⟩, 31, [], 31⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5195558674 19327352832 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 8880 (mod 32768): B = 5238026002 (mod 19327352832), clock 31, endpoint 11666360 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨5238026002, 19327352832⟩, 31, [], 31⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5238026002 19327352832 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 8949 (mod 32768): B = 5278723858 (mod 19327352832), clock 31, endpoint 35271011 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨5278723858, 19327352832⟩, 31, [], 31⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5278723858 19327352832 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 9410 (mod 32768): B = 5550632722 (mod 19327352832), clock 31, endpoint 333790490 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨5550632722, 19327352832⟩, 31, [], 31⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5550632722 19327352832 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 9500 (mod 32768): B = 5603716882 (mod 19327352832), clock 31, endpoint 112327580 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨5603716882, 19327352832⟩, 31, [], 31⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5603716882 19327352832 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 9543 (mod 32768): B = 5629079314 (mod 19327352832), clock 31, endpoint 37611992 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨5629079314, 19327352832⟩, 31, [], 31⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5629079314 19327352832 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 9552 (mod 32768): B = 5634387730 (mod 19327352832), clock 31, endpoint 37647461 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨5634387730, 19327352832⟩, 31, [], 31⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5634387730 19327352832 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 9637 (mod 32768): B = 5684522770 (mod 19327352832), clock 31, endpoint 37982450 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨5684522770, 19327352832⟩, 31, [], 31⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5684522770 19327352832 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 9712 (mod 32768): B = 5728759570 (mod 19327352832), clock 31, endpoint 344502254 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨5728759570, 19327352832⟩, 31, [], 31⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5728759570 19327352832 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 9908 (mod 32768): B = 5844365074 (mod 19327352832), clock 31, endpoint 117151418 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨5844365074, 19327352832⟩, 31, [], 31⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5844365074 19327352832 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 9967 (mod 32768): B = 5879164690 (mod 19327352832), clock 31, endpoint 39282995 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨5879164690, 19327352832⟩, 31, [], 31⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879164690 19327352832 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 10084 (mod 32768): B = 5948174098 (mod 19327352832), clock 31, endpoint 119232290 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨5948174098, 19327352832⟩, 31, [], 31⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5948174098 19327352832 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 10100 (mod 32768): B = 5957611282 (mod 19327352832), clock 31, endpoint 358264379 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨5957611282, 19327352832⟩, 31, [], 31⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5957611282 19327352832 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 10109 (mod 32768): B = 5962919698 (mod 19327352832), clock 31, endpoint 39842624 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨5962919698, 19327352832⟩, 31, [], 31⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5962919698 19327352832 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 10178 (mod 32768): B = 6003617554 (mod 19327352832), clock 31, endpoint 1083092978 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨6003617554, 19327352832⟩, 31, [], 31⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6003617554 19327352832 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 10546 (mod 32768): B = 6220672786 (mod 19327352832), clock 31, endpoint 124694579 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨6220672786, 19327352832⟩, 31, [], 31⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6220672786 19327352832 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 10786 (mod 32768): B = 6362230546 (mod 19327352832), clock 31, endpoint 382596392 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨6362230546, 19327352832⟩, 31, [], 31⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6362230546 19327352832 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 11198 (mod 32768): B = 6605238034 (mod 19327352832), clock 31, endpoint 14711474 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨6605238034, 19327352832⟩, 31, [], 31⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6605238034 19327352832 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 11215 (mod 32768): B = 6615265042 (mod 19327352832), clock 31, endpoint 132604256 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨6615265042, 19327352832⟩, 31, [], 31⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6615265042 19327352832 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 11255 (mod 32768): B = 6638858002 (mod 19327352832), clock 31, endpoint 14786354 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨6638858002, 19327352832⟩, 31, [], 31⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6638858002 19327352832 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 11663 (mod 32768): B = 6879506194 (mod 19327352832), clock 31, endpoint 45967007 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨6879506194, 19327352832⟩, 31, [], 31⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6879506194 19327352832 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 11679 (mod 32768): B = 6888943378 (mod 19327352832), clock 31, endpoint 15343355 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨6888943378, 19327352832⟩, 31, [], 31⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6888943378 19327352832 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 11804 (mod 32768): B = 6962671378 (mod 19327352832), clock 31, endpoint 418704248 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨6962671378, 19327352832⟩, 31, [], 31⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6962671378 19327352832 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 11950 (mod 32768): B = 7048785682 (mod 19327352832), clock 31, endpoint 141294260 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨7048785682, 19327352832⟩, 31, [], 31⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7048785682 19327352832 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 11975 (mod 32768): B = 7063531282 (mod 19327352832), clock 31, endpoint 47196614 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨7063531282, 19327352832⟩, 31, [], 31⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7063531282 19327352832 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 12229 (mod 32768): B = 7213346578 (mod 19327352832), clock 31, endpoint 48197639 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨7213346578, 19327352832⟩, 31, [], 31⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7213346578 19327352832 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 12330 (mod 32768): B = 7272918802 (mod 19327352832), clock 31, endpoint 145787051 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨7272918802, 19327352832⟩, 31, [], 31⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7272918802 19327352832 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 12351 (mod 32768): B = 7285305106 (mod 19327352832), clock 31, endpoint 48678446 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨7285305106, 19327352832⟩, 31, [], 31⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7285305106 19327352832 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 12396 (mod 32768): B = 7311847186 (mod 19327352832), clock 31, endpoint 146567378 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨7311847186, 19327352832⟩, 31, [], 31⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7311847186 19327352832 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 12440 (mod 32768): B = 7337799442 (mod 19327352832), clock 31, endpoint 1323788366 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨7337799442, 19327352832⟩, 31, [], 31⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7337799442 19327352832 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 12511 (mod 32768): B = 7379676946 (mod 19327352832), clock 31, endpoint 443781119 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨7379676946, 19327352832⟩, 31, [], 31⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7379676946 19327352832 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 12640 (mod 32768): B = 7455764242 (mod 19327352832), clock 31, endpoint 16605803 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨7455764242, 19327352832⟩, 31, [], 31⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7455764242 19327352832 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 12652 (mod 32768): B = 7462842130 (mod 19327352832), clock 31, endpoint 448782302 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨7462842130, 19327352832⟩, 31, [], 31⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7462842130 19327352832 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 12886 (mod 32768): B = 7600860946 (mod 19327352832), clock 31, endpoint 152360714 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨7600860946, 19327352832⟩, 31, [], 31⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7600860946 19327352832 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 13063 (mod 32768): B = 7705259794 (mod 19327352832), clock 31, endpoint 154453412 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨7705259794, 19327352832⟩, 31, [], 31⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7705259794 19327352832 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 13284 (mod 32768): B = 7835610898 (mod 19327352832), clock 31, endpoint 52355441 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨7835610898, 19327352832⟩, 31, [], 31⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7835610898 19327352832 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 13319 (mod 32768): B = 7856254738 (mod 19327352832), clock 31, endpoint 17497793 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨7856254738, 19327352832⟩, 31, [], 31⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7856254738 19327352832 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 13388 (mod 32768): B = 7896952594 (mod 19327352832), clock 31, endpoint 52765310 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨7896952594, 19327352832⟩, 31, [], 31⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7896952594 19327352832 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 13573 (mod 32768): B = 8006070034 (mod 19327352832), clock 31, endpoint 17831468 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨8006070034, 19327352832⟩, 31, [], 31⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8006070034 19327352832 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 13586 (mod 32768): B = 8013737746 (mod 19327352832), clock 31, endpoint 53545637 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨8013737746, 19327352832⟩, 31, [], 31⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8013737746 19327352832 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 13628 (mod 32768): B = 8038510354 (mod 19327352832), clock 31, endpoint 161133482 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨8038510354, 19327352832⟩, 31, [], 31⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8038510354 19327352832 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 13722 (mod 32768): B = 8093953810 (mod 19327352832), clock 31, endpoint 486734564 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨8093953810, 19327352832⟩, 31, [], 31⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8093953810 19327352832 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 13839 (mod 32768): B = 8162963218 (mod 19327352832), clock 31, endpoint 163628162 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨8162963218, 19327352832⟩, 31, [], 31⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8162963218 19327352832 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 13884 (mod 32768): B = 8189505298 (mod 19327352832), clock 31, endpoint 18240023 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨8189505298, 19327352832⟩, 31, [], 31⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189505298 19327352832 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 14415 (mod 32768): B = 8502701842 (mod 19327352832), clock 31, endpoint 56812763 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨8502701842, 19327352832⟩, 31, [], 31⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8502701842 19327352832 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 14448 (mod 32768): B = 8522166034 (mod 19327352832), clock 31, endpoint 170828453 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨8522166034, 19327352832⟩, 31, [], 31⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8522166034 19327352832 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 14704 (mod 32768): B = 8673160978 (mod 19327352832), clock 31, endpoint 19317242 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨8673160978, 19327352832⟩, 31, [], 31⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8673160978 19327352832 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 14818 (mod 32768): B = 8740400914 (mod 19327352832), clock 31, endpoint 175203011 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨8740400914, 19327352832⟩, 31, [], 31⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740400914 19327352832 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 15060 (mod 32768): B = 8883138322 (mod 19327352832), clock 31, endpoint 178064210 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨8883138322, 19327352832⟩, 31, [], 31⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8883138322 19327352832 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 15141 (mod 32768): B = 8930914066 (mod 19327352832), clock 31, endpoint 59673962 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨8930914066, 19327352832⟩, 31, [], 31⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8930914066 19327352832 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 15150 (mod 32768): B = 8936222482 (mod 19327352832), clock 31, endpoint 59709431 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨8936222482, 19327352832⟩, 31, [], 31⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8936222482 19327352832 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 15503 (mod 32768): B = 9144430354 (mod 19327352832), clock 31, endpoint 183301859 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨9144430354, 19327352832⟩, 31, [], 31⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9144430354 19327352832 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 15659 (mod 32768): B = 9236442898 (mod 19327352832), clock 31, endpoint 61715423 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨9236442898, 19327352832⟩, 31, [], 31⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9236442898 19327352832 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 16144 (mod 32768): B = 9522507538 (mod 19327352832), clock 31, endpoint 190880489 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨9522507538, 19327352832⟩, 31, [], 31⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9522507538 19327352832 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 16427 (mod 32768): B = 9689427730 (mod 19327352832), clock 31, endpoint 194226437 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨9689427730, 19327352832⟩, 31, [], 31⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9689427730 19327352832 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 16618 (mod 32768): B = 9802084114 (mod 19327352832), clock 31, endpoint 196484654 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨9802084114, 19327352832⟩, 31, [], 31⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9802084114 19327352832 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 16808 (mod 32768): B = 9914150674 (mod 19327352832), clock 31, endpoint 5365738343 + 10460353203 z. -/
def route118 : Chain :=
  ⟨⟨9914150674, 19327352832⟩, 31, [], 31⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9914150674 19327352832 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 17016 (mod 32768): B = 10036834066 (mod 19327352832), clock 31, endpoint 67063421 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨10036834066, 19327352832⟩, 31, [], 31⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10036834066 19327352832 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 17114 (mod 32768): B = 10094636818 (mod 19327352832), clock 31, endpoint 607046786 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨10094636818, 19327352832⟩, 31, [], 31⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10094636818 19327352832 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 17120 (mod 32768): B = 10098175762 (mod 19327352832), clock 31, endpoint 67473290 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨10098175762, 19327352832⟩, 31, [], 31⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10098175762 19327352832 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 17205 (mod 32768): B = 10148310802 (mod 19327352832), clock 31, endpoint 67808279 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨10148310802, 19327352832⟩, 31, [], 31⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10148310802 19327352832 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 17247 (mod 32768): B = 10173083410 (mod 19327352832), clock 31, endpoint 203921408 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨10173083410, 19327352832⟩, 31, [], 31⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10173083410 19327352832 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 17277 (mod 32768): B = 10190778130 (mod 19327352832), clock 31, endpoint 22697345 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨10190778130, 19327352832⟩, 31, [], 31⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10190778130 19327352832 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 17360 (mod 32768): B = 10239733522 (mod 19327352832), clock 31, endpoint 205257422 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨10239733522, 19327352832⟩, 31, [], 31⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10239733522 19327352832 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 17503 (mod 32768): B = 10324078354 (mod 19327352832), clock 31, endpoint 22994237 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨10324078354, 19327352832⟩, 31, [], 31⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10324078354 19327352832 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 17548 (mod 32768): B = 10350620434 (mod 19327352832), clock 31, endpoint 207480170 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨10350620434, 19327352832⟩, 31, [], 31⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10350620434 19327352832 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 17616 (mod 32768): B = 10390728466 (mod 19327352832), clock 31, endpoint 23142683 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨10390728466, 19327352832⟩, 31, [], 31⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10390728466 19327352832 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 17949 (mod 32768): B = 10587139858 (mod 19327352832), clock 31, endpoint 70740416 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨10587139858, 19327352832⟩, 31, [], 31⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10587139858 19327352832 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 18012 (mod 32768): B = 10624298770 (mod 19327352832), clock 31, endpoint 23662901 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨10624298770, 19327352832⟩, 31, [], 31⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10624298770 19327352832 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 18109 (mod 32768): B = 10681511698 (mod 19327352832), clock 31, endpoint 642338849 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨10681511698, 19327352832⟩, 31, [], 31⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10681511698 19327352832 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 18364 (mod 32768): B = 10831916818 (mod 19327352832), clock 31, endpoint 72375950 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨10831916818, 19327352832⟩, 31, [], 31⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10831916818 19327352832 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 18484 (mod 32768): B = 10902695698 (mod 19327352832), clock 31, endpoint 218546624 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨10902695698, 19327352832⟩, 31, [], 31⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10902695698 19327352832 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 18635 (mod 32768): B = 10991759122 (mod 19327352832), clock 31, endpoint 24481325 + 43046721 z. -/
def route134 : Chain :=
  ⟨⟨10991759122, 19327352832⟩, 31, [], 31⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10991759122 19327352832 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 18647 (mod 32768): B = 10998837010 (mod 19327352832), clock 31, endpoint 73491266 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨10998837010, 19327352832⟩, 31, [], 31⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10998837010 19327352832 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 18760 (mod 32768): B = 11065487122 (mod 19327352832), clock 31, endpoint 73936604 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨11065487122, 19327352832⟩, 31, [], 31⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11065487122 19327352832 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 18943 (mod 32768): B = 11173424914 (mod 19327352832), clock 31, endpoint 223973444 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨11173424914, 19327352832⟩, 31, [], 31⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11173424914 19327352832 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 19106 (mod 32768): B = 11269566226 (mod 19327352832), clock 31, endpoint 225900614 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨11269566226, 19327352832⟩, 31, [], 31⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11269566226 19327352832 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 19143 (mod 32768): B = 11291389714 (mod 19327352832), clock 31, endpoint 25148675 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨11291389714, 19327352832⟩, 31, [], 31⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11291389714 19327352832 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 19306 (mod 32768): B = 11387531026 (mod 19327352832), clock 31, endpoint 76088414 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨11387531026, 19327352832⟩, 31, [], 31⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11387531026 19327352832 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 19354 (mod 32768): B = 11415842578 (mod 19327352832), clock 31, endpoint 2059494761 + 3486784401 z. -/
def route141 : Chain :=
  ⟨⟨11415842578, 19327352832⟩, 31, [], 31⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11415842578 19327352832 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 19552 (mod 32768): B = 11532627730 (mod 19327352832), clock 31, endpoint 77057912 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨11532627730, 19327352832⟩, 31, [], 31⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11532627730 19327352832 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 19802 (mod 32768): B = 11680083730 (mod 19327352832), clock 31, endpoint 702388547 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨11680083730, 19327352832⟩, 31, [], 31⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11680083730 19327352832 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 19991 (mod 32768): B = 11791560466 (mod 19327352832), clock 31, endpoint 26262677 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨11791560466, 19327352832⟩, 31, [], 31⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11791560466 19327352832 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 20116 (mod 32768): B = 11865288466 (mod 19327352832), clock 31, endpoint 713525942 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨11865288466, 19327352832⟩, 31, [], 31⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11865288466 19327352832 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 20159 (mod 32768): B = 11890650898 (mod 19327352832), clock 31, endpoint 238350377 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨11890650898, 19327352832⟩, 31, [], 31⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11890650898 19327352832 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 20415 (mod 32768): B = 12041645842 (mod 19327352832), clock 31, endpoint 26819678 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨12041645842, 19327352832⟩, 31, [], 31⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12041645842 19327352832 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 20682 (mod 32768): B = 12199128850 (mod 19327352832), clock 31, endpoint 81511292 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨12199128850, 19327352832⟩, 31, [], 31⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12199128850 19327352832 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 20696 (mod 32768): B = 12207386386 (mod 19327352832), clock 31, endpoint 244699400 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨12207386386, 19327352832⟩, 31, [], 31⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12207386386 19327352832 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 20748 (mod 32768): B = 12238057234 (mod 19327352832), clock 31, endpoint 81771401 + 129140163 z. -/
def route150 : Chain :=
  ⟨⟨12238057234, 19327352832⟩, 31, [], 31⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12238057234 19327352832 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 20837 (mod 32768): B = 12290551570 (mod 19327352832), clock 31, endpoint 2217298151 + 3486784401 z. -/
def route151 : Chain :=
  ⟨⟨12290551570, 19327352832⟩, 31, [], 31⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12290551570 19327352832 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 21037 (mod 32768): B = 12408516370 (mod 19327352832), clock 31, endpoint 27636788 + 43046721 z. -/
def route152 : Chain :=
  ⟨⟨12408516370, 19327352832⟩, 31, [], 31⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12408516370 19327352832 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 21192 (mod 32768): B = 12499939090 (mod 19327352832), clock 31, endpoint 83521226 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨12499939090, 19327352832⟩, 31, [], 31⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12499939090 19327352832 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 21586 (mod 32768): B = 12732329746 (mod 19327352832), clock 31, endpoint 6890993696 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨12732329746, 19327352832⟩, 31, [], 31⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12732329746 19327352832 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 21718 (mod 32768): B = 12810186514 (mod 19327352832), clock 31, endpoint 770347928 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨12810186514, 19327352832⟩, 31, [], 31⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12810186514 19327352832 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 21742 (mod 32768): B = 12824342290 (mod 19327352832), clock 31, endpoint 257066399 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨12824342290, 19327352832⟩, 31, [], 31⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12824342290 19327352832 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 21794 (mod 32768): B = 12855013138 (mod 19327352832), clock 31, endpoint 85893734 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨12855013138, 19327352832⟩, 31, [], 31⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12855013138 19327352832 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 21902 (mod 32768): B = 12918714130 (mod 19327352832), clock 31, endpoint 258958100 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨12918714130, 19327352832⟩, 31, [], 31⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12918714130 19327352832 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 22096 (mod 32768): B = 13033139986 (mod 19327352832), clock 31, endpoint 87083930 + 129140163 z. -/
def route159 : Chain :=
  ⟨⟨13033139986, 19327352832⟩, 31, [], 31⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13033139986 19327352832 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 22282 (mod 32768): B = 13142847250 (mod 19327352832), clock 31, endpoint 263450891 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨13142847250, 19327352832⟩, 31, [], 31⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13142847250 19327352832 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 22350 (mod 32768): B = 13182955282 (mod 19327352832), clock 31, endpoint 88084955 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨13182955282, 19327352832⟩, 31, [], 31⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13182955282 19327352832 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 22812 (mod 32768): B = 13455453970 (mod 19327352832), clock 31, endpoint 89905718 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨13455453970, 19327352832⟩, 31, [], 31⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13455453970 19327352832 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 22845 (mod 32768): B = 13474918162 (mod 19327352832), clock 31, endpoint 270107318 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨13474918162, 19327352832⟩, 31, [], 31⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13474918162 19327352832 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 23000 (mod 32768): B = 13566340882 (mod 19327352832), clock 31, endpoint 815819708 + 1162261467 z. -/
def route164 : Chain :=
  ⟨⟨13566340882, 19327352832⟩, 31, [], 31⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13566340882 19327352832 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 23101 (mod 32768): B = 13625913106 (mod 19327352832), clock 31, endpoint 30348227 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨13625913106, 19327352832⟩, 31, [], 31⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13625913106 19327352832 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 23146 (mod 32768): B = 13652455186 (mod 19327352832), clock 31, endpoint 273666080 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨13652455186, 19327352832⟩, 31, [], 31⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13652455186 19327352832 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 23170 (mod 32768): B = 13666610962 (mod 19327352832), clock 31, endpoint 91316612 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨13666610962, 19327352832⟩, 31, [], 31⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13666610962 19327352832 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 23858 (mod 32768): B = 14072409874 (mod 19327352832), clock 31, endpoint 94028051 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨14072409874, 19327352832⟩, 31, [], 31⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14072409874 19327352832 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 24046 (mod 32768): B = 14183296786 (mod 19327352832), clock 31, endpoint 852920705 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨14183296786, 19327352832⟩, 31, [], 31⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14183296786 19327352832 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 24148 (mod 32768): B = 14243458834 (mod 19327352832), clock 31, endpoint 285512861 + 387420489 z. -/
def route170 : Chain :=
  ⟨⟨14243458834, 19327352832⟩, 31, [], 31⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14243458834 19327352832 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 24235 (mod 32768): B = 14294773522 (mod 19327352832), clock 31, endpoint 95513825 + 129140163 z. -/
def route171 : Chain :=
  ⟨⟨14294773522, 19327352832⟩, 31, [], 31⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14294773522 19327352832 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 24541 (mod 32768): B = 14475259666 (mod 19327352832), clock 31, endpoint 290159354 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨14475259666, 19327352832⟩, 31, [], 31⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14475259666 19327352832 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 24770 (mod 32768): B = 14610329362 (mod 19327352832), clock 31, endpoint 292866851 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨14610329362, 19327352832⟩, 31, [], 31⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14610329362 19327352832 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 24824 (mod 32768): B = 14642179858 (mod 19327352832), clock 31, endpoint 293505302 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨14642179858, 19327352832⟩, 31, [], 31⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14642179858 19327352832 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 24895 (mod 32768): B = 14684057362 (mod 19327352832), clock 31, endpoint 98114915 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨14684057362, 19327352832⟩, 31, [], 31⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14684057362 19327352832 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 25080 (mod 32768): B = 14793174802 (mod 19327352832), clock 31, endpoint 32948003 + 43046721 z. -/
def route176 : Chain :=
  ⟨⟨14793174802, 19327352832⟩, 31, [], 31⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14793174802 19327352832 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 25205 (mod 32768): B = 14866902802 (mod 19327352832), clock 31, endpoint 8046267698 + 10460353203 z. -/
def route177 : Chain :=
  ⟨⟨14866902802, 19327352832⟩, 31, [], 31⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14866902802 19327352832 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 25404 (mod 32768): B = 14984277778 (mod 19327352832), clock 31, endpoint 100120907 + 129140163 z. -/
def route178 : Chain :=
  ⟨⟨14984277778, 19327352832⟩, 31, [], 31⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14984277778 19327352832 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 25413 (mod 32768): B = 14989586194 (mod 19327352832), clock 31, endpoint 100156376 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨14989586194, 19327352832⟩, 31, [], 31⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14989586194 19327352832 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 25517 (mod 32768): B = 15050927890 (mod 19327352832), clock 31, endpoint 100566245 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨15050927890, 19327352832⟩, 31, [], 31⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15050927890 19327352832 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 25634 (mod 32768): B = 15119937298 (mod 19327352832), clock 31, endpoint 303082040 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨15119937298, 19327352832⟩, 31, [], 31⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15119937298 19327352832 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 25714 (mod 32768): B = 15167123218 (mod 19327352832), clock 31, endpoint 912083672 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨15167123218, 19327352832⟩, 31, [], 31⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15167123218 19327352832 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 25757 (mod 32768): B = 15192485650 (mod 19327352832), clock 31, endpoint 304536287 + 387420489 z. -/
def route183 : Chain :=
  ⟨⟨15192485650, 19327352832⟩, 31, [], 31⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15192485650 19327352832 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 25882 (mod 32768): B = 15266213650 (mod 19327352832), clock 31, endpoint 306014177 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨15266213650, 19327352832⟩, 31, [], 31⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15266213650 19327352832 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 26013 (mod 32768): B = 15343480594 (mod 19327352832), clock 31, endpoint 34173668 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨15343480594, 19327352832⟩, 31, [], 31⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15343480594 19327352832 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 26058 (mod 32768): B = 15370022674 (mod 19327352832), clock 31, endpoint 308095049 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨15370022674, 19327352832⟩, 31, [], 31⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15370022674 19327352832 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 26224 (mod 32768): B = 15467933458 (mod 19327352832), clock 31, endpoint 103352564 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨15467933458, 19327352832⟩, 31, [], 31⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15467933458 19327352832 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 26635 (mod 32768): B = 15710351122 (mod 19327352832), clock 31, endpoint 34990778 + 43046721 z. -/
def route188 : Chain :=
  ⟨⟨15710351122, 19327352832⟩, 31, [], 31⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15710351122 19327352832 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 26720 (mod 32768): B = 15760486162 (mod 19327352832), clock 31, endpoint 35102441 + 43046721 z. -/
def route189 : Chain :=
  ⟨⟨15760486162, 19327352832⟩, 31, [], 31⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15760486162 19327352832 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 26748 (mod 32768): B = 15777001234 (mod 19327352832), clock 31, endpoint 35139224 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨15777001234, 19327352832⟩, 31, [], 31⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15777001234 19327352832 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 26903 (mod 32768): B = 15868423954 (mod 19327352832), clock 31, endpoint 106028534 + 129140163 z. -/
def route191 : Chain :=
  ⟨⟨15868423954, 19327352832⟩, 31, [], 31⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15868423954 19327352832 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 27157 (mod 32768): B = 16018239250 (mod 19327352832), clock 31, endpoint 107029559 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨16018239250, 19327352832⟩, 31, [], 31⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16018239250 19327352832 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 27162 (mod 32768): B = 16021188370 (mod 19327352832), clock 31, endpoint 963443369 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨16021188370, 19327352832⟩, 31, [], 31⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16021188370 19327352832 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 27255 (mod 32768): B = 16076042002 (mod 19327352832), clock 31, endpoint 2900226080 + 3486784401 z. -/
def route194 : Chain :=
  ⟨⟨16076042002, 19327352832⟩, 31, [], 31⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16076042002 19327352832 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 27316 (mod 32768): B = 16112021266 (mod 19327352832), clock 31, endpoint 968905658 + 1162261467 z. -/
def route195 : Chain :=
  ⟨⟨16112021266, 19327352832⟩, 31, [], 31⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16112021266 19327352832 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 27340 (mod 32768): B = 16126177042 (mod 19327352832), clock 31, endpoint 323252309 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨16126177042, 19327352832⟩, 31, [], 31⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16126177042 19327352832 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 27500 (mod 32768): B = 16220548882 (mod 19327352832), clock 31, endpoint 325144010 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨16220548882, 19327352832⟩, 31, [], 31⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16220548882 19327352832 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 27568 (mod 32768): B = 16260656914 (mod 19327352832), clock 31, endpoint 36216443 + 43046721 z. -/
def route198 : Chain :=
  ⟨⟨16260656914, 19327352832⟩, 31, [], 31⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16260656914 19327352832 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 27723 (mod 32768): B = 16352079634 (mod 19327352832), clock 31, endpoint 109260191 + 129140163 z. -/
def route199 : Chain :=
  ⟨⟨16352079634, 19327352832⟩, 31, [], 31⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16352079634 19327352832 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 27879 (mod 32768): B = 16444092178 (mod 19327352832), clock 31, endpoint 36624998 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨16444092178, 19327352832⟩, 31, [], 31⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16444092178 19327352832 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 27948 (mod 32768): B = 16484790034 (mod 19327352832), clock 31, endpoint 110146925 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨16484790034, 19327352832⟩, 31, [], 31⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16484790034 19327352832 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 27949 (mod 32768): B = 16485379858 (mod 19327352832), clock 31, endpoint 110150867 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨16485379858, 19327352832⟩, 31, [], 31⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16485379858 19327352832 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 27990 (mod 32768): B = 16509562642 (mod 19327352832), clock 31, endpoint 330937346 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨16509562642, 19327352832⟩, 31, [], 31⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16509562642 19327352832 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 28203 (mod 32768): B = 16635195154 (mod 19327352832), clock 31, endpoint 111151892 + 129140163 z. -/
def route204 : Chain :=
  ⟨⟨16635195154, 19327352832⟩, 31, [], 31⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16635195154 19327352832 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 28316 (mod 32768): B = 16701845266 (mod 19327352832), clock 31, endpoint 111597230 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨16701845266, 19327352832⟩, 31, [], 31⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16701845266 19327352832 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 28360 (mod 32768): B = 16727797522 (mod 19327352832), clock 31, endpoint 37256879 + 43046721 z. -/
def route206 : Chain :=
  ⟨⟨16727797522, 19327352832⟩, 31, [], 31⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16727797522 19327352832 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 28546 (mod 32768): B = 16837504786 (mod 19327352832), clock 31, endpoint 337511009 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨16837504786, 19327352832⟩, 31, [], 31⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16837504786 19327352832 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 28859 (mod 32768): B = 17022119698 (mod 19327352832), clock 31, endpoint 12637469 + 14348907 z. -/
def route208 : Chain :=
  ⟨⟨17022119698, 19327352832⟩, 31, [], 31⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17022119698 19327352832 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 29023 (mod 32768): B = 17118850834 (mod 19327352832), clock 31, endpoint 114383549 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨17118850834, 19327352832⟩, 31, [], 31⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17118850834 19327352832 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 29032 (mod 32768): B = 17124159250 (mod 19327352832), clock 31, endpoint 114419018 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨17124159250, 19327352832⟩, 31, [], 31⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17124159250 19327352832 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 29093 (mod 32768): B = 17160138514 (mod 19327352832), clock 31, endpoint 343978265 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨17160138514, 19327352832⟩, 31, [], 31⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17160138514 19327352832 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 29136 (mod 32768): B = 17185500946 (mod 19327352832), clock 31, endpoint 114828887 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨17185500946, 19327352832⟩, 31, [], 31⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17185500946 19327352832 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 29208 (mod 32768): B = 17227968274 (mod 19327352832), clock 31, endpoint 38370881 + 43046721 z. -/
def route213 : Chain :=
  ⟨⟨17227968274, 19327352832⟩, 31, [], 31⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17227968274 19327352832 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 29456 (mod 32768): B = 17374244626 (mod 19327352832), clock 31, endpoint 116090021 + 129140163 z. -/
def route214 : Chain :=
  ⟨⟨17374244626, 19327352832⟩, 31, [], 31⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17374244626 19327352832 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 29460 (mod 32768): B = 17376603922 (mod 19327352832), clock 31, endpoint 3134856188 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨17376603922, 19327352832⟩, 31, [], 31⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17376603922 19327352832 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 29547 (mod 32768): B = 17427918610 (mod 19327352832), clock 31, endpoint 38816219 + 43046721 z. -/
def route216 : Chain :=
  ⟨⟨17427918610, 19327352832⟩, 31, [], 31⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17427918610 19327352832 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 29560 (mod 32768): B = 17435586322 (mod 19327352832), clock 31, endpoint 116499890 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨17435586322, 19327352832⟩, 31, [], 31⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17435586322 19327352832 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 29589 (mod 32768): B = 17452691218 (mod 19327352832), clock 31, endpoint 116614181 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨17452691218, 19327352832⟩, 31, [], 31⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17452691218 19327352832 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 29636 (mod 32768): B = 17480412946 (mod 19327352832), clock 31, endpoint 350398226 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨17480412946, 19327352832⟩, 31, [], 31⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17480412946 19327352832 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 29644 (mod 32768): B = 17485131538 (mod 19327352832), clock 31, endpoint 1051478435 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨17485131538, 19327352832⟩, 31, [], 31⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17485131538 19327352832 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 29738 (mod 32768): B = 17540574994 (mod 19327352832), clock 31, endpoint 1054812557 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨17540574994, 19327352832⟩, 31, [], 31⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17540574994 19327352832 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 29831 (mod 32768): B = 17595428626 (mod 19327352832), clock 31, endpoint 39189305 + 43046721 z. -/
def route222 : Chain :=
  ⟨⟨17595428626, 19327352832⟩, 31, [], 31⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17595428626 19327352832 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 30191 (mod 32768): B = 17807765266 (mod 19327352832), clock 31, endpoint 118986689 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨17807765266, 19327352832⟩, 31, [], 31⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17807765266 19327352832 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 30367 (mod 32768): B = 17911574290 (mod 19327352832), clock 31, endpoint 39893438 + 43046721 z. -/
def route224 : Chain :=
  ⟨⟨17911574290, 19327352832⟩, 31, [], 31⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17911574290 19327352832 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 30436 (mod 32768): B = 17952272146 (mod 19327352832), clock 31, endpoint 119952245 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨17952272146, 19327352832⟩, 31, [], 31⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17952272146 19327352832 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 30493 (mod 32768): B = 17985892114 (mod 19327352832), clock 31, endpoint 120176885 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨17985892114, 19327352832⟩, 31, [], 31⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17985892114 19327352832 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 30858 (mod 32768): B = 18201177874 (mod 19327352832), clock 31, endpoint 364846097 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨18201177874, 19327352832⟩, 31, [], 31⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18201177874 19327352832 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 31115 (mod 32768): B = 18352762642 (mod 19327352832), clock 31, endpoint 122628215 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨18352762642, 19327352832⟩, 31, [], 31⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18352762642 19327352832 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 31124 (mod 32768): B = 18358071058 (mod 19327352832), clock 31, endpoint 122663684 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨18358071058, 19327352832⟩, 31, [], 31⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18358071058 19327352832 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 31159 (mod 32768): B = 18378714898 (mod 19327352832), clock 31, endpoint 40933874 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨18378714898, 19327352832⟩, 31, [], 31⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18378714898 19327352832 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 31354 (mod 32768): B = 18493730578 (mod 19327352832), clock 31, endpoint 1112131115 + 1162261467 z. -/
def route231 : Chain :=
  ⟨⟨18493730578, 19327352832⟩, 31, [], 31⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18493730578 19327352832 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 31397 (mod 32768): B = 18519093010 (mod 19327352832), clock 31, endpoint 1113656303 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨18519093010, 19327352832⟩, 31, [], 31⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18519093010 19327352832 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 31502 (mod 32768): B = 18581024530 (mod 19327352832), clock 31, endpoint 372460196 + 387420489 z. -/
def route233 : Chain :=
  ⟨⟨18581024530, 19327352832⟩, 31, [], 31⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18581024530 19327352832 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 31722 (mod 32768): B = 18710785810 (mod 19327352832), clock 31, endpoint 375061286 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨18710785810, 19327352832⟩, 31, [], 31⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18710785810 19327352832 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 31935 (mod 32768): B = 18836418322 (mod 19327352832), clock 31, endpoint 125859872 + 129140163 z. -/
def route235 : Chain :=
  ⟨⟨18836418322, 19327352832⟩, 31, [], 31⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18836418322 19327352832 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 32138 (mod 32768): B = 18956152594 (mod 19327352832), clock 31, endpoint 1139939129 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨18956152594, 19327352832⟩, 31, [], 31⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18956152594 19327352832 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 32226 (mod 32768): B = 19008057106 (mod 19327352832), clock 31, endpoint 1143060437 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨19008057106, 19327352832⟩, 31, [], 31⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19008057106 19327352832 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 32255 (mod 32768): B = 19025162002 (mod 19327352832), clock 31, endpoint 127121006 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨19025162002, 19327352832⟩, 31, [], 31⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19025162002 19327352832 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 32302 (mod 32768): B = 19052883730 (mod 19327352832), clock 31, endpoint 127306235 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨19052883730, 19327352832⟩, 31, [], 31⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19052883730 19327352832 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 32724 (mod 32768): B = 19301789458 (mod 19327352832), clock 31, endpoint 386908067 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨19301789458, 19327352832⟩, 31, [], 31⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19301789458 19327352832 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 32740 (mod 32768): B = 19311226642 (mod 19327352832), clock 31, endpoint 387097238 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨19311226642, 19327352832⟩, 31, [], 31⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19311226642 19327352832 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 32743 (mod 32768): B = 19312996114 (mod 19327352832), clock 31, endpoint 43014746 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨19312996114, 19327352832⟩, 31, [], 31⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19312996114 19327352832 :=
  path (face J) hinv route242 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10Depth15
