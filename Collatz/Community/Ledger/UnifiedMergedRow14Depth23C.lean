import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 C: 2279 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23C
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1137903 (mod 8388608): B = 10738601848594 (mod 79164837199872), clock 43, endpoint 38311180193 + 282429536481 z. -/
def route0 : Chain :=
  ⟨⟨10738601848594, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10738601848594 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1138025 (mod 8388608): B = 10739753185042 (mod 79164837199872), clock 43, endpoint 1419084731 + 10460353203 z. -/
def route1 : Chain :=
  ⟨⟨10739753185042, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10739753185042 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1138116 (mod 8388608): B = 10740611968786 (mod 79164837199872), clock 43, endpoint 114955054562 + 847288609443 z. -/
def route2 : Chain :=
  ⟨⟨10740611968786, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10740611968786 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1138788 (mod 8388608): B = 10746953756434 (mod 79164837199872), clock 43, endpoint 12780325523 + 94143178827 z. -/
def route3 : Chain :=
  ⟨⟨10746953756434, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10746953756434 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1138839 (mod 8388608): B = 10747435052818 (mod 79164837199872), clock 43, endpoint 38342693648 + 282429536481 z. -/
def route4 : Chain :=
  ⟨⟨10747435052818, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10747435052818 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1138991 (mod 8388608): B = 10748869504786 (mod 79164837199872), clock 43, endpoint 4260867914 + 31381059609 z. -/
def route5 : Chain :=
  ⟨⟨10748869504786, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10748869504786 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1139572 (mod 8388608): B = 10754352508690 (mod 79164837199872), clock 43, endpoint 345306352097 + 2541865828329 z. -/
def route6 : Chain :=
  ⟨⟨10754352508690, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10754352508690 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1139859 (mod 8388608): B = 10757060980498 (mod 79164837199872), clock 43, endpoint 38377035236 + 282429536481 z. -/
def route7 : Chain :=
  ⟨⟨10757060980498, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10757060980498 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1139869 (mod 8388608): B = 10757155352338 (mod 79164837199872), clock 43, endpoint 4264152437 + 31381059609 z. -/
def route8 : Chain :=
  ⟨⟨10757155352338, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10757155352338 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1140039 (mod 8388608): B = 10758759673618 (mod 79164837199872), clock 43, endpoint 115149286550 + 847288609443 z. -/
def route9 : Chain :=
  ⟨⟨10758759673618, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10758759673618 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1140231 (mod 8388608): B = 10760571612946 (mod 79164837199872), clock 43, endpoint 38389559816 + 282429536481 z. -/
def route10 : Chain :=
  ⟨⟨10760571612946, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10760571612946 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1140591 (mod 8388608): B = 10763968999186 (mod 79164837199872), clock 43, endpoint 474094820 + 3486784401 z. -/
def route11 : Chain :=
  ⟨⟨10763968999186, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10763968999186 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1140701 (mod 8388608): B = 10765007089426 (mod 79164837199872), clock 43, endpoint 115216151645 + 847288609443 z. -/
def route12 : Chain :=
  ⟨⟨10765007089426, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10765007089426 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1140924 (mod 8388608): B = 10767111581458 (mod 79164837199872), clock 43, endpoint 115238675684 + 847288609443 z. -/
def route13 : Chain :=
  ⟨⟨10767111581458, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10767111581458 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1141042 (mod 8388608): B = 10768225169170 (mod 79164837199872), clock 43, endpoint 345751782707 + 2541865828329 z. -/
def route14 : Chain :=
  ⟨⟨10768225169170, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10768225169170 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1141468 (mod 8388608): B = 10772245409554 (mod 79164837199872), clock 43, endpoint 12810402470 + 94143178827 z. -/
def route15 : Chain :=
  ⟨⟨10772245409554, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10772245409554 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1141615 (mod 8388608): B = 10773632675602 (mod 79164837199872), clock 43, endpoint 1423561358 + 10460353203 z. -/
def route16 : Chain :=
  ⟨⟨10773632675602, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10773632675602 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1141988 (mod 8388608): B = 10777152745234 (mod 79164837199872), clock 43, endpoint 115346144657 + 847288609443 z. -/
def route17 : Chain :=
  ⟨⟨10777152745234, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10777152745234 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1142180 (mod 8388608): B = 10778964684562 (mod 79164837199872), clock 43, endpoint 38455179185 + 282429536481 z. -/
def route18 : Chain :=
  ⟨⟨10778964684562, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10778964684562 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1142243 (mod 8388608): B = 10779559227154 (mod 79164837199872), clock 43, endpoint 115371900848 + 847288609443 z. -/
def route19 : Chain :=
  ⟨⟨10779559227154, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10779559227154 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1142583 (mod 8388608): B = 10782767869714 (mod 79164837199872), clock 43, endpoint 12822915827 + 94143178827 z. -/
def route20 : Chain :=
  ⟨⟨10782767869714, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10782767869714 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1142749 (mod 8388608): B = 10784334442258 (mod 79164837199872), clock 43, endpoint 38474336405 + 282429536481 z. -/
def route21 : Chain :=
  ⟨⟨10784334442258, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10784334442258 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1142983 (mod 8388608): B = 10786542743314 (mod 79164837199872), clock 43, endpoint 38482214771 + 282429536481 z. -/
def route22 : Chain :=
  ⟨⟨10786542743314, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10786542743314 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 1143313 (mod 8388608): B = 10789657014034 (mod 79164837199872), clock 43, endpoint 12831108428 + 94143178827 z. -/
def route23 : Chain :=
  ⟨⟨10789657014034, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10789657014034 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 1143330 (mod 8388608): B = 10789817446162 (mod 79164837199872), clock 43, endpoint 38493897644 + 282429536481 z. -/
def route24 : Chain :=
  ⟨⟨10789817446162, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10789817446162 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 1143364 (mod 8388608): B = 10790138310418 (mod 79164837199872), clock 43, endpoint 38495042363 + 282429536481 z. -/
def route25 : Chain :=
  ⟨⟨10790138310418, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10790138310418 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 1143868 (mod 8388608): B = 10794894651154 (mod 79164837199872), clock 43, endpoint 115536033443 + 847288609443 z. -/
def route26 : Chain :=
  ⟨⟨10794894651154, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10794894651154 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 1144274 (mod 8388608): B = 10798726147858 (mod 79164837199872), clock 43, endpoint 115577041340 + 847288609443 z. -/
def route27 : Chain :=
  ⟨⟨10798726147858, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10798726147858 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 1144415 (mod 8388608): B = 10800056790802 (mod 79164837199872), clock 43, endpoint 38530427672 + 282429536481 z. -/
def route28 : Chain :=
  ⟨⟨10800056790802, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10800056790802 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 1144448 (mod 8388608): B = 10800368217874 (mod 79164837199872), clock 43, endpoint 115594616153 + 847288609443 z. -/
def route29 : Chain :=
  ⟨⟨10800368217874, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10800368217874 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 1144460 (mod 8388608): B = 10800481464082 (mod 79164837199872), clock 43, endpoint 115595828210 + 847288609443 z. -/
def route30 : Chain :=
  ⟨⟨10800481464082, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10800481464082 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 1144530 (mod 8388608): B = 10801142066962 (mod 79164837199872), clock 43, endpoint 115602898538 + 847288609443 z. -/
def route31 : Chain :=
  ⟨⟨10801142066962, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10801142066962 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 1144578 (mod 8388608): B = 10801595051794 (mod 79164837199872), clock 43, endpoint 12845305196 + 94143178827 z. -/
def route32 : Chain :=
  ⟨⟨10801595051794, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10801595051794 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 1144681 (mod 8388608): B = 10802567081746 (mod 79164837199872), clock 43, endpoint 4282153715 + 31381059609 z. -/
def route33 : Chain :=
  ⟨⟨10802567081746, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10802567081746 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 1145195 (mod 8388608): B = 10807417794322 (mod 79164837199872), clock 43, endpoint 12852229628 + 94143178827 z. -/
def route34 : Chain :=
  ⟨⟨10807417794322, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10807417794322 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 1145259 (mod 8388608): B = 10808021774098 (mod 79164837199872), clock 43, endpoint 38558843648 + 282429536481 z. -/
def route35 : Chain :=
  ⟨⟨10808021774098, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10808021774098 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 1145313 (mod 8388608): B = 10808531382034 (mod 79164837199872), clock 43, endpoint 347045955590 + 2541865828329 z. -/
def route36 : Chain :=
  ⟨⟨10808531382034, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10808531382034 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 1145719 (mod 8388608): B = 10812362878738 (mod 79164837199872), clock 43, endpoint 38574331031 + 282429536481 z. -/
def route37 : Chain :=
  ⟨⟨10812362878738, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10812362878738 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 1145752 (mod 8388608): B = 10812674305810 (mod 79164837199872), clock 43, endpoint 12858480695 + 94143178827 z. -/
def route38 : Chain :=
  ⟨⟨10812674305810, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10812674305810 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 1146147 (mod 8388608): B = 10816401993490 (mod 79164837199872), clock 43, endpoint 115766223092 + 847288609443 z. -/
def route39 : Chain :=
  ⟨⟨10816401993490, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10816401993490 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 1146249 (mod 8388608): B = 10817364586258 (mod 79164837199872), clock 43, endpoint 12864058397 + 94143178827 z. -/
def route40 : Chain :=
  ⟨⟨10817364586258, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10817364586258 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 1146334 (mod 8388608): B = 10818166746898 (mod 79164837199872), clock 43, endpoint 38595036989 + 282429536481 z. -/
def route41 : Chain :=
  ⟨⟨10818166746898, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10818166746898 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 1146411 (mod 8388608): B = 10818893410066 (mod 79164837199872), clock 43, endpoint 115792888331 + 847288609443 z. -/
def route42 : Chain :=
  ⟨⟨10818893410066, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10818893410066 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 1146447 (mod 8388608): B = 10819233148690 (mod 79164837199872), clock 43, endpoint 12866280500 + 94143178827 z. -/
def route43 : Chain :=
  ⟨⟨10819233148690, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10819233148690 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 1146887 (mod 8388608): B = 10823385509650 (mod 79164837199872), clock 43, endpoint 1430135390 + 10460353203 z. -/
def route44 : Chain :=
  ⟨⟨10823385509650, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10823385509650 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 1146958 (mod 8388608): B = 10824055549714 (mod 79164837199872), clock 43, endpoint 4290671774 + 31381059609 z. -/
def route45 : Chain :=
  ⟨⟨10824055549714, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10824055549714 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 1147298 (mod 8388608): B = 10827264192274 (mod 79164837199872), clock 43, endpoint 38627493158 + 282429536481 z. -/
def route46 : Chain :=
  ⟨⟨10827264192274, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10827264192274 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 1147523 (mod 8388608): B = 10829387558674 (mod 79164837199872), clock 43, endpoint 115905205523 + 847288609443 z. -/
def route47 : Chain :=
  ⟨⟨10829387558674, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10829387558674 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 1148343 (mod 8388608): B = 10837126049554 (mod 79164837199872), clock 43, endpoint 38662676453 + 282429536481 z. -/
def route48 : Chain :=
  ⟨⟨10837126049554, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10837126049554 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 1149293 (mod 8388608): B = 10846091374354 (mod 79164837199872), clock 43, endpoint 1433135603 + 10460353203 z. -/
def route49 : Chain :=
  ⟨⟨10846091374354, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10846091374354 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 1149438 (mod 8388608): B = 10847459766034 (mod 79164837199872), clock 43, endpoint 116098629473 + 847288609443 z. -/
def route50 : Chain :=
  ⟨⟨10847459766034, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10847459766034 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 1149512 (mod 8388608): B = 10848158117650 (mod 79164837199872), clock 43, endpoint 1433408690 + 10460353203 z. -/
def route51 : Chain :=
  ⟨⟨10848158117650, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10848158117650 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 1149537 (mod 8388608): B = 10848394047250 (mod 79164837199872), clock 43, endpoint 38702876312 + 282429536481 z. -/
def route52 : Chain :=
  ⟨⟨10848394047250, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10848394047250 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 1150206 (mod 8388608): B = 10854707523346 (mod 79164837199872), clock 43, endpoint 12908466785 + 94143178827 z. -/
def route53 : Chain :=
  ⟨⟨10854707523346, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10854707523346 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 1150372 (mod 8388608): B = 10856274095890 (mod 79164837199872), clock 43, endpoint 38730989279 + 282429536481 z. -/
def route54 : Chain :=
  ⟨⟨10856274095890, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10856274095890 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 1150396 (mod 8388608): B = 10856500588306 (mod 79164837199872), clock 43, endpoint 38731797317 + 282429536481 z. -/
def route55 : Chain :=
  ⟨⟨10856500588306, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10856500588306 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 1150790 (mod 8388608): B = 10860218838802 (mod 79164837199872), clock 43, endpoint 38745062597 + 282429536481 z. -/
def route56 : Chain :=
  ⟨⟨10860218838802, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10860218838802 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 1150964 (mod 8388608): B = 10861860908818 (mod 79164837199872), clock 43, endpoint 38750920868 + 282429536481 z. -/
def route57 : Chain :=
  ⟨⟨10861860908818, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10861860908818 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 1151127 (mod 8388608): B = 10863399169810 (mod 79164837199872), clock 43, endpoint 38756408789 + 282429536481 z. -/
def route58 : Chain :=
  ⟨⟨10863399169810, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10863399169810 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 1151233 (mod 8388608): B = 10864399511314 (mod 79164837199872), clock 43, endpoint 38759977622 + 282429536481 z. -/
def route59 : Chain :=
  ⟨⟨10864399511314, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10864399511314 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 1151619 (mod 8388608): B = 10868042264338 (mod 79164837199872), clock 43, endpoint 116318920664 + 847288609443 z. -/
def route60 : Chain :=
  ⟨⟨10868042264338, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10868042264338 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 1151649 (mod 8388608): B = 10868325379858 (mod 79164837199872), clock 43, endpoint 38773983602 + 282429536481 z. -/
def route61 : Chain :=
  ⟨⟨10868325379858, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10868325379858 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 1152360 (mod 8388608): B = 10875035217682 (mod 79164837199872), clock 43, endpoint 38797921709 + 282429536481 z. -/
def route62 : Chain :=
  ⟨⟨10875035217682, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10875035217682 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 1152840 (mod 8388608): B = 10879565066002 (mod 79164837199872), clock 43, endpoint 4312675829 + 31381059609 z. -/
def route63 : Chain :=
  ⟨⟨10879565066002, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10879565066002 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 1152991 (mod 8388608): B = 10880990080786 (mod 79164837199872), clock 43, endpoint 12939722120 + 94143178827 z. -/
def route64 : Chain :=
  ⟨⟨10880990080786, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10880990080786 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 1153331 (mod 8388608): B = 10884198723346 (mod 79164837199872), clock 43, endpoint 38830613555 + 282429536481 z. -/
def route65 : Chain :=
  ⟨⟨10884198723346, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10884198723346 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 1153610 (mod 8388608): B = 10886831697682 (mod 79164837199872), clock 43, endpoint 4315556333 + 31381059609 z. -/
def route66 : Chain :=
  ⟨⟨10886831697682, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10886831697682 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 1153652 (mod 8388608): B = 10887228059410 (mod 79164837199872), clock 43, endpoint 12947140352 + 94143178827 z. -/
def route67 : Chain :=
  ⟨⟨10887228059410, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10887228059410 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 1153662 (mod 8388608): B = 10887322431250 (mod 79164837199872), clock 43, endpoint 349575819632 + 2541865828329 z. -/
def route68 : Chain :=
  ⟨⟨10887322431250, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10887322431250 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 1154002 (mod 8388608): B = 10890531073810 (mod 79164837199872), clock 43, endpoint 12951068312 + 94143178827 z. -/
def route69 : Chain :=
  ⟨⟨10890531073810, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10890531073810 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 1154209 (mod 8388608): B = 10892484570898 (mod 79164837199872), clock 43, endpoint 12953391419 + 94143178827 z. -/
def route70 : Chain :=
  ⟨⟨10892484570898, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10892484570898 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 1154210 (mod 8388608): B = 10892494008082 (mod 79164837199872), clock 43, endpoint 12953402642 + 94143178827 z. -/
def route71 : Chain :=
  ⟨⟨10892494008082, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10892494008082 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 1154234 (mod 8388608): B = 10892720500498 (mod 79164837199872), clock 43, endpoint 4317890663 + 31381059609 z. -/
def route72 : Chain :=
  ⟨⟨10892720500498, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10892720500498 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 1155011 (mod 8388608): B = 10900053192466 (mod 79164837199872), clock 43, endpoint 12962392058 + 94143178827 z. -/
def route73 : Chain :=
  ⟨⟨10900053192466, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10900053192466 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 1155603 (mod 8388608): B = 10905640005394 (mod 79164837199872), clock 43, endpoint 116721323282 + 847288609443 z. -/
def route74 : Chain :=
  ⟨⟨10905640005394, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10905640005394 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 1155805 (mod 8388608): B = 10907546316562 (mod 79164837199872), clock 43, endpoint 1441255880 + 10460353203 z. -/
def route75 : Chain :=
  ⟨⟨10907546316562, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10907546316562 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 1155843 (mod 8388608): B = 10907904929554 (mod 79164837199872), clock 43, endpoint 116745564404 + 847288609443 z. -/
def route76 : Chain :=
  ⟨⟨10907904929554, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10907904929554 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 1156045 (mod 8388608): B = 10909811240722 (mod 79164837199872), clock 43, endpoint 4324665458 + 31381059609 z. -/
def route77 : Chain :=
  ⟨⟨10909811240722, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10909811240722 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 1156093 (mod 8388608): B = 10910264225554 (mod 79164837199872), clock 43, endpoint 12974535065 + 94143178827 z. -/
def route78 : Chain :=
  ⟨⟨10910264225554, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10910264225554 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 1156370 (mod 8388608): B = 10912878325522 (mod 79164837199872), clock 43, endpoint 12977643764 + 94143178827 z. -/
def route79 : Chain :=
  ⟨⟨10912878325522, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10912878325522 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 1156914 (mod 8388608): B = 10918012153618 (mod 79164837199872), clock 43, endpoint 4327916312 + 31381059609 z. -/
def route80 : Chain :=
  ⟨⟨10918012153618, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10918012153618 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 1157290 (mod 8388608): B = 10921560534802 (mod 79164837199872), clock 43, endpoint 38963906057 + 282429536481 z. -/
def route81 : Chain :=
  ⟨⟨10921560534802, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10921560534802 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 1157430 (mod 8388608): B = 10922881740562 (mod 79164837199872), clock 43, endpoint 38968619609 + 282429536481 z. -/
def route82 : Chain :=
  ⟨⟨10922881740562, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10922881740562 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 1157602 (mod 8388608): B = 10924504936210 (mod 79164837199872), clock 43, endpoint 350769694880 + 2541865828329 z. -/
def route83 : Chain :=
  ⟨⟨10924504936210, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10924504936210 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 1157831 (mod 8388608): B = 10926666051346 (mod 79164837199872), clock 43, endpoint 12994040189 + 94143178827 z. -/
def route84 : Chain :=
  ⟨⟨10926666051346, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10926666051346 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 1157917 (mod 8388608): B = 10927477649170 (mod 79164837199872), clock 43, endpoint 38985016034 + 282429536481 z. -/
def route85 : Chain :=
  ⟨⟨10927477649170, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10927477649170 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 1157969 (mod 8388608): B = 10927968382738 (mod 79164837199872), clock 43, endpoint 12995588927 + 94143178827 z. -/
def route86 : Chain :=
  ⟨⟨10927968382738, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10927968382738 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 1158036 (mod 8388608): B = 10928600674066 (mod 79164837199872), clock 43, endpoint 116967067652 + 847288609443 z. -/
def route87 : Chain :=
  ⟨⟨10928600674066, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10928600674066 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 1158144 (mod 8388608): B = 10929619889938 (mod 79164837199872), clock 43, endpoint 116977976156 + 847288609443 z. -/
def route88 : Chain :=
  ⟨⟨10929619889938, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10929619889938 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 1158461 (mod 8388608): B = 10932611477266 (mod 79164837199872), clock 43, endpoint 13001110517 + 94143178827 z. -/
def route89 : Chain :=
  ⟨⟨10932611477266, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10932611477266 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 1158888 (mod 8388608): B = 10936641154834 (mod 79164837199872), clock 43, endpoint 117053123633 + 847288609443 z. -/
def route90 : Chain :=
  ⟨⟨10936641154834, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10936641154834 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 1158967 (mod 8388608): B = 10937386692370 (mod 79164837199872), clock 43, endpoint 4335596408 + 31381059609 z. -/
def route91 : Chain :=
  ⟨⟨10937386692370, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10937386692370 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 1158977 (mod 8388608): B = 10937481064210 (mod 79164837199872), clock 43, endpoint 117062113052 + 847288609443 z. -/
def route92 : Chain :=
  ⟨⟨10937481064210, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10937481064210 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 1159807 (mod 8388608): B = 10945313926930 (mod 79164837199872), clock 43, endpoint 4338738776 + 31381059609 z. -/
def route93 : Chain :=
  ⟨⟨10945313926930, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10945313926930 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 1159956 (mod 8388608): B = 10946720067346 (mod 79164837199872), clock 43, endpoint 351482989871 + 2541865828329 z. -/
def route94 : Chain :=
  ⟨⟨10946720067346, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10946720067346 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 1160024 (mod 8388608): B = 10947361795858 (mod 79164837199872), clock 43, endpoint 13018651661 + 94143178827 z. -/
def route95 : Chain :=
  ⟨⟨10947361795858, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10947361795858 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 1160221 (mod 8388608): B = 10949220921106 (mod 79164837199872), clock 43, endpoint 4340287514 + 31381059609 z. -/
def route96 : Chain :=
  ⟨⟨10949220921106, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10949220921106 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 1160350 (mod 8388608): B = 10950438317842 (mod 79164837199872), clock 43, endpoint 117200792465 + 847288609443 z. -/
def route97 : Chain :=
  ⟨⟨10950438317842, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10950438317842 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 1160431 (mod 8388608): B = 10951202729746 (mod 79164837199872), clock 43, endpoint 4341073106 + 31381059609 z. -/
def route98 : Chain :=
  ⟨⟨10951202729746, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10951202729746 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 1160670 (mod 8388608): B = 10953458216722 (mod 79164837199872), clock 43, endpoint 117233113961 + 847288609443 z. -/
def route99 : Chain :=
  ⟨⟨10953458216722, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10953458216722 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 1161048 (mod 8388608): B = 10957025472274 (mod 79164837199872), clock 43, endpoint 39090431243 + 282429536481 z. -/
def route100 : Chain :=
  ⟨⟨10957025472274, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10957025472274 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 1161106 (mod 8388608): B = 10957572828946 (mod 79164837199872), clock 43, endpoint 13030794668 + 94143178827 z. -/
def route101 : Chain :=
  ⟨⟨10957572828946, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10957572828946 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 1161268 (mod 8388608): B = 10959101652754 (mod 79164837199872), clock 43, endpoint 39097838252 + 282429536481 z. -/
def route102 : Chain :=
  ⟨⟨10959101652754, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10959101652754 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 1161651 (mod 8388608): B = 10962716094226 (mod 79164837199872), clock 43, endpoint 39110733182 + 282429536481 z. -/
def route103 : Chain :=
  ⟨⟨10962716094226, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10962716094226 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 1161698 (mod 8388608): B = 10963159641874 (mod 79164837199872), clock 43, endpoint 13037438531 + 94143178827 z. -/
def route104 : Chain :=
  ⟨⟨10963159641874, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10963159641874 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 1162515 (mod 8388608): B = 10970869821202 (mod 79164837199872), clock 43, endpoint 117419467583 + 847288609443 z. -/
def route105 : Chain :=
  ⟨⟨10970869821202, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10970869821202 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 1162589 (mod 8388608): B = 10971568172818 (mod 79164837199872), clock 43, endpoint 4349145998 + 31381059609 z. -/
def route106 : Chain :=
  ⟨⟨10971568172818, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10971568172818 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 1162788 (mod 8388608): B = 10973446172434 (mod 79164837199872), clock 43, endpoint 39149013953 + 282429536481 z. -/
def route107 : Chain :=
  ⟨⟨10973446172434, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10973446172434 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 1162846 (mod 8388608): B = 10973993529106 (mod 79164837199872), clock 43, endpoint 39150966710 + 282429536481 z. -/
def route108 : Chain :=
  ⟨⟨10973993529106, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10973993529106 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 1162912 (mod 8388608): B = 10974616383250 (mod 79164837199872), clock 43, endpoint 13051062938 + 94143178827 z. -/
def route109 : Chain :=
  ⟨⟨10974616383250, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10974616383250 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 1163086 (mod 8388608): B = 10976258453266 (mod 79164837199872), clock 43, endpoint 13053015695 + 94143178827 z. -/
def route110 : Chain :=
  ⟨⟨10976258453266, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10976258453266 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 1163207 (mod 8388608): B = 10977400352530 (mod 79164837199872), clock 43, endpoint 39163120940 + 282429536481 z. -/
def route111 : Chain :=
  ⟨⟨10977400352530, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10977400352530 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 1163276 (mod 8388608): B = 10978051518226 (mod 79164837199872), clock 43, endpoint 39165444047 + 282429536481 z. -/
def route112 : Chain :=
  ⟨⟨10978051518226, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10978051518226 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 1163471 (mod 8388608): B = 10979891769106 (mod 79164837199872), clock 43, endpoint 13057336451 + 94143178827 z. -/
def route113 : Chain :=
  ⟨⟨10979891769106, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10979891769106 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 1163527 (mod 8388608): B = 10980420251410 (mod 79164837199872), clock 43, endpoint 483628331 + 3486784401 z. -/
def route114 : Chain :=
  ⟨⟨10980420251410, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10980420251410 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 1163575 (mod 8388608): B = 10980873236242 (mod 79164837199872), clock 43, endpoint 13058503616 + 94143178827 z. -/
def route115 : Chain :=
  ⟨⟨10980873236242, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10980873236242 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 1163606 (mod 8388608): B = 10981165788946 (mod 79164837199872), clock 43, endpoint 117529663682 + 847288609443 z. -/
def route116 : Chain :=
  ⟨⟨10981165788946, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10981165788946 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 1163798 (mod 8388608): B = 10982977728274 (mod 79164837199872), clock 43, endpoint 39183018860 + 282429536481 z. -/
def route117 : Chain :=
  ⟨⟨10982977728274, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10982977728274 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 1163844 (mod 8388608): B = 10983411838738 (mod 79164837199872), clock 43, endpoint 39184567598 + 282429536481 z. -/
def route118 : Chain :=
  ⟨⟨10983411838738, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10983411838738 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 1163995 (mod 8388608): B = 10984836853522 (mod 79164837199872), clock 43, endpoint 39189651500 + 282429536481 z. -/
def route119 : Chain :=
  ⟨⟨10984836853522, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10984836853522 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 1164050 (mod 8388608): B = 10985355898642 (mod 79164837199872), clock 43, endpoint 4354611473 + 31381059609 z. -/
def route120 : Chain :=
  ⟨⟨10985355898642, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10985355898642 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 1164425 (mod 8388608): B = 10988894842642 (mod 79164837199872), clock 43, endpoint 39204128837 + 282429536481 z. -/
def route121 : Chain :=
  ⟨⟨10988894842642, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10988894842642 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 1164551 (mod 8388608): B = 10990083927826 (mod 79164837199872), clock 43, endpoint 1452161891 + 10460353203 z. -/
def route122 : Chain :=
  ⟨⟨10990083927826, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10990083927826 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 1164784 (mod 8388608): B = 10992282791698 (mod 79164837199872), clock 43, endpoint 39216215729 + 282429536481 z. -/
def route123 : Chain :=
  ⟨⟨10992282791698, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10992282791698 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 1164819 (mod 8388608): B = 10992613093138 (mod 79164837199872), clock 43, endpoint 39217394117 + 282429536481 z. -/
def route124 : Chain :=
  ⟨⟨10992613093138, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10992613093138 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 1164954 (mod 8388608): B = 10993887112978 (mod 79164837199872), clock 43, endpoint 4357993259 + 31381059609 z. -/
def route125 : Chain :=
  ⟨⟨10993887112978, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10993887112978 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 1164999 (mod 8388608): B = 10994311786258 (mod 79164837199872), clock 43, endpoint 117670363193 + 847288609443 z. -/
def route126 : Chain :=
  ⟨⟨10994311786258, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10994311786258 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 1165517 (mod 8388608): B = 10999200247570 (mod 79164837199872), clock 43, endpoint 4360099394 + 31381059609 z. -/
def route127 : Chain :=
  ⟨⟨10999200247570, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10999200247570 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 1165721 (mod 8388608): B = 11001125433106 (mod 79164837199872), clock 43, endpoint 4360862540 + 31381059609 z. -/
def route128 : Chain :=
  ⟨⟨11001125433106, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11001125433106 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 1166078 (mod 8388608): B = 11004494507794 (mod 79164837199872), clock 43, endpoint 117779347235 + 847288609443 z. -/
def route129 : Chain :=
  ⟨⟨11004494507794, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11004494507794 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 1166386 (mod 8388608): B = 11007401160466 (mod 79164837199872), clock 43, endpoint 4363350248 + 31381059609 z. -/
def route130 : Chain :=
  ⟨⟨11007401160466, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11007401160466 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 1166701 (mod 8388608): B = 11010373873426 (mod 79164837199872), clock 43, endpoint 4364528636 + 31381059609 z. -/
def route131 : Chain :=
  ⟨⟨11010373873426, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11010373873426 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 1166739 (mod 8388608): B = 11010732486418 (mod 79164837199872), clock 43, endpoint 117846111323 + 847288609443 z. -/
def route132 : Chain :=
  ⟨⟨11010732486418, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11010732486418 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 1166759 (mod 8388608): B = 11010921230098 (mod 79164837199872), clock 43, endpoint 39282710474 + 282429536481 z. -/
def route133 : Chain :=
  ⟨⟨11010921230098, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11010921230098 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 1167174 (mod 8388608): B = 11014837661458 (mod 79164837199872), clock 43, endpoint 353670145067 + 2541865828329 z. -/
def route134 : Chain :=
  ⟨⟨11014837661458, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11014837661458 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 1167182 (mod 8388608): B = 11014913158930 (mod 79164837199872), clock 43, endpoint 4366328015 + 31381059609 z. -/
def route135 : Chain :=
  ⟨⟨11014913158930, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11014913158930 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 1167211 (mod 8388608): B = 11015186837266 (mod 79164837199872), clock 43, endpoint 39297928511 + 282429536481 z. -/
def route136 : Chain :=
  ⟨⟨11015186837266, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11015186837266 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 1167287 (mod 8388608): B = 11015904063250 (mod 79164837199872), clock 43, endpoint 4366720811 + 31381059609 z. -/
def route137 : Chain :=
  ⟨⟨11015904063250, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11015904063250 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 1167293 (mod 8388608): B = 11015960686354 (mod 79164837199872), clock 43, endpoint 4366743257 + 31381059609 z. -/
def route138 : Chain :=
  ⟨⟨11015960686354, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11015960686354 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 1167778 (mod 8388608): B = 11020537720594 (mod 79164837199872), clock 43, endpoint 39317018393 + 282429536481 z. -/
def route139 : Chain :=
  ⟨⟨11020537720594, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11020537720594 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 1168064 (mod 8388608): B = 11023236755218 (mod 79164837199872), clock 43, endpoint 13108882502 + 94143178827 z. -/
def route140 : Chain :=
  ⟨⟨11023236755218, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11023236755218 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 1168344 (mod 8388608): B = 11025879166738 (mod 79164837199872), clock 43, endpoint 13112024870 + 94143178827 z. -/
def route141 : Chain :=
  ⟨⟨11025879166738, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11025879166738 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 1168366 (mod 8388608): B = 11026086784786 (mod 79164837199872), clock 43, endpoint 4370757257 + 31381059609 z. -/
def route142 : Chain :=
  ⟨⟨11026086784786, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11026086784786 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 1168589 (mod 8388608): B = 11028191276818 (mod 79164837199872), clock 43, endpoint 13114774442 + 94143178827 z. -/
def route143 : Chain :=
  ⟨⟨11028191276818, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11028191276818 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 1168681 (mod 8388608): B = 11029059497746 (mod 79164837199872), clock 43, endpoint 4371935645 + 31381059609 z. -/
def route144 : Chain :=
  ⟨⟨11029059497746, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11029059497746 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 1168776 (mod 8388608): B = 11029956030226 (mod 79164837199872), clock 43, endpoint 39350619281 + 282429536481 z. -/
def route145 : Chain :=
  ⟨⟨11029956030226, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11029956030226 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 1168993 (mod 8388608): B = 11032003899154 (mod 79164837199872), clock 43, endpoint 4373102810 + 31381059609 z. -/
def route146 : Chain :=
  ⟨⟨11032003899154, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11032003899154 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 1169003 (mod 8388608): B = 11032098270994 (mod 79164837199872), clock 43, endpoint 118074785906 + 847288609443 z. -/
def route147 : Chain :=
  ⟨⟨11032098270994, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11032098270994 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 1169353 (mod 8388608): B = 11035401285394 (mod 79164837199872), clock 43, endpoint 13123348616 + 94143178827 z. -/
def route148 : Chain :=
  ⟨⟨11035401285394, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11035401285394 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 1169379 (mod 8388608): B = 11035646652178 (mod 79164837199872), clock 43, endpoint 39370921220 + 282429536481 z. -/
def route149 : Chain :=
  ⟨⟨11035646652178, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11035646652178 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 1169631 (mod 8388608): B = 11038024822546 (mod 79164837199872), clock 43, endpoint 13126468538 + 94143178827 z. -/
def route150 : Chain :=
  ⟨⟨11038024822546, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11038024822546 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 1169716 (mod 8388608): B = 11038826983186 (mod 79164837199872), clock 43, endpoint 39382267412 + 282429536481 z. -/
def route151 : Chain :=
  ⟨⟨11038826983186, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11038826983186 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 1169936 (mod 8388608): B = 11040903163666 (mod 79164837199872), clock 43, endpoint 39389674421 + 282429536481 z. -/
def route152 : Chain :=
  ⟨⟨11040903163666, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11040903163666 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 1170559 (mod 8388608): B = 11046782529298 (mod 79164837199872), clock 43, endpoint 4378961081 + 31381059609 z. -/
def route153 : Chain :=
  ⟨⟨11046782529298, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11046782529298 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 1171067 (mod 8388608): B = 11051576618770 (mod 79164837199872), clock 43, endpoint 118283259548 + 847288609443 z. -/
def route154 : Chain :=
  ⟨⟨11051576618770, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11051576618770 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 1171094 (mod 8388608): B = 11051831422738 (mod 79164837199872), clock 43, endpoint 13142887409 + 94143178827 z. -/
def route155 : Chain :=
  ⟨⟨11051831422738, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11051831422738 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 1171151 (mod 8388608): B = 11052369342226 (mod 79164837199872), clock 43, endpoint 4381175702 + 31381059609 z. -/
def route156 : Chain :=
  ⟨⟨11052369342226, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11052369342226 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 1171609 (mod 8388608): B = 11056691572498 (mod 79164837199872), clock 43, endpoint 4382889041 + 31381059609 z. -/
def route157 : Chain :=
  ⟨⟨11056691572498, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11056691572498 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 1171891 (mod 8388608): B = 11059352858386 (mod 79164837199872), clock 43, endpoint 118366487399 + 847288609443 z. -/
def route158 : Chain :=
  ⟨⟨11059352858386, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11059352858386 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 1171990 (mod 8388608): B = 11060287139602 (mod 79164837199872), clock 43, endpoint 39458828954 + 282429536481 z. -/
def route159 : Chain :=
  ⟨⟨11060287139602, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11060287139602 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 1172544 (mod 8388608): B = 11065515339538 (mod 79164837199872), clock 43, endpoint 1462128932 + 10460353203 z. -/
def route160 : Chain :=
  ⟨⟨11065515339538, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11065515339538 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 1172711 (mod 8388608): B = 11067091349266 (mod 79164837199872), clock 43, endpoint 39483103745 + 282429536481 z. -/
def route161 : Chain :=
  ⟨⟨11067091349266, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11067091349266 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 1173070 (mod 8388608): B = 11070479298322 (mod 79164837199872), clock 43, endpoint 4388354516 + 31381059609 z. -/
def route162 : Chain :=
  ⟨⟨11070479298322, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11070479298322 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 1173303 (mod 8388608): B = 11072678162194 (mod 79164837199872), clock 43, endpoint 39503035334 + 282429536481 z. -/
def route163 : Chain :=
  ⟨⟨11072678162194, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11072678162194 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 1173738 (mod 8388608): B = 11076783337234 (mod 79164837199872), clock 43, endpoint 4390853447 + 31381059609 z. -/
def route164 : Chain :=
  ⟨⟨11076783337234, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11076783337234 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 1173879 (mod 8388608): B = 11078113980178 (mod 79164837199872), clock 43, endpoint 13174142744 + 94143178827 z. -/
def route165 : Chain :=
  ⟨⟨11078113980178, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11078113980178 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 1173916 (mod 8388608): B = 11078463155986 (mod 79164837199872), clock 43, endpoint 39523673954 + 282429536481 z. -/
def route166 : Chain :=
  ⟨⟨11078463155986, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11078463155986 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 1174017 (mod 8388608): B = 11079416311570 (mod 79164837199872), clock 43, endpoint 13175691482 + 94143178827 z. -/
def route167 : Chain :=
  ⟨⟨11079416311570, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11079416311570 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 1174903 (mod 8388608): B = 11087777656594 (mod 79164837199872), clock 43, endpoint 39556904492 + 282429536481 z. -/
def route168 : Chain :=
  ⟨⟨11087777656594, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11087777656594 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 1174920 (mod 8388608): B = 11087938088722 (mod 79164837199872), clock 43, endpoint 118672430555 + 847288609443 z. -/
def route169 : Chain :=
  ⟨⟨11087938088722, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11087938088722 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 1175166 (mod 8388608): B = 11090259635986 (mod 79164837199872), clock 43, endpoint 13188586412 + 94143178827 z. -/
def route170 : Chain :=
  ⟨⟨11090259635986, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11090259635986 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 1175460 (mod 8388608): B = 11093034168082 (mod 79164837199872), clock 43, endpoint 39575657693 + 282429536481 z. -/
def route171 : Chain :=
  ⟨⟨11093034168082, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11093034168082 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 1175470 (mod 8388608): B = 11093128539922 (mod 79164837199872), clock 43, endpoint 4397332709 + 31381059609 z. -/
def route172 : Chain :=
  ⟨⟨11093128539922, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11093128539922 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 1175550 (mod 8388608): B = 11093883514642 (mod 79164837199872), clock 43, endpoint 13192895945 + 94143178827 z. -/
def route173 : Chain :=
  ⟨⟨11093883514642, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11093883514642 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 1175593 (mod 8388608): B = 11094289313554 (mod 79164837199872), clock 43, endpoint 118740406700 + 847288609443 z. -/
def route174 : Chain :=
  ⟨⟨11094289313554, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11094289313554 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 1175723 (mod 8388608): B = 11095516147474 (mod 79164837199872), clock 43, endpoint 13194837479 + 94143178827 z. -/
def route175 : Chain :=
  ⟨⟨11095516147474, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11095516147474 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 1175808 (mod 8388608): B = 11096318308114 (mod 79164837199872), clock 43, endpoint 39587374235 + 282429536481 z. -/
def route176 : Chain :=
  ⟨⟨11096318308114, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11096318308114 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 1176032 (mod 8388608): B = 11098432237330 (mod 79164837199872), clock 43, endpoint 39594915917 + 282429536481 z. -/
def route177 : Chain :=
  ⟨⟨11098432237330, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11098432237330 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 1176247 (mod 8388608): B = 11100461231890 (mod 79164837199872), clock 43, endpoint 13200718196 + 94143178827 z. -/
def route178 : Chain :=
  ⟨⟨11100461231890, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11100461231890 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 1176366 (mod 8388608): B = 11101584256786 (mod 79164837199872), clock 43, endpoint 118818483311 + 847288609443 z. -/
def route179 : Chain :=
  ⟨⟨11101584256786, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11101584256786 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 1177196 (mod 8388608): B = 11109417119506 (mod 79164837199872), clock 43, endpoint 13211368577 + 94143178827 z. -/
def route180 : Chain :=
  ⟨⟨11109417119506, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11109417119506 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 1177313 (mod 8388608): B = 11110521270034 (mod 79164837199872), clock 43, endpoint 4404227213 + 31381059609 z. -/
def route181 : Chain :=
  ⟨⟨11110521270034, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11110521270034 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 1177542 (mod 8388608): B = 11112682385170 (mod 79164837199872), clock 43, endpoint 118937264807 + 847288609443 z. -/
def route182 : Chain :=
  ⟨⟨11112682385170, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11112682385170 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 1177619 (mod 8388608): B = 11113409048338 (mod 79164837199872), clock 43, endpoint 39648347390 + 282429536481 z. -/
def route183 : Chain :=
  ⟨⟨11113409048338, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11113409048338 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 1177723 (mod 8388608): B = 11114390515474 (mod 79164837199872), clock 43, endpoint 39651848885 + 282429536481 z. -/
def route184 : Chain :=
  ⟨⟨11114390515474, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11114390515474 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 1178180 (mod 8388608): B = 11118703308562 (mod 79164837199872), clock 43, endpoint 119001705788 + 847288609443 z. -/
def route185 : Chain :=
  ⟨⟨11118703308562, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11118703308562 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 1178497 (mod 8388608): B = 11121694895890 (mod 79164837199872), clock 43, endpoint 4408656455 + 31381059609 z. -/
def route186 : Chain :=
  ⟨⟨11121694895890, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11121694895890 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 1178578 (mod 8388608): B = 11122459307794 (mod 79164837199872), clock 43, endpoint 13226878406 + 94143178827 z. -/
def route187 : Chain :=
  ⟨⟨11122459307794, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11122459307794 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 1179069 (mod 8388608): B = 11127092965138 (mod 79164837199872), clock 43, endpoint 39697166315 + 282429536481 z. -/
def route188 : Chain :=
  ⟨⟨11127092965138, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11127092965138 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 1179120 (mod 8388608): B = 11127574261522 (mod 79164837199872), clock 43, endpoint 119096650181 + 847288609443 z. -/
def route189 : Chain :=
  ⟨⟨11127574261522, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11127574261522 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 1179579 (mod 8388608): B = 11131905928978 (mod 79164837199872), clock 43, endpoint 39714337109 + 282429536481 z. -/
def route190 : Chain :=
  ⟨⟨11131905928978, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11131905928978 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 1179758 (mod 8388608): B = 11133595184914 (mod 79164837199872), clock 43, endpoint 1072449820460 + 7625597484987 z. -/
def route191 : Chain :=
  ⟨⟨11133595184914, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11133595184914 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 1179812 (mod 8388608): B = 11134104792850 (mod 79164837199872), clock 43, endpoint 39722181806 + 282429536481 z. -/
def route192 : Chain :=
  ⟨⟨11134104792850, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11134104792850 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 1179997 (mod 8388608): B = 11135850671890 (mod 79164837199872), clock 43, endpoint 39728410427 + 282429536481 z. -/
def route193 : Chain :=
  ⟨⟨11135850671890, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11135850671890 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 1180008 (mod 8388608): B = 11135954480914 (mod 79164837199872), clock 43, endpoint 39728780777 + 282429536481 z. -/
def route194 : Chain :=
  ⟨⟨11135954480914, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11135954480914 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 1180144 (mod 8388608): B = 11137237937938 (mod 79164837199872), clock 43, endpoint 13244453219 + 94143178827 z. -/
def route195 : Chain :=
  ⟨⟨11137237937938, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11137237937938 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 1180218 (mod 8388608): B = 11137936289554 (mod 79164837199872), clock 43, endpoint 39735851105 + 282429536481 z. -/
def route196 : Chain :=
  ⟨⟨11137936289554, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11137936289554 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 1180369 (mod 8388608): B = 11139361304338 (mod 79164837199872), clock 43, endpoint 39740935007 + 282429536481 z. -/
def route197 : Chain :=
  ⟨⟨11139361304338, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11139361304338 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 1180420 (mod 8388608): B = 11139842600722 (mod 79164837199872), clock 43, endpoint 119227956257 + 847288609443 z. -/
def route198 : Chain :=
  ⟨⟨11139842600722, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11139842600722 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 1180701 (mod 8388608): B = 11142494449426 (mod 79164837199872), clock 43, endpoint 13250704286 + 94143178827 z. -/
def route199 : Chain :=
  ⟨⟨11142494449426, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11142494449426 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 1181072 (mod 8388608): B = 11145995644690 (mod 79164837199872), clock 43, endpoint 4418289308 + 31381059609 z. -/
def route200 : Chain :=
  ⟨⟨11145995644690, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11145995644690 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 1181563 (mod 8388608): B = 11150629302034 (mod 79164837199872), clock 43, endpoint 39781134866 + 282429536481 z. -/
def route201 : Chain :=
  ⟨⟨11150629302034, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11150629302034 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 1181590 (mod 8388608): B = 11150884106002 (mod 79164837199872), clock 43, endpoint 39782043908 + 282429536481 z. -/
def route202 : Chain :=
  ⟨⟨11150884106002, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11150884106002 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 1182097 (mod 8388608): B = 11155668758290 (mod 79164837199872), clock 43, endpoint 39799113698 + 282429536481 z. -/
def route203 : Chain :=
  ⟨⟨11155668758290, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11155668758290 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 1182407 (mod 8388608): B = 11158594285330 (mod 79164837199872), clock 43, endpoint 13269850283 + 94143178827 z. -/
def route204 : Chain :=
  ⟨⟨11158594285330, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11158594285330 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 1183201 (mod 8388608): B = 11166087409426 (mod 79164837199872), clock 43, endpoint 4426253714 + 31381059609 z. -/
def route205 : Chain :=
  ⟨⟨11166087409426, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11166087409426 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 1183211 (mod 8388608): B = 11166181781266 (mod 79164837199872), clock 43, endpoint 13278873368 + 94143178827 z. -/
def route206 : Chain :=
  ⟨⟨11166181781266, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11166181781266 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 1183440 (mod 8388608): B = 11168342896402 (mod 79164837199872), clock 43, endpoint 4427147792 + 31381059609 z. -/
def route207 : Chain :=
  ⟨⟨11168342896402, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11168342896402 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 1183521 (mod 8388608): B = 11169107308306 (mod 79164837199872), clock 43, endpoint 13282352417 + 94143178827 z. -/
def route208 : Chain :=
  ⟨⟨11169107308306, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11169107308306 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 1183604 (mod 8388608): B = 11169890594578 (mod 79164837199872), clock 43, endpoint 119549555135 + 847288609443 z. -/
def route209 : Chain :=
  ⟨⟨11169890594578, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11169890594578 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 1183826 (mod 8388608): B = 11171985649426 (mod 79164837199872), clock 43, endpoint 39857326058 + 282429536481 z. -/
def route210 : Chain :=
  ⟨⟨11171985649426, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11171985649426 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 1183942 (mod 8388608): B = 11173080362770 (mod 79164837199872), clock 43, endpoint 39861231572 + 282429536481 z. -/
def route211 : Chain :=
  ⟨⟨11173080362770, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11173080362770 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 1184000 (mod 8388608): B = 11173627719442 (mod 79164837199872), clock 43, endpoint 39863184329 + 282429536481 z. -/
def route212 : Chain :=
  ⟨⟨11173627719442, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11173627719442 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 1185087 (mod 8388608): B = 11183885938450 (mod 79164837199872), clock 43, endpoint 13299927230 + 94143178827 z. -/
def route213 : Chain :=
  ⟨⟨11183885938450, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11183885938450 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 1185556 (mod 8388608): B = 11188311977746 (mod 79164837199872), clock 43, endpoint 119746716257 + 847288609443 z. -/
def route214 : Chain :=
  ⟨⟨11188311977746, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11188311977746 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 1185640 (mod 8388608): B = 11189104701202 (mod 79164837199872), clock 43, endpoint 39918400217 + 282429536481 z. -/
def route215 : Chain :=
  ⟨⟨11189104701202, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11189104701202 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 1185783 (mod 8388608): B = 11190454218514 (mod 79164837199872), clock 43, endpoint 13307738258 + 94143178827 z. -/
def route216 : Chain :=
  ⟨⟨11190454218514, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11190454218514 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 1185817 (mod 8388608): B = 11190775082770 (mod 79164837199872), clock 43, endpoint 4436039945 + 31381059609 z. -/
def route217 : Chain :=
  ⟨⟨11190775082770, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11190775082770 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 1186008 (mod 8388608): B = 11192577584914 (mod 79164837199872), clock 43, endpoint 39930790124 + 282429536481 z. -/
def route218 : Chain :=
  ⟨⟨11192577584914, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11192577584914 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 1186155 (mod 8388608): B = 11193964850962 (mod 79164837199872), clock 43, endpoint 4437304373 + 31381059609 z. -/
def route219 : Chain :=
  ⟨⟨11193964850962, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11193964850962 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 1186642 (mod 8388608): B = 11198560759570 (mod 79164837199872), clock 43, endpoint 4439126198 + 31381059609 z. -/
def route220 : Chain :=
  ⟨⟨11198560759570, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11198560759570 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 1186932 (mod 8388608): B = 11201297542930 (mod 79164837199872), clock 43, endpoint 13320633188 + 94143178827 z. -/
def route221 : Chain :=
  ⟨⟨11201297542930, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11201297542930 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 1187339 (mod 8388608): B = 11205138476818 (mod 79164837199872), clock 43, endpoint 4441733615 + 31381059609 z. -/
def route222 : Chain :=
  ⟨⟨11205138476818, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11205138476818 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 1188247 (mod 8388608): B = 11213707439890 (mod 79164837199872), clock 43, endpoint 40006173278 + 282429536481 z. -/
def route223 : Chain :=
  ⟨⟨11213707439890, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11213707439890 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 1188496 (mod 8388608): B = 11216057298706 (mod 79164837199872), clock 43, endpoint 120043669997 + 847288609443 z. -/
def route224 : Chain :=
  ⟨⟨11216057298706, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11216057298706 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 1189489 (mod 8388608): B = 11225428422418 (mod 79164837199872), clock 43, endpoint 40047989213 + 282429536481 z. -/
def route225 : Chain :=
  ⟨⟨11225428422418, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11225428422418 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 1189523 (mod 8388608): B = 11225749286674 (mod 79164837199872), clock 43, endpoint 360442205390 + 2541865828329 z. -/
def route226 : Chain :=
  ⟨⟨11225749286674, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11225749286674 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 1189879 (mod 8388608): B = 11229108924178 (mod 79164837199872), clock 43, endpoint 4451235536 + 31381059609 z. -/
def route227 : Chain :=
  ⟨⟨11229108924178, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11229108924178 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 1190882 (mod 8388608): B = 11238574419730 (mod 79164837199872), clock 43, endpoint 40094889050 + 282429536481 z. -/
def route228 : Chain :=
  ⟨⟨11238574419730, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11238574419730 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 1191100 (mod 8388608): B = 11240631725842 (mod 79164837199872), clock 43, endpoint 120306686165 + 847288609443 z. -/
def route229 : Chain :=
  ⟨⟨11240631725842, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11240631725842 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 1191145 (mod 8388608): B = 11241056399122 (mod 79164837199872), clock 43, endpoint 4455971534 + 31381059609 z. -/
def route230 : Chain :=
  ⟨⟨11241056399122, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11241056399122 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 1191697 (mod 8388608): B = 11246265724690 (mod 79164837199872), clock 43, endpoint 40122328652 + 282429536481 z. -/
def route231 : Chain :=
  ⟨⟨11246265724690, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11246265724690 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 1191897 (mod 8388608): B = 11248153161490 (mod 79164837199872), clock 43, endpoint 1486261568 + 10460353203 z. -/
def route232 : Chain :=
  ⟨⟨11248153161490, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11248153161490 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 1191950 (mod 8388608): B = 11248653332242 (mod 79164837199872), clock 43, endpoint 120392540138 + 847288609443 z. -/
def route233 : Chain :=
  ⟨⟨11248653332242, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11248653332242 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 1192592 (mod 8388608): B = 11254712004370 (mod 79164837199872), clock 43, endpoint 120457385138 + 847288609443 z. -/
def route234 : Chain :=
  ⟨⟨11254712004370, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11254712004370 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 1192664 (mod 8388608): B = 11255391481618 (mod 79164837199872), clock 43, endpoint 4461653981 + 31381059609 z. -/
def route235 : Chain :=
  ⟨⟨11255391481618, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11255391481618 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 1192703 (mod 8388608): B = 11255759531794 (mod 79164837199872), clock 43, endpoint 40156198886 + 282429536481 z. -/
def route236 : Chain :=
  ⟨⟨11255759531794, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11255759531794 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 1192746 (mod 8388608): B = 11256165330706 (mod 79164837199872), clock 43, endpoint 13385882207 + 94143178827 z. -/
def route237 : Chain :=
  ⟨⟨11256165330706, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11256165330706 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 1192784 (mod 8388608): B = 11256523943698 (mod 79164837199872), clock 43, endpoint 40158926012 + 282429536481 z. -/
def route238 : Chain :=
  ⟨⟨11256523943698, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11256523943698 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 1192865 (mod 8388608): B = 11257288355602 (mod 79164837199872), clock 43, endpoint 361454878244 + 2541865828329 z. -/
def route239 : Chain :=
  ⟨⟨11257288355602, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11257288355602 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 1192944 (mod 8388608): B = 11258033893138 (mod 79164837199872), clock 43, endpoint 120492938783 + 847288609443 z. -/
def route240 : Chain :=
  ⟨⟨11258033893138, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11258033893138 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 1194066 (mod 8388608): B = 11268622413586 (mod 79164837199872), clock 43, endpoint 120606266027 + 847288609443 z. -/
def route241 : Chain :=
  ⟨⟨11268622413586, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11268622413586 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 1194521 (mod 8388608): B = 11272916332306 (mod 79164837199872), clock 43, endpoint 13405802573 + 94143178827 z. -/
def route242 : Chain :=
  ⟨⟨11272916332306, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11272916332306 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 1194574 (mod 8388608): B = 11273416503058 (mod 79164837199872), clock 43, endpoint 40219192136 + 282429536481 z. -/
def route243 : Chain :=
  ⟨⟨11273416503058, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11273416503058 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 1194754 (mod 8388608): B = 11275115196178 (mod 79164837199872), clock 43, endpoint 1489824164 + 10460353203 z. -/
def route244 : Chain :=
  ⟨⟨11275115196178, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11275115196178 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 1194820 (mod 8388608): B = 11275738050322 (mod 79164837199872), clock 43, endpoint 120682423550 + 847288609443 z. -/
def route245 : Chain :=
  ⟨⟨11275738050322, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11275738050322 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 1195775 (mod 8388608): B = 11284750561042 (mod 79164837199872), clock 43, endpoint 13419875891 + 94143178827 z. -/
def route246 : Chain :=
  ⟨⟨11284750561042, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11284750561042 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 1195882 (mod 8388608): B = 11285760339730 (mod 79164837199872), clock 43, endpoint 13421076725 + 94143178827 z. -/
def route247 : Chain :=
  ⟨⟨11285760339730, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11285760339730 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 1195895 (mod 8388608): B = 11285883023122 (mod 79164837199872), clock 43, endpoint 40263667859 + 282429536481 z. -/
def route248 : Chain :=
  ⟨⟨11285883023122, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11285883023122 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 1196100 (mod 8388608): B = 11287817645842 (mod 79164837199872), clock 43, endpoint 120811709531 + 847288609443 z. -/
def route249 : Chain :=
  ⟨⟨11287817645842, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11287817645842 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 1196818 (mod 8388608): B = 11294593543954 (mod 79164837199872), clock 43, endpoint 120884230892 + 847288609443 z. -/
def route250 : Chain :=
  ⟨⟨11294593543954, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11294593543954 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 1196983 (mod 8388608): B = 11296150679314 (mod 79164837199872), clock 43, endpoint 4477810988 + 31381059609 z. -/
def route251 : Chain :=
  ⟨⟨11296150679314, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11296150679314 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 1197168 (mod 8388608): B = 11297896558354 (mod 79164837199872), clock 43, endpoint 13435509170 + 94143178827 z. -/
def route252 : Chain :=
  ⟨⟨11297896558354, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11297896558354 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 1197214 (mod 8388608): B = 11298330668818 (mod 79164837199872), clock 43, endpoint 120924228737 + 847288609443 z. -/
def route253 : Chain :=
  ⟨⟨11298330668818, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11298330668818 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 1197400 (mod 8388608): B = 11300085985042 (mod 79164837199872), clock 43, endpoint 120943015607 + 847288609443 z. -/
def route254 : Chain :=
  ⟨⟨11300085985042, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11300085985042 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 1197647 (mod 8388608): B = 11302416969490 (mod 79164837199872), clock 43, endpoint 40322654588 + 282429536481 z. -/
def route255 : Chain :=
  ⟨⟨11302416969490, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11302416969490 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 1197801 (mod 8388608): B = 11303870295826 (mod 79164837199872), clock 43, endpoint 13442613167 + 94143178827 z. -/
def route256 : Chain :=
  ⟨⟨11303870295826, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11303870295826 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 1197811 (mod 8388608): B = 11303964667666 (mod 79164837199872), clock 43, endpoint 40328176178 + 282429536481 z. -/
def route257 : Chain :=
  ⟨⟨11303964667666, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11303964667666 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 1197820 (mod 8388608): B = 11304049602322 (mod 79164837199872), clock 43, endpoint 40328479190 + 282429536481 z. -/
def route258 : Chain :=
  ⟨⟨11304049602322, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11304049602322 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 1197991 (mod 8388608): B = 11305663360786 (mod 79164837199872), clock 43, endpoint 1493860610 + 10460353203 z. -/
def route259 : Chain :=
  ⟨⟨11305663360786, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11305663360786 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 1198158 (mod 8388608): B = 11307239370514 (mod 79164837199872), clock 43, endpoint 40339859051 + 282429536481 z. -/
def route260 : Chain :=
  ⟨⟨11307239370514, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11307239370514 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 1198192 (mod 8388608): B = 11307560234770 (mod 79164837199872), clock 43, endpoint 40341003770 + 282429536481 z. -/
def route261 : Chain :=
  ⟨⟨11307560234770, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11307560234770 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 1198350 (mod 8388608): B = 11309051309842 (mod 79164837199872), clock 43, endpoint 13448774450 + 94143178827 z. -/
def route262 : Chain :=
  ⟨⟨11309051309842, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11309051309842 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 1198487 (mod 8388608): B = 11310344204050 (mod 79164837199872), clock 43, endpoint 121052807687 + 847288609443 z. -/
def route263 : Chain :=
  ⟨⟨11310344204050, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11310344204050 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 1198524 (mod 8388608): B = 11310693379858 (mod 79164837199872), clock 43, endpoint 13450727207 + 94143178827 z. -/
def route264 : Chain :=
  ⟨⟨11310693379858, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11310693379858 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 1198872 (mod 8388608): B = 11313977519890 (mod 79164837199872), clock 43, endpoint 13454632721 + 94143178827 z. -/
def route265 : Chain :=
  ⟨⟨11313977519890, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11313977519890 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 1198944 (mod 8388608): B = 11314656997138 (mod 79164837199872), clock 43, endpoint 13455440759 + 94143178827 z. -/
def route266 : Chain :=
  ⟨⟨11314656997138, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11314656997138 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 1199046 (mod 8388608): B = 11315619589906 (mod 79164837199872), clock 43, endpoint 13456585478 + 94143178827 z. -/
def route267 : Chain :=
  ⟨⟨11315619589906, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11315619589906 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 1199063 (mod 8388608): B = 11315780022034 (mod 79164837199872), clock 43, endpoint 121110986378 + 847288609443 z. -/
def route268 : Chain :=
  ⟨⟨11315780022034, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11315780022034 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 1199108 (mod 8388608): B = 11316204695314 (mod 79164837199872), clock 43, endpoint 40371843863 + 282429536481 z. -/
def route269 : Chain :=
  ⟨⟨11316204695314, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11316204695314 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 1199152 (mod 8388608): B = 11316619931410 (mod 79164837199872), clock 43, endpoint 121119975794 + 847288609443 z. -/
def route270 : Chain :=
  ⟨⟨11316619931410, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11316619931410 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 1199453 (mod 8388608): B = 11319460523794 (mod 79164837199872), clock 43, endpoint 4487051045 + 31381059609 z. -/
def route271 : Chain :=
  ⟨⟨11319460523794, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11319460523794 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 1199638 (mod 8388608): B = 11321206402834 (mod 79164837199872), clock 43, endpoint 13463229341 + 94143178827 z. -/
def route272 : Chain :=
  ⟨⟨11321206402834, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11321206402834 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 1199748 (mod 8388608): B = 11322244493074 (mod 79164837199872), clock 43, endpoint 363540523736 + 2541865828329 z. -/
def route273 : Chain :=
  ⟨⟨11322244493074, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11322244493074 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 1199977 (mod 8388608): B = 11324405608210 (mod 79164837199872), clock 43, endpoint 1496337095 + 10460353203 z. -/
def route274 : Chain :=
  ⟨⟨11324405608210, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11324405608210 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 1200618 (mod 8388608): B = 11330454843154 (mod 79164837199872), clock 43, endpoint 13474227629 + 94143178827 z. -/
def route275 : Chain :=
  ⟨⟨11330454843154, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11330454843154 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 1202080 (mod 8388608): B = 11344252006162 (mod 79164837199872), clock 43, endpoint 121415717477 + 847288609443 z. -/
def route276 : Chain :=
  ⟨⟨11344252006162, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11344252006162 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 1202179 (mod 8388608): B = 11345186287378 (mod 79164837199872), clock 43, endpoint 13491746327 + 94143178827 z. -/
def route277 : Chain :=
  ⟨⟨11345186287378, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11345186287378 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 1202562 (mod 8388608): B = 11348800728850 (mod 79164837199872), clock 43, endpoint 13496044637 + 94143178827 z. -/
def route278 : Chain :=
  ⟨⟨11348800728850, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11348800728850 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 1202671 (mod 8388608): B = 11349829381906 (mod 79164837199872), clock 43, endpoint 13497267917 + 94143178827 z. -/
def route279 : Chain :=
  ⟨⟨11349829381906, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11349829381906 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 1202908 (mod 8388608): B = 11352065994514 (mod 79164837199872), clock 43, endpoint 121499349347 + 847288609443 z. -/
def route280 : Chain :=
  ⟨⟨11352065994514, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11352065994514 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 1203328 (mod 8388608): B = 11356029611794 (mod 79164837199872), clock 43, endpoint 13504641257 + 94143178827 z. -/
def route281 : Chain :=
  ⟨⟨11356029611794, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11356029611794 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 1203626 (mod 8388608): B = 11358841892626 (mod 79164837199872), clock 43, endpoint 40523956904 + 282429536481 z. -/
def route282 : Chain :=
  ⟨⟨11358841892626, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11358841892626 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 1203762 (mod 8388608): B = 11360125349650 (mod 79164837199872), clock 43, endpoint 40528535780 + 282429536481 z. -/
def route283 : Chain :=
  ⟨⟨11360125349650, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11360125349650 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 1203874 (mod 8388608): B = 11361182314258 (mod 79164837199872), clock 43, endpoint 4503589625 + 31381059609 z. -/
def route284 : Chain :=
  ⟨⟨11361182314258, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11361182314258 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 1204094 (mod 8388608): B = 11363258494738 (mod 79164837199872), clock 43, endpoint 13513237877 + 94143178827 z. -/
def route285 : Chain :=
  ⟨⟨11363258494738, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11363258494738 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 1204099 (mod 8388608): B = 11363305680658 (mod 79164837199872), clock 43, endpoint 121619645912 + 847288609443 z. -/
def route286 : Chain :=
  ⟨⟨11363305680658, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11363305680658 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 1205409 (mod 8388608): B = 11375668391698 (mod 79164837199872), clock 43, endpoint 40583987345 + 282429536481 z. -/
def route287 : Chain :=
  ⟨⟨11375668391698, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11375668391698 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 1205730 (mod 8388608): B = 11378697727762 (mod 79164837199872), clock 43, endpoint 13531598282 + 94143178827 z. -/
def route288 : Chain :=
  ⟨⟨11378697727762, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11378697727762 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 1206490 (mod 8388608): B = 11385869987602 (mod 79164837199872), clock 43, endpoint 4513375856 + 31381059609 z. -/
def route289 : Chain :=
  ⟨⟨11385869987602, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11385869987602 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 1206800 (mod 8388608): B = 11388795514642 (mod 79164837199872), clock 43, endpoint 121892459534 + 847288609443 z. -/
def route290 : Chain :=
  ⟨⟨11388795514642, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11388795514642 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 1206825 (mod 8388608): B = 11389031444242 (mod 79164837199872), clock 43, endpoint 365684953961 + 2541865828329 z. -/
def route291 : Chain :=
  ⟨⟨11389031444242, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11389031444242 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 1206833 (mod 8388608): B = 11389106941714 (mod 79164837199872), clock 43, endpoint 1504886330 + 10460353203 z. -/
def route292 : Chain :=
  ⟨⟨11389106941714, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11389106941714 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 1207000 (mod 8388608): B = 11390682951442 (mod 79164837199872), clock 43, endpoint 40637553491 + 282429536481 z. -/
def route293 : Chain :=
  ⟨⟨11390682951442, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11390682951442 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 1207232 (mod 8388608): B = 11392872378130 (mod 79164837199872), clock 43, endpoint 121936093553 + 847288609443 z. -/
def route294 : Chain :=
  ⟨⟨11392872378130, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11392872378130 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 1208009 (mod 8388608): B = 11400205070098 (mod 79164837199872), clock 43, endpoint 366043722563 + 2541865828329 z. -/
def route295 : Chain :=
  ⟨⟨11400205070098, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11400205070098 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 1208029 (mod 8388608): B = 11400393813778 (mod 79164837199872), clock 43, endpoint 13557399365 + 94143178827 z. -/
def route296 : Chain :=
  ⟨⟨11400393813778, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11400393813778 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 1208114 (mod 8388608): B = 11401195974418 (mod 79164837199872), clock 43, endpoint 40675059893 + 282429536481 z. -/
def route297 : Chain :=
  ⟨⟨11401195974418, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11401195974418 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 1208248 (mod 8388608): B = 11402460557074 (mod 79164837199872), clock 43, endpoint 13559857145 + 94143178827 z. -/
def route298 : Chain :=
  ⟨⟨11402460557074, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11402460557074 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 1208830 (mod 8388608): B = 11407952998162 (mod 79164837199872), clock 43, endpoint 13566388781 + 94143178827 z. -/
def route299 : Chain :=
  ⟨⟨11407952998162, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11407952998162 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 1208929 (mod 8388608): B = 11408887279378 (mod 79164837199872), clock 43, endpoint 40702499495 + 282429536481 z. -/
def route300 : Chain :=
  ⟨⟨11408887279378, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11408887279378 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 1209919 (mod 8388608): B = 11418230091538 (mod 79164837199872), clock 43, endpoint 13578610346 + 94143178827 z. -/
def route301 : Chain :=
  ⟨⟨11418230091538, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11418230091538 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 1209924 (mod 8388608): B = 11418277277458 (mod 79164837199872), clock 43, endpoint 122207998133 + 847288609443 z. -/
def route302 : Chain :=
  ⟨⟨11418277277458, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11418277277458 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 1210008 (mod 8388608): B = 11419070000914 (mod 79164837199872), clock 43, endpoint 40738827509 + 282429536481 z. -/
def route303 : Chain :=
  ⟨⟨11419070000914, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11419070000914 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 1210081 (mod 8388608): B = 11419758915346 (mod 79164837199872), clock 43, endpoint 122223855872 + 847288609443 z. -/
def route304 : Chain :=
  ⟨⟨11419758915346, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11419758915346 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 1210109 (mod 8388608): B = 11420023156498 (mod 79164837199872), clock 43, endpoint 4526914223 + 31381059609 z. -/
def route305 : Chain :=
  ⟨⟨11420023156498, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11420023156498 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 1210151 (mod 8388608): B = 11420419518226 (mod 79164837199872), clock 43, endpoint 13581214022 + 94143178827 z. -/
def route306 : Chain :=
  ⟨⟨11420419518226, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11420419518226 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 1210880 (mod 8388608): B = 11427299225362 (mod 79164837199872), clock 43, endpoint 122304558602 + 847288609443 z. -/
def route307 : Chain :=
  ⟨⟨11427299225362, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11427299225362 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 1210944 (mod 8388608): B = 11427903205138 (mod 79164837199872), clock 43, endpoint 40770340967 + 282429536481 z. -/
def route308 : Chain :=
  ⟨⟨11427903205138, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11427903205138 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 1211026 (mod 8388608): B = 11428677054226 (mod 79164837199872), clock 43, endpoint 13591033922 + 94143178827 z. -/
def route309 : Chain :=
  ⟨⟨11428677054226, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11428677054226 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 1212105 (mod 8388608): B = 11438859775762 (mod 79164837199872), clock 43, endpoint 13603143260 + 94143178827 z. -/
def route310 : Chain :=
  ⟨⟨11438859775762, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11438859775762 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 1212258 (mod 8388608): B = 11440303664914 (mod 79164837199872), clock 43, endpoint 40814581016 + 282429536481 z. -/
def route311 : Chain :=
  ⟨⟨11440303664914, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11440303664914 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 1212605 (mod 8388608): B = 11443578367762 (mod 79164837199872), clock 43, endpoint 40826263889 + 282429536481 z. -/
def route312 : Chain :=
  ⟨⟨11443578367762, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11443578367762 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 1213270 (mod 8388608): B = 11449854095122 (mod 79164837199872), clock 43, endpoint 122545959770 + 847288609443 z. -/
def route313 : Chain :=
  ⟨⟨11449854095122, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11449854095122 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 1213370 (mod 8388608): B = 11450797813522 (mod 79164837199872), clock 43, endpoint 40852020080 + 282429536481 z. -/
def route314 : Chain :=
  ⟨⟨11450797813522, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11450797813522 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 1213440 (mod 8388608): B = 11451458416402 (mod 79164837199872), clock 43, endpoint 122563130564 + 847288609443 z. -/
def route315 : Chain :=
  ⟨⟨11451458416402, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11451458416402 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 1213444 (mod 8388608): B = 11451496165138 (mod 79164837199872), clock 43, endpoint 122563534583 + 847288609443 z. -/
def route316 : Chain :=
  ⟨⟨11451496165138, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11451496165138 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 1213865 (mod 8388608): B = 11455469219602 (mod 79164837199872), clock 43, endpoint 4540965095 + 31381059609 z. -/
def route317 : Chain :=
  ⟨⟨11455469219602, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11455469219602 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 1214187 (mod 8388608): B = 11458507992850 (mod 79164837199872), clock 43, endpoint 1103747229506 + 7625597484987 z. -/
def route318 : Chain :=
  ⟨⟨11458507992850, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11458507992850 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 1214808 (mod 8388608): B = 11464368484114 (mod 79164837199872), clock 43, endpoint 40900434986 + 282429536481 z. -/
def route319 : Chain :=
  ⟨⟨11464368484114, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11464368484114 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 1215055 (mod 8388608): B = 11466699468562 (mod 79164837199872), clock 43, endpoint 4545416783 + 31381059609 z. -/
def route320 : Chain :=
  ⟨⟨11466699468562, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11466699468562 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 1215387 (mod 8388608): B = 11469832613650 (mod 79164837199872), clock 43, endpoint 122759786663 + 847288609443 z. -/
def route321 : Chain :=
  ⟨⟨11469832613650, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11469832613650 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 1215495 (mod 8388608): B = 11470851829522 (mod 79164837199872), clock 43, endpoint 40923565058 + 282429536481 z. -/
def route322 : Chain :=
  ⟨⟨11470851829522, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11470851829522 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 1215547 (mod 8388608): B = 11471342563090 (mod 79164837199872), clock 43, endpoint 13641771935 + 94143178827 z. -/
def route323 : Chain :=
  ⟨⟨11471342563090, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11471342563090 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 1215574 (mod 8388608): B = 11471597367058 (mod 79164837199872), clock 43, endpoint 40926224846 + 282429536481 z. -/
def route324 : Chain :=
  ⟨⟨11471597367058, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11471597367058 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 1216003 (mod 8388608): B = 11475645918994 (mod 79164837199872), clock 43, endpoint 40940668514 + 282429536481 z. -/
def route325 : Chain :=
  ⟨⟨11475645918994, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11475645918994 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 1216233 (mod 8388608): B = 11477816471314 (mod 79164837199872), clock 43, endpoint 4549823579 + 31381059609 z. -/
def route326 : Chain :=
  ⟨⟨11477816471314, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11477816471314 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 1216434 (mod 8388608): B = 11479713345298 (mod 79164837199872), clock 43, endpoint 40955179520 + 282429536481 z. -/
def route327 : Chain :=
  ⟨⟨11479713345298, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11479713345298 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 1216956 (mod 8388608): B = 11484639555346 (mod 79164837199872), clock 43, endpoint 40972754333 + 282429536481 z. -/
def route328 : Chain :=
  ⟨⟨11484639555346, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11484639555346 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 1217332 (mod 8388608): B = 11488187936530 (mod 79164837199872), clock 43, endpoint 368868722255 + 2541865828329 z. -/
def route329 : Chain :=
  ⟨⟨11488187936530, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11488187936530 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 1217392 (mod 8388608): B = 11488754167570 (mod 79164837199872), clock 43, endpoint 13662477893 + 94143178827 z. -/
def route330 : Chain :=
  ⟨⟨11488754167570, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11488754167570 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 1217707 (mod 8388608): B = 11491726880530 (mod 79164837199872), clock 43, endpoint 13666013057 + 94143178827 z. -/
def route331 : Chain :=
  ⟨⟨11491726880530, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11491726880530 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 1217710 (mod 8388608): B = 11491755192082 (mod 79164837199872), clock 43, endpoint 13666046726 + 94143178827 z. -/
def route332 : Chain :=
  ⟨⟨11491755192082, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11491755192082 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 1217732 (mod 8388608): B = 11491962810130 (mod 79164837199872), clock 43, endpoint 40998880874 + 282429536481 z. -/
def route333 : Chain :=
  ⟨⟨11491962810130, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11491962810130 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 1218253 (mod 8388608): B = 11496879582994 (mod 79164837199872), clock 43, endpoint 1519126742 + 10460353203 z. -/
def route334 : Chain :=
  ⟨⟨11496879582994, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11496879582994 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 1218569 (mod 8388608): B = 11499861733138 (mod 79164837199872), clock 43, endpoint 4558562354 + 31381059609 z. -/
def route335 : Chain :=
  ⟨⟨11499861733138, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11499861733138 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 1219671 (mod 8388608): B = 11510261509906 (mod 79164837199872), clock 43, endpoint 41064163562 + 282429536481 z. -/
def route336 : Chain :=
  ⟨⟨11510261509906, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11510261509906 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 1219968 (mod 8388608): B = 11513064353554 (mod 79164837199872), clock 43, endpoint 13691387675 + 94143178827 z. -/
def route337 : Chain :=
  ⟨⟨11513064353554, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11513064353554 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 1220009 (mod 8388608): B = 11513451278098 (mod 79164837199872), clock 43, endpoint 1521316424 + 10460353203 z. -/
def route338 : Chain :=
  ⟨⟨11513451278098, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11513451278098 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 1220402 (mod 8388608): B = 11517160091410 (mod 79164837199872), clock 43, endpoint 41088775034 + 282429536481 z. -/
def route339 : Chain :=
  ⟨⟨11517160091410, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11517160091410 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 1220539 (mod 8388608): B = 11518452985618 (mod 79164837199872), clock 43, endpoint 123280162739 + 847288609443 z. -/
def route340 : Chain :=
  ⟨⟨11518452985618, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11518452985618 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 1220627 (mod 8388608): B = 11519283457810 (mod 79164837199872), clock 43, endpoint 123289051151 + 847288609443 z. -/
def route341 : Chain :=
  ⟨⟨11519283457810, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11519283457810 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 1220664 (mod 8388608): B = 11519632633618 (mod 79164837199872), clock 43, endpoint 13699198703 + 94143178827 z. -/
def route342 : Chain :=
  ⟨⟨11519632633618, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11519632633618 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 1220898 (mod 8388608): B = 11521840934674 (mod 79164837199872), clock 43, endpoint 1522424981 + 10460353203 z. -/
def route343 : Chain :=
  ⟨⟨11521840934674, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11521840934674 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 1220944 (mod 8388608): B = 11522275045138 (mod 79164837199872), clock 43, endpoint 13702341071 + 94143178827 z. -/
def route344 : Chain :=
  ⟨⟨11522275045138, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11522275045138 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 1221310 (mod 8388608): B = 11525729054482 (mod 79164837199872), clock 43, endpoint 41119345784 + 282429536481 z. -/
def route345 : Chain :=
  ⟨⟨11525729054482, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11525729054482 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 1221639 (mod 8388608): B = 11528833888018 (mod 79164837199872), clock 43, endpoint 13710140876 + 94143178827 z. -/
def route346 : Chain :=
  ⟨⟨11528833888018, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11528833888018 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 1222161 (mod 8388608): B = 11533760098066 (mod 79164837199872), clock 43, endpoint 13715999147 + 94143178827 z. -/
def route347 : Chain :=
  ⟨⟨11533760098066, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11533760098066 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 1222536 (mod 8388608): B = 11537299042066 (mod 79164837199872), clock 43, endpoint 41160623024 + 282429536481 z. -/
def route348 : Chain :=
  ⟨⟨11537299042066, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11537299042066 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 1222989 (mod 8388608): B = 11541574086418 (mod 79164837199872), clock 43, endpoint 1525032398 + 10460353203 z. -/
def route349 : Chain :=
  ⟨⟨11541574086418, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11541574086418 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 1223242 (mod 8388608): B = 11543961693970 (mod 79164837199872), clock 43, endpoint 13728130931 + 94143178827 z. -/
def route350 : Chain :=
  ⟨⟨11543961693970, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11543961693970 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 1223891 (mod 8388608): B = 11550086426386 (mod 79164837199872), clock 43, endpoint 4578471497 + 31381059609 z. -/
def route351 : Chain :=
  ⟨⟨11550086426386, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11550086426386 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 1223897 (mod 8388608): B = 11550143049490 (mod 79164837199872), clock 43, endpoint 4578493943 + 31381059609 z. -/
def route352 : Chain :=
  ⟨⟨11550143049490, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11550143049490 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 1224413 (mod 8388608): B = 11555012636434 (mod 79164837199872), clock 43, endpoint 4580424254 + 31381059609 z. -/
def route353 : Chain :=
  ⟨⟨11555012636434, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11555012636434 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 1224450 (mod 8388608): B = 11555361812242 (mod 79164837199872), clock 43, endpoint 1526854223 + 10460353203 z. -/
def route354 : Chain :=
  ⟨⟨11555361812242, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11555361812242 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 1225016 (mod 8388608): B = 11560703258386 (mod 79164837199872), clock 43, endpoint 13748040074 + 94143178827 z. -/
def route355 : Chain :=
  ⟨⟨11560703258386, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11560703258386 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 1225228 (mod 8388608): B = 11562703941394 (mod 79164837199872), clock 43, endpoint 41251257884 + 282429536481 z. -/
def route356 : Chain :=
  ⟨⟨11562703941394, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11562703941394 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 1226443 (mod 8388608): B = 11574170119954 (mod 79164837199872), clock 43, endpoint 13764054926 + 94143178827 z. -/
def route357 : Chain :=
  ⟨⟨11574170119954, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11574170119954 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 1226445 (mod 8388608): B = 11574188994322 (mod 79164837199872), clock 43, endpoint 13764077372 + 94143178827 z. -/
def route358 : Chain :=
  ⟨⟨11574188994322, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11574188994322 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 1227245 (mod 8388608): B = 11581738741522 (mod 79164837199872), clock 43, endpoint 13773055565 + 94143178827 z. -/
def route359 : Chain :=
  ⟨⟨11581738741522, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11581738741522 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 1227338 (mod 8388608): B = 11582616399634 (mod 79164837199872), clock 43, endpoint 4591366427 + 31381059609 z. -/
def route360 : Chain :=
  ⟨⟨11582616399634, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11582616399634 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 1227731 (mod 8388608): B = 11586325212946 (mod 79164837199872), clock 43, endpoint 13778509817 + 94143178827 z. -/
def route361 : Chain :=
  ⟨⟨11586325212946, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11586325212946 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 1227879 (mod 8388608): B = 11587721916178 (mod 79164837199872), clock 43, endpoint 13780170785 + 94143178827 z. -/
def route362 : Chain :=
  ⟨⟨11587721916178, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11587721916178 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 1228114 (mod 8388608): B = 11589939654418 (mod 79164837199872), clock 43, endpoint 13782808127 + 94143178827 z. -/
def route363 : Chain :=
  ⟨⟨11589939654418, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11589939654418 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 1228617 (mod 8388608): B = 11594686557970 (mod 79164837199872), clock 43, endpoint 41365359497 + 282429536481 z. -/
def route364 : Chain :=
  ⟨⟨11594686557970, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11594686557970 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 1228758 (mod 8388608): B = 11596017200914 (mod 79164837199872), clock 43, endpoint 41370106718 + 282429536481 z. -/
def route365 : Chain :=
  ⟨⟨11596017200914, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11596017200914 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 1229347 (mod 8388608): B = 11601575702290 (mod 79164837199872), clock 43, endpoint 372509435702 + 2541865828329 z. -/
def route366 : Chain :=
  ⟨⟨11601575702290, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11601575702290 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 1229789 (mod 8388608): B = 11605746937618 (mod 79164837199872), clock 43, endpoint 13801606220 + 94143178827 z. -/
def route367 : Chain :=
  ⟨⟨11605746937618, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11605746937618 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 1230078 (mod 8388608): B = 11608474283794 (mod 79164837199872), clock 43, endpoint 372730938950 + 2541865828329 z. -/
def route368 : Chain :=
  ⟨⟨11608474283794, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11608474283794 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 1230270 (mod 8388608): B = 11610286223122 (mod 79164837199872), clock 43, endpoint 124263039215 + 847288609443 z. -/
def route369 : Chain :=
  ⟨⟨11610286223122, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11610286223122 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 1230288 (mod 8388608): B = 11610456092434 (mod 79164837199872), clock 43, endpoint 41421619100 + 282429536481 z. -/
def route370 : Chain :=
  ⟨⟨11610456092434, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11610456092434 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 1230481 (mod 8388608): B = 11612277468946 (mod 79164837199872), clock 43, endpoint 13809372356 + 94143178827 z. -/
def route371 : Chain :=
  ⟨⟨11612277468946, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11612277468946 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 1230658 (mod 8388608): B = 11613947850514 (mod 79164837199872), clock 43, endpoint 13811358782 + 94143178827 z. -/
def route372 : Chain :=
  ⟨⟨11613947850514, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11613947850514 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 1230852 (mod 8388608): B = 11615778664210 (mod 79164837199872), clock 43, endpoint 4604511998 + 31381059609 z. -/
def route373 : Chain :=
  ⟨⟨11615778664210, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11615778664210 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 1231073 (mod 8388608): B = 11617864281874 (mod 79164837199872), clock 43, endpoint 13816016219 + 94143178827 z. -/
def route374 : Chain :=
  ⟨⟨11617864281874, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11617864281874 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 1231140 (mod 8388608): B = 11618496573202 (mod 79164837199872), clock 43, endpoint 124350913280 + 847288609443 z. -/
def route375 : Chain :=
  ⟨⟨11618496573202, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11618496573202 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 1231351 (mod 8388608): B = 11620487819026 (mod 79164837199872), clock 43, endpoint 13819136141 + 94143178827 z. -/
def route376 : Chain :=
  ⟨⟨11620487819026, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11620487819026 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 1231565 (mod 8388608): B = 11622507376402 (mod 79164837199872), clock 43, endpoint 13821537809 + 94143178827 z. -/
def route377 : Chain :=
  ⟨⟨11622507376402, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11622507376402 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 1231747 (mod 8388608): B = 11624224943890 (mod 79164837199872), clock 43, endpoint 124412223116 + 847288609443 z. -/
def route378 : Chain :=
  ⟨⟨11624224943890, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11624224943890 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 1231774 (mod 8388608): B = 11624479747858 (mod 79164837199872), clock 43, endpoint 124414950242 + 847288609443 z. -/
def route379 : Chain :=
  ⟨⟨11624479747858, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11624479747858 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 1231837 (mod 8388608): B = 11625074290450 (mod 79164837199872), clock 43, endpoint 124421313539 + 847288609443 z. -/
def route380 : Chain :=
  ⟨⟨11625074290450, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11625074290450 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 1232132 (mod 8388608): B = 11627858259730 (mod 79164837199872), clock 43, endpoint 373353329747 + 2541865828329 z. -/
def route381 : Chain :=
  ⟨⟨11627858259730, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11627858259730 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 1232254 (mod 8388608): B = 11629009596178 (mod 79164837199872), clock 43, endpoint 124463432486 + 847288609443 z. -/
def route382 : Chain :=
  ⟨⟨11629009596178, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11629009596178 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 1232351 (mod 8388608): B = 11629925003026 (mod 79164837199872), clock 43, endpoint 4610119628 + 31381059609 z. -/
def route383 : Chain :=
  ⟨⟨11629925003026, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11629925003026 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 1232536 (mod 8388608): B = 11631670882066 (mod 79164837199872), clock 43, endpoint 13832435090 + 94143178827 z. -/
def route384 : Chain :=
  ⟨⟨11631670882066, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11631670882066 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 1232733 (mod 8388608): B = 11633530007314 (mod 79164837199872), clock 43, endpoint 4611548657 + 31381059609 z. -/
def route385 : Chain :=
  ⟨⟨11633530007314, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11633530007314 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 1233127 (mod 8388608): B = 11637248257810 (mod 79164837199872), clock 43, endpoint 13839067730 + 94143178827 z. -/
def route386 : Chain :=
  ⟨⟨11637248257810, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11637248257810 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 1233443 (mod 8388608): B = 11640230407954 (mod 79164837199872), clock 43, endpoint 373750581125 + 2541865828329 z. -/
def route387 : Chain :=
  ⟨⟨11640230407954, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11640230407954 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 1233917 (mod 8388608): B = 11644703633170 (mod 79164837199872), clock 43, endpoint 4615977899 + 31381059609 z. -/
def route388 : Chain :=
  ⟨⟨11644703633170, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11644703633170 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 1234310 (mod 8388608): B = 11648412446482 (mod 79164837199872), clock 43, endpoint 13852344233 + 94143178827 z. -/
def route389 : Chain :=
  ⟨⟨11648412446482, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11648412446482 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 1234372 (mod 8388608): B = 11648997551890 (mod 79164837199872), clock 43, endpoint 41559120128 + 282429536481 z. -/
def route390 : Chain :=
  ⟨⟨11648997551890, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11648997551890 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 1234640 (mod 8388608): B = 11651526717202 (mod 79164837199872), clock 43, endpoint 41568143213 + 282429536481 z. -/
def route391 : Chain :=
  ⟨⟨11651526717202, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11651526717202 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 1234902 (mod 8388608): B = 11653999259410 (mod 79164837199872), clock 43, endpoint 13858988096 + 94143178827 z. -/
def route392 : Chain :=
  ⟨⟨11653999259410, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11653999259410 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 1234992 (mod 8388608): B = 11654848605970 (mod 79164837199872), clock 43, endpoint 1122659849522 + 7625597484987 z. -/
def route393 : Chain :=
  ⟨⟨11654848605970, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11654848605970 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 1235580 (mod 8388608): B = 11660397670162 (mod 79164837199872), clock 43, endpoint 124799374028 + 847288609443 z. -/
def route394 : Chain :=
  ⟨⟨11660397670162, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11660397670162 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 1236253 (mod 8388608): B = 11666748894994 (mod 79164837199872), clock 43, endpoint 4624716674 + 31381059609 z. -/
def route395 : Chain :=
  ⟨⟨11666748894994, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11666748894994 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 1236285 (mod 8388608): B = 11667050884882 (mod 79164837199872), clock 43, endpoint 4624836383 + 31381059609 z. -/
def route396 : Chain :=
  ⟨⟨11667050884882, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11667050884882 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 1236381 (mod 8388608): B = 11667956854546 (mod 79164837199872), clock 43, endpoint 41626759592 + 282429536481 z. -/
def route397 : Chain :=
  ⟨⟨11667956854546, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11667956854546 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 1236436 (mod 8388608): B = 11668475899666 (mod 79164837199872), clock 43, endpoint 124885834028 + 847288609443 z. -/
def route398 : Chain :=
  ⟨⟨11668475899666, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11668475899666 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 1236502 (mod 8388608): B = 11669098753810 (mod 79164837199872), clock 43, endpoint 124892500340 + 847288609443 z. -/
def route399 : Chain :=
  ⟨⟨11669098753810, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11669098753810 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 1236855 (mod 8388608): B = 11672430079762 (mod 79164837199872), clock 43, endpoint 13880906111 + 94143178827 z. -/
def route400 : Chain :=
  ⟨⟨11672430079762, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11672430079762 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 1236941 (mod 8388608): B = 11673241677586 (mod 79164837199872), clock 43, endpoint 41645613800 + 282429536481 z. -/
def route401 : Chain :=
  ⟨⟨11673241677586, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11673241677586 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 1237121 (mod 8388608): B = 11674940370706 (mod 79164837199872), clock 43, endpoint 1542654596 + 10460353203 z. -/
def route402 : Chain :=
  ⟨⟨11674940370706, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11674940370706 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 1237154 (mod 8388608): B = 11675251797778 (mod 79164837199872), clock 43, endpoint 4628087237 + 31381059609 z. -/
def route403 : Chain :=
  ⟨⟨11675251797778, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11675251797778 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 1237321 (mod 8388608): B = 11676827807506 (mod 79164837199872), clock 43, endpoint 124975223165 + 847288609443 z. -/
def route404 : Chain :=
  ⟨⟨11676827807506, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11676827807506 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 1237482 (mod 8388608): B = 11678347194130 (mod 79164837199872), clock 43, endpoint 13887942770 + 94143178827 z. -/
def route405 : Chain :=
  ⟨⟨11678347194130, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11678347194130 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 1237687 (mod 8388608): B = 11680281816850 (mod 79164837199872), clock 43, endpoint 13890243431 + 94143178827 z. -/
def route406 : Chain :=
  ⟨⟨11680281816850, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11680281816850 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 1237870 (mod 8388608): B = 11682008821522 (mod 79164837199872), clock 43, endpoint 125030674730 + 847288609443 z. -/
def route407 : Chain :=
  ⟨⟨11682008821522, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11682008821522 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 1238029 (mod 8388608): B = 11683509333778 (mod 79164837199872), clock 43, endpoint 4631360537 + 31381059609 z. -/
def route408 : Chain :=
  ⟨⟨11683509333778, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11683509333778 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 1238210 (mod 8388608): B = 11685217464082 (mod 79164837199872), clock 43, endpoint 13896112925 + 94143178827 z. -/
def route409 : Chain :=
  ⟨⟨11685217464082, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11685217464082 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 1238224 (mod 8388608): B = 11685349584658 (mod 79164837199872), clock 43, endpoint 375199291154 + 2541865828329 z. -/
def route410 : Chain :=
  ⟨⟨11685349584658, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11685349584658 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 1238236 (mod 8388608): B = 11685462830866 (mod 79164837199872), clock 43, endpoint 41689214147 + 282429536481 z. -/
def route411 : Chain :=
  ⟨⟨11685462830866, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11685462830866 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 1238338 (mod 8388608): B = 11686425423634 (mod 79164837199872), clock 43, endpoint 4632516479 + 31381059609 z. -/
def route412 : Chain :=
  ⟨⟨11686425423634, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11686425423634 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 1238733 (mod 8388608): B = 11690153111314 (mod 79164837199872), clock 43, endpoint 13901982419 + 94143178827 z. -/
def route413 : Chain :=
  ⟨⟨11690153111314, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11690153111314 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 1238980 (mod 8388608): B = 11692484095762 (mod 79164837199872), clock 43, endpoint 125142789917 + 847288609443 z. -/
def route414 : Chain :=
  ⟨⟨11692484095762, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11692484095762 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 1239263 (mod 8388608): B = 11695154818834 (mod 79164837199872), clock 43, endpoint 125171374241 + 847288609443 z. -/
def route415 : Chain :=
  ⟨⟨11695154818834, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11695154818834 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 1239393 (mod 8388608): B = 11696381652754 (mod 79164837199872), clock 43, endpoint 13909389428 + 94143178827 z. -/
def route416 : Chain :=
  ⟨⟨11696381652754, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11696381652754 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 1239522 (mod 8388608): B = 11697599049490 (mod 79164837199872), clock 43, endpoint 4636945721 + 31381059609 z. -/
def route417 : Chain :=
  ⟨⟨11697599049490, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11697599049490 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 1239796 (mod 8388608): B = 11700184837906 (mod 79164837199872), clock 43, endpoint 125225209730 + 847288609443 z. -/
def route418 : Chain :=
  ⟨⟨11700184837906, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11700184837906 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 1239836 (mod 8388608): B = 11700562325266 (mod 79164837199872), clock 43, endpoint 125229249917 + 847288609443 z. -/
def route419 : Chain :=
  ⟨⟨11700562325266, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11700562325266 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 1240036 (mod 8388608): B = 11702449762066 (mod 79164837199872), clock 43, endpoint 125249450852 + 847288609443 z. -/
def route420 : Chain :=
  ⟨⟨11702449762066, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11702449762066 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 1240989 (mod 8388608): B = 11711443398418 (mod 79164837199872), clock 43, endpoint 4642433642 + 31381059609 z. -/
def route421 : Chain :=
  ⟨⟨11711443398418, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11711443398418 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 1241289 (mod 8388608): B = 11714274553618 (mod 79164837199872), clock 43, endpoint 41792003237 + 282429536481 z. -/
def route422 : Chain :=
  ⟨⟨11714274553618, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11714274553618 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 1241362 (mod 8388608): B = 11714963468050 (mod 79164837199872), clock 43, endpoint 41794461020 + 282429536481 z. -/
def route423 : Chain :=
  ⟨⟨11714963468050, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11714963468050 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 1241378 (mod 8388608): B = 11715114462994 (mod 79164837199872), clock 43, endpoint 13931666570 + 94143178827 z. -/
def route424 : Chain :=
  ⟨⟨11715114462994, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11715114462994 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 1241515 (mod 8388608): B = 11716407357202 (mod 79164837199872), clock 43, endpoint 125398836767 + 847288609443 z. -/
def route425 : Chain :=
  ⟨⟨11716407357202, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11716407357202 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 1242167 (mod 8388608): B = 11722560401170 (mod 79164837199872), clock 43, endpoint 4646840438 + 31381059609 z. -/
def route426 : Chain :=
  ⟨⟨11722560401170, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11722560401170 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 1242345 (mod 8388608): B = 11724240219922 (mod 79164837199872), clock 43, endpoint 4647506321 + 31381059609 z. -/
def route427 : Chain :=
  ⟨⟨11724240219922, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11724240219922 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 1242689 (mod 8388608): B = 11727486611218 (mod 79164837199872), clock 43, endpoint 4648793195 + 31381059609 z. -/
def route428 : Chain :=
  ⟨⟨11727486611218, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11727486611218 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 1242883 (mod 8388608): B = 11729317424914 (mod 79164837199872), clock 43, endpoint 125537011157 + 847288609443 z. -/
def route429 : Chain :=
  ⟨⟨11729317424914, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11729317424914 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 1243428 (mod 8388608): B = 11734460690194 (mod 79164837199872), clock 43, endpoint 1130328528329 + 7625597484987 z. -/
def route430 : Chain :=
  ⟨⟨11734460690194, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11734460690194 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 1243740 (mod 8388608): B = 11737405091602 (mod 79164837199872), clock 43, endpoint 41874524054 + 282429536481 z. -/
def route431 : Chain :=
  ⟨⟨11737405091602, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11737405091602 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 1243838 (mod 8388608): B = 11738329935634 (mod 79164837199872), clock 43, endpoint 4653091505 + 31381059609 z. -/
def route432 : Chain :=
  ⟨⟨11738329935634, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11738329935634 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 1243904 (mod 8388608): B = 11738952789778 (mod 79164837199872), clock 43, endpoint 125640136928 + 847288609443 z. -/
def route433 : Chain :=
  ⟨⟨11738952789778, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11738952789778 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 1243943 (mod 8388608): B = 11739320839954 (mod 79164837199872), clock 43, endpoint 4653484301 + 31381059609 z. -/
def route434 : Chain :=
  ⟨⟨11739320839954, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11739320839954 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 1244336 (mod 8388608): B = 11743029653266 (mod 79164837199872), clock 43, endpoint 13964863439 + 94143178827 z. -/
def route435 : Chain :=
  ⟨⟨11743029653266, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11743029653266 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 1245059 (mod 8388608): B = 11749852737298 (mod 79164837199872), clock 43, endpoint 41918932442 + 282429536481 z. -/
def route436 : Chain :=
  ⟨⟨11749852737298, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11749852737298 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 1245095 (mod 8388608): B = 11750192475922 (mod 79164837199872), clock 43, endpoint 4657793834 + 31381059609 z. -/
def route437 : Chain :=
  ⟨⟨11750192475922, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11750192475922 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 1245382 (mod 8388608): B = 11752900947730 (mod 79164837199872), clock 43, endpoint 13976602427 + 94143178827 z. -/
def route438 : Chain :=
  ⟨⟨11752900947730, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11752900947730 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 1246302 (mod 8388608): B = 11761583157010 (mod 79164837199872), clock 43, endpoint 41960782046 + 282429536481 z. -/
def route439 : Chain :=
  ⟨⟨11761583157010, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11761583157010 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 1246353 (mod 8388608): B = 11762064453394 (mod 79164837199872), clock 43, endpoint 125887497374 + 847288609443 z. -/
def route440 : Chain :=
  ⟨⟨11762064453394, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11762064453394 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 1246483 (mod 8388608): B = 11763291287314 (mod 79164837199872), clock 43, endpoint 4662986222 + 31381059609 z. -/
def route441 : Chain :=
  ⟨⟨11763291287314, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11763291287314 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 1246928 (mod 8388608): B = 11767490834194 (mod 79164837199872), clock 43, endpoint 41981858354 + 282429536481 z. -/
def route442 : Chain :=
  ⟨⟨11767490834194, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11767490834194 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 1248270 (mod 8388608): B = 11780155535122 (mod 79164837199872), clock 43, endpoint 14009013704 + 94143178827 z. -/
def route443 : Chain :=
  ⟨⟨11780155535122, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11780155535122 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 1248580 (mod 8388608): B = 11783081062162 (mod 79164837199872), clock 43, endpoint 1135011913013 + 7625597484987 z. -/
def route444 : Chain :=
  ⟨⟨11783081062162, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11783081062162 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 1248708 (mod 8388608): B = 11784289021714 (mod 79164837199872), clock 43, endpoint 126125363378 + 847288609443 z. -/
def route445 : Chain :=
  ⟨⟨11784289021714, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11784289021714 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 1248746 (mod 8388608): B = 11784647634706 (mod 79164837199872), clock 43, endpoint 4671451910 + 31381059609 z. -/
def route446 : Chain :=
  ⟨⟨11784647634706, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11784647634706 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 1248772 (mod 8388608): B = 11784893001490 (mod 79164837199872), clock 43, endpoint 378395483033 + 2541865828329 z. -/
def route447 : Chain :=
  ⟨⟨11784893001490, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11784893001490 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 1249108 (mod 8388608): B = 11788063895314 (mod 79164837199872), clock 43, endpoint 378497295740 + 2541865828329 z. -/
def route448 : Chain :=
  ⟨⟨11788063895314, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11788063895314 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 1249454 (mod 8388608): B = 11791329160978 (mod 79164837199872), clock 43, endpoint 14022301430 + 94143178827 z. -/
def route449 : Chain :=
  ⟨⟨11791329160978, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11791329160978 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 1249648 (mod 8388608): B = 11793159974674 (mod 79164837199872), clock 43, endpoint 126220307771 + 847288609443 z. -/
def route450 : Chain :=
  ⟨⟨11793159974674, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11793159974674 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 1249683 (mod 8388608): B = 11793490276114 (mod 79164837199872), clock 43, endpoint 126223842935 + 847288609443 z. -/
def route451 : Chain :=
  ⟨⟨11793490276114, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11793490276114 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 1250241 (mod 8388608): B = 11798756224786 (mod 79164837199872), clock 43, endpoint 126280203542 + 847288609443 z. -/
def route452 : Chain :=
  ⟨⟨11798756224786, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11798756224786 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 1250535 (mod 8388608): B = 11801530756882 (mod 79164837199872), clock 43, endpoint 14034433214 + 94143178827 z. -/
def route453 : Chain :=
  ⟨⟨11801530756882, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11801530756882 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 1250774 (mod 8388608): B = 11803786243858 (mod 79164837199872), clock 43, endpoint 126334039034 + 847288609443 z. -/
def route454 : Chain :=
  ⟨⟨11803786243858, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11803786243858 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 1250987 (mod 8388608): B = 11805796364050 (mod 79164837199872), clock 43, endpoint 14039505893 + 94143178827 z. -/
def route455 : Chain :=
  ⟨⟨11805796364050, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11805796364050 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 1251090 (mod 8388608): B = 11806768394002 (mod 79164837199872), clock 43, endpoint 14040661835 + 94143178827 z. -/
def route456 : Chain :=
  ⟨⟨11806768394002, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11806768394002 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 1251787 (mod 8388608): B = 11813346111250 (mod 79164837199872), clock 43, endpoint 1560942677 + 10460353203 z. -/
def route457 : Chain :=
  ⟨⟨11813346111250, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11813346111250 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 1252047 (mod 8388608): B = 11815799779090 (mod 79164837199872), clock 43, endpoint 42154205996 + 282429536481 z. -/
def route458 : Chain :=
  ⟨⟨11815799779090, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11815799779090 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 1252091 (mod 8388608): B = 11816215015186 (mod 79164837199872), clock 43, endpoint 42155687396 + 282429536481 z. -/
def route459 : Chain :=
  ⟨⟨11816215015186, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11816215015186 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 1252224 (mod 8388608): B = 11817470160658 (mod 79164837199872), clock 43, endpoint 126480495809 + 847288609443 z. -/
def route460 : Chain :=
  ⟨⟨11817470160658, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11817470160658 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 1252428 (mod 8388608): B = 11819395346194 (mod 79164837199872), clock 43, endpoint 42167033588 + 282429536481 z. -/
def route461 : Chain :=
  ⟨⟨11819395346194, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11819395346194 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 1252849 (mod 8388608): B = 11823368400658 (mod 79164837199872), clock 43, endpoint 42181207913 + 282429536481 z. -/
def route462 : Chain :=
  ⟨⟨11823368400658, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11823368400658 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 1253248 (mod 8388608): B = 11827133837074 (mod 79164837199872), clock 43, endpoint 14064880511 + 94143178827 z. -/
def route463 : Chain :=
  ⟨⟨11827133837074, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11827133837074 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 1253352 (mod 8388608): B = 11828115304210 (mod 79164837199872), clock 43, endpoint 14066047676 + 94143178827 z. -/
def route464 : Chain :=
  ⟨⟨11828115304210, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11828115304210 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 1253840 (mod 8388608): B = 11832720650002 (mod 79164837199872), clock 43, endpoint 14071524374 + 94143178827 z. -/
def route465 : Chain :=
  ⟨⟨11832720650002, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11832720650002 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 1254275 (mod 8388608): B = 11836825825042 (mod 79164837199872), clock 43, endpoint 126687656393 + 847288609443 z. -/
def route466 : Chain :=
  ⟨⟨11836825825042, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11836825825042 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 1254528 (mod 8388608): B = 11839213432594 (mod 79164837199872), clock 43, endpoint 42237736859 + 282429536481 z. -/
def route467 : Chain :=
  ⟨⟨11839213432594, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11839213432594 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 1254545 (mod 8388608): B = 11839373864722 (mod 79164837199872), clock 43, endpoint 126714927656 + 847288609443 z. -/
def route468 : Chain :=
  ⟨⟨11839373864722, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11839373864722 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 1254620 (mod 8388608): B = 11840081653522 (mod 79164837199872), clock 43, endpoint 380167509017 + 2541865828329 z. -/
def route469 : Chain :=
  ⟨⟨11840081653522, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11840081653522 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 1254641 (mod 8388608): B = 11840279834386 (mod 79164837199872), clock 43, endpoint 14080513790 + 94143178827 z. -/
def route470 : Chain :=
  ⟨⟨11840279834386, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11840279834386 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 1255248 (mod 8388608): B = 11846008205074 (mod 79164837199872), clock 43, endpoint 42261977981 + 282429536481 z. -/
def route471 : Chain :=
  ⟨⟨11846008205074, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11846008205074 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 1255963 (mod 8388608): B = 11852755791634 (mod 79164837199872), clock 43, endpoint 14095350254 + 94143178827 z. -/
def route472 : Chain :=
  ⟨⟨11852755791634, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11852755791634 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 1256010 (mod 8388608): B = 11853199339282 (mod 79164837199872), clock 43, endpoint 14095877723 + 94143178827 z. -/
def route473 : Chain :=
  ⟨⟨11853199339282, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11853199339282 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 1256137 (mod 8388608): B = 11854397861650 (mod 79164837199872), clock 43, endpoint 14097303011 + 94143178827 z. -/
def route474 : Chain :=
  ⟨⟨11854397861650, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11854397861650 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 1256417 (mod 8388608): B = 11857040273170 (mod 79164837199872), clock 43, endpoint 126904008404 + 847288609443 z. -/
def route475 : Chain :=
  ⟨⟨11857040273170, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11857040273170 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 1256591 (mod 8388608): B = 11858682343186 (mod 79164837199872), clock 43, endpoint 4700799380 + 31381059609 z. -/
def route476 : Chain :=
  ⟨⟨11858682343186, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11858682343186 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 1256930 (mod 8388608): B = 11861881548562 (mod 79164837199872), clock 43, endpoint 42318607934 + 282429536481 z. -/
def route477 : Chain :=
  ⟨⟨11861881548562, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11861881548562 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 1257458 (mod 8388608): B = 11866864381714 (mod 79164837199872), clock 43, endpoint 127009154270 + 847288609443 z. -/
def route478 : Chain :=
  ⟨⟨11866864381714, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11866864381714 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 1257489 (mod 8388608): B = 11867156934418 (mod 79164837199872), clock 43, endpoint 4704158720 + 31381059609 z. -/
def route479 : Chain :=
  ⟨⟨11867156934418, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11867156934418 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 1258655 (mod 8388608): B = 11878160690962 (mod 79164837199872), clock 43, endpoint 14125561874 + 94143178827 z. -/
def route480 : Chain :=
  ⟨⟨11878160690962, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11878160690962 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 1258911 (mod 8388608): B = 11880576610066 (mod 79164837199872), clock 43, endpoint 1569826100 + 10460353203 z. -/
def route481 : Chain :=
  ⟨⟨11880576610066, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11880576610066 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 1259062 (mod 8388608): B = 11882001624850 (mod 79164837199872), clock 43, endpoint 14130129530 + 94143178827 z. -/
def route482 : Chain :=
  ⟨⟨11882001624850, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11882001624850 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 1259987 (mod 8388608): B = 11890731020050 (mod 79164837199872), clock 43, endpoint 127264595087 + 847288609443 z. -/
def route483 : Chain :=
  ⟨⟨11890731020050, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11890731020050 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 1260143 (mod 8388608): B = 11892203220754 (mod 79164837199872), clock 43, endpoint 4714087106 + 31381059609 z. -/
def route484 : Chain :=
  ⟨⟨11892203220754, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11892203220754 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 1260376 (mod 8388608): B = 11894402084626 (mod 79164837199872), clock 43, endpoint 42434628635 + 282429536481 z. -/
def route485 : Chain :=
  ⟨⟨11894402084626, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11894402084626 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 1260415 (mod 8388608): B = 11894770134802 (mod 79164837199872), clock 43, endpoint 42435941696 + 282429536481 z. -/
def route486 : Chain :=
  ⟨⟨11894770134802, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11894770134802 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 1260572 (mod 8388608): B = 11896251772690 (mod 79164837199872), clock 43, endpoint 127323682820 + 847288609443 z. -/
def route487 : Chain :=
  ⟨⟨11896251772690, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11896251772690 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 1261035 (mod 8388608): B = 11900621188882 (mod 79164837199872), clock 43, endpoint 4717424000 + 31381059609 z. -/
def route488 : Chain :=
  ⟨⟨11900621188882, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11900621188882 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 1261070 (mod 8388608): B = 11900951490322 (mod 79164837199872), clock 43, endpoint 127373983148 + 847288609443 z. -/
def route489 : Chain :=
  ⟨⟨11900951490322, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11900951490322 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 1261081 (mod 8388608): B = 11901055299346 (mod 79164837199872), clock 43, endpoint 14152788245 + 94143178827 z. -/
def route490 : Chain :=
  ⟨⟨11901055299346, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11901055299346 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 1261115 (mod 8388608): B = 11901376163602 (mod 79164837199872), clock 43, endpoint 14153169818 + 94143178827 z. -/
def route491 : Chain :=
  ⟨⟨11901376163602, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11901376163602 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 1261289 (mod 8388608): B = 11903018233618 (mod 79164837199872), clock 43, endpoint 4718374193 + 31381059609 z. -/
def route492 : Chain :=
  ⟨⟨11903018233618, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11903018233618 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 1261471 (mod 8388608): B = 11904735801106 (mod 79164837199872), clock 43, endpoint 14157165116 + 94143178827 z. -/
def route493 : Chain :=
  ⟨⟨11904735801106, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11904735801106 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 1261661 (mod 8388608): B = 11906528866066 (mod 79164837199872), clock 43, endpoint 1573255271 + 10460353203 z. -/
def route494 : Chain :=
  ⟨⟨11906528866066, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11906528866066 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 1261828 (mod 8388608): B = 11908104875794 (mod 79164837199872), clock 43, endpoint 42483514898 + 282429536481 z. -/
def route495 : Chain :=
  ⟨⟨11908104875794, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11908104875794 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 1262114 (mod 8388608): B = 11910803910418 (mod 79164837199872), clock 43, endpoint 4721460446 + 31381059609 z. -/
def route496 : Chain :=
  ⟨⟨11910803910418, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11910803910418 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 1262461 (mod 8388608): B = 11914078613266 (mod 79164837199872), clock 43, endpoint 4722758543 + 31381059609 z. -/
def route497 : Chain :=
  ⟨⟨11914078613266, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11914078613266 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 1262627 (mod 8388608): B = 11915645185810 (mod 79164837199872), clock 43, endpoint 382593742274 + 2541865828329 z. -/
def route498 : Chain :=
  ⟨⟨11915645185810, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11915645185810 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 1262665 (mod 8388608): B = 11916003798802 (mod 79164837199872), clock 43, endpoint 42511695203 + 282429536481 z. -/
def route499 : Chain :=
  ⟨⟨11916003798802, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11916003798802 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 1262732 (mod 8388608): B = 11916636090130 (mod 79164837199872), clock 43, endpoint 42513950972 + 282429536481 z. -/
def route500 : Chain :=
  ⟨⟨11916636090130, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11916636090130 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 1264275 (mod 8388608): B = 11931197665042 (mod 79164837199872), clock 43, endpoint 42565901042 + 282429536481 z. -/
def route501 : Chain :=
  ⟨⟨11931197665042, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11931197665042 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 1264594 (mod 8388608): B = 11934208126738 (mod 79164837199872), clock 43, endpoint 1149569312555 + 7625597484987 z. -/
def route502 : Chain :=
  ⟨⟨11934208126738, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11934208126738 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 1264756 (mod 8388608): B = 11935736950546 (mod 79164837199872), clock 43, endpoint 127746286373 + 847288609443 z. -/
def route503 : Chain :=
  ⟨⟨11935736950546, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11935736950546 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 1265042 (mod 8388608): B = 11938435985170 (mod 79164837199872), clock 43, endpoint 4732413842 + 31381059609 z. -/
def route504 : Chain :=
  ⟨⟨11938435985170, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11938435985170 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 1265357 (mod 8388608): B = 11941408698130 (mod 79164837199872), clock 43, endpoint 4733592230 + 31381059609 z. -/
def route505 : Chain :=
  ⟨⟨11941408698130, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11941408698130 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 1265362 (mod 8388608): B = 11941455884050 (mod 79164837199872), clock 43, endpoint 14200832801 + 94143178827 z. -/
def route506 : Chain :=
  ⟨⟨11941455884050, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11941455884050 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 1265633 (mod 8388608): B = 11944013360914 (mod 79164837199872), clock 43, endpoint 42611622491 + 282429536481 z. -/
def route507 : Chain :=
  ⟨⟨11944013360914, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11944013360914 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 1265739 (mod 8388608): B = 11945013702418 (mod 79164837199872), clock 43, endpoint 4735021259 + 31381059609 z. -/
def route508 : Chain :=
  ⟨⟨11945013702418, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11945013702418 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 1266283 (mod 8388608): B = 11950147530514 (mod 79164837199872), clock 43, endpoint 42633506837 + 282429536481 z. -/
def route509 : Chain :=
  ⟨⟨11950147530514, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11950147530514 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 1266397 (mod 8388608): B = 11951223369490 (mod 79164837199872), clock 43, endpoint 1579160927 + 10460353203 z. -/
def route510 : Chain :=
  ⟨⟨11951223369490, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11951223369490 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 1266546 (mod 8388608): B = 11952629509906 (mod 79164837199872), clock 43, endpoint 14214120527 + 94143178827 z. -/
def route511 : Chain :=
  ⟨⟨11952629509906, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11952629509906 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 1266799 (mod 8388608): B = 11955017117458 (mod 79164837199872), clock 43, endpoint 14216959883 + 94143178827 z. -/
def route512 : Chain :=
  ⟨⟨11955017117458, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11955017117458 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 1267444 (mod 8388608): B = 11961104101138 (mod 79164837199872), clock 43, endpoint 128017786934 + 847288609443 z. -/
def route513 : Chain :=
  ⟨⟨11961104101138, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11961104101138 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 1267522 (mod 8388608): B = 11961840201490 (mod 79164837199872), clock 43, endpoint 14225073923 + 94143178827 z. -/
def route514 : Chain :=
  ⟨⟨11961840201490, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11961840201490 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 1268002 (mod 8388608): B = 11966370049810 (mod 79164837199872), clock 43, endpoint 4743486947 + 31381059609 z. -/
def route515 : Chain :=
  ⟨⟨11966370049810, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11966370049810 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 1268321 (mod 8388608): B = 11969380511506 (mod 79164837199872), clock 43, endpoint 14234040893 + 94143178827 z. -/
def route516 : Chain :=
  ⟨⟨11969380511506, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11969380511506 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 1268475 (mod 8388608): B = 11970833837842 (mod 79164837199872), clock 43, endpoint 384365768258 + 2541865828329 z. -/
def route517 : Chain :=
  ⟨⟨11970833837842, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11970833837842 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 1268765 (mod 8388608): B = 11973570621202 (mod 79164837199872), clock 43, endpoint 1582113755 + 10460353203 z. -/
def route518 : Chain :=
  ⟨⟨11973570621202, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11973570621202 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 1268986 (mod 8388608): B = 11975656238866 (mod 79164837199872), clock 43, endpoint 14241504017 + 94143178827 z. -/
def route519 : Chain :=
  ⟨⟨11975656238866, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11975656238866 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 1269160 (mod 8388608): B = 11977298308882 (mod 79164837199872), clock 43, endpoint 42730370318 + 282429536481 z. -/
def route520 : Chain :=
  ⟨⟨11977298308882, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11977298308882 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 1269180 (mod 8388608): B = 11977487052562 (mod 79164837199872), clock 43, endpoint 4747893743 + 31381059609 z. -/
def route521 : Chain :=
  ⟨⟨11977487052562, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11977487052562 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 1269888 (mod 8388608): B = 11984168578834 (mod 79164837199872), clock 43, endpoint 14251626929 + 94143178827 z. -/
def route522 : Chain :=
  ⟨⟨11984168578834, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11984168578834 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 1269922 (mod 8388608): B = 11984489443090 (mod 79164837199872), clock 43, endpoint 128268076520 + 847288609443 z. -/
def route523 : Chain :=
  ⟨⟨11984489443090, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11984489443090 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 1270078 (mod 8388608): B = 11985961643794 (mod 79164837199872), clock 43, endpoint 42761277749 + 282429536481 z. -/
def route524 : Chain :=
  ⟨⟨11985961643794, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11985961643794 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 1270364 (mod 8388608): B = 11988660678418 (mod 79164837199872), clock 43, endpoint 4752322985 + 31381059609 z. -/
def route525 : Chain :=
  ⟨⟨11988660678418, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11988660678418 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 1270495 (mod 8388608): B = 11989896949522 (mod 79164837199872), clock 43, endpoint 384977856584 + 2541865828329 z. -/
def route526 : Chain :=
  ⟨⟨11989896949522, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11989896949522 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 1270864 (mod 8388608): B = 11993379270418 (mod 79164837199872), clock 43, endpoint 14262580325 + 94143178827 z. -/
def route527 : Chain :=
  ⟨⟨11993379270418, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11993379270418 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 1270924 (mod 8388608): B = 11993945501458 (mod 79164837199872), clock 43, endpoint 42789761066 + 282429536481 z. -/
def route528 : Chain :=
  ⟨⟨11993945501458, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11993945501458 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 1272324 (mod 8388608): B = 12007157559058 (mod 79164837199872), clock 43, endpoint 14278965527 + 94143178827 z. -/
def route529 : Chain :=
  ⟨⟨12007157559058, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12007157559058 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 1272599 (mod 8388608): B = 12009752784658 (mod 79164837199872), clock 43, endpoint 42846155342 + 282429536481 z. -/
def route530 : Chain :=
  ⟨⟨12009752784658, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12009752784658 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 1272828 (mod 8388608): B = 12011913899794 (mod 79164837199872), clock 43, endpoint 42853865366 + 282429536481 z. -/
def route531 : Chain :=
  ⟨⟨12011913899794, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12011913899794 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 1272862 (mod 8388608): B = 12012234764050 (mod 79164837199872), clock 43, endpoint 42855010085 + 282429536481 z. -/
def route532 : Chain :=
  ⟨⟨12012234764050, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12012234764050 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 1273059 (mod 8388608): B = 12014093889298 (mod 79164837199872), clock 43, endpoint 42861642725 + 282429536481 z. -/
def route533 : Chain :=
  ⟨⟨12014093889298, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12014093889298 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 1273338 (mod 8388608): B = 12016726863634 (mod 79164837199872), clock 43, endpoint 1587816155 + 10460353203 z. -/
def route534 : Chain :=
  ⟨⟨12016726863634, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12016726863634 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 1273706 (mod 8388608): B = 12020199747346 (mod 79164837199872), clock 43, endpoint 4764825119 + 31381059609 z. -/
def route535 : Chain :=
  ⟨⟨12020199747346, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12020199747346 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 1273776 (mod 8388608): B = 12020860350226 (mod 79164837199872), clock 43, endpoint 128657348525 + 847288609443 z. -/
def route536 : Chain :=
  ⟨⟨12020860350226, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12020860350226 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 1273811 (mod 8388608): B = 12021190651666 (mod 79164837199872), clock 43, endpoint 128660883689 + 847288609443 z. -/
def route537 : Chain :=
  ⟨⟨12021190651666, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12021190651666 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 1274227 (mod 8388608): B = 12025116520210 (mod 79164837199872), clock 43, endpoint 1588924712 + 10460353203 z. -/
def route538 : Chain :=
  ⟨⟨12025116520210, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12025116520210 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 1276035 (mod 8388608): B = 12042178948882 (mod 79164837199872), clock 43, endpoint 128885518082 + 847288609443 z. -/
def route539 : Chain :=
  ⟨⟨12042178948882, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12042178948882 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 1276146 (mod 8388608): B = 12043226476306 (mod 79164837199872), clock 43, endpoint 42965576534 + 282429536481 z. -/
def route540 : Chain :=
  ⟨⟨12043226476306, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12043226476306 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 1276386 (mod 8388608): B = 12045491400466 (mod 79164837199872), clock 43, endpoint 4774850768 + 31381059609 z. -/
def route541 : Chain :=
  ⟨⟨12045491400466, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12045491400466 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 1276633 (mod 8388608): B = 12047822384914 (mod 79164837199872), clock 43, endpoint 1591924925 + 10460353203 z. -/
def route542 : Chain :=
  ⟨⟨12047822384914, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12047822384914 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 1276865 (mod 8388608): B = 12050011811602 (mod 79164837199872), clock 43, endpoint 42989783987 + 282429536481 z. -/
def route543 : Chain :=
  ⟨⟨12050011811602, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12050011811602 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 1277163 (mod 8388608): B = 12052824092434 (mod 79164837199872), clock 43, endpoint 14333272373 + 94143178827 z. -/
def route544 : Chain :=
  ⟨⟨12052824092434, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12052824092434 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 1277465 (mod 8388608): B = 12055674122002 (mod 79164837199872), clock 43, endpoint 4778887214 + 31381059609 z. -/
def route545 : Chain :=
  ⟨⟨12055674122002, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12055674122002 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 1277535 (mod 8388608): B = 12056334724882 (mod 79164837199872), clock 43, endpoint 4779149078 + 31381059609 z. -/
def route546 : Chain :=
  ⟨⟨12056334724882, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12056334724882 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 1278083 (mod 8388608): B = 12061506301714 (mod 79164837199872), clock 43, endpoint 387277126958 + 2541865828329 z. -/
def route547 : Chain :=
  ⟨⟨12061506301714, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12061506301714 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 1278442 (mod 8388608): B = 12064894250770 (mod 79164837199872), clock 43, endpoint 4782542087 + 31381059609 z. -/
def route548 : Chain :=
  ⟨⟨12064894250770, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12064894250770 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 1278664 (mod 8388608): B = 12066989305618 (mod 79164837199872), clock 43, endpoint 43050353123 + 282429536481 z. -/
def route549 : Chain :=
  ⟨⟨12066989305618, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12066989305618 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 1279052 (mod 8388608): B = 12070650933010 (mod 79164837199872), clock 43, endpoint 129190249181 + 847288609443 z. -/
def route550 : Chain :=
  ⟨⟨12070650933010, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12070650933010 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 1279311 (mod 8388608): B = 12073095163666 (mod 79164837199872), clock 43, endpoint 4785792941 + 31381059609 z. -/
def route551 : Chain :=
  ⟨⟨12073095163666, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12073095163666 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 1279342 (mod 8388608): B = 12073387716370 (mod 79164837199872), clock 43, endpoint 129219540536 + 847288609443 z. -/
def route552 : Chain :=
  ⟨⟨12073387716370, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12073387716370 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 1279548 (mod 8388608): B = 12075331776274 (mod 79164837199872), clock 43, endpoint 129240347498 + 847288609443 z. -/
def route553 : Chain :=
  ⟨⟨12075331776274, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12075331776274 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 1279616 (mod 8388608): B = 12075973504786 (mod 79164837199872), clock 43, endpoint 43082405273 + 282429536481 z. -/
def route554 : Chain :=
  ⟨⟨12075973504786, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12075973504786 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 1280180 (mod 8388608): B = 12081296076562 (mod 79164837199872), clock 43, endpoint 4789043795 + 31381059609 z. -/
def route555 : Chain :=
  ⟨⟨12081296076562, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12081296076562 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 1280659 (mod 8388608): B = 12085816487698 (mod 79164837199872), clock 43, endpoint 388057691072 + 2541865828329 z. -/
def route556 : Chain :=
  ⟨⟨12085816487698, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12085816487698 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 1280696 (mod 8388608): B = 12086165663506 (mod 79164837199872), clock 43, endpoint 43118766956 + 282429536481 z. -/
def route557 : Chain :=
  ⟨⟨12086165663506, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12086165663506 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 1280750 (mod 8388608): B = 12086675271442 (mod 79164837199872), clock 43, endpoint 14373528347 + 94143178827 z. -/
def route558 : Chain :=
  ⟨⟨12086675271442, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12086675271442 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 1280822 (mod 8388608): B = 12087354748690 (mod 79164837199872), clock 43, endpoint 43123009151 + 282429536481 z. -/
def route559 : Chain :=
  ⟨⟨12087354748690, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12087354748690 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 1281054 (mod 8388608): B = 12089544175378 (mod 79164837199872), clock 43, endpoint 43130820179 + 282429536481 z. -/
def route560 : Chain :=
  ⟨⟨12089544175378, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12089544175378 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 1281259 (mod 8388608): B = 12091478798098 (mod 79164837199872), clock 43, endpoint 4793080241 + 31381059609 z. -/
def route561 : Chain :=
  ⟨⟨12091478798098, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12091478798098 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 1281294 (mod 8388608): B = 12091809099538 (mod 79164837199872), clock 43, endpoint 4793211173 + 31381059609 z. -/
def route562 : Chain :=
  ⟨⟨12091809099538, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12091809099538 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 1281410 (mod 8388608): B = 12092903812882 (mod 79164837199872), clock 43, endpoint 14380935356 + 94143178827 z. -/
def route563 : Chain :=
  ⟨⟨12092903812882, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12092903812882 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 1281582 (mod 8388608): B = 12094527008530 (mod 79164837199872), clock 43, endpoint 129445791005 + 847288609443 z. -/
def route564 : Chain :=
  ⟨⟨12094527008530, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12094527008530 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 1282061 (mod 8388608): B = 12099047419666 (mod 79164837199872), clock 43, endpoint 4796080454 + 31381059609 z. -/
def route565 : Chain :=
  ⟨⟨12099047419666, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12099047419666 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 1282179 (mod 8388608): B = 12100161007378 (mod 79164837199872), clock 43, endpoint 388518272381 + 2541865828329 z. -/
def route566 : Chain :=
  ⟨⟨12100161007378, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12100161007378 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 1282239 (mod 8388608): B = 12100727238418 (mod 79164837199872), clock 43, endpoint 4796746337 + 31381059609 z. -/
def route567 : Chain :=
  ⟨⟨12100727238418, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12100727238418 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 1282273 (mod 8388608): B = 12101048102674 (mod 79164837199872), clock 43, endpoint 43171861745 + 282429536481 z. -/
def route568 : Chain :=
  ⟨⟨12101048102674, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12101048102674 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 1282386 (mod 8388608): B = 12102114504466 (mod 79164837199872), clock 43, endpoint 14391888752 + 94143178827 z. -/
def route569 : Chain :=
  ⟨⟨12102114504466, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12102114504466 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 1283282 (mod 8388608): B = 12110570221330 (mod 79164837199872), clock 43, endpoint 43205832983 + 282429536481 z. -/
def route570 : Chain :=
  ⟨⟨12110570221330, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12110570221330 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 1283638 (mod 8388608): B = 12113929858834 (mod 79164837199872), clock 43, endpoint 14405939624 + 94143178827 z. -/
def route571 : Chain :=
  ⟨⟨12113929858834, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12113929858834 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 1283661 (mod 8388608): B = 12114146914066 (mod 79164837199872), clock 43, endpoint 1600688639 + 10460353203 z. -/
def route572 : Chain :=
  ⟨⟨12114146914066, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12114146914066 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 1283679 (mod 8388608): B = 12114316783378 (mod 79164837199872), clock 43, endpoint 1600711085 + 10460353203 z. -/
def route573 : Chain :=
  ⟨⟨12114316783378, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12114316783378 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 1283933 (mod 8388608): B = 12116713828114 (mod 79164837199872), clock 43, endpoint 43227750998 + 282429536481 z. -/
def route574 : Chain :=
  ⟨⟨12116713828114, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12116713828114 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 1283986 (mod 8388608): B = 12117213998866 (mod 79164837199872), clock 43, endpoint 4803281714 + 31381059609 z. -/
def route575 : Chain :=
  ⟨⟨12117213998866, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12117213998866 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 1284222 (mod 8388608): B = 12119441174290 (mod 79164837199872), clock 43, endpoint 43237481114 + 282429536481 z. -/
def route576 : Chain :=
  ⟨⟨12119441174290, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12119441174290 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 1284429 (mod 8388608): B = 12121394671378 (mod 79164837199872), clock 43, endpoint 4804938938 + 31381059609 z. -/
def route577 : Chain :=
  ⟨⟨12121394671378, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12121394671378 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 1284568 (mod 8388608): B = 12122706439954 (mod 79164837199872), clock 43, endpoint 1601819642 + 10460353203 z. -/
def route578 : Chain :=
  ⟨⟨12122706439954, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12122706439954 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 1284711 (mod 8388608): B = 12124055957266 (mod 79164837199872), clock 43, endpoint 1601997959 + 10460353203 z. -/
def route579 : Chain :=
  ⟨⟨12124055957266, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12124055957266 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 1284770 (mod 8388608): B = 12124612751122 (mod 79164837199872), clock 43, endpoint 43255931303 + 282429536481 z. -/
def route580 : Chain :=
  ⟨⟨12124612751122, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12124612751122 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 1285257 (mod 8388608): B = 12129208659730 (mod 79164837199872), clock 43, endpoint 43272327728 + 282429536481 z. -/
def route581 : Chain :=
  ⟨⟨12129208659730, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12129208659730 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 1285362 (mod 8388608): B = 12130199564050 (mod 79164837199872), clock 43, endpoint 43275862892 + 282429536481 z. -/
def route582 : Chain :=
  ⟨⟨12130199564050, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12130199564050 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 1285428 (mod 8388608): B = 12130822418194 (mod 79164837199872), clock 43, endpoint 389502764930 + 2541865828329 z. -/
def route583 : Chain :=
  ⟨⟨12130822418194, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12130822418194 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 1285995 (mod 8388608): B = 12136173301522 (mod 79164837199872), clock 43, endpoint 4810797209 + 31381059609 z. -/
def route584 : Chain :=
  ⟨⟨12136173301522, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12136173301522 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 1286388 (mod 8388608): B = 12139882114834 (mod 79164837199872), clock 43, endpoint 14436802163 + 94143178827 z. -/
def route585 : Chain :=
  ⟨⟨12139882114834, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12139882114834 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 1286454 (mod 8388608): B = 12140504968978 (mod 79164837199872), clock 43, endpoint 43312628591 + 282429536481 z. -/
def route586 : Chain :=
  ⟨⟨12140504968978, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12140504968978 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 1286493 (mod 8388608): B = 12140873019154 (mod 79164837199872), clock 43, endpoint 14437980551 + 94143178827 z. -/
def route587 : Chain :=
  ⟨⟨12140873019154, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12140873019154 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 1286716 (mod 8388608): B = 12142977511186 (mod 79164837199872), clock 43, endpoint 389893046987 + 2541865828329 z. -/
def route588 : Chain :=
  ⟨⟨12142977511186, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12142977511186 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 1286827 (mod 8388608): B = 12144025038610 (mod 79164837199872), clock 43, endpoint 129975560516 + 847288609443 z. -/
def route589 : Chain :=
  ⟨⟨12144025038610, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12144025038610 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 1286864 (mod 8388608): B = 12144374214418 (mod 79164837199872), clock 43, endpoint 4814048063 + 31381059609 z. -/
def route590 : Chain :=
  ⟨⟨12144374214418, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12144374214418 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 1286889 (mod 8388608): B = 12144610144018 (mod 79164837199872), clock 43, endpoint 14442424760 + 94143178827 z. -/
def route591 : Chain :=
  ⟨⟨12144610144018, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12144610144018 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 1286972 (mod 8388608): B = 12145393430290 (mod 79164837199872), clock 43, endpoint 43330068731 + 282429536481 z. -/
def route592 : Chain :=
  ⟨⟨12145393430290, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12145393430290 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 1287147 (mod 8388608): B = 12147044937490 (mod 79164837199872), clock 43, endpoint 4815106742 + 31381059609 z. -/
def route593 : Chain :=
  ⟨⟨12147044937490, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12147044937490 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 1287179 (mod 8388608): B = 12147346927378 (mod 79164837199872), clock 43, endpoint 4815226451 + 31381059609 z. -/
def route594 : Chain :=
  ⟨⟨12147346927378, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12147346927378 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 1287469 (mod 8388608): B = 12150083710738 (mod 79164837199872), clock 43, endpoint 14448933947 + 94143178827 z. -/
def route595 : Chain :=
  ⟨⟨12150083710738, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12150083710738 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 1287537 (mod 8388608): B = 12150725439250 (mod 79164837199872), clock 43, endpoint 14449697093 + 94143178827 z. -/
def route596 : Chain :=
  ⟨⟨12150725439250, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12150725439250 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 1287567 (mod 8388608): B = 12151008554770 (mod 79164837199872), clock 43, endpoint 4816677926 + 31381059609 z. -/
def route597 : Chain :=
  ⟨⟨12151008554770, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12151008554770 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 1288120 (mod 8388608): B = 12156227317522 (mod 79164837199872), clock 43, endpoint 1606248884 + 10460353203 z. -/
def route598 : Chain :=
  ⟨⟨12156227317522, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12156227317522 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 1288214 (mod 8388608): B = 12157114412818 (mod 79164837199872), clock 43, endpoint 43371884666 + 282429536481 z. -/
def route599 : Chain :=
  ⟨⟨12157114412818, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12157114412818 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 1288271 (mod 8388608): B = 12157652332306 (mod 79164837199872), clock 43, endpoint 14457934586 + 94143178827 z. -/
def route600 : Chain :=
  ⟨⟨12157652332306, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12157652332306 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 1288397 (mod 8388608): B = 12158841417490 (mod 79164837199872), clock 43, endpoint 1606594295 + 10460353203 z. -/
def route601 : Chain :=
  ⟨⟨12158841417490, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12158841417490 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 1289200 (mod 8388608): B = 12166419476242 (mod 79164837199872), clock 43, endpoint 43405081535 + 282429536481 z. -/
def route602 : Chain :=
  ⟨⟨12166419476242, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12166419476242 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 1289537 (mod 8388608): B = 12169599807250 (mod 79164837199872), clock 43, endpoint 43416427727 + 282429536481 z. -/
def route603 : Chain :=
  ⟨⟨12169599807250, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12169599807250 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 1289929 (mod 8388608): B = 12173299183378 (mod 79164837199872), clock 43, endpoint 4825513964 + 31381059609 z. -/
def route604 : Chain :=
  ⟨⟨12173299183378, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12173299183378 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 1290173 (mod 8388608): B = 12175601856274 (mod 79164837199872), clock 43, endpoint 1608808916 + 10460353203 z. -/
def route605 : Chain :=
  ⟨⟨12175601856274, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12175601856274 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 1290322 (mod 8388608): B = 12177007996690 (mod 79164837199872), clock 43, endpoint 14480952428 + 94143178827 z. -/
def route606 : Chain :=
  ⟨⟨12177007996690, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12177007996690 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 1290372 (mod 8388608): B = 12177479855890 (mod 79164837199872), clock 43, endpoint 43444540694 + 282429536481 z. -/
def route607 : Chain :=
  ⟨⟨12177479855890, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12177479855890 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 1290651 (mod 8388608): B = 12180112830226 (mod 79164837199872), clock 43, endpoint 43453934129 + 282429536481 z. -/
def route608 : Chain :=
  ⟨⟨12180112830226, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12180112830226 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 1290811 (mod 8388608): B = 12181622779666 (mod 79164837199872), clock 43, endpoint 14486440349 + 94143178827 z. -/
def route609 : Chain :=
  ⟨⟨12181622779666, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12181622779666 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 1290914 (mod 8388608): B = 12182594809618 (mod 79164837199872), clock 43, endpoint 14487596291 + 94143178827 z. -/
def route610 : Chain :=
  ⟨⟨12182594809618, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12182594809618 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 1291115 (mod 8388608): B = 12184491683602 (mod 79164837199872), clock 43, endpoint 43469556185 + 282429536481 z. -/
def route611 : Chain :=
  ⟨⟨12184491683602, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12184491683602 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 1291730 (mod 8388608): B = 12190295551762 (mod 79164837199872), clock 43, endpoint 43490262143 + 282429536481 z. -/
def route612 : Chain :=
  ⟨⟨12190295551762, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12190295551762 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 1292060 (mod 8388608): B = 12193409822482 (mod 79164837199872), clock 43, endpoint 130504117970 + 847288609443 z. -/
def route613 : Chain :=
  ⟨⟨12193409822482, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12193409822482 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 1292097 (mod 8388608): B = 12193758998290 (mod 79164837199872), clock 43, endpoint 14500872794 + 94143178827 z. -/
def route614 : Chain :=
  ⟨⟨12193758998290, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12193758998290 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 1292287 (mod 8388608): B = 12195552063250 (mod 79164837199872), clock 43, endpoint 43509015344 + 282429536481 z. -/
def route615 : Chain :=
  ⟨⟨12195552063250, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12195552063250 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 1292428 (mod 8388608): B = 12196882706194 (mod 79164837199872), clock 43, endpoint 43513762565 + 282429536481 z. -/
def route616 : Chain :=
  ⟨⟨12196882706194, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12196882706194 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 1292480 (mod 8388608): B = 12197373439762 (mod 79164837199872), clock 43, endpoint 14505171104 + 94143178827 z. -/
def route617 : Chain :=
  ⟨⟨12197373439762, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12197373439762 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 1292926 (mod 8388608): B = 12201582423826 (mod 79164837199872), clock 43, endpoint 130591588016 + 847288609443 z. -/
def route618 : Chain :=
  ⟨⟨12201582423826, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12201582423826 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 1293134 (mod 8388608): B = 12203545358098 (mod 79164837199872), clock 43, endpoint 4837503593 + 31381059609 z. -/
def route619 : Chain :=
  ⟨⟨12203545358098, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12203545358098 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 1293278 (mod 8388608): B = 12204904312594 (mod 79164837199872), clock 43, endpoint 1175644274951 + 7625597484987 z. -/
def route620 : Chain :=
  ⟨⟨12204904312594, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12204904312594 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 1293470 (mod 8388608): B = 12206716251922 (mod 79164837199872), clock 43, endpoint 43548844853 + 282429536481 z. -/
def route621 : Chain :=
  ⟨⟨12206716251922, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12206716251922 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 1293508 (mod 8388608): B = 12207074864914 (mod 79164837199872), clock 43, endpoint 391951118207 + 2541865828329 z. -/
def route622 : Chain :=
  ⟨⟨12207074864914, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12207074864914 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 1294414 (mod 8388608): B = 12215624953618 (mod 79164837199872), clock 43, endpoint 43580627660 + 282429536481 z. -/
def route623 : Chain :=
  ⟨⟨12215624953618, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12215624953618 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 1294673 (mod 8388608): B = 12218069184274 (mod 79164837199872), clock 43, endpoint 14529782576 + 94143178827 z. -/
def route624 : Chain :=
  ⟨⟨12218069184274, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12218069184274 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 1294743 (mod 8388608): B = 12218729787154 (mod 79164837199872), clock 43, endpoint 14530568168 + 94143178827 z. -/
def route625 : Chain :=
  ⟨⟨12218729787154, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12218729787154 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 1294778 (mod 8388608): B = 12219060088594 (mod 79164837199872), clock 43, endpoint 14530960964 + 94143178827 z. -/
def route626 : Chain :=
  ⟨⟨12219060088594, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12219060088594 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 1295706 (mod 8388608): B = 12227817795346 (mod 79164837199872), clock 43, endpoint 4847125223 + 31381059609 z. -/
def route627 : Chain :=
  ⟨⟨12227817795346, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12227817795346 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 1295751 (mod 8388608): B = 12228242468626 (mod 79164837199872), clock 43, endpoint 130876926221 + 847288609443 z. -/
def route628 : Chain :=
  ⟨⟨12228242468626, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12228242468626 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 1296221 (mod 8388608): B = 12232677945106 (mod 79164837199872), clock 43, endpoint 43641466139 + 282429536481 z. -/
def route629 : Chain :=
  ⟨⟨12232677945106, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12232677945106 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 1296298 (mod 8388608): B = 12233404608274 (mod 79164837199872), clock 43, endpoint 4849339844 + 31381059609 z. -/
def route630 : Chain :=
  ⟨⟨12233404608274, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12233404608274 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 1296535 (mod 8388608): B = 12235641220882 (mod 79164837199872), clock 43, endpoint 130956113882 + 847288609443 z. -/
def route631 : Chain :=
  ⟨⟨12235641220882, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12235641220882 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 1297124 (mod 8388608): B = 12241199722258 (mod 79164837199872), clock 43, endpoint 131015605634 + 847288609443 z. -/
def route632 : Chain :=
  ⟨⟨12241199722258, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12241199722258 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 1297300 (mod 8388608): B = 12242860666642 (mod 79164837199872), clock 43, endpoint 43677794153 + 282429536481 z. -/
def route633 : Chain :=
  ⟨⟨12242860666642, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12242860666642 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 1297520 (mod 8388608): B = 12244936847122 (mod 79164837199872), clock 43, endpoint 43685201162 + 282429536481 z. -/
def route634 : Chain :=
  ⟨⟨12244936847122, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12244936847122 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 1297683 (mod 8388608): B = 12246475108114 (mod 79164837199872), clock 43, endpoint 43690689083 + 282429536481 z. -/
def route635 : Chain :=
  ⟨⟨12246475108114, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12246475108114 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 1297737 (mod 8388608): B = 12246984716050 (mod 79164837199872), clock 43, endpoint 14564169056 + 94143178827 z. -/
def route636 : Chain :=
  ⟨⟨12246984716050, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12246984716050 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 1298414 (mod 8388608): B = 12253373689618 (mod 79164837199872), clock 43, endpoint 43715300555 + 282429536481 z. -/
def route637 : Chain :=
  ⟨⟨12253373689618, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12253373689618 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 1298456 (mod 8388608): B = 12253770051346 (mod 79164837199872), clock 43, endpoint 4857412736 + 31381059609 z. -/
def route638 : Chain :=
  ⟨⟨12253770051346, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12253770051346 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 1298518 (mod 8388608): B = 12254355156754 (mod 79164837199872), clock 43, endpoint 43718802050 + 282429536481 z. -/
def route639 : Chain :=
  ⟨⟨12254355156754, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12254355156754 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 1298572 (mod 8388608): B = 12254864764690 (mod 79164837199872), clock 43, endpoint 14573540045 + 94143178827 z. -/
def route640 : Chain :=
  ⟨⟨12254864764690, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12254864764690 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 1299245 (mod 8388608): B = 12261215989522 (mod 79164837199872), clock 43, endpoint 14581092953 + 94143178827 z. -/
def route641 : Chain :=
  ⟨⟨12261215989522, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12261215989522 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 1299369 (mod 8388608): B = 12262386200338 (mod 79164837199872), clock 43, endpoint 4860828191 + 31381059609 z. -/
def route642 : Chain :=
  ⟨⟨12262386200338, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12262386200338 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 1299388 (mod 8388608): B = 12262565506834 (mod 79164837199872), clock 43, endpoint 43748093405 + 282429536481 z. -/
def route643 : Chain :=
  ⟨⟨12262565506834, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12262565506834 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 1299922 (mod 8388608): B = 12267604963090 (mod 79164837199872), clock 43, endpoint 43766072237 + 282429536481 z. -/
def route644 : Chain :=
  ⟨⟨12267604963090, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12267604963090 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 1300858 (mod 8388608): B = 12276438167314 (mod 79164837199872), clock 43, endpoint 1622132804 + 10460353203 z. -/
def route645 : Chain :=
  ⟨⟨12276438167314, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12276438167314 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 1300991 (mod 8388608): B = 12277693312786 (mod 79164837199872), clock 43, endpoint 131406190706 + 847288609443 z. -/
def route646 : Chain :=
  ⟨⟨12277693312786, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12277693312786 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 1301025 (mod 8388608): B = 12278014177042 (mod 79164837199872), clock 43, endpoint 43803208289 + 282429536481 z. -/
def route647 : Chain :=
  ⟨⟨12278014177042, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12278014177042 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 1301234 (mod 8388608): B = 12279986548498 (mod 79164837199872), clock 43, endpoint 43810244948 + 282429536481 z. -/
def route648 : Chain :=
  ⟨⟨12279986548498, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12279986548498 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 1301709 (mod 8388608): B = 12284469210898 (mod 79164837199872), clock 43, endpoint 14608745786 + 94143178827 z. -/
def route649 : Chain :=
  ⟨⟨12284469210898, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12284469210898 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 1301949 (mod 8388608): B = 12286734135058 (mod 79164837199872), clock 43, endpoint 14611439243 + 94143178827 z. -/
def route650 : Chain :=
  ⟨⟨12286734135058, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12286734135058 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 1302016 (mod 8388608): B = 12287366426386 (mod 79164837199872), clock 43, endpoint 131509720496 + 847288609443 z. -/
def route651 : Chain :=
  ⟨⟨12287366426386, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12287366426386 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 1302454 (mod 8388608): B = 12291499912978 (mod 79164837199872), clock 43, endpoint 43851320183 + 282429536481 z. -/
def route652 : Chain :=
  ⟨⟨12291499912978, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12291499912978 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 1302596 (mod 8388608): B = 12292839993106 (mod 79164837199872), clock 43, endpoint 131568303206 + 847288609443 z. -/
def route653 : Chain :=
  ⟨⟨12292839993106, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12292839993106 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 1302912 (mod 8388608): B = 12295822143250 (mod 79164837199872), clock 43, endpoint 4874082248 + 31381059609 z. -/
def route654 : Chain :=
  ⟨⟨12295822143250, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12295822143250 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 1303485 (mod 8388608): B = 12301229649682 (mod 79164837199872), clock 43, endpoint 14628677375 + 94143178827 z. -/
def route655 : Chain :=
  ⟨⟨12301229649682, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12301229649682 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 1303536 (mod 8388608): B = 12301710946066 (mod 79164837199872), clock 43, endpoint 131663247599 + 847288609443 z. -/
def route656 : Chain :=
  ⟨⟨12301710946066, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12301710946066 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 1303612 (mod 8388608): B = 12302428172050 (mod 79164837199872), clock 43, endpoint 43890307985 + 282429536481 z. -/
def route657 : Chain :=
  ⟨⟨12302428172050, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12302428172050 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 1303710 (mod 8388608): B = 12303353016082 (mod 79164837199872), clock 43, endpoint 131680822412 + 847288609443 z. -/
def route658 : Chain :=
  ⟨⟨12303353016082, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12303353016082 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 1304123 (mod 8388608): B = 12307250573074 (mod 79164837199872), clock 43, endpoint 43907512448 + 282429536481 z. -/
def route659 : Chain :=
  ⟨⟨12307250573074, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12307250573074 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 1304316 (mod 8388608): B = 12309071949586 (mod 79164837199872), clock 43, endpoint 14638003472 + 94143178827 z. -/
def route660 : Chain :=
  ⟨⟨12309071949586, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12309071949586 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 1304851 (mod 8388608): B = 12314120843026 (mod 79164837199872), clock 43, endpoint 131796068744 + 847288609443 z. -/
def route661 : Chain :=
  ⟨⟨12314120843026, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12314120843026 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 1305002 (mod 8388608): B = 12315545857810 (mod 79164837199872), clock 43, endpoint 1627300253 + 10460353203 z. -/
def route662 : Chain :=
  ⟨⟨12315545857810, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12315545857810 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 1305048 (mod 8388608): B = 12315979968274 (mod 79164837199872), clock 43, endpoint 14646218519 + 94143178827 z. -/
def route663 : Chain :=
  ⟨⟨12315979968274, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12315979968274 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 1305185 (mod 8388608): B = 12317272862482 (mod 79164837199872), clock 43, endpoint 131829804308 + 847288609443 z. -/
def route664 : Chain :=
  ⟨⟨12317272862482, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12317272862482 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 1305258 (mod 8388608): B = 12317961776914 (mod 79164837199872), clock 43, endpoint 14648575295 + 94143178827 z. -/
def route665 : Chain :=
  ⟨⟨12317961776914, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12317961776914 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 1305326 (mod 8388608): B = 12318603505426 (mod 79164837199872), clock 43, endpoint 14649338441 + 94143178827 z. -/
def route666 : Chain :=
  ⟨⟨12318603505426, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12318603505426 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 1305527 (mod 8388608): B = 12320500379410 (mod 79164837199872), clock 43, endpoint 43954782635 + 282429536481 z. -/
def route667 : Chain :=
  ⟨⟨12320500379410, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12320500379410 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 1305908 (mod 8388608): B = 12324095946514 (mod 79164837199872), clock 43, endpoint 131902830683 + 847288609443 z. -/
def route668 : Chain :=
  ⟨⟨12324095946514, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12324095946514 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 1306015 (mod 8388608): B = 12325105725202 (mod 79164837199872), clock 43, endpoint 4885690304 + 31381059609 z. -/
def route669 : Chain :=
  ⟨⟨12325105725202, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12325105725202 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 1306081 (mod 8388608): B = 12325728579346 (mod 79164837199872), clock 43, endpoint 1628645735 + 10460353203 z. -/
def route670 : Chain :=
  ⟨⟨12325728579346, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12325728579346 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 1306409 (mod 8388608): B = 12328823975698 (mod 79164837199872), clock 43, endpoint 43984478009 + 282429536481 z. -/
def route671 : Chain :=
  ⟨⟨12328823975698, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12328823975698 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 1306429 (mod 8388608): B = 12329012719378 (mod 79164837199872), clock 43, endpoint 4887239042 + 31381059609 z. -/
def route672 : Chain :=
  ⟨⟨12329012719378, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12329012719378 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 1306734 (mod 8388608): B = 12331891060498 (mod 79164837199872), clock 43, endpoint 43995420182 + 282429536481 z. -/
def route673 : Chain :=
  ⟨⟨12331891060498, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12331891060498 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 1306929 (mod 8388608): B = 12333731311378 (mod 79164837199872), clock 43, endpoint 14667328496 + 94143178827 z. -/
def route674 : Chain :=
  ⟨⟨12333731311378, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12333731311378 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 1307337 (mod 8388608): B = 12337581682450 (mod 79164837199872), clock 43, endpoint 44015722121 + 282429536481 z. -/
def route675 : Chain :=
  ⟨⟨12337581682450, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12337581682450 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 1307414 (mod 8388608): B = 12338308345618 (mod 79164837199872), clock 43, endpoint 14672771525 + 94143178827 z. -/
def route676 : Chain :=
  ⟨⟨12338308345618, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12338308345618 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 1307484 (mod 8388608): B = 12338968948498 (mod 79164837199872), clock 43, endpoint 14673557117 + 94143178827 z. -/
def route677 : Chain :=
  ⟨⟨12338968948498, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12338968948498 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 1308336 (mod 8388608): B = 12347009429266 (mod 79164837199872), clock 43, endpoint 44049356678 + 282429536481 z. -/
def route678 : Chain :=
  ⟨⟨12347009429266, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12347009429266 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 1308495 (mod 8388608): B = 12348509941522 (mod 79164837199872), clock 43, endpoint 14684903309 + 94143178827 z. -/
def route679 : Chain :=
  ⟨⟨12348509941522, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12348509941522 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 1308651 (mod 8388608): B = 12349982142226 (mod 79164837199872), clock 43, endpoint 44059962170 + 282429536481 z. -/
def route680 : Chain :=
  ⟨⟨12349982142226, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12349982142226 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 1308831 (mod 8388608): B = 12351680835346 (mod 79164837199872), clock 43, endpoint 1632074906 + 10460353203 z. -/
def route681 : Chain :=
  ⟨⟨12351680835346, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12351680835346 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 1309389 (mod 8388608): B = 12356946784018 (mod 79164837199872), clock 43, endpoint 4898312147 + 31381059609 z. -/
def route682 : Chain :=
  ⟨⟨12356946784018, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12356946784018 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 1309423 (mod 8388608): B = 12357267648274 (mod 79164837199872), clock 43, endpoint 1632813113 + 10460353203 z. -/
def route683 : Chain :=
  ⟨⟨12357267648274, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12357267648274 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 1309638 (mod 8388608): B = 12359296642834 (mod 79164837199872), clock 43, endpoint 44093192705 + 282429536481 z. -/
def route684 : Chain :=
  ⟨⟨12359296642834, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12359296642834 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 1309666 (mod 8388608): B = 12359560883986 (mod 79164837199872), clock 43, endpoint 4899348380 + 31381059609 z. -/
def route685 : Chain :=
  ⟨⟨12359560883986, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12359560883986 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 1310023 (mod 8388608): B = 12362929958674 (mod 79164837199872), clock 43, endpoint 132318464915 + 847288609443 z. -/
def route686 : Chain :=
  ⟨⟨12362929958674, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12362929958674 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 1310422 (mod 8388608): B = 12366695395090 (mod 79164837199872), clock 43, endpoint 132358765778 + 847288609443 z. -/
def route687 : Chain :=
  ⟨⟨12366695395090, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12366695395090 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 1310448 (mod 8388608): B = 12366940761874 (mod 79164837199872), clock 43, endpoint 132361391900 + 847288609443 z. -/
def route688 : Chain :=
  ⟨⟨12366940761874, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12366940761874 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 1311102 (mod 8388608): B = 12373112680210 (mod 79164837199872), clock 43, endpoint 132427448957 + 847288609443 z. -/
def route689 : Chain :=
  ⟨⟨12373112680210, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12373112680210 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 1311120 (mod 8388608): B = 12373282549522 (mod 79164837199872), clock 43, endpoint 44143089014 + 282429536481 z. -/
def route690 : Chain :=
  ⟨⟨12373282549522, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12373282549522 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 1311162 (mod 8388608): B = 12373678911250 (mod 79164837199872), clock 43, endpoint 4904944787 + 31381059609 z. -/
def route691 : Chain :=
  ⟨⟨12373678911250, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12373678911250 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 1311373 (mod 8388608): B = 12375670157074 (mod 79164837199872), clock 43, endpoint 4905734120 + 31381059609 z. -/
def route692 : Chain :=
  ⟨⟨12375670157074, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12375670157074 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 1311409 (mod 8388608): B = 12376009895698 (mod 79164837199872), clock 43, endpoint 1635289598 + 10460353203 z. -/
def route693 : Chain :=
  ⟨⟨12376009895698, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12376009895698 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 1311522 (mod 8388608): B = 12377076297490 (mod 79164837199872), clock 43, endpoint 14718874547 + 94143178827 z. -/
def route694 : Chain :=
  ⟨⟨12377076297490, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12377076297490 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 1311538 (mod 8388608): B = 12377227292434 (mod 79164837199872), clock 43, endpoint 44157162332 + 282429536481 z. -/
def route695 : Chain :=
  ⟨⟨12377227292434, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12377227292434 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 1311975 (mod 8388608): B = 12381351341842 (mod 79164837199872), clock 43, endpoint 14723958449 + 94143178827 z. -/
def route696 : Chain :=
  ⟨⟨12381351341842, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12381351341842 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 1312235 (mod 8388608): B = 12383805009682 (mod 79164837199872), clock 43, endpoint 44180629085 + 282429536481 z. -/
def route697 : Chain :=
  ⟨⟨12383805009682, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12383805009682 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 1313136 (mod 8388608): B = 12392307912466 (mod 79164837199872), clock 43, endpoint 132632892461 + 847288609443 z. -/
def route698 : Chain :=
  ⟨⟨12392307912466, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12392307912466 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 1313313 (mod 8388608): B = 12393978294034 (mod 79164837199872), clock 43, endpoint 44216923430 + 282429536481 z. -/
def route699 : Chain :=
  ⟨⟨12393978294034, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12393978294034 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 1313680 (mod 8388608): B = 12397441740562 (mod 79164837199872), clock 43, endpoint 14743093223 + 94143178827 z. -/
def route700 : Chain :=
  ⟨⟨12397441740562, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12397441740562 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 1313724 (mod 8388608): B = 12397856976658 (mod 79164837199872), clock 43, endpoint 132692283209 + 847288609443 z. -/
def route701 : Chain :=
  ⟨⟨12397856976658, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12397856976658 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 1313982 (mod 8388608): B = 12400291770130 (mod 79164837199872), clock 43, endpoint 4915494164 + 31381059609 z. -/
def route702 : Chain :=
  ⟨⟨12400291770130, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12400291770130 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 1314160 (mod 8388608): B = 12401971588882 (mod 79164837199872), clock 43, endpoint 44245440416 + 282429536481 z. -/
def route703 : Chain :=
  ⟨⟨12401971588882, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12401971588882 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 1314205 (mod 8388608): B = 12402396262162 (mod 79164837199872), clock 43, endpoint 14748985163 + 94143178827 z. -/
def route704 : Chain :=
  ⟨⟨12402396262162, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12402396262162 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 1314288 (mod 8388608): B = 12403179548434 (mod 79164837199872), clock 43, endpoint 44249749949 + 282429536481 z. -/
def route705 : Chain :=
  ⟨⟨12403179548434, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12403179548434 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 1314377 (mod 8388608): B = 12404019457810 (mod 79164837199872), clock 43, endpoint 14750915474 + 94143178827 z. -/
def route706 : Chain :=
  ⟨⟨12404019457810, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12404019457810 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 1314427 (mod 8388608): B = 12404491317010 (mod 79164837199872), clock 43, endpoint 44254429832 + 282429536481 z. -/
def route707 : Chain :=
  ⟨⟨12404491317010, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12404491317010 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 1314657 (mod 8388608): B = 12406661869330 (mod 79164837199872), clock 43, endpoint 14754057842 + 94143178827 z. -/
def route708 : Chain :=
  ⟨⟨12406661869330, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12406661869330 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 1314832 (mod 8388608): B = 12408313376530 (mod 79164837199872), clock 43, endpoint 398412589160 + 2541865828329 z. -/
def route709 : Chain :=
  ⟨⟨12408313376530, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12408313376530 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 1314962 (mod 8388608): B = 12409540210450 (mod 79164837199872), clock 43, endpoint 4919160260 + 31381059609 z. -/
def route710 : Chain :=
  ⟨⟨12409540210450, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12409540210450 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 1315012 (mod 8388608): B = 12410012069650 (mod 79164837199872), clock 43, endpoint 132822377228 + 847288609443 z. -/
def route711 : Chain :=
  ⟨⟨12410012069650, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12410012069650 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 1315030 (mod 8388608): B = 12410181938962 (mod 79164837199872), clock 43, endpoint 44274731771 + 282429536481 z. -/
def route712 : Chain :=
  ⟨⟨12410181938962, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12410181938962 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 1315055 (mod 8388608): B = 12410417868562 (mod 79164837199872), clock 43, endpoint 44275573478 + 282429536481 z. -/
def route713 : Chain :=
  ⟨⟨12410417868562, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12410417868562 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 1315277 (mod 8388608): B = 12412512923410 (mod 79164837199872), clock 43, endpoint 4920338648 + 31381059609 z. -/
def route714 : Chain :=
  ⟨⟨12412512923410, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12412512923410 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 1316073 (mod 8388608): B = 12420024921874 (mod 79164837199872), clock 43, endpoint 4923316415 + 31381059609 z. -/
def route715 : Chain :=
  ⟨⟨12420024921874, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12420024921874 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 1316431 (mod 8388608): B = 12423403433746 (mod 79164837199872), clock 43, endpoint 14773966985 + 94143178827 z. -/
def route716 : Chain :=
  ⟨⟨12423403433746, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12423403433746 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 1316465 (mod 8388608): B = 12423724298002 (mod 79164837199872), clock 43, endpoint 14774348558 + 94143178827 z. -/
def route717 : Chain :=
  ⟨⟨12423724298002, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12423724298002 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 1316850 (mod 8388608): B = 12427357613842 (mod 79164837199872), clock 43, endpoint 14778669314 + 94143178827 z. -/
def route718 : Chain :=
  ⟨⟨12427357613842, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12427357613842 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 1316942 (mod 8388608): B = 12428225834770 (mod 79164837199872), clock 43, endpoint 4926567269 + 31381059609 z. -/
def route719 : Chain :=
  ⟨⟨12428225834770, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12428225834770 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 1317248 (mod 8388608): B = 12431113613074 (mod 79164837199872), clock 43, endpoint 44349407894 + 282429536481 z. -/
def route720 : Chain :=
  ⟨⟨12431113613074, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12431113613074 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 1317440 (mod 8388608): B = 12432925552402 (mod 79164837199872), clock 43, endpoint 14785290731 + 94143178827 z. -/
def route721 : Chain :=
  ⟨⟨12432925552402, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12432925552402 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 1317607 (mod 8388608): B = 12434501562130 (mod 79164837199872), clock 43, endpoint 4929054977 + 31381059609 z. -/
def route722 : Chain :=
  ⟨⟨12434501562130, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12434501562130 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 1317614 (mod 8388608): B = 12434567622418 (mod 79164837199872), clock 43, endpoint 14787243488 + 94143178827 z. -/
def route723 : Chain :=
  ⟨⟨12434567622418, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12434567622418 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 1317929 (mod 8388608): B = 12437540335378 (mod 79164837199872), clock 43, endpoint 14790778652 + 94143178827 z. -/
def route724 : Chain :=
  ⟨⟨12437540335378, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12437540335378 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 1318215 (mod 8388608): B = 12440239370002 (mod 79164837199872), clock 43, endpoint 133145895197 + 847288609443 z. -/
def route725 : Chain :=
  ⟨⟨12440239370002, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12440239370002 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 1318222 (mod 8388608): B = 12440305430290 (mod 79164837199872), clock 43, endpoint 44382200744 + 282429536481 z. -/
def route726 : Chain :=
  ⟨⟨12440305430290, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12440305430290 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 1318314 (mod 8388608): B = 12441173651218 (mod 79164837199872), clock 43, endpoint 14795099408 + 94143178827 z. -/
def route727 : Chain :=
  ⟨⟨12441173651218, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12441173651218 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 1318644 (mod 8388608): B = 12444287921938 (mod 79164837199872), clock 43, endpoint 133189226201 + 847288609443 z. -/
def route728 : Chain :=
  ⟨⟨12444287921938, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12444287921938 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 1318705 (mod 8388608): B = 12444863590162 (mod 79164837199872), clock 43, endpoint 14799487502 + 94143178827 z. -/
def route729 : Chain :=
  ⟨⟨12444863590162, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12444863590162 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 1318953 (mod 8388608): B = 12447204011794 (mod 79164837199872), clock 43, endpoint 44406812216 + 282429536481 z. -/
def route730 : Chain :=
  ⟨⟨12447204011794, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12447204011794 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 1319056 (mod 8388608): B = 12448176041746 (mod 79164837199872), clock 43, endpoint 399692520380 + 2541865828329 z. -/
def route731 : Chain :=
  ⟨⟨12448176041746, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12448176041746 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 1319406 (mod 8388608): B = 12451479056146 (mod 79164837199872), clock 43, endpoint 44422063922 + 282429536481 z. -/
def route732 : Chain :=
  ⟨⟨12451479056146, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12451479056146 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 1319457 (mod 8388608): B = 12451960352530 (mod 79164837199872), clock 43, endpoint 133271343002 + 847288609443 z. -/
def route733 : Chain :=
  ⟨⟨12451960352530, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12451960352530 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 1319730 (mod 8388608): B = 12454536703762 (mod 79164837199872), clock 43, endpoint 44432972426 + 282429536481 z. -/
def route734 : Chain :=
  ⟨⟨12454536703762, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12454536703762 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 1319773 (mod 8388608): B = 12454942502674 (mod 79164837199872), clock 43, endpoint 14811473387 + 94143178827 z. -/
def route735 : Chain :=
  ⟨⟨12454942502674, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12454942502674 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 1320043 (mod 8388608): B = 12457490542354 (mod 79164837199872), clock 43, endpoint 44443510580 + 282429536481 z. -/
def route736 : Chain :=
  ⟨⟨12457490542354, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12457490542354 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 1320600 (mod 8388608): B = 12462747053842 (mod 79164837199872), clock 43, endpoint 44462263781 + 282429536481 z. -/
def route737 : Chain :=
  ⟨⟨12462747053842, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12462747053842 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 1320710 (mod 8388608): B = 12463785144082 (mod 79164837199872), clock 43, endpoint 133397901857 + 847288609443 z. -/
def route738 : Chain :=
  ⟨⟨12463785144082, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12463785144082 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 1321238 (mod 8388608): B = 12468767977234 (mod 79164837199872), clock 43, endpoint 44483744108 + 282429536481 z. -/
def route739 : Chain :=
  ⟨⟨12468767977234, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12468767977234 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 1321258 (mod 8388608): B = 12468956720914 (mod 79164837199872), clock 43, endpoint 4942713053 + 31381059609 z. -/
def route740 : Chain :=
  ⟨⟨12468956720914, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12468956720914 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 1321822 (mod 8388608): B = 12474279292690 (mod 79164837199872), clock 43, endpoint 44503406351 + 282429536481 z. -/
def route741 : Chain :=
  ⟨⟨12474279292690, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12474279292690 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 1321860 (mod 8388608): B = 12474637905682 (mod 79164837199872), clock 43, endpoint 400542171689 + 2541865828329 z. -/
def route742 : Chain :=
  ⟨⟨12474637905682, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12474637905682 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 1321966 (mod 8388608): B = 12475638247186 (mod 79164837199872), clock 43, endpoint 14836084859 + 94143178827 z. -/
def route743 : Chain :=
  ⟨⟨12475638247186, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12475638247186 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 1322627 (mod 8388608): B = 12481876225810 (mod 79164837199872), clock 43, endpoint 14843503091 + 94143178827 z. -/
def route744 : Chain :=
  ⟨⟨12481876225810, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12481876225810 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 1322735 (mod 8388608): B = 12482895441682 (mod 79164837199872), clock 43, endpoint 14844715148 + 94143178827 z. -/
def route745 : Chain :=
  ⟨⟨12482895441682, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12482895441682 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 1322824 (mod 8388608): B = 12483735351058 (mod 79164837199872), clock 43, endpoint 4948571324 + 31381059609 z. -/
def route746 : Chain :=
  ⟨⟨12483735351058, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12483735351058 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 1322940 (mod 8388608): B = 12484830064402 (mod 79164837199872), clock 43, endpoint 14847015809 + 94143178827 z. -/
def route747 : Chain :=
  ⟨⟨12484830064402, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12484830064402 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 1323152 (mod 8388608): B = 12486830747410 (mod 79164837199872), clock 43, endpoint 400933665803 + 2541865828329 z. -/
def route748 : Chain :=
  ⟨⟨12486830747410, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12486830747410 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 1323636 (mod 8388608): B = 12491398344466 (mod 79164837199872), clock 43, endpoint 14854826837 + 94143178827 z. -/
def route749 : Chain :=
  ⟨⟨12491398344466, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12491398344466 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 1323651 (mod 8388608): B = 12491539902226 (mod 79164837199872), clock 43, endpoint 401084869799 + 2541865828329 z. -/
def route750 : Chain :=
  ⟨⟨12491539902226, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12491539902226 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 1323986 (mod 8388608): B = 12494701358866 (mod 79164837199872), clock 43, endpoint 14858754797 + 94143178827 z. -/
def route751 : Chain :=
  ⟨⟨12494701358866, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12494701358866 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 1324539 (mod 8388608): B = 12499920121618 (mod 79164837199872), clock 43, endpoint 133784648750 + 847288609443 z. -/
def route752 : Chain :=
  ⟨⟨12499920121618, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12499920121618 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 1324751 (mod 8388608): B = 12501920804626 (mod 79164837199872), clock 43, endpoint 14867340194 + 94143178827 z. -/
def route753 : Chain :=
  ⟨⟨12501920804626, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12501920804626 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 1325551 (mod 8388608): B = 12509470551826 (mod 79164837199872), clock 43, endpoint 4958772797 + 31381059609 z. -/
def route754 : Chain :=
  ⟨⟨12509470551826, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12509470551826 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 1325588 (mod 8388608): B = 12509819727634 (mod 79164837199872), clock 43, endpoint 133890602651 + 847288609443 z. -/
def route755 : Chain :=
  ⟨⟨12509819727634, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12509819727634 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 1325784 (mod 8388608): B = 12511669415698 (mod 79164837199872), clock 43, endpoint 4959644429 + 31381059609 z. -/
def route756 : Chain :=
  ⟨⟨12511669415698, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12511669415698 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 1326335 (mod 8388608): B = 12516869304082 (mod 79164837199872), clock 43, endpoint 44655351050 + 282429536481 z. -/
def route757 : Chain :=
  ⟨⟨12516869304082, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12516869304082 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 1326403 (mod 8388608): B = 12517511032594 (mod 79164837199872), clock 43, endpoint 133972921460 + 847288609443 z. -/
def route758 : Chain :=
  ⟨⟨12517511032594, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12517511032594 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 1326586 (mod 8388608): B = 12519238037266 (mod 79164837199872), clock 43, endpoint 4962644642 + 31381059609 z. -/
def route759 : Chain :=
  ⟨⟨12519238037266, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12519238037266 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 1326793 (mod 8388608): B = 12521191534354 (mod 79164837199872), clock 43, endpoint 4963419011 + 31381059609 z. -/
def route760 : Chain :=
  ⟨⟨12521191534354, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12521191534354 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 1327080 (mod 8388608): B = 12523900006162 (mod 79164837199872), clock 43, endpoint 1206371714618 + 7625597484987 z. -/
def route761 : Chain :=
  ⟨⟨12523900006162, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12523900006162 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 1327326 (mod 8388608): B = 12526221553426 (mod 79164837199872), clock 43, endpoint 14896238753 + 94143178827 z. -/
def route762 : Chain :=
  ⟨⟨12526221553426, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12526221553426 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 1327570 (mod 8388608): B = 12528524226322 (mod 79164837199872), clock 43, endpoint 14898977102 + 94143178827 z. -/
def route763 : Chain :=
  ⟨⟨12528524226322, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12528524226322 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 1327918 (mod 8388608): B = 12531808366354 (mod 79164837199872), clock 43, endpoint 14902882616 + 94143178827 z. -/
def route764 : Chain :=
  ⟨⟨12531808366354, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12531808366354 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 1327920 (mod 8388608): B = 12531827240722 (mod 79164837199872), clock 43, endpoint 14902905062 + 94143178827 z. -/
def route765 : Chain :=
  ⟨⟨12531827240722, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12531827240722 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 1328225 (mod 8388608): B = 12534705581842 (mod 79164837199872), clock 43, endpoint 4968776000 + 31381059609 z. -/
def route766 : Chain :=
  ⟨⟨12534705581842, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12534705581842 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 1329117 (mod 8388608): B = 12543123549970 (mod 79164837199872), clock 43, endpoint 402741144434 + 2541865828329 z. -/
def route767 : Chain :=
  ⟨⟨12543123549970, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12543123549970 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 1329686 (mod 8388608): B = 12548493307666 (mod 79164837199872), clock 43, endpoint 44768173268 + 282429536481 z. -/
def route768 : Chain :=
  ⟨⟨12548493307666, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12548493307666 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 1330510 (mod 8388608): B = 12556269547282 (mod 79164837199872), clock 43, endpoint 44795915885 + 282429536481 z. -/
def route769 : Chain :=
  ⟨⟨12556269547282, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12556269547282 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 1330847 (mod 8388608): B = 12559449878290 (mod 79164837199872), clock 43, endpoint 44807262077 + 282429536481 z. -/
def route770 : Chain :=
  ⟨⟨12559449878290, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12559449878290 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 1330926 (mod 8388608): B = 12560195415826 (mod 79164837199872), clock 43, endpoint 134429765597 + 847288609443 z. -/
def route771 : Chain :=
  ⟨⟨12560195415826, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12560195415826 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 1331389 (mod 8388608): B = 12564564832018 (mod 79164837199872), clock 43, endpoint 4980612251 + 31381059609 z. -/
def route772 : Chain :=
  ⟨⟨12564564832018, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12564564832018 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 1331439 (mod 8388608): B = 12565036691218 (mod 79164837199872), clock 43, endpoint 44827193666 + 282429536481 z. -/
def route773 : Chain :=
  ⟨⟨12565036691218, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12565036691218 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 1331635 (mod 8388608): B = 12566886379282 (mod 79164837199872), clock 43, endpoint 44833792637 + 282429536481 z. -/
def route774 : Chain :=
  ⟨⟨12566886379282, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12566886379282 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 1331672 (mod 8388608): B = 12567235555090 (mod 79164837199872), clock 43, endpoint 4981670930 + 31381059609 z. -/
def route775 : Chain :=
  ⟨⟨12567235555090, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12567235555090 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 1331771 (mod 8388608): B = 12568169836306 (mod 79164837199872), clock 43, endpoint 4982041280 + 31381059609 z. -/
def route776 : Chain :=
  ⟨⟨12568169836306, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12568169836306 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 1332352 (mod 8388608): B = 12573652840210 (mod 79164837199872), clock 43, endpoint 134573798261 + 847288609443 z. -/
def route777 : Chain :=
  ⟨⟨12573652840210, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12573652840210 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 1332476 (mod 8388608): B = 12574823051026 (mod 79164837199872), clock 43, endpoint 134586322841 + 847288609443 z. -/
def route778 : Chain :=
  ⟨⟨12574823051026, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12574823051026 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 1332811 (mod 8388608): B = 12577984507666 (mod 79164837199872), clock 43, endpoint 44873386469 + 282429536481 z. -/
def route779 : Chain :=
  ⟨⟨12577984507666, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12577984507666 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 1333455 (mod 8388608): B = 12584062054162 (mod 79164837199872), clock 43, endpoint 14965022936 + 94143178827 z. -/
def route780 : Chain :=
  ⟨⟨12584062054162, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12584062054162 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 1333480 (mod 8388608): B = 12584297983762 (mod 79164837199872), clock 43, endpoint 44895910511 + 282429536481 z. -/
def route781 : Chain :=
  ⟨⟨12584297983762, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12584297983762 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 1333590 (mod 8388608): B = 12585336074002 (mod 79164837199872), clock 43, endpoint 134698842047 + 847288609443 z. -/
def route782 : Chain :=
  ⟨⟨12585336074002, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12585336074002 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 1333593 (mod 8388608): B = 12585364385554 (mod 79164837199872), clock 43, endpoint 14966571674 + 94143178827 z. -/
def route783 : Chain :=
  ⟨⟨12585364385554, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12585364385554 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 1333782 (mod 8388608): B = 12587148013330 (mod 79164837199872), clock 43, endpoint 44906078315 + 282429536481 z. -/
def route784 : Chain :=
  ⟨⟨12587148013330, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12587148013330 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 1334045 (mod 8388608): B = 12589629992722 (mod 79164837199872), clock 43, endpoint 14971644353 + 94143178827 z. -/
def route785 : Chain :=
  ⟨⟨12589629992722, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12589629992722 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 1334164 (mod 8388608): B = 12590753017618 (mod 79164837199872), clock 43, endpoint 404270456186 + 2541865828329 z. -/
def route786 : Chain :=
  ⟨⟨12590753017618, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12590753017618 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 1334173 (mod 8388608): B = 12590837952274 (mod 79164837199872), clock 43, endpoint 1663675652 + 10460353203 z. -/
def route787 : Chain :=
  ⟨⟨12590837952274, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12590837952274 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 1334461 (mod 8388608): B = 12593555861266 (mod 79164837199872), clock 43, endpoint 1213081354073 + 7625597484987 z. -/
def route788 : Chain :=
  ⟨⟨12593555861266, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12593555861266 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 1334931 (mod 8388608): B = 12597991337746 (mod 79164837199872), clock 43, endpoint 44944763105 + 282429536481 z. -/
def route789 : Chain :=
  ⟨⟨12597991337746, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12597991337746 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 1335403 (mod 8388608): B = 12602445688594 (mod 79164837199872), clock 43, endpoint 14986884836 + 94143178827 z. -/
def route790 : Chain :=
  ⟨⟨12602445688594, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12602445688594 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 1335425 (mod 8388608): B = 12602653306642 (mod 79164837199872), clock 43, endpoint 44961395213 + 282429536481 z. -/
def route791 : Chain :=
  ⟨⟨12602653306642, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12602653306642 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 1335600 (mod 8388608): B = 12604304813842 (mod 79164837199872), clock 43, endpoint 4996365239 + 31381059609 z. -/
def route792 : Chain :=
  ⟨⟨12604304813842, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12604304813842 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 1335613 (mod 8388608): B = 12604427497234 (mod 79164837199872), clock 43, endpoint 14989241612 + 94143178827 z. -/
def route793 : Chain :=
  ⟨⟨12604427497234, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12604427497234 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 1335940 (mod 8388608): B = 12607513456402 (mod 79164837199872), clock 43, endpoint 44978734343 + 282429536481 z. -/
def route794 : Chain :=
  ⟨⟨12607513456402, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12607513456402 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 1335995 (mod 8388608): B = 12608032501522 (mod 79164837199872), clock 43, endpoint 14993528699 + 94143178827 z. -/
def route795 : Chain :=
  ⟨⟨12608032501522, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12608032501522 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 1335998 (mod 8388608): B = 12608060813074 (mod 79164837199872), clock 43, endpoint 14993562368 + 94143178827 z. -/
def route796 : Chain :=
  ⟨⟨12608060813074, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12608060813074 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 1336046 (mod 8388608): B = 12608513797906 (mod 79164837199872), clock 43, endpoint 44982303176 + 282429536481 z. -/
def route797 : Chain :=
  ⟨⟨12608513797906, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12608513797906 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 1336439 (mod 8388608): B = 12612222611218 (mod 79164837199872), clock 43, endpoint 44995534787 + 282429536481 z. -/
def route798 : Chain :=
  ⟨⟨12612222611218, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12612222611218 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 1336640 (mod 8388608): B = 12614119485202 (mod 79164837199872), clock 43, endpoint 45002302100 + 282429536481 z. -/
def route799 : Chain :=
  ⟨⟨12614119485202, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12614119485202 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 1336689 (mod 8388608): B = 12614581907218 (mod 79164837199872), clock 43, endpoint 135011855531 + 847288609443 z. -/
def route800 : Chain :=
  ⟨⟨12614581907218, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12614581907218 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 1336861 (mod 8388608): B = 12616205102866 (mod 79164837199872), clock 43, endpoint 45009742778 + 282429536481 z. -/
def route801 : Chain :=
  ⟨⟨12616205102866, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12616205102866 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 1338048 (mod 8388608): B = 12627407040274 (mod 79164837199872), clock 43, endpoint 15016568987 + 94143178827 z. -/
def route802 : Chain :=
  ⟨⟨12627407040274, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12627407040274 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 1338110 (mod 8388608): B = 12627992145682 (mod 79164837199872), clock 43, endpoint 45051794390 + 282429536481 z. -/
def route803 : Chain :=
  ⟨⟨12627992145682, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12627992145682 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 1338527 (mod 8388608): B = 12631927451410 (mod 79164837199872), clock 43, endpoint 1669104965 + 10460353203 z. -/
def route804 : Chain :=
  ⟨⟨12631927451410, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12631927451410 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 1338800 (mod 8388608): B = 12634503802642 (mod 79164837199872), clock 43, endpoint 135225076394 + 847288609443 z. -/
def route805 : Chain :=
  ⟨⟨12634503802642, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12634503802642 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 1338955 (mod 8388608): B = 12635966566162 (mod 79164837199872), clock 43, endpoint 15026748014 + 94143178827 z. -/
def route806 : Chain :=
  ⟨⟨12635966566162, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12635966566162 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 1339117 (mod 8388608): B = 12637495389970 (mod 79164837199872), clock 43, endpoint 5009522033 + 31381059609 z. -/
def route807 : Chain :=
  ⟨⟨12637495389970, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12637495389970 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 1339474 (mod 8388608): B = 12640864464658 (mod 79164837199872), clock 43, endpoint 135293153546 + 847288609443 z. -/
def route808 : Chain :=
  ⟨⟨12640864464658, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12640864464658 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 1339712 (mod 8388608): B = 12643110514450 (mod 79164837199872), clock 43, endpoint 5011747877 + 31381059609 z. -/
def route809 : Chain :=
  ⟨⟨12643110514450, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12643110514450 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 1339945 (mod 8388608): B = 12645309378322 (mod 79164837199872), clock 43, endpoint 45113575583 + 282429536481 z. -/
def route810 : Chain :=
  ⟨⟨12645309378322, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12645309378322 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 1340065 (mod 8388608): B = 12646441840402 (mod 79164837199872), clock 43, endpoint 135352847306 + 847288609443 z. -/
def route811 : Chain :=
  ⟨⟨12646441840402, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12646441840402 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 1340164 (mod 8388608): B = 12647376121618 (mod 79164837199872), clock 43, endpoint 45120948923 + 282429536481 z. -/
def route812 : Chain :=
  ⟨⟨12647376121618, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12647376121618 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 1340303 (mod 8388608): B = 12648687890194 (mod 79164837199872), clock 43, endpoint 1671319586 + 10460353203 z. -/
def route813 : Chain :=
  ⟨⟨12648687890194, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12648687890194 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 1340694 (mod 8388608): B = 12652377829138 (mod 79164837199872), clock 43, endpoint 15046264361 + 94143178827 z. -/
def route814 : Chain :=
  ⟨⟨12652377829138, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12652377829138 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 1341135 (mod 8388608): B = 12656539627282 (mod 79164837199872), clock 43, endpoint 5017071197 + 31381059609 z. -/
def route815 : Chain :=
  ⟨⟨12656539627282, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12656539627282 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 1341218 (mod 8388608): B = 12657322913554 (mod 79164837199872), clock 43, endpoint 15052145078 + 94143178827 z. -/
def route816 : Chain :=
  ⟨⟨12657322913554, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12657322913554 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 1341449 (mod 8388608): B = 12659502903058 (mod 79164837199872), clock 43, endpoint 1672748615 + 10460353203 z. -/
def route817 : Chain :=
  ⟨⟨12659502903058, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12659502903058 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 1341487 (mod 8388608): B = 12659861516050 (mod 79164837199872), clock 43, endpoint 1672796000 + 10460353203 z. -/
def route818 : Chain :=
  ⟨⟨12659861516050, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12659861516050 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 1341550 (mod 8388608): B = 12660456058642 (mod 79164837199872), clock 43, endpoint 135502839245 + 847288609443 z. -/
def route819 : Chain :=
  ⟨⟨12660456058642, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12660456058642 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 1342041 (mod 8388608): B = 12665089715986 (mod 79164837199872), clock 43, endpoint 1673486822 + 10460353203 z. -/
def route820 : Chain :=
  ⟨⟨12665089715986, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12665089715986 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 1342103 (mod 8388608): B = 12665674821394 (mod 79164837199872), clock 43, endpoint 45186231611 + 282429536481 z. -/
def route821 : Chain :=
  ⟨⟨12665674821394, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12665674821394 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 1342625 (mod 8388608): B = 12670601031442 (mod 79164837199872), clock 43, endpoint 45203806424 + 282429536481 z. -/
def route822 : Chain :=
  ⟨⟨12670601031442, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12670601031442 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 1342659 (mod 8388608): B = 12670921895698 (mod 79164837199872), clock 43, endpoint 45204951143 + 282429536481 z. -/
def route823 : Chain :=
  ⟨⟨12670921895698, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12670921895698 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 1343012 (mod 8388608): B = 12674253221650 (mod 79164837199872), clock 43, endpoint 135650508077 + 847288609443 z. -/
def route824 : Chain :=
  ⟨⟨12674253221650, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12674253221650 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 1343099 (mod 8388608): B = 12675074256658 (mod 79164837199872), clock 43, endpoint 406977886451 + 2541865828329 z. -/
def route825 : Chain :=
  ⟨⟨12675074256658, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12675074256658 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 1343274 (mod 8388608): B = 12676725763858 (mod 79164837199872), clock 43, endpoint 15075219035 + 94143178827 z. -/
def route826 : Chain :=
  ⟨⟨12676725763858, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12676725763858 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 1343297 (mod 8388608): B = 12676942819090 (mod 79164837199872), clock 43, endpoint 45226431470 + 282429536481 z. -/
def route827 : Chain :=
  ⟨⟨12676942819090, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12676942819090 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 1343529 (mod 8388608): B = 12679132245778 (mod 79164837199872), clock 43, endpoint 407108182484 + 2541865828329 z. -/
def route828 : Chain :=
  ⟨⟨12679132245778, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12679132245778 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 1343598 (mod 8388608): B = 12679783411474 (mod 79164837199872), clock 43, endpoint 407129090447 + 2541865828329 z. -/
def route829 : Chain :=
  ⟨⟨12679783411474, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12679783411474 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 1343855 (mod 8388608): B = 12682208767762 (mod 79164837199872), clock 43, endpoint 1675748828 + 10460353203 z. -/
def route830 : Chain :=
  ⟨⟨12682208767762, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12682208767762 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 1343895 (mod 8388608): B = 12682586255122 (mod 79164837199872), clock 43, endpoint 135739695206 + 847288609443 z. -/
def route831 : Chain :=
  ⟨⟨12682586255122, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12682586255122 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 1344455 (mod 8388608): B = 12687871078162 (mod 79164837199872), clock 43, endpoint 15088473092 + 94143178827 z. -/
def route832 : Chain :=
  ⟨⟨12687871078162, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12687871078162 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 1344558 (mod 8388608): B = 12688843108114 (mod 79164837199872), clock 43, endpoint 15089629034 + 94143178827 z. -/
def route833 : Chain :=
  ⟨⟨12688843108114, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12688843108114 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 1344929 (mod 8388608): B = 12692344303378 (mod 79164837199872), clock 43, endpoint 5031264224 + 31381059609 z. -/
def route834 : Chain :=
  ⟨⟨12692344303378, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12692344303378 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 1344935 (mod 8388608): B = 12692400926482 (mod 79164837199872), clock 43, endpoint 5031286670 + 31381059609 z. -/
def route835 : Chain :=
  ⟨⟨12692400926482, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12692400926482 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 1345300 (mod 8388608): B = 12695845498642 (mod 79164837199872), clock 43, endpoint 407644820306 + 2541865828329 z. -/
def route836 : Chain :=
  ⟨⟨12695845498642, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12695845498642 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 1345524 (mod 8388608): B = 12697959427858 (mod 79164837199872), clock 43, endpoint 407712695447 + 2541865828329 z. -/
def route837 : Chain :=
  ⟨⟨12697959427858, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12697959427858 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 1345585 (mod 8388608): B = 12698535096082 (mod 79164837199872), clock 43, endpoint 45303464369 + 282429536481 z. -/
def route838 : Chain :=
  ⟨⟨12698535096082, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12698535096082 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 1345639 (mod 8388608): B = 12699044704018 (mod 79164837199872), clock 43, endpoint 15101760818 + 94143178827 z. -/
def route839 : Chain :=
  ⟨⟨12699044704018, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12699044704018 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 1346113 (mod 8388608): B = 12703517929234 (mod 79164837199872), clock 43, endpoint 5035693466 + 31381059609 z. -/
def route840 : Chain :=
  ⟨⟨12703517929234, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12703517929234 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 1346218 (mod 8388608): B = 12704508833554 (mod 79164837199872), clock 43, endpoint 5036086262 + 31381059609 z. -/
def route841 : Chain :=
  ⟨⟨12704508833554, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12704508833554 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 1346231 (mod 8388608): B = 12704631516946 (mod 79164837199872), clock 43, endpoint 15108404681 + 94143178827 z. -/
def route842 : Chain :=
  ⟨⟨12704631516946, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12704631516946 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 1346253 (mod 8388608): B = 12704839134994 (mod 79164837199872), clock 43, endpoint 5036217194 + 31381059609 z. -/
def route843 : Chain :=
  ⟨⟨12704839134994, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12704839134994 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 1346560 (mod 8388608): B = 12707736350482 (mod 79164837199872), clock 43, endpoint 136008872657 + 847288609443 z. -/
def route844 : Chain :=
  ⟨⟨12707736350482, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12707736350482 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 1346952 (mod 8388608): B = 12711435726610 (mod 79164837199872), clock 43, endpoint 45349488830 + 282429536481 z. -/
def route845 : Chain :=
  ⟨⟨12711435726610, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12711435726610 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 1347256 (mod 8388608): B = 12714304630546 (mod 79164837199872), clock 43, endpoint 45359723972 + 282429536481 z. -/
def route846 : Chain :=
  ⟨⟨12714304630546, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12714304630546 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 1347474 (mod 8388608): B = 12716361936658 (mod 79164837199872), clock 43, endpoint 1680261617 + 10460353203 z. -/
def route847 : Chain :=
  ⟨⟨12716361936658, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12716361936658 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 1347892 (mod 8388608): B = 12720306679570 (mod 79164837199872), clock 43, endpoint 45381136961 + 282429536481 z. -/
def route848 : Chain :=
  ⟨⟨12720306679570, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12720306679570 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 1348574 (mod 8388608): B = 12726742839058 (mod 79164837199872), clock 43, endpoint 136212296069 + 847288609443 z. -/
def route849 : Chain :=
  ⟨⟨12726742839058, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12726742839058 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 1348768 (mod 8388608): B = 12728573652754 (mod 79164837199872), clock 43, endpoint 136231890977 + 847288609443 z. -/
def route850 : Chain :=
  ⟨⟨12728573652754, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12728573652754 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 1348979 (mod 8388608): B = 12730564898578 (mod 79164837199872), clock 43, endpoint 15139244774 + 94143178827 z. -/
def route851 : Chain :=
  ⟨⟨12730564898578, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12730564898578 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 1349563 (mod 8388608): B = 12736076214034 (mod 79164837199872), clock 43, endpoint 45437396564 + 282429536481 z. -/
def route852 : Chain :=
  ⟨⟨12736076214034, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12736076214034 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 1349864 (mod 8388608): B = 12738916806418 (mod 79164837199872), clock 43, endpoint 409027776293 + 2541865828329 z. -/
def route853 : Chain :=
  ⟨⟨12738916806418, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12738916806418 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 1349977 (mod 8388608): B = 12739983208210 (mod 79164837199872), clock 43, endpoint 5050148357 + 31381059609 z. -/
def route854 : Chain :=
  ⟨⟨12739983208210, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12739983208210 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 1350230 (mod 8388608): B = 12742370815762 (mod 79164837199872), clock 43, endpoint 136379559809 + 847288609443 z. -/
def route855 : Chain :=
  ⟨⟨12742370815762, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12742370815762 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 1350232 (mod 8388608): B = 12742389690130 (mod 79164837199872), clock 43, endpoint 15153306869 + 94143178827 z. -/
def route856 : Chain :=
  ⟨⟨12742389690130, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12742389690130 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 1350276 (mod 8388608): B = 12742804926226 (mod 79164837199872), clock 43, endpoint 136384206023 + 847288609443 z. -/
def route857 : Chain :=
  ⟨⟨12742804926226, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12742804926226 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 1351002 (mod 8388608): B = 12749656321810 (mod 79164837199872), clock 43, endpoint 45485845139 + 282429536481 z. -/
def route858 : Chain :=
  ⟨⟨12749656321810, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12749656321810 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 1351752 (mod 8388608): B = 12756734209810 (mod 79164837199872), clock 43, endpoint 1685596160 + 10460353203 z. -/
def route859 : Chain :=
  ⟨⟨12756734209810, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12756734209810 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 1352106 (mod 8388608): B = 12760074972946 (mod 79164837199872), clock 43, endpoint 5058112763 + 31381059609 z. -/
def route860 : Chain :=
  ⟨⟨12760074972946, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12760074972946 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 1352446 (mod 8388608): B = 12763283615506 (mod 79164837199872), clock 43, endpoint 136603386164 + 847288609443 z. -/
def route861 : Chain :=
  ⟨⟨12763283615506, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12763283615506 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 1352580 (mod 8388608): B = 12764548198162 (mod 79164837199872), clock 43, endpoint 45538973597 + 282429536481 z. -/
def route862 : Chain :=
  ⟨⟨12764548198162, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12764548198162 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 1352616 (mod 8388608): B = 12764887936786 (mod 79164837199872), clock 43, endpoint 45540185654 + 282429536481 z. -/
def route863 : Chain :=
  ⟨⟨12764887936786, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12764887936786 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 1353290 (mod 8388608): B = 12771248598802 (mod 79164837199872), clock 43, endpoint 5062542005 + 31381059609 z. -/
def route864 : Chain :=
  ⟨⟨12771248598802, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12771248598802 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 1353400 (mod 8388608): B = 12772286689042 (mod 79164837199872), clock 43, endpoint 15188860514 + 94143178827 z. -/
def route865 : Chain :=
  ⟨⟨12772286689042, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12772286689042 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 1353470 (mod 8388608): B = 12772947291922 (mod 79164837199872), clock 43, endpoint 15189646106 + 94143178827 z. -/
def route866 : Chain :=
  ⟨⟨12772947291922, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12772947291922 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 1353505 (mod 8388608): B = 12773277593362 (mod 79164837199872), clock 43, endpoint 15190038902 + 94143178827 z. -/
def route867 : Chain :=
  ⟨⟨12773277593362, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12773277593362 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 1353728 (mod 8388608): B = 12775382085394 (mod 79164837199872), clock 43, endpoint 410198622464 + 2541865828329 z. -/
def route868 : Chain :=
  ⟨⟨12775382085394, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12775382085394 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 1353779 (mod 8388608): B = 12775863381778 (mod 79164837199872), clock 43, endpoint 45579341798 + 282429536481 z. -/
def route869 : Chain :=
  ⟨⟨12775863381778, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12775863381778 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 1354312 (mod 8388608): B = 12780893400850 (mod 79164837199872), clock 43, endpoint 15199095656 + 94143178827 z. -/
def route870 : Chain :=
  ⟨⟨12780893400850, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12780893400850 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 1354326 (mod 8388608): B = 12781025521426 (mod 79164837199872), clock 43, endpoint 136793274950 + 847288609443 z. -/
def route871 : Chain :=
  ⟨⟨12781025521426, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12781025521426 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 1354481 (mod 8388608): B = 12782488284946 (mod 79164837199872), clock 43, endpoint 15200992298 + 94143178827 z. -/
def route872 : Chain :=
  ⟨⟨12782488284946, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12782488284946 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 1354530 (mod 8388608): B = 12782950706962 (mod 79164837199872), clock 43, endpoint 45604626635 + 282429536481 z. -/
def route873 : Chain :=
  ⟨⟨12782950706962, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12782950706962 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 1355122 (mod 8388608): B = 12788537519890 (mod 79164837199872), clock 43, endpoint 45624558224 + 282429536481 z. -/
def route874 : Chain :=
  ⟨⟨12788537519890, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12788537519890 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 1355471 (mod 8388608): B = 12791831097106 (mod 79164837199872), clock 43, endpoint 45636308435 + 282429536481 z. -/
def route875 : Chain :=
  ⟨⟨12791831097106, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12791831097106 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 1355811 (mod 8388608): B = 12795039739666 (mod 79164837199872), clock 43, endpoint 136943266889 + 847288609443 z. -/
def route876 : Chain :=
  ⟨⟨12795039739666, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12795039739666 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 1356249 (mod 8388608): B = 12799173226258 (mod 79164837199872), clock 43, endpoint 1691203790 + 10460353203 z. -/
def route877 : Chain :=
  ⟨⟨12799173226258, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12799173226258 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 1356596 (mod 8388608): B = 12802447929106 (mod 79164837199872), clock 43, endpoint 137022555557 + 847288609443 z. -/
def route878 : Chain :=
  ⟨⟨12802447929106, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12802447929106 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 1356612 (mod 8388608): B = 12802598924050 (mod 79164837199872), clock 43, endpoint 411072514895 + 2541865828329 z. -/
def route879 : Chain :=
  ⟨⟨12802598924050, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12802598924050 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 1357021 (mod 8388608): B = 12806458732306 (mod 79164837199872), clock 43, endpoint 15229498061 + 94143178827 z. -/
def route880 : Chain :=
  ⟨⟨12806458732306, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12806458732306 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 1357126 (mod 8388608): B = 12807449636626 (mod 79164837199872), clock 43, endpoint 15230676449 + 94143178827 z. -/
def route881 : Chain :=
  ⟨⟨12807449636626, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12807449636626 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 1357326 (mod 8388608): B = 12809337073426 (mod 79164837199872), clock 43, endpoint 45698762990 + 282429536481 z. -/
def route882 : Chain :=
  ⟨⟨12809337073426, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12809337073426 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 1357929 (mod 8388608): B = 12815027695378 (mod 79164837199872), clock 43, endpoint 1693298702 + 10460353203 z. -/
def route883 : Chain :=
  ⟨⟨12815027695378, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12815027695378 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 1358813 (mod 8388608): B = 12823370166034 (mod 79164837199872), clock 43, endpoint 45748827641 + 282429536481 z. -/
def route884 : Chain :=
  ⟨⟨12823370166034, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12823370166034 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 1358905 (mod 8388608): B = 12824238386962 (mod 79164837199872), clock 43, endpoint 15250641707 + 94143178827 z. -/
def route885 : Chain :=
  ⟨⟨12824238386962, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12824238386962 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 1359299 (mod 8388608): B = 12827956637458 (mod 79164837199872), clock 43, endpoint 45765190397 + 282429536481 z. -/
def route886 : Chain :=
  ⟨⟨12827956637458, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12827956637458 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 1359664 (mod 8388608): B = 12831401209618 (mod 79164837199872), clock 43, endpoint 137332437896 + 847288609443 z. -/
def route887 : Chain :=
  ⟨⟨12831401209618, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12831401209618 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 1359725 (mod 8388608): B = 12831976877842 (mod 79164837199872), clock 43, endpoint 1695538262 + 10460353203 z. -/
def route888 : Chain :=
  ⟨⟨12831976877842, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12831976877842 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 1359891 (mod 8388608): B = 12833543450386 (mod 79164837199872), clock 43, endpoint 45785121986 + 282429536481 z. -/
def route889 : Chain :=
  ⟨⟨12833543450386, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12833543450386 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 1360073 (mod 8388608): B = 12835261017874 (mod 79164837199872), clock 43, endpoint 5087916623 + 31381059609 z. -/
def route890 : Chain :=
  ⟨⟨12835261017874, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12835261017874 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 1360446 (mod 8388608): B = 12838781087506 (mod 79164837199872), clock 43, endpoint 137411423549 + 847288609443 z. -/
def route891 : Chain :=
  ⟨⟨12838781087506, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12838781087506 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 1360866 (mod 8388608): B = 12842744704786 (mod 79164837199872), clock 43, endpoint 45817948505 + 282429536481 z. -/
def route892 : Chain :=
  ⟨⟨12842744704786, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12842744704786 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 1361257 (mod 8388608): B = 12846434643730 (mod 79164837199872), clock 43, endpoint 5092345865 + 31381059609 z. -/
def route893 : Chain :=
  ⟨⟨12846434643730, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12846434643730 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 1361407 (mod 8388608): B = 12847850221330 (mod 79164837199872), clock 43, endpoint 15278721005 + 94143178827 z. -/
def route894 : Chain :=
  ⟨⟨12847850221330, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12847850221330 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 1362161 (mod 8388608): B = 12854965858066 (mod 79164837199872), clock 43, endpoint 5095727651 + 31381059609 z. -/
def route895 : Chain :=
  ⟨⟨12854965858066, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12854965858066 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 1362190 (mod 8388608): B = 12855239536402 (mod 79164837199872), clock 43, endpoint 45862525235 + 282429536481 z. -/
def route896 : Chain :=
  ⟨⟨12855239536402, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12855239536402 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 1362285 (mod 8388608): B = 12856136068882 (mod 79164837199872), clock 43, endpoint 15288574574 + 94143178827 z. -/
def route897 : Chain :=
  ⟨⟨12856136068882, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12856136068882 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 1362642 (mod 8388608): B = 12859505143570 (mod 79164837199872), clock 43, endpoint 45877743272 + 282429536481 z. -/
def route898 : Chain :=
  ⟨⟨12859505143570, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12859505143570 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 1362815 (mod 8388608): B = 12861137776402 (mod 79164837199872), clock 43, endpoint 45883567874 + 282429536481 z. -/
def route899 : Chain :=
  ⟨⟨12861137776402, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12861137776402 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 1363039 (mod 8388608): B = 12863251705618 (mod 79164837199872), clock 43, endpoint 5099012174 + 31381059609 z. -/
def route900 : Chain :=
  ⟨⟨12863251705618, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12863251705618 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 1363323 (mod 8388608): B = 12865931865874 (mod 79164837199872), clock 43, endpoint 15300223778 + 94143178827 z. -/
def route901 : Chain :=
  ⟨⟨12865931865874, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12865931865874 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 1363426 (mod 8388608): B = 12866903895826 (mod 79164837199872), clock 43, endpoint 15301379720 + 94143178827 z. -/
def route902 : Chain :=
  ⟨⟨12866903895826, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12866903895826 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 1363721 (mod 8388608): B = 12869687865106 (mod 79164837199872), clock 43, endpoint 45914071286 + 282429536481 z. -/
def route903 : Chain :=
  ⟨⟨12869687865106, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12869687865106 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 1364313 (mod 8388608): B = 12875274678034 (mod 79164837199872), clock 43, endpoint 45934002875 + 282429536481 z. -/
def route904 : Chain :=
  ⟨⟨12875274678034, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12875274678034 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 1364377 (mod 8388608): B = 12875878657810 (mod 79164837199872), clock 43, endpoint 15312052547 + 94143178827 z. -/
def route905 : Chain :=
  ⟨⟨12875878657810, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12875878657810 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 1364434 (mod 8388608): B = 12876416577298 (mod 79164837199872), clock 43, endpoint 137814230189 + 847288609443 z. -/
def route906 : Chain :=
  ⟨⟨12876416577298, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12876416577298 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 1364539 (mod 8388608): B = 12877407481618 (mod 79164837199872), clock 43, endpoint 137824835681 + 847288609443 z. -/
def route907 : Chain :=
  ⟨⟨12877407481618, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12877407481618 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 1364624 (mod 8388608): B = 12878209642258 (mod 79164837199872), clock 43, endpoint 413500263221 + 2541865828329 z. -/
def route908 : Chain :=
  ⟨⟨12878209642258, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12878209642258 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 1364880 (mod 8388608): B = 12880625561362 (mod 79164837199872), clock 43, endpoint 45953092757 + 282429536481 z. -/
def route909 : Chain :=
  ⟨⟨12880625561362, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12880625561362 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 1365298 (mod 8388608): B = 12884570304274 (mod 79164837199872), clock 43, endpoint 45967166075 + 282429536481 z. -/
def route910 : Chain :=
  ⟨⟨12884570304274, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12884570304274 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 1365678 (mod 8388608): B = 12888156434194 (mod 79164837199872), clock 43, endpoint 5108884445 + 31381059609 z. -/
def route911 : Chain :=
  ⟨⟨12888156434194, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12888156434194 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 1366800 (mod 8388608): B = 12898744954642 (mod 79164837199872), clock 43, endpoint 138053207243 + 847288609443 z. -/
def route912 : Chain :=
  ⟨⟨12898744954642, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12898744954642 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 1368158 (mod 8388608): B = 12911560650514 (mod 79164837199872), clock 43, endpoint 138190371590 + 847288609443 z. -/
def route913 : Chain :=
  ⟨⟨12911560650514, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12911560650514 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 1368167 (mod 8388608): B = 12911645585170 (mod 79164837199872), clock 43, endpoint 15354586739 + 94143178827 z. -/
def route914 : Chain :=
  ⟨⟨12911645585170, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12911645585170 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 1368329 (mod 8388608): B = 12913174408978 (mod 79164837199872), clock 43, endpoint 5118801608 + 31381059609 z. -/
def route915 : Chain :=
  ⟨⟨12913174408978, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12913174408978 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 1369310 (mod 8388608): B = 12922432286482 (mod 79164837199872), clock 43, endpoint 15367414331 + 94143178827 z. -/
def route916 : Chain :=
  ⟨⟨12922432286482, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12922432286482 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 1369437 (mod 8388608): B = 12923630808850 (mod 79164837199872), clock 43, endpoint 5122946540 + 31381059609 z. -/
def route917 : Chain :=
  ⟨⟨12923630808850, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12923630808850 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 1369518 (mod 8388608): B = 12924395220754 (mod 79164837199872), clock 43, endpoint 15369748661 + 94143178827 z. -/
def route918 : Chain :=
  ⟨⟨12924395220754, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12924395220754 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 1369622 (mod 8388608): B = 12925376687890 (mod 79164837199872), clock 43, endpoint 15370915826 + 94143178827 z. -/
def route919 : Chain :=
  ⟨⟨12925376687890, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12925376687890 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 1369668 (mod 8388608): B = 12925810798354 (mod 79164837199872), clock 43, endpoint 415028665934 + 2541865828329 z. -/
def route920 : Chain :=
  ⟨⟨12925810798354, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12925810798354 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 1369693 (mod 8388608): B = 12926046727954 (mod 79164837199872), clock 43, endpoint 15371712641 + 94143178827 z. -/
def route921 : Chain :=
  ⟨⟨12926046727954, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12926046727954 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 1369902 (mod 8388608): B = 12928019099410 (mod 79164837199872), clock 43, endpoint 15374058194 + 94143178827 z. -/
def route922 : Chain :=
  ⟨⟨12928019099410, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12928019099410 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 1370079 (mod 8388608): B = 12929689480978 (mod 79164837199872), clock 43, endpoint 46128133856 + 282429536481 z. -/
def route923 : Chain :=
  ⟨⟨12929689480978, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12929689480978 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 1370411 (mod 8388608): B = 12932822626066 (mod 79164837199872), clock 43, endpoint 5126590190 + 31381059609 z. -/
def route924 : Chain :=
  ⟨⟨12932822626066, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12932822626066 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 1370624 (mod 8388608): B = 12934832746258 (mod 79164837199872), clock 43, endpoint 46146483038 + 282429536481 z. -/
def route925 : Chain :=
  ⟨⟨12934832746258, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12934832746258 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 1370772 (mod 8388608): B = 12936229449490 (mod 79164837199872), clock 43, endpoint 138454397804 + 847288609443 z. -/
def route926 : Chain :=
  ⟨⟨12936229449490, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12936229449490 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 1371137 (mod 8388608): B = 12939674021650 (mod 79164837199872), clock 43, endpoint 46163754839 + 282429536481 z. -/
def route927 : Chain :=
  ⟨⟨12939674021650, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12939674021650 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 1371347 (mod 8388608): B = 12941655830290 (mod 79164837199872), clock 43, endpoint 46170825167 + 282429536481 z. -/
def route928 : Chain :=
  ⟨⟨12941655830290, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12941655830290 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 1371806 (mod 8388608): B = 12945987497746 (mod 79164837199872), clock 43, endpoint 138558836636 + 847288609443 z. -/
def route929 : Chain :=
  ⟨⟨12945987497746, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12945987497746 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 1371881 (mod 8388608): B = 12946695286546 (mod 79164837199872), clock 43, endpoint 5132089334 + 31381059609 z. -/
def route930 : Chain :=
  ⟨⟨12946695286546, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12946695286546 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 1372283 (mod 8388608): B = 12950489034514 (mod 79164837199872), clock 43, endpoint 415821047600 + 2541865828329 z. -/
def route931 : Chain :=
  ⟨⟨12950489034514, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12950489034514 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 1372370 (mod 8388608): B = 12951310069522 (mod 79164837199872), clock 43, endpoint 138615803273 + 847288609443 z. -/
def route932 : Chain :=
  ⟨⟨12951310069522, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12951310069522 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 1372856 (mod 8388608): B = 12955896540946 (mod 79164837199872), clock 43, endpoint 46221630515 + 282429536481 z. -/
def route933 : Chain :=
  ⟨⟨12955896540946, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12955896540946 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 1373154 (mod 8388608): B = 12958708821778 (mod 79164837199872), clock 43, endpoint 46231663646 + 282429536481 z. -/
def route934 : Chain :=
  ⟨⟨12958708821778, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12958708821778 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 1373187 (mod 8388608): B = 12959020248850 (mod 79164837199872), clock 43, endpoint 138698324090 + 847288609443 z. -/
def route935 : Chain :=
  ⟨⟨12959020248850, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12959020248850 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 1373341 (mod 8388608): B = 12960473575186 (mod 79164837199872), clock 43, endpoint 1712517023 + 10460353203 z. -/
def route936 : Chain :=
  ⟨⟨12960473575186, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12960473575186 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 1373753 (mod 8388608): B = 12964361694994 (mod 79164837199872), clock 43, endpoint 5139092324 + 31381059609 z. -/
def route937 : Chain :=
  ⟨⟨12964361694994, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12964361694994 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 1374092 (mod 8388608): B = 12967560900370 (mod 79164837199872), clock 43, endpoint 138789733319 + 847288609443 z. -/
def route938 : Chain :=
  ⟨⟨12967560900370, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12967560900370 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 1374140 (mod 8388608): B = 12968013885202 (mod 79164837199872), clock 43, endpoint 46264860515 + 282429536481 z. -/
def route939 : Chain :=
  ⟨⟨12968013885202, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12968013885202 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 1374378 (mod 8388608): B = 12970259934994 (mod 79164837199872), clock 43, endpoint 138818620658 + 847288609443 z. -/
def route940 : Chain :=
  ⟨⟨12970259934994, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12970259934994 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 1374635 (mod 8388608): B = 12972685291282 (mod 79164837199872), clock 43, endpoint 15427175429 + 94143178827 z. -/
def route941 : Chain :=
  ⟨⟨12972685291282, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12972685291282 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 1374698 (mod 8388608): B = 12973279833874 (mod 79164837199872), clock 43, endpoint 5142627488 + 31381059609 z. -/
def route942 : Chain :=
  ⟨⟨12973279833874, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12973279833874 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 1375192 (mod 8388608): B = 12977941802770 (mod 79164837199872), clock 43, endpoint 15433426496 + 94143178827 z. -/
def route943 : Chain :=
  ⟨⟨12977941802770, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12977941802770 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 1375645 (mod 8388608): B = 12982216847122 (mod 79164837199872), clock 43, endpoint 15438510398 + 94143178827 z. -/
def route944 : Chain :=
  ⟨⟨12982216847122, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12982216847122 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 1375738 (mod 8388608): B = 12983094505234 (mod 79164837199872), clock 43, endpoint 1715506013 + 10460353203 z. -/
def route945 : Chain :=
  ⟨⟨12983094505234, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12983094505234 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 1376586 (mod 8388608): B = 12991097237266 (mod 79164837199872), clock 43, endpoint 15449070998 + 94143178827 z. -/
def route946 : Chain :=
  ⟨⟨12991097237266, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12991097237266 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 1378047 (mod 8388608): B = 13004884963090 (mod 79164837199872), clock 43, endpoint 15465467423 + 94143178827 z. -/
def route947 : Chain :=
  ⟨⟨13004884963090, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13004884963090 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 1378125 (mod 8388608): B = 13005621063442 (mod 79164837199872), clock 43, endpoint 5155447601 + 31381059609 z. -/
def route948 : Chain :=
  ⟨⟨13005621063442, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13005621063442 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 1378339 (mod 8388608): B = 13007640620818 (mod 79164837199872), clock 43, endpoint 139218700166 + 847288609443 z. -/
def route949 : Chain :=
  ⟨⟨13007640620818, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13007640620818 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 1378986 (mod 8388608): B = 13013746478866 (mod 79164837199872), clock 43, endpoint 139284050195 + 847288609443 z. -/
def route950 : Chain :=
  ⟨⟨13013746478866, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13013746478866 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 1379335 (mod 8388608): B = 13017040056082 (mod 79164837199872), clock 43, endpoint 15479922314 + 94143178827 z. -/
def route951 : Chain :=
  ⟨⟨13017040056082, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13017040056082 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 1379524 (mod 8388608): B = 13018823683858 (mod 79164837199872), clock 43, endpoint 46446130235 + 282429536481 z. -/
def route952 : Chain :=
  ⟨⟨13018823683858, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13018823683858 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 1379743 (mod 8388608): B = 13020890427154 (mod 79164837199872), clock 43, endpoint 5161500398 + 31381059609 z. -/
def route953 : Chain :=
  ⟨⟨13020890427154, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13020890427154 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 1380369 (mod 8388608): B = 13026798104338 (mod 79164837199872), clock 43, endpoint 1721280737 + 10460353203 z. -/
def route954 : Chain :=
  ⟨⟨13026798104338, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13026798104338 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 1380418 (mod 8388608): B = 13027260526354 (mod 79164837199872), clock 43, endpoint 15492076544 + 94143178827 z. -/
def route955 : Chain :=
  ⟨⟨13027260526354, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13027260526354 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 1380848 (mod 8388608): B = 13031318515474 (mod 79164837199872), clock 43, endpoint 46490706965 + 282429536481 z. -/
def route956 : Chain :=
  ⟨⟨13031318515474, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13031318515474 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 1381599 (mod 8388608): B = 13038405840658 (mod 79164837199872), clock 43, endpoint 15505330601 + 94143178827 z. -/
def route957 : Chain :=
  ⟨⟨13038405840658, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13038405840658 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 1381682 (mod 8388608): B = 13039189126930 (mod 79164837199872), clock 43, endpoint 418669076369 + 2541865828329 z. -/
def route958 : Chain :=
  ⟨⟨13039189126930, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13039189126930 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 1382158 (mod 8388608): B = 13043681226514 (mod 79164837199872), clock 43, endpoint 46534812338 + 282429536481 z. -/
def route959 : Chain :=
  ⟨⟨13043681226514, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13043681226514 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 1382178 (mod 8388608): B = 13043869970194 (mod 79164837199872), clock 43, endpoint 5170609523 + 31381059609 z. -/
def route960 : Chain :=
  ⟨⟨13043869970194, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13043869970194 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 1382589 (mod 8388608): B = 13047748652818 (mod 79164837199872), clock 43, endpoint 46549323344 + 282429536481 z. -/
def route961 : Chain :=
  ⟨⟨13047748652818, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13047748652818 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 1382623 (mod 8388608): B = 13048069517074 (mod 79164837199872), clock 43, endpoint 46550468063 + 282429536481 z. -/
def route962 : Chain :=
  ⟨⟨13048069517074, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13048069517074 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 1382991 (mod 8388608): B = 13051542400786 (mod 79164837199872), clock 43, endpoint 15520952657 + 94143178827 z. -/
def route963 : Chain :=
  ⟨⟨13051542400786, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13051542400786 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 1383440 (mod 8388608): B = 13055779696402 (mod 79164837199872), clock 43, endpoint 139733925005 + 847288609443 z. -/
def route964 : Chain :=
  ⟨⟨13055779696402, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13055779696402 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 1383713 (mod 8388608): B = 13058356047634 (mod 79164837199872), clock 43, endpoint 46587166427 + 282429536481 z. -/
def route965 : Chain :=
  ⟨⟨13058356047634, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13058356047634 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 1383808 (mod 8388608): B = 13059252580114 (mod 79164837199872), clock 43, endpoint 46590364910 + 282429536481 z. -/
def route966 : Chain :=
  ⟨⟨13059252580114, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13059252580114 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 1383883 (mod 8388608): B = 13059960368914 (mod 79164837199872), clock 43, endpoint 1725662594 + 10460353203 z. -/
def route967 : Chain :=
  ⟨⟨13059960368914, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13059960368914 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 1384270 (mod 8388608): B = 13063612559122 (mod 79164837199872), clock 43, endpoint 46605919628 + 282429536481 z. -/
def route968 : Chain :=
  ⟨⟨13063612559122, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13063612559122 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 1384754 (mod 8388608): B = 13068180156178 (mod 79164837199872), clock 43, endpoint 419599935434 + 2541865828329 z. -/
def route969 : Chain :=
  ⟨⟨13068180156178, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13068180156178 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 1384851 (mod 8388608): B = 13069095563026 (mod 79164837199872), clock 43, endpoint 46625480867 + 282429536481 z. -/
def route970 : Chain :=
  ⟨⟨13069095563026, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13069095563026 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 1385794 (mod 8388608): B = 13077994827538 (mod 79164837199872), clock 43, endpoint 46657230005 + 282429536481 z. -/
def route971 : Chain :=
  ⟨⟨13077994827538, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13077994827538 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 1386115 (mod 8388608): B = 13081024163602 (mod 79164837199872), clock 43, endpoint 46668037502 + 282429536481 z. -/
def route972 : Chain :=
  ⟨⟨13081024163602, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13081024163602 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 1386251 (mod 8388608): B = 13082307620626 (mod 79164837199872), clock 43, endpoint 1728615422 + 10460353203 z. -/
def route973 : Chain :=
  ⟨⟨13082307620626, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13082307620626 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 1386289 (mod 8388608): B = 13082666233618 (mod 79164837199872), clock 43, endpoint 1728662807 + 10460353203 z. -/
def route974 : Chain :=
  ⟨⟨13082666233618, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13082666233618 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 1386302 (mod 8388608): B = 13082788917010 (mod 79164837199872), clock 43, endpoint 140023000379 + 847288609443 z. -/
def route975 : Chain :=
  ⟨⟨13082788917010, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13082788917010 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 1386402 (mod 8388608): B = 13083732635410 (mod 79164837199872), clock 43, endpoint 15559233428 + 94143178827 z. -/
def route976 : Chain :=
  ⟨⟨13083732635410, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13083732635410 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 1387536 (mod 8388608): B = 13094434402066 (mod 79164837199872), clock 43, endpoint 140147640146 + 847288609443 z. -/
def route977 : Chain :=
  ⟨⟨13094434402066, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13094434402066 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 1387783 (mod 8388608): B = 13096765386514 (mod 79164837199872), clock 43, endpoint 5191577345 + 31381059609 z. -/
def route978 : Chain :=
  ⟨⟨13096765386514, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13096765386514 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 1388477 (mod 8388608): B = 13103314792210 (mod 79164837199872), clock 43, endpoint 46747561853 + 282429536481 z. -/
def route979 : Chain :=
  ⟨⟨13103314792210, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13103314792210 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 1388873 (mod 8388608): B = 13107051917074 (mod 79164837199872), clock 43, endpoint 15586964822 + 94143178827 z. -/
def route980 : Chain :=
  ⟨⟨13107051917074, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13107051917074 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 1389001 (mod 8388608): B = 13108259876626 (mod 79164837199872), clock 43, endpoint 1732044593 + 10460353203 z. -/
def route981 : Chain :=
  ⟨⟨13108259876626, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13108259876626 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 1389422 (mod 8388608): B = 13112232931090 (mod 79164837199872), clock 43, endpoint 46779378320 + 282429536481 z. -/
def route982 : Chain :=
  ⟨⟨13112232931090, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13112232931090 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 1389952 (mod 8388608): B = 13117234638610 (mod 79164837199872), clock 43, endpoint 15599074160 + 94143178827 z. -/
def route983 : Chain :=
  ⟨⟨13117234638610, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13117234638610 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 1390022 (mod 8388608): B = 13117895241490 (mod 79164837199872), clock 43, endpoint 15599859752 + 94143178827 z. -/
def route984 : Chain :=
  ⟨⟨13117895241490, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13117895241490 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 1390177 (mod 8388608): B = 13119358005010 (mod 79164837199872), clock 43, endpoint 421243180472 + 2541865828329 z. -/
def route985 : Chain :=
  ⟨⟨13119358005010, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13119358005010 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 1390718 (mod 8388608): B = 13124463521554 (mod 79164837199872), clock 43, endpoint 15607670780 + 94143178827 z. -/
def route986 : Chain :=
  ⟨⟨13124463521554, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13124463521554 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 1390768 (mod 8388608): B = 13124935380754 (mod 79164837199872), clock 43, endpoint 46824695750 + 282429536481 z. -/
def route987 : Chain :=
  ⟨⟨13124935380754, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13124935380754 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 1391342 (mod 8388608): B = 13130352324370 (mod 79164837199872), clock 43, endpoint 1264788575390 + 7625597484987 z. -/
def route988 : Chain :=
  ⟨⟨13130352324370, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13130352324370 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 1391689 (mod 8388608): B = 13133627027218 (mod 79164837199872), clock 43, endpoint 46855704185 + 282429536481 z. -/
def route989 : Chain :=
  ⟨⟨13133627027218, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13133627027218 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 1391730 (mod 8388608): B = 13134013951762 (mod 79164837199872), clock 43, endpoint 15619028195 + 94143178827 z. -/
def route990 : Chain :=
  ⟨⟨13134013951762, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13134013951762 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 1391998 (mod 8388608): B = 13136543117074 (mod 79164837199872), clock 43, endpoint 46866107666 + 282429536481 z. -/
def route991 : Chain :=
  ⟨⟨13136543117074, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13136543117074 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 1392201 (mod 8388608): B = 13138458865426 (mod 79164837199872), clock 43, endpoint 140618826947 + 847288609443 z. -/
def route992 : Chain :=
  ⟨⟨13138458865426, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13138458865426 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 1392487 (mod 8388608): B = 13141157900050 (mod 79164837199872), clock 43, endpoint 5209174604 + 31381059609 z. -/
def route993 : Chain :=
  ⟨⟨13141157900050, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13141157900050 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 1392553 (mod 8388608): B = 13141780754194 (mod 79164837199872), clock 43, endpoint 1736473835 + 10460353203 z. -/
def route994 : Chain :=
  ⟨⟨13141780754194, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13141780754194 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 1393118 (mod 8388608): B = 13147112763154 (mod 79164837199872), clock 43, endpoint 140711448233 + 847288609443 z. -/
def route995 : Chain :=
  ⟨⟨13147112763154, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13147112763154 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 1393136 (mod 8388608): B = 13147282632466 (mod 79164837199872), clock 43, endpoint 46904422106 + 282429536481 z. -/
def route996 : Chain :=
  ⟨⟨13147282632466, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13147282632466 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 1393294 (mod 8388608): B = 13148773707538 (mod 79164837199872), clock 43, endpoint 15636580562 + 94143178827 z. -/
def route997 : Chain :=
  ⟨⟨13148773707538, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13148773707538 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 1393681 (mod 8388608): B = 13152425897746 (mod 79164837199872), clock 43, endpoint 15640923764 + 94143178827 z. -/
def route998 : Chain :=
  ⟨⟨13152425897746, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13152425897746 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 1394180 (mod 8388608): B = 13157135052562 (mod 79164837199872), clock 43, endpoint 46939571732 + 282429536481 z. -/
def route999 : Chain :=
  ⟨⟨13157135052562, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13157135052562 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 1394273 (mod 8388608): B = 13158012710674 (mod 79164837199872), clock 43, endpoint 15647567627 + 94143178827 z. -/
def route1000 : Chain :=
  ⟨⟨13158012710674, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13158012710674 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 1394321 (mod 8388608): B = 13158465695506 (mod 79164837199872), clock 43, endpoint 46944318953 + 282429536481 z. -/
def route1001 : Chain :=
  ⟨⟨13158465695506, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13158465695506 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 1394862 (mod 8388608): B = 13163571212050 (mod 79164837199872), clock 43, endpoint 15654177821 + 94143178827 z. -/
def route1002 : Chain :=
  ⟨⟨13163571212050, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13163571212050 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 1394961 (mod 8388608): B = 13164505493266 (mod 79164837199872), clock 43, endpoint 46965866615 + 282429536481 z. -/
def route1003 : Chain :=
  ⟨⟨13164505493266, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13164505493266 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 1395140 (mod 8388608): B = 13166194749202 (mod 79164837199872), clock 43, endpoint 140915679680 + 847288609443 z. -/
def route1004 : Chain :=
  ⟨⟨13166194749202, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13166194749202 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 1395166 (mod 8388608): B = 13166440115986 (mod 79164837199872), clock 43, endpoint 46972768601 + 282429536481 z. -/
def route1005 : Chain :=
  ⟨⟨13166440115986, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13166440115986 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 1395758 (mod 8388608): B = 13172026928914 (mod 79164837199872), clock 43, endpoint 46992700190 + 282429536481 z. -/
def route1006 : Chain :=
  ⟨⟨13172026928914, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13172026928914 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 1395804 (mod 8388608): B = 13172461039378 (mod 79164837199872), clock 43, endpoint 46994248928 + 282429536481 z. -/
def route1007 : Chain :=
  ⟨⟨13172461039378, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13172461039378 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 1395816 (mod 8388608): B = 13172574285586 (mod 79164837199872), clock 43, endpoint 46994652947 + 282429536481 z. -/
def route1008 : Chain :=
  ⟨⟨13172574285586, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13172574285586 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 1396326 (mod 8388608): B = 13177387249426 (mod 79164837199872), clock 43, endpoint 15670607915 + 94143178827 z. -/
def route1009 : Chain :=
  ⟨⟨13177387249426, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13177387249426 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 1396419 (mod 8388608): B = 13178264907538 (mod 79164837199872), clock 43, endpoint 47014954886 + 282429536481 z. -/
def route1010 : Chain :=
  ⟨⟨13178264907538, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13178264907538 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 1396498 (mod 8388608): B = 13179010445074 (mod 79164837199872), clock 43, endpoint 15672538226 + 94143178827 z. -/
def route1011 : Chain :=
  ⟨⟨13179010445074, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13179010445074 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 1396706 (mod 8388608): B = 13180973379346 (mod 79164837199872), clock 43, endpoint 15674872556 + 94143178827 z. -/
def route1012 : Chain :=
  ⟨⟨13180973379346, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13180973379346 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 1396755 (mod 8388608): B = 13181435801362 (mod 79164837199872), clock 43, endpoint 423236406683 + 2541865828329 z. -/
def route1013 : Chain :=
  ⟨⟨13181435801362, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13181435801362 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 1397283 (mod 8388608): B = 13186418634514 (mod 79164837199872), clock 43, endpoint 141132132695 + 847288609443 z. -/
def route1014 : Chain :=
  ⟨⟨13186418634514, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13186418634514 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 1397715 (mod 8388608): B = 13190495498002 (mod 79164837199872), clock 43, endpoint 15686196302 + 94143178827 z. -/
def route1015 : Chain :=
  ⟨⟨13190495498002, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13190495498002 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 1397738 (mod 8388608): B = 13190712553234 (mod 79164837199872), clock 43, endpoint 1742939381 + 10460353203 z. -/
def route1016 : Chain :=
  ⟨⟨13190712553234, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13190712553234 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 1397870 (mod 8388608): B = 13191958261522 (mod 79164837199872), clock 43, endpoint 47063807480 + 282429536481 z. -/
def route1017 : Chain :=
  ⟨⟨13191958261522, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13191958261522 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 1398063 (mod 8388608): B = 13193779638034 (mod 79164837199872), clock 43, endpoint 5230033940 + 31381059609 z. -/
def route1018 : Chain :=
  ⟨⟨13193779638034, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13193779638034 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 1398272 (mod 8388608): B = 13195752009490 (mod 79164837199872), clock 43, endpoint 15692447369 + 94143178827 z. -/
def route1019 : Chain :=
  ⟨⟨13195752009490, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13195752009490 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 1398286 (mod 8388608): B = 13195884130066 (mod 79164837199872), clock 43, endpoint 141233440382 + 847288609443 z. -/
def route1020 : Chain :=
  ⟨⟨13195884130066, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13195884130066 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 1398772 (mod 8388608): B = 13200470601490 (mod 79164837199872), clock 43, endpoint 141282528653 + 847288609443 z. -/
def route1021 : Chain :=
  ⟨⟨13200470601490, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13200470601490 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 1399073 (mod 8388608): B = 13203311193874 (mod 79164837199872), clock 43, endpoint 15701436785 + 94143178827 z. -/
def route1022 : Chain :=
  ⟨⟨13203311193874, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13203311193874 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 1399248 (mod 8388608): B = 13204962701074 (mod 79164837199872), clock 43, endpoint 15703400765 + 94143178827 z. -/
def route1023 : Chain :=
  ⟨⟨13204962701074, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13204962701074 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 1399480 (mod 8388608): B = 13207152127762 (mod 79164837199872), clock 43, endpoint 5235334814 + 31381059609 z. -/
def route1024 : Chain :=
  ⟨⟨13207152127762, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13207152127762 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 1399552 (mod 8388608): B = 13207831605010 (mod 79164837199872), clock 43, endpoint 47120437433 + 282429536481 z. -/
def route1025 : Chain :=
  ⟨⟨13207831605010, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13207831605010 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 1399680 (mod 8388608): B = 13209039564562 (mod 79164837199872), clock 43, endpoint 47124746966 + 282429536481 z. -/
def route1026 : Chain :=
  ⟨⟨13209039564562, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13209039564562 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 1399908 (mod 8388608): B = 13211191242514 (mod 79164837199872), clock 43, endpoint 15710807774 + 94143178827 z. -/
def route1027 : Chain :=
  ⟨⟨13211191242514, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13211191242514 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 1400298 (mod 8388608): B = 13214871744274 (mod 79164837199872), clock 43, endpoint 15715184645 + 94143178827 z. -/
def route1028 : Chain :=
  ⟨⟨13214871744274, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13214871744274 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 1400384 (mod 8388608): B = 13215683342098 (mod 79164837199872), clock 43, endpoint 5238716600 + 31381059609 z. -/
def route1029 : Chain :=
  ⟨⟨13215683342098, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13215683342098 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 1401119 (mod 8388608): B = 13222619672338 (mod 79164837199872), clock 43, endpoint 5241466172 + 31381059609 z. -/
def route1030 : Chain :=
  ⟨⟨13222619672338, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13222619672338 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 1401432 (mod 8388608): B = 13225573510930 (mod 79164837199872), clock 43, endpoint 47183733695 + 282429536481 z. -/
def route1031 : Chain :=
  ⟨⟨13225573510930, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13225573510930 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 1401433 (mod 8388608): B = 13225582948114 (mod 79164837199872), clock 43, endpoint 1747546940 + 10460353203 z. -/
def route1032 : Chain :=
  ⟨⟨13225582948114, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13225582948114 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 1401718 (mod 8388608): B = 13228272545554 (mod 79164837199872), clock 43, endpoint 15731120936 + 94143178827 z. -/
def route1033 : Chain :=
  ⟨⟨13228272545554, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13228272545554 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 1401908 (mod 8388608): B = 13230065610514 (mod 79164837199872), clock 43, endpoint 47199759770 + 282429536481 z. -/
def route1034 : Chain :=
  ⟨⟨13230065610514, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13230065610514 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 1402116 (mod 8388608): B = 13232028544786 (mod 79164837199872), clock 43, endpoint 424860864842 + 2541865828329 z. -/
def route1035 : Chain :=
  ⟨⟨13232028544786, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13232028544786 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 1402175 (mod 8388608): B = 13232585338642 (mod 79164837199872), clock 43, endpoint 47208749186 + 282429536481 z. -/
def route1036 : Chain :=
  ⟨⟨13232585338642, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13232585338642 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 1402238 (mod 8388608): B = 13233179881234 (mod 79164837199872), clock 43, endpoint 141632610851 + 847288609443 z. -/
def route1037 : Chain :=
  ⟨⟨13233179881234, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13233179881234 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 1402256 (mod 8388608): B = 13233349750546 (mod 79164837199872), clock 43, endpoint 424903286810 + 2541865828329 z. -/
def route1038 : Chain :=
  ⟨⟨13233349750546, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13233349750546 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 1402354 (mod 8388608): B = 13234274594578 (mod 79164837199872), clock 43, endpoint 141644327393 + 847288609443 z. -/
def route1039 : Chain :=
  ⟨⟨13234274594578, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13234274594578 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 1402582 (mod 8388608): B = 13236426272530 (mod 79164837199872), clock 43, endpoint 141667356458 + 847288609443 z. -/
def route1040 : Chain :=
  ⟨⟨13236426272530, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13236426272530 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 1402666 (mod 8388608): B = 13237218995986 (mod 79164837199872), clock 43, endpoint 15741760097 + 94143178827 z. -/
def route1041 : Chain :=
  ⟨⟨13237218995986, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13237218995986 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 1402717 (mod 8388608): B = 13237700292370 (mod 79164837199872), clock 43, endpoint 5247444152 + 31381059609 z. -/
def route1042 : Chain :=
  ⟨⟨13237700292370, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13237700292370 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 1403309 (mod 8388608): B = 13243287105298 (mod 79164837199872), clock 43, endpoint 5249658773 + 31381059609 z. -/
def route1043 : Chain :=
  ⟨⟨13243287105298, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13243287105298 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 1403615 (mod 8388608): B = 13246174883602 (mod 79164837199872), clock 43, endpoint 47257231430 + 282429536481 z. -/
def route1044 : Chain :=
  ⟨⟨13246174883602, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13246174883602 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 1403691 (mod 8388608): B = 13246892109586 (mod 79164837199872), clock 43, endpoint 5251087802 + 31381059609 z. -/
def route1045 : Chain :=
  ⟨⟨13246892109586, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13246892109586 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 1403697 (mod 8388608): B = 13246948732690 (mod 79164837199872), clock 43, endpoint 5251110248 + 31381059609 z. -/
def route1046 : Chain :=
  ⟨⟨13246948732690, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13246948732690 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 1404347 (mod 8388608): B = 13253082902290 (mod 79164837199872), clock 43, endpoint 47281876571 + 282429536481 z. -/
def route1047 : Chain :=
  ⟨⟨13253082902290, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13253082902290 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 1404745 (mod 8388608): B = 13256838901522 (mod 79164837199872), clock 43, endpoint 141885829568 + 847288609443 z. -/
def route1048 : Chain :=
  ⟨⟨13256838901522, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13256838901522 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 1404888 (mod 8388608): B = 13258188418834 (mod 79164837199872), clock 43, endpoint 15766697027 + 94143178827 z. -/
def route1049 : Chain :=
  ⟨⟨13258188418834, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13258188418834 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 1405104 (mod 8388608): B = 13260226850578 (mod 79164837199872), clock 43, endpoint 141922090244 + 847288609443 z. -/
def route1050 : Chain :=
  ⟨⟨13260226850578, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13260226850578 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 1405119 (mod 8388608): B = 13260368408338 (mod 79164837199872), clock 43, endpoint 1752143276 + 10460353203 z. -/
def route1051 : Chain :=
  ⟨⟨13260368408338, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13260368408338 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 1405824 (mod 8388608): B = 13267021623058 (mod 79164837199872), clock 43, endpoint 141994813610 + 847288609443 z. -/
def route1052 : Chain :=
  ⟨⟨13267021623058, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13267021623058 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 1406035 (mod 8388608): B = 13269012868882 (mod 79164837199872), clock 43, endpoint 15779569511 + 94143178827 z. -/
def route1053 : Chain :=
  ⟨⟨13269012868882, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13269012868882 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 1406365 (mod 8388608): B = 13272127139602 (mod 79164837199872), clock 43, endpoint 47349819047 + 282429536481 z. -/
def route1054 : Chain :=
  ⟨⟨13272127139602, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13272127139602 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 1406967 (mod 8388608): B = 13277808324370 (mod 79164837199872), clock 43, endpoint 47370087317 + 282429536481 z. -/
def route1055 : Chain :=
  ⟨⟨13277808324370, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13277808324370 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 1407199 (mod 8388608): B = 13279997751058 (mod 79164837199872), clock 43, endpoint 426401085107 + 2541865828329 z. -/
def route1056 : Chain :=
  ⟨⟨13279997751058, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13279997751058 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 1407211 (mod 8388608): B = 13280110997266 (mod 79164837199872), clock 43, endpoint 5264255819 + 31381059609 z. -/
def route1057 : Chain :=
  ⟨⟨13280110997266, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13280110997266 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 1407869 (mod 8388608): B = 13286320664338 (mod 79164837199872), clock 43, endpoint 1755572447 + 10460353203 z. -/
def route1058 : Chain :=
  ⟨⟨13286320664338, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13286320664338 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 1407872 (mod 8388608): B = 13286348975890 (mod 79164837199872), clock 43, endpoint 47400557060 + 282429536481 z. -/
def route1059 : Chain :=
  ⟨⟨13286348975890, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13286348975890 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 1408035 (mod 8388608): B = 13287887236882 (mod 79164837199872), clock 43, endpoint 47406044981 + 282429536481 z. -/
def route1060 : Chain :=
  ⟨⟨13287887236882, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13287887236882 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 1408077 (mod 8388608): B = 13288283598610 (mod 79164837199872), clock 43, endpoint 5267495450 + 31381059609 z. -/
def route1061 : Chain :=
  ⟨⟨13288283598610, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13288283598610 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 1408228 (mod 8388608): B = 13289708613394 (mod 79164837199872), clock 43, endpoint 15804180983 + 94143178827 z. -/
def route1062 : Chain :=
  ⟨⟨13289708613394, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13289708613394 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 1408491 (mod 8388608): B = 13292190592786 (mod 79164837199872), clock 43, endpoint 47421397694 + 282429536481 z. -/
def route1063 : Chain :=
  ⟨⟨13292190592786, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13292190592786 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 1409102 (mod 8388608): B = 13297956712210 (mod 79164837199872), clock 43, endpoint 15813989660 + 94143178827 z. -/
def route1064 : Chain :=
  ⟨⟨13297956712210, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13297956712210 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 1409309 (mod 8388608): B = 13299910209298 (mod 79164837199872), clock 43, endpoint 15816312767 + 94143178827 z. -/
def route1065 : Chain :=
  ⟨⟨13299910209298, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13299910209298 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 1409401 (mod 8388608): B = 13300778430226 (mod 79164837199872), clock 43, endpoint 5272448420 + 31381059609 z. -/
def route1066 : Chain :=
  ⟨⟨13300778430226, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13300778430226 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 1409444 (mod 8388608): B = 13301184229138 (mod 79164837199872), clock 43, endpoint 142360450526 + 847288609443 z. -/
def route1067 : Chain :=
  ⟨⟨13301184229138, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13301184229138 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 1409888 (mod 8388608): B = 13305374338834 (mod 79164837199872), clock 43, endpoint 5274270245 + 31381059609 z. -/
def route1068 : Chain :=
  ⟨⟨13305374338834, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13305374338834 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 1410663 (mod 8388608): B = 13312688156434 (mod 79164837199872), clock 43, endpoint 586352162 + 3486784401 z. -/
def route1069 : Chain :=
  ⟨⟨13312688156434, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13312688156434 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 1410786 (mod 8388608): B = 13313848930066 (mod 79164837199872), clock 43, endpoint 47498666267 + 282429536481 z. -/
def route1070 : Chain :=
  ⟨⟨13313848930066, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13313848930066 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 1410875 (mod 8388608): B = 13314688839442 (mod 79164837199872), clock 43, endpoint 15833887580 + 94143178827 z. -/
def route1071 : Chain :=
  ⟨⟨13314688839442, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13314688839442 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 1411273 (mod 8388608): B = 13318444838674 (mod 79164837199872), clock 43, endpoint 47515062692 + 282429536481 z. -/
def route1072 : Chain :=
  ⟨⟨13318444838674, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13318444838674 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 1411324 (mod 8388608): B = 13318926135058 (mod 79164837199872), clock 43, endpoint 142550339312 + 847288609443 z. -/
def route1073 : Chain :=
  ⟨⟨13318926135058, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13318926135058 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 1411486 (mod 8388608): B = 13320454958866 (mod 79164837199872), clock 43, endpoint 142566702068 + 847288609443 z. -/
def route1074 : Chain :=
  ⟨⟨13320454958866, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13320454958866 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 1411677 (mod 8388608): B = 13322257461010 (mod 79164837199872), clock 43, endpoint 15842888219 + 94143178827 z. -/
def route1075 : Chain :=
  ⟨⟨13322257461010, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13322257461010 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 1412651 (mod 8388608): B = 13331449278226 (mod 79164837199872), clock 43, endpoint 15853819169 + 94143178827 z. -/
def route1076 : Chain :=
  ⟨⟨13331449278226, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13331449278226 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 1413171 (mod 8388608): B = 13336356613906 (mod 79164837199872), clock 43, endpoint 15859654994 + 94143178827 z. -/
def route1077 : Chain :=
  ⟨⟨13336356613906, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13336356613906 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 1413647 (mod 8388608): B = 13340848713490 (mod 79164837199872), clock 43, endpoint 5288332340 + 31381059609 z. -/
def route1078 : Chain :=
  ⟨⟨13340848713490, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13340848713490 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 1413833 (mod 8388608): B = 13342604029714 (mod 79164837199872), clock 43, endpoint 15867084449 + 94143178827 z. -/
def route1079 : Chain :=
  ⟨⟨13342604029714, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13342604029714 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 1413999 (mod 8388608): B = 13344170602258 (mod 79164837199872), clock 43, endpoint 1763216381 + 10460353203 z. -/
def route1080 : Chain :=
  ⟨⟨13344170602258, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13344170602258 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 1414077 (mod 8388608): B = 13344906702610 (mod 79164837199872), clock 43, endpoint 142828405184 + 847288609443 z. -/
def route1081 : Chain :=
  ⟨⟨13344906702610, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13344906702610 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 1414162 (mod 8388608): B = 13345708863250 (mod 79164837199872), clock 43, endpoint 47612330192 + 282429536481 z. -/
def route1082 : Chain :=
  ⟨⟨13345708863250, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13345708863250 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 1414306 (mod 8388608): B = 13347067817746 (mod 79164837199872), clock 43, endpoint 142851535247 + 847288609443 z. -/
def route1083 : Chain :=
  ⟨⟨13347067817746, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13347067817746 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 1414320 (mod 8388608): B = 13347199938322 (mod 79164837199872), clock 43, endpoint 15872549924 + 94143178827 z. -/
def route1084 : Chain :=
  ⟨⟨13347199938322, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13347199938322 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 1414322 (mod 8388608): B = 13347218812690 (mod 79164837199872), clock 43, endpoint 15872572370 + 94143178827 z. -/
def route1085 : Chain :=
  ⟨⟨13347218812690, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13347218812690 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 1414740 (mod 8388608): B = 13351163555602 (mod 79164837199872), clock 43, endpoint 142895371274 + 847288609443 z. -/
def route1086 : Chain :=
  ⟨⟨13351163555602, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13351163555602 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 1414946 (mod 8388608): B = 13353107615506 (mod 79164837199872), clock 43, endpoint 142916178242 + 847288609443 z. -/
def route1087 : Chain :=
  ⟨⟨13353107615506, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13353107615506 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 1415016 (mod 8388608): B = 13353768218386 (mod 79164837199872), clock 43, endpoint 15880360952 + 94143178827 z. -/
def route1088 : Chain :=
  ⟨⟨13353768218386, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13353768218386 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 1415292 (mod 8388608): B = 13356372881170 (mod 79164837199872), clock 43, endpoint 142951125854 + 847288609443 z. -/
def route1089 : Chain :=
  ⟨⟨13356372881170, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13356372881170 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 1415337 (mod 8388608): B = 13356797554450 (mod 79164837199872), clock 43, endpoint 15883963454 + 94143178827 z. -/
def route1090 : Chain :=
  ⟨⟨13356797554450, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13356797554450 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 1415571 (mod 8388608): B = 13359005855506 (mod 79164837199872), clock 43, endpoint 142979306159 + 847288609443 z. -/
def route1091 : Chain :=
  ⟨⟨13359005855506, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13359005855506 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 1415937 (mod 8388608): B = 13362459864850 (mod 79164837199872), clock 43, endpoint 47672091290 + 282429536481 z. -/
def route1092 : Chain :=
  ⟨⟨13362459864850, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13362459864850 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 1416378 (mod 8388608): B = 13366621662994 (mod 79164837199872), clock 43, endpoint 15895646327 + 94143178827 z. -/
def route1093 : Chain :=
  ⟨⟨13366621662994, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13366621662994 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 1416912 (mod 8388608): B = 13371661119250 (mod 79164837199872), clock 43, endpoint 47704917809 + 282429536481 z. -/
def route1094 : Chain :=
  ⟨⟨13371661119250, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13371661119250 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 1417470 (mod 8388608): B = 13376927067922 (mod 79164837199872), clock 43, endpoint 47723704679 + 282429536481 z. -/
def route1095 : Chain :=
  ⟨⟨13376927067922, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13376927067922 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 1418151 (mod 8388608): B = 13383353790226 (mod 79164837199872), clock 43, endpoint 15915544247 + 94143178827 z. -/
def route1096 : Chain :=
  ⟨⟨13383353790226, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13383353790226 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 1418173 (mod 8388608): B = 13383561408274 (mod 79164837199872), clock 43, endpoint 5305263716 + 31381059609 z. -/
def route1097 : Chain :=
  ⟨⟨13383561408274, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13383561408274 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 1418200 (mod 8388608): B = 13383816212242 (mod 79164837199872), clock 43, endpoint 47748282482 + 282429536481 z. -/
def route1098 : Chain :=
  ⟨⟨13383816212242, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13383816212242 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 1418896 (mod 8388608): B = 13390384492306 (mod 79164837199872), clock 43, endpoint 47771715566 + 282429536481 z. -/
def route1099 : Chain :=
  ⟨⟨13390384492306, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13390384492306 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 1419140 (mod 8388608): B = 13392687165202 (mod 79164837199872), clock 43, endpoint 47779930613 + 282429536481 z. -/
def route1100 : Chain :=
  ⟨⟨13392687165202, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13392687165202 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 1419262 (mod 8388608): B = 13393838501650 (mod 79164837199872), clock 43, endpoint 143352114410 + 847288609443 z. -/
def route1101 : Chain :=
  ⟨⟨13393838501650, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13393838501650 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 1419742 (mod 8388608): B = 13398368349970 (mod 79164837199872), clock 43, endpoint 430201789949 + 2541865828329 z. -/
def route1102 : Chain :=
  ⟨⟨13398368349970, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13398368349970 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 1419809 (mod 8388608): B = 13399000641298 (mod 79164837199872), clock 43, endpoint 5311383851 + 31381059609 z. -/
def route1103 : Chain :=
  ⟨⟨13399000641298, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13399000641298 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 1420247 (mod 8388608): B = 13403134127890 (mod 79164837199872), clock 43, endpoint 143451604010 + 847288609443 z. -/
def route1104 : Chain :=
  ⟨⟨13403134127890, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13403134127890 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 1420519 (mod 8388608): B = 13405701041938 (mod 79164837199872), clock 43, endpoint 15942119699 + 94143178827 z. -/
def route1105 : Chain :=
  ⟨⟨13405701041938, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13405701041938 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 1420818 (mod 8388608): B = 13408522759954 (mod 79164837199872), clock 43, endpoint 5315158433 + 31381059609 z. -/
def route1106 : Chain :=
  ⟨⟨13408522759954, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13408522759954 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 1420822 (mod 8388608): B = 13408560508690 (mod 79164837199872), clock 43, endpoint 47836560566 + 282429536481 z. -/
def route1107 : Chain :=
  ⟨⟨13408560508690, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13408560508690 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 1421295 (mod 8388608): B = 13413024296722 (mod 79164837199872), clock 43, endpoint 15950828549 + 94143178827 z. -/
def route1108 : Chain :=
  ⟨⟨13413024296722, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13413024296722 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 1421995 (mod 8388608): B = 13419630325522 (mod 79164837199872), clock 43, endpoint 47876053394 + 282429536481 z. -/
def route1109 : Chain :=
  ⟨⟨13419630325522, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13419630325522 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 1422044 (mod 8388608): B = 13420092747538 (mod 79164837199872), clock 43, endpoint 47877703136 + 282429536481 z. -/
def route1110 : Chain :=
  ⟨⟨13420092747538, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13420092747538 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 1422083 (mod 8388608): B = 13420460797714 (mod 79164837199872), clock 43, endpoint 15959672066 + 94143178827 z. -/
def route1111 : Chain :=
  ⟨⟨13420460797714, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13420460797714 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 1422250 (mod 8388608): B = 13422036807442 (mod 79164837199872), clock 43, endpoint 5320515422 + 31381059609 z. -/
def route1112 : Chain :=
  ⟨⟨13422036807442, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13422036807442 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 1422365 (mod 8388608): B = 13423122083602 (mod 79164837199872), clock 43, endpoint 15962836880 + 94143178827 z. -/
def route1113 : Chain :=
  ⟨⟨13423122083602, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13423122083602 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 1422575 (mod 8388608): B = 13425103892242 (mod 79164837199872), clock 43, endpoint 15965193656 + 94143178827 z. -/
def route1114 : Chain :=
  ⟨⟨13425103892242, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13425103892242 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 1423009 (mod 8388608): B = 13429199630098 (mod 79164837199872), clock 43, endpoint 143730578918 + 847288609443 z. -/
def route1115 : Chain :=
  ⟨⟨13429199630098, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13429199630098 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 1423091 (mod 8388608): B = 13429973479186 (mod 79164837199872), clock 43, endpoint 143738861303 + 847288609443 z. -/
def route1116 : Chain :=
  ⟨⟨13429973479186, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13429973479186 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 1423131 (mod 8388608): B = 13430350966546 (mod 79164837199872), clock 43, endpoint 47914300496 + 282429536481 z. -/
def route1117 : Chain :=
  ⟨⟨13430350966546, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13430350966546 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 1423282 (mod 8388608): B = 13431775981330 (mod 79164837199872), clock 43, endpoint 431274459584 + 2541865828329 z. -/
def route1118 : Chain :=
  ⟨⟨13431775981330, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13431775981330 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 1423299 (mod 8388608): B = 13431936413458 (mod 79164837199872), clock 43, endpoint 143759870273 + 847288609443 z. -/
def route1119 : Chain :=
  ⟨⟨13431936413458, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13431936413458 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 1423361 (mod 8388608): B = 13432521518866 (mod 79164837199872), clock 43, endpoint 5324671577 + 31381059609 z. -/
def route1120 : Chain :=
  ⟨⟨13432521518866, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13432521518866 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 1423491 (mod 8388608): B = 13433748352786 (mod 79164837199872), clock 43, endpoint 47926421057 + 282429536481 z. -/
def route1121 : Chain :=
  ⟨⟨13433748352786, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13433748352786 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 1423561 (mod 8388608): B = 13434408955666 (mod 79164837199872), clock 43, endpoint 47928777833 + 282429536481 z. -/
def route1122 : Chain :=
  ⟨⟨13434408955666, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13434408955666 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 1423824 (mod 8388608): B = 13436890935058 (mod 79164837199872), clock 43, endpoint 15979210859 + 94143178827 z. -/
def route1123 : Chain :=
  ⟨⟨13436890935058, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13436890935058 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 1423993 (mod 8388608): B = 13438485819154 (mod 79164837199872), clock 43, endpoint 197297624 + 1162261467 z. -/
def route1124 : Chain :=
  ⟨⟨13438485819154, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13438485819154 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 1424617 (mod 8388608): B = 13444374621970 (mod 79164837199872), clock 43, endpoint 1776456722 + 10460353203 z. -/
def route1125 : Chain :=
  ⟨⟨13444374621970, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13444374621970 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 1424660 (mod 8388608): B = 13444780420882 (mod 79164837199872), clock 43, endpoint 143897337632 + 847288609443 z. -/
def route1126 : Chain :=
  ⟨⟨13444780420882, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13444780420882 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 1424686 (mod 8388608): B = 13445025787666 (mod 79164837199872), clock 43, endpoint 47966654585 + 282429536481 z. -/
def route1127 : Chain :=
  ⟨⟨13445025787666, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13445025787666 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 1425540 (mod 8388608): B = 13453085142802 (mod 79164837199872), clock 43, endpoint 431958665234 + 2541865828329 z. -/
def route1128 : Chain :=
  ⟨⟨13453085142802, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13453085142802 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 1426068 (mod 8388608): B = 13458067975954 (mod 79164837199872), clock 43, endpoint 144039552212 + 847288609443 z. -/
def route1129 : Chain :=
  ⟨⟨13458067975954, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13458067975954 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 1426311 (mod 8388608): B = 13460361211666 (mod 79164837199872), clock 43, endpoint 48021365450 + 282429536481 z. -/
def route1130 : Chain :=
  ⟨⟨13460361211666, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13460361211666 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 1426493 (mod 8388608): B = 13462078779154 (mod 79164837199872), clock 43, endpoint 5336388119 + 31381059609 z. -/
def route1131 : Chain :=
  ⟨⟨13462078779154, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13462078779154 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 1427026 (mod 8388608): B = 13467108798226 (mod 79164837199872), clock 43, endpoint 16015146077 + 94143178827 z. -/
def route1132 : Chain :=
  ⟨⟨13467108798226, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13467108798226 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 1427044 (mod 8388608): B = 13467278667538 (mod 79164837199872), clock 43, endpoint 48046044260 + 282429536481 z. -/
def route1133 : Chain :=
  ⟨⟨13467278667538, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13467278667538 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 1427149 (mod 8388608): B = 13468269571858 (mod 79164837199872), clock 43, endpoint 48049579424 + 282429536481 z. -/
def route1134 : Chain :=
  ⟨⟨13468269571858, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13468269571858 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 1427442 (mod 8388608): B = 13471034666770 (mod 79164837199872), clock 43, endpoint 144178332635 + 847288609443 z. -/
def route1135 : Chain :=
  ⟨⟨13471034666770, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13471034666770 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 1427548 (mod 8388608): B = 13472035008274 (mod 79164837199872), clock 43, endpoint 16021004348 + 94143178827 z. -/
def route1136 : Chain :=
  ⟨⟨13472035008274, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13472035008274 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 1427550 (mod 8388608): B = 13472053882642 (mod 79164837199872), clock 43, endpoint 16021026794 + 94143178827 z. -/
def route1137 : Chain :=
  ⟨⟨13472053882642, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13472053882642 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 1427824 (mod 8388608): B = 13474639671058 (mod 79164837199872), clock 43, endpoint 1297952247764 + 7625597484987 z. -/
def route1138 : Chain :=
  ⟨⟨13474639671058, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13474639671058 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 1427865 (mod 8388608): B = 13475026595602 (mod 79164837199872), clock 43, endpoint 16024561958 + 94143178827 z. -/
def route1139 : Chain :=
  ⟨⟨13475026595602, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13475026595602 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 1427951 (mod 8388608): B = 13475838193426 (mod 79164837199872), clock 43, endpoint 48076581341 + 282429536481 z. -/
def route1140 : Chain :=
  ⟨⟨13475838193426, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13475838193426 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 1428608 (mod 8388608): B = 13482038423314 (mod 79164837199872), clock 43, endpoint 48098701361 + 282429536481 z. -/
def route1141 : Chain :=
  ⟨⟨13482038423314, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13482038423314 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 1428664 (mod 8388608): B = 13482566905618 (mod 79164837199872), clock 43, endpoint 16033528928 + 94143178827 z. -/
def route1142 : Chain :=
  ⟨⟨13482566905618, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13482566905618 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 1428761 (mod 8388608): B = 13483482312466 (mod 79164837199872), clock 43, endpoint 1781624171 + 10460353203 z. -/
def route1143 : Chain :=
  ⟨⟨13483482312466, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13483482312466 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 1429039 (mod 8388608): B = 13486105849618 (mod 79164837199872), clock 43, endpoint 5345912486 + 31381059609 z. -/
def route1144 : Chain :=
  ⟨⟨13486105849618, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13486105849618 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 1429289 (mod 8388608): B = 13488465145618 (mod 79164837199872), clock 43, endpoint 16040543141 + 94143178827 z. -/
def route1145 : Chain :=
  ⟨⟨13488465145618, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13488465145618 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 1429320 (mod 8388608): B = 13488757698322 (mod 79164837199872), clock 43, endpoint 48122673137 + 282429536481 z. -/
def route1146 : Chain :=
  ⟨⟨13488757698322, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13488757698322 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 1429490 (mod 8388608): B = 13490362019602 (mod 79164837199872), clock 43, endpoint 48128396735 + 282429536481 z. -/
def route1147 : Chain :=
  ⟨⟨13490362019602, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13490362019602 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 1429971 (mod 8388608): B = 13494901305106 (mod 79164837199872), clock 43, endpoint 144433773452 + 847288609443 z. -/
def route1148 : Chain :=
  ⟨⟨13494901305106, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13494901305106 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 1430302 (mod 8388608): B = 13498025013010 (mod 79164837199872), clock 43, endpoint 48155735333 + 282429536481 z. -/
def route1149 : Chain :=
  ⟨⟨13498025013010, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13498025013010 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 1430337 (mod 8388608): B = 13498355314450 (mod 79164837199872), clock 43, endpoint 48156913721 + 282429536481 z. -/
def route1150 : Chain :=
  ⟨⟨13498355314450, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13498355314450 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 1430386 (mod 8388608): B = 13498817736466 (mod 79164837199872), clock 43, endpoint 48158563466 + 282429536481 z. -/
def route1151 : Chain :=
  ⟨⟨13498817736466, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13498817736466 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 1430825 (mod 8388608): B = 13502960660242 (mod 79164837199872), clock 43, endpoint 16057781273 + 94143178827 z. -/
def route1152 : Chain :=
  ⟨⟨13502960660242, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13502960660242 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 1431019 (mod 8388608): B = 13504791473938 (mod 79164837199872), clock 43, endpoint 5353319495 + 31381059609 z. -/
def route1153 : Chain :=
  ⟨⟨13504791473938, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13504791473938 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 1431062 (mod 8388608): B = 13505197272850 (mod 79164837199872), clock 43, endpoint 144543969551 + 847288609443 z. -/
def route1154 : Chain :=
  ⟨⟨13505197272850, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13505197272850 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 1431447 (mod 8388608): B = 13508830588690 (mod 79164837199872), clock 43, endpoint 16064761817 + 94143178827 z. -/
def route1155 : Chain :=
  ⟨⟨13508830588690, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13508830588690 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 1431612 (mod 8388608): B = 13510387724050 (mod 79164837199872), clock 43, endpoint 144599522120 + 847288609443 z. -/
def route1156 : Chain :=
  ⟨⟨13510387724050, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13510387724050 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 1431683 (mod 8388608): B = 13511057764114 (mod 79164837199872), clock 43, endpoint 48202231151 + 282429536481 z. -/
def route1157 : Chain :=
  ⟨⟨13511057764114, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13511057764114 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 1432299 (mod 8388608): B = 13516871069458 (mod 79164837199872), clock 43, endpoint 48222970778 + 282429536481 z. -/
def route1158 : Chain :=
  ⟨⟨13516871069458, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13516871069458 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 1433122 (mod 8388608): B = 13524637871890 (mod 79164837199872), clock 43, endpoint 48250679726 + 282429536481 z. -/
def route1159 : Chain :=
  ⟨⟨13524637871890, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13524637871890 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 1433355 (mod 8388608): B = 13526836735762 (mod 79164837199872), clock 43, endpoint 5362058270 + 31381059609 z. -/
def route1160 : Chain :=
  ⟨⟨13526836735762, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13526836735762 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 1433769 (mod 8388608): B = 13530743729938 (mod 79164837199872), clock 43, endpoint 5363607008 + 31381059609 z. -/
def route1161 : Chain :=
  ⟨⟨13530743729938, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13530743729938 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 1434651 (mod 8388608): B = 13539067326226 (mod 79164837199872), clock 43, endpoint 16100719481 + 94143178827 z. -/
def route1162 : Chain :=
  ⟨⟨13539067326226, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13539067326226 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 1434807 (mod 8388608): B = 13540539526930 (mod 79164837199872), clock 43, endpoint 48307410686 + 282429536481 z. -/
def route1163 : Chain :=
  ⟨⟨13540539526930, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13540539526930 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 1434861 (mod 8388608): B = 13541049134866 (mod 79164837199872), clock 43, endpoint 16103076257 + 94143178827 z. -/
def route1164 : Chain :=
  ⟨⟨13541049134866, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13541049134866 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 1434987 (mod 8388608): B = 13542238220050 (mod 79164837199872), clock 43, endpoint 1789387814 + 10460353203 z. -/
def route1165 : Chain :=
  ⟨⟨13542238220050, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13542238220050 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 1435137 (mod 8388608): B = 13543653797650 (mod 79164837199872), clock 43, endpoint 16106173733 + 94143178827 z. -/
def route1166 : Chain :=
  ⟨⟨13543653797650, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13543653797650 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 1435154 (mod 8388608): B = 13543814229778 (mod 79164837199872), clock 43, endpoint 48319093559 + 282429536481 z. -/
def route1167 : Chain :=
  ⟨⟨13543814229778, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13543814229778 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 1435324 (mod 8388608): B = 13545418551058 (mod 79164837199872), clock 43, endpoint 144974451467 + 847288609443 z. -/
def route1168 : Chain :=
  ⟨⟨13545418551058, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13545418551058 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 1435835 (mod 8388608): B = 13550240952082 (mod 79164837199872), clock 43, endpoint 16114007207 + 94143178827 z. -/
def route1169 : Chain :=
  ⟨⟨13550240952082, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13550240952082 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 1436112 (mod 8388608): B = 13552855052050 (mod 79164837199872), clock 43, endpoint 16117115906 + 94143178827 z. -/
def route1170 : Chain :=
  ⟨⟨13552855052050, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13552855052050 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 1436272 (mod 8388608): B = 13554365001490 (mod 79164837199872), clock 43, endpoint 145070203898 + 847288609443 z. -/
def route1171 : Chain :=
  ⟨⟨13554365001490, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13554365001490 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 1436530 (mod 8388608): B = 13556799794962 (mod 79164837199872), clock 43, endpoint 16121807012 + 94143178827 z. -/
def route1172 : Chain :=
  ⟨⟨13556799794962, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13556799794962 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 1436823 (mod 8388608): B = 13559564889874 (mod 79164837199872), clock 43, endpoint 435377572418 + 2541865828329 z. -/
def route1173 : Chain :=
  ⟨⟨13559564889874, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13559564889874 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 1436859 (mod 8388608): B = 13559904628498 (mod 79164837199872), clock 43, endpoint 48376497881 + 282429536481 z. -/
def route1174 : Chain :=
  ⟨⟨13559904628498, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13559904628498 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 1436870 (mod 8388608): B = 13560008437522 (mod 79164837199872), clock 43, endpoint 48376868231 + 282429536481 z. -/
def route1175 : Chain :=
  ⟨⟨13560008437522, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13560008437522 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 1437502 (mod 8388608): B = 13565972737810 (mod 79164837199872), clock 43, endpoint 145194439646 + 847288609443 z. -/
def route1176 : Chain :=
  ⟨⟨13565972737810, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13565972737810 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 1437506 (mod 8388608): B = 13566010486546 (mod 79164837199872), clock 43, endpoint 16132760408 + 94143178827 z. -/
def route1177 : Chain :=
  ⟨⟨13566010486546, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13566010486546 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 1437614 (mod 8388608): B = 13567029702418 (mod 79164837199872), clock 43, endpoint 16133972465 + 94143178827 z. -/
def route1178 : Chain :=
  ⟨⟨13567029702418, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13567029702418 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 1437729 (mod 8388608): B = 13568114978578 (mod 79164837199872), clock 43, endpoint 48405789236 + 282429536481 z. -/
def route1179 : Chain :=
  ⟨⟨13568114978578, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13568114978578 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 1437743 (mod 8388608): B = 13568247099154 (mod 79164837199872), clock 43, endpoint 597608156 + 3486784401 z. -/
def route1180 : Chain :=
  ⟨⟨13568247099154, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13568247099154 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 1437842 (mod 8388608): B = 13569181380370 (mod 79164837199872), clock 43, endpoint 1792947917 + 10460353203 z. -/
def route1181 : Chain :=
  ⟨⟨13569181380370, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13569181380370 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 1437904 (mod 8388608): B = 13569766485778 (mod 79164837199872), clock 43, endpoint 48411681176 + 282429536481 z. -/
def route1182 : Chain :=
  ⟨⟨13569766485778, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13569766485778 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 1438305 (mod 8388608): B = 13573550796562 (mod 79164837199872), clock 43, endpoint 16141727378 + 94143178827 z. -/
def route1183 : Chain :=
  ⟨⟨13573550796562, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13573550796562 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 1438843 (mod 8388608): B = 13578628001554 (mod 79164837199872), clock 43, endpoint 48443295638 + 282429536481 z. -/
def route1184 : Chain :=
  ⟨⟨13578628001554, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13578628001554 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 1439059 (mod 8388608): B = 13580666433298 (mod 79164837199872), clock 43, endpoint 5383396442 + 31381059609 z. -/
def route1185 : Chain :=
  ⟨⟨13580666433298, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13580666433298 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 1439384 (mod 8388608): B = 13583733518098 (mod 79164837199872), clock 43, endpoint 16153836716 + 94143178827 z. -/
def route1186 : Chain :=
  ⟨⟨13583733518098, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13583733518098 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 1439657 (mod 8388608): B = 13586309869330 (mod 79164837199872), clock 43, endpoint 5385633509 + 31381059609 z. -/
def route1187 : Chain :=
  ⟨⟨13586309869330, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13586309869330 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 1439802 (mod 8388608): B = 13587678261010 (mod 79164837199872), clock 43, endpoint 16158527822 + 94143178827 z. -/
def route1188 : Chain :=
  ⟨⟨13587678261010, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13587678261010 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 1439872 (mod 8388608): B = 13588338863890 (mod 79164837199872), clock 43, endpoint 16159313414 + 94143178827 z. -/
def route1189 : Chain :=
  ⟨⟨13588338863890, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13588338863890 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 1440464 (mod 8388608): B = 13593925676818 (mod 79164837199872), clock 43, endpoint 16165957277 + 94143178827 z. -/
def route1190 : Chain :=
  ⟨⟨13593925676818, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13593925676818 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 1440484 (mod 8388608): B = 13594114420498 (mod 79164837199872), clock 43, endpoint 145495635581 + 847288609443 z. -/
def route1191 : Chain :=
  ⟨⟨13594114420498, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13594114420498 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 1440848 (mod 8388608): B = 13597549555474 (mod 79164837199872), clock 43, endpoint 16170266810 + 94143178827 z. -/
def route1192 : Chain :=
  ⟨⟨13597549555474, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13597549555474 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 1441262 (mod 8388608): B = 13601456549650 (mod 79164837199872), clock 43, endpoint 145574217218 + 847288609443 z. -/
def route1193 : Chain :=
  ⟨⟨13601456549650, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13601456549650 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 1441545 (mod 8388608): B = 13604127272722 (mod 79164837199872), clock 43, endpoint 16178089061 + 94143178827 z. -/
def route1194 : Chain :=
  ⟨⟨13604127272722, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13604127272722 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 1441927 (mod 8388608): B = 13607732277010 (mod 79164837199872), clock 43, endpoint 16182376148 + 94143178827 z. -/
def route1195 : Chain :=
  ⟨⟨13607732277010, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13607732277010 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 1442030 (mod 8388608): B = 13608704306962 (mod 79164837199872), clock 43, endpoint 16183532090 + 94143178827 z. -/
def route1196 : Chain :=
  ⟨⟨13608704306962, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13608704306962 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 1442196 (mod 8388608): B = 13610270879506 (mod 79164837199872), clock 43, endpoint 48556185194 + 282429536481 z. -/
def route1197 : Chain :=
  ⟨⟨13610270879506, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13610270879506 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 1442236 (mod 8388608): B = 13610648366866 (mod 79164837199872), clock 43, endpoint 1311053361914 + 7625597484987 z. -/
def route1198 : Chain :=
  ⟨⟨13610648366866, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13610648366866 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 1442583 (mod 8388608): B = 13613923069714 (mod 79164837199872), clock 43, endpoint 48569214797 + 282429536481 z. -/
def route1199 : Chain :=
  ⟨⟨13613923069714, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13613923069714 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 1442589 (mod 8388608): B = 13613979692818 (mod 79164837199872), clock 43, endpoint 16189805603 + 94143178827 z. -/
def route1200 : Chain :=
  ⟨⟨13613979692818, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13613979692818 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 1442614 (mod 8388608): B = 13614215622418 (mod 79164837199872), clock 43, endpoint 48570258512 + 282429536481 z. -/
def route1201 : Chain :=
  ⟨⟨13614215622418, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13614215622418 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 1442673 (mod 8388608): B = 13614772416274 (mod 79164837199872), clock 43, endpoint 48572244938 + 282429536481 z. -/
def route1202 : Chain :=
  ⟨⟨13614772416274, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13614772416274 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 1443133 (mod 8388608): B = 13619113520914 (mod 79164837199872), clock 43, endpoint 5398636925 + 31381059609 z. -/
def route1203 : Chain :=
  ⟨⟨13619113520914, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13619113520914 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 1444282 (mod 8388608): B = 13629956845330 (mod 79164837199872), clock 43, endpoint 5402935235 + 31381059609 z. -/
def route1204 : Chain :=
  ⟨⟨13629956845330, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13629956845330 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 1444587 (mod 8388608): B = 13632835186450 (mod 79164837199872), clock 43, endpoint 48636685919 + 282429536481 z. -/
def route1205 : Chain :=
  ⟨⟨13632835186450, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13632835186450 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 1444726 (mod 8388608): B = 13634146955026 (mod 79164837199872), clock 43, endpoint 48641365802 + 282429536481 z. -/
def route1206 : Chain :=
  ⟨⟨13634146955026, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13634146955026 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 1444780 (mod 8388608): B = 13634656562962 (mod 79164837199872), clock 43, endpoint 16214394629 + 94143178827 z. -/
def route1207 : Chain :=
  ⟨⟨13634656562962, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13634656562962 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 1444850 (mod 8388608): B = 13635317165842 (mod 79164837199872), clock 43, endpoint 16215180221 + 94143178827 z. -/
def route1208 : Chain :=
  ⟨⟨13635317165842, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13635317165842 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 1445234 (mod 8388608): B = 13638941044498 (mod 79164837199872), clock 43, endpoint 16219489754 + 94143178827 z. -/
def route1209 : Chain :=
  ⟨⟨13638941044498, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13638941044498 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 1445486 (mod 8388608): B = 13641319214866 (mod 79164837199872), clock 43, endpoint 438002582867 + 2541865828329 z. -/
def route1210 : Chain :=
  ⟨⟨13641319214866, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13641319214866 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 1445848 (mod 8388608): B = 13644735475474 (mod 79164837199872), clock 43, endpoint 5408793506 + 31381059609 z. -/
def route1211 : Chain :=
  ⟨⟨13644735475474, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13644735475474 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 1445921 (mod 8388608): B = 13645424389906 (mod 79164837199872), clock 43, endpoint 48681599330 + 282429536481 z. -/
def route1212 : Chain :=
  ⟨⟨13645424389906, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13645424389906 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 1445966 (mod 8388608): B = 13645849063186 (mod 79164837199872), clock 43, endpoint 16227704801 + 94143178827 z. -/
def route1213 : Chain :=
  ⟨⟨13645849063186, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13645849063186 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 1446019 (mod 8388608): B = 13646349233938 (mod 79164837199872), clock 43, endpoint 146054696447 + 847288609443 z. -/
def route1214 : Chain :=
  ⟨⟨13646349233938, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13646349233938 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 1446045 (mod 8388608): B = 13646594600722 (mod 79164837199872), clock 43, endpoint 16228591400 + 94143178827 z. -/
def route1215 : Chain :=
  ⟨⟨13646594600722, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13646594600722 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 1446370 (mod 8388608): B = 13649661685522 (mod 79164837199872), clock 43, endpoint 5410746263 + 31381059609 z. -/
def route1216 : Chain :=
  ⟨⟨13649661685522, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13649661685522 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 1446761 (mod 8388608): B = 13653351624466 (mod 79164837199872), clock 43, endpoint 5412208961 + 31381059609 z. -/
def route1217 : Chain :=
  ⟨⟨13653351624466, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13653351624466 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 1447035 (mod 8388608): B = 13655937412882 (mod 79164837199872), clock 43, endpoint 48719105732 + 282429536481 z. -/
def route1218 : Chain :=
  ⟨⟨13655937412882, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13655937412882 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 1447113 (mod 8388608): B = 13656673513234 (mod 79164837199872), clock 43, endpoint 16240577285 + 94143178827 z. -/
def route1219 : Chain :=
  ⟨⟨13656673513234, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13656673513234 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 1447383 (mod 8388608): B = 13659221552914 (mod 79164837199872), clock 43, endpoint 48730822274 + 282429536481 z. -/
def route1220 : Chain :=
  ⟨⟨13659221552914, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13659221552914 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 1447478 (mod 8388608): B = 13660118085394 (mod 79164837199872), clock 43, endpoint 48734020757 + 282429536481 z. -/
def route1221 : Chain :=
  ⟨⟨13660118085394, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13660118085394 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 1447740 (mod 8388608): B = 13662590627602 (mod 79164837199872), clock 43, endpoint 146228525489 + 847288609443 z. -/
def route1222 : Chain :=
  ⟨⟨13662590627602, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13662590627602 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 1447869 (mod 8388608): B = 13663808024338 (mod 79164837199872), clock 43, endpoint 5416353893 + 31381059609 z. -/
def route1223 : Chain :=
  ⟨⟨13663808024338, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13663808024338 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 1447894 (mod 8388608): B = 13664043953938 (mod 79164837199872), clock 43, endpoint 48748026737 + 282429536481 z. -/
def route1224 : Chain :=
  ⟨⟨13664043953938, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13664043953938 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 1449201 (mod 8388608): B = 13676378353426 (mod 79164837199872), clock 43, endpoint 16264010369 + 94143178827 z. -/
def route1225 : Chain :=
  ⟨⟨13676378353426, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13676378353426 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 1449424 (mod 8388608): B = 13678482845458 (mod 79164837199872), clock 43, endpoint 146398617359 + 847288609443 z. -/
def route1226 : Chain :=
  ⟨⟨13678482845458, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13678482845458 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 1449521 (mod 8388608): B = 13679398252306 (mod 79164837199872), clock 43, endpoint 16267601648 + 94143178827 z. -/
def route1227 : Chain :=
  ⟨⟨13679398252306, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13679398252306 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 1449655 (mod 8388608): B = 13680662834962 (mod 79164837199872), clock 43, endpoint 16269105494 + 94143178827 z. -/
def route1228 : Chain :=
  ⟨⟨13680662834962, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13680662834962 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 1449793 (mod 8388608): B = 13681965166354 (mod 79164837199872), clock 43, endpoint 16270654232 + 94143178827 z. -/
def route1229 : Chain :=
  ⟨⟨13681965166354, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13681965166354 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 1449808 (mod 8388608): B = 13682106724114 (mod 79164837199872), clock 43, endpoint 439312209464 + 2541865828329 z. -/
def route1230 : Chain :=
  ⟨⟨13682106724114, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13682106724114 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 1449860 (mod 8388608): B = 13682597457682 (mod 79164837199872), clock 43, endpoint 146442655397 + 847288609443 z. -/
def route1231 : Chain :=
  ⟨⟨13682597457682, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13682597457682 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 1449887 (mod 8388608): B = 13682852261650 (mod 79164837199872), clock 43, endpoint 5423903057 + 31381059609 z. -/
def route1232 : Chain :=
  ⟨⟨13682852261650, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13682852261650 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 1449968 (mod 8388608): B = 13683616673554 (mod 79164837199872), clock 43, endpoint 146453563901 + 847288609443 z. -/
def route1233 : Chain :=
  ⟨⟨13683616673554, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13683616673554 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 1450209 (mod 8388608): B = 13685891034898 (mod 79164837199872), clock 43, endpoint 146477906030 + 847288609443 z. -/
def route1234 : Chain :=
  ⟨⟨13685891034898, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13685891034898 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 1450436 (mod 8388608): B = 13688033275666 (mod 79164837199872), clock 43, endpoint 146500834088 + 847288609443 z. -/
def route1235 : Chain :=
  ⟨⟨13688033275666, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13688033275666 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 1450680 (mod 8388608): B = 13690335948562 (mod 79164837199872), clock 43, endpoint 48841826411 + 282429536481 z. -/
def route1236 : Chain :=
  ⟨⟨13690335948562, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13690335948562 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 1450791 (mod 8388608): B = 13691383475986 (mod 79164837199872), clock 43, endpoint 5427284843 + 31381059609 z. -/
def route1237 : Chain :=
  ⟨⟨13691383475986, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13691383475986 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 1450974 (mod 8388608): B = 13693110480658 (mod 79164837199872), clock 43, endpoint 146555174603 + 847288609443 z. -/
def route1238 : Chain :=
  ⟨⟨13693110480658, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13693110480658 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 1451024 (mod 8388608): B = 13693582339858 (mod 79164837199872), clock 43, endpoint 146560224836 + 847288609443 z. -/
def route1239 : Chain :=
  ⟨⟨13693582339858, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13693582339858 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 1451105 (mod 8388608): B = 13694346751762 (mod 79164837199872), clock 43, endpoint 1809486497 + 10460353203 z. -/
def route1240 : Chain :=
  ⟨⟨13694346751762, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13694346751762 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 1451336 (mod 8388608): B = 13696526741266 (mod 79164837199872), clock 43, endpoint 16287970922 + 94143178827 z. -/
def route1241 : Chain :=
  ⟨⟨13696526741266, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13696526741266 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 1451453 (mod 8388608): B = 13697630891794 (mod 79164837199872), clock 43, endpoint 5429761328 + 31381059609 z. -/
def route1242 : Chain :=
  ⟨⟨13697630891794, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13697630891794 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 1451643 (mod 8388608): B = 13699423956754 (mod 79164837199872), clock 43, endpoint 146622746729 + 847288609443 z. -/
def route1243 : Chain :=
  ⟨⟨13699423956754, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13699423956754 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 1451848 (mod 8388608): B = 13701358579474 (mod 79164837199872), clock 43, endpoint 16293716966 + 94143178827 z. -/
def route1244 : Chain :=
  ⟨⟨13701358579474, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13701358579474 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 1452160 (mod 8388608): B = 13704302980882 (mod 79164837199872), clock 43, endpoint 16297218461 + 94143178827 z. -/
def route1245 : Chain :=
  ⟨⟨13704302980882, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13704302980882 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 1452543 (mod 8388608): B = 13707917422354 (mod 79164837199872), clock 43, endpoint 16301516771 + 94143178827 z. -/
def route1246 : Chain :=
  ⟨⟨13707917422354, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13707917422354 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 1452637 (mod 8388608): B = 13708804517650 (mod 79164837199872), clock 43, endpoint 5434190570 + 31381059609 z. -/
def route1247 : Chain :=
  ⟨⟨13708804517650, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13708804517650 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 1453675 (mod 8388608): B = 13718600314642 (mod 79164837199872), clock 43, endpoint 48942662744 + 282429536481 z. -/
def route1248 : Chain :=
  ⟨⟨13718600314642, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13718600314642 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 1453956 (mod 8388608): B = 13721252163346 (mod 79164837199872), clock 43, endpoint 146856370538 + 847288609443 z. -/
def route1249 : Chain :=
  ⟨⟨13721252163346, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13721252163346 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 1454388 (mod 8388608): B = 13725329026834 (mod 79164837199872), clock 43, endpoint 16322222729 + 94143178827 z. -/
def route1250 : Chain :=
  ⟨⟨13725329026834, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13725329026834 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 1454544 (mod 8388608): B = 13726801227538 (mod 79164837199872), clock 43, endpoint 48971920430 + 282429536481 z. -/
def route1251 : Chain :=
  ⟨⟨13726801227538, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13726801227538 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 1454944 (mod 8388608): B = 13730576101138 (mod 79164837199872), clock 43, endpoint 5442820859 + 31381059609 z. -/
def route1252 : Chain :=
  ⟨⟨13730576101138, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13730576101138 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 1455282 (mod 8388608): B = 13733765869330 (mod 79164837199872), clock 43, endpoint 5444085287 + 31381059609 z. -/
def route1253 : Chain :=
  ⟨⟨13733765869330, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13733765869330 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 1455359 (mod 8388608): B = 13734492532498 (mod 79164837199872), clock 43, endpoint 48999360032 + 282429536481 z. -/
def route1254 : Chain :=
  ⟨⟨13734492532498, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13734492532498 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 1455363 (mod 8388608): B = 13734530281234 (mod 79164837199872), clock 43, endpoint 16333164902 + 94143178827 z. -/
def route1255 : Chain :=
  ⟨⟨13734530281234, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13734530281234 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 1455476 (mod 8388608): B = 13735596683026 (mod 79164837199872), clock 43, endpoint 147009897641 + 847288609443 z. -/
def route1256 : Chain :=
  ⟨⟨13735596683026, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13735596683026 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 1455668 (mod 8388608): B = 13737408622354 (mod 79164837199872), clock 43, endpoint 49009763513 + 282429536481 z. -/
def route1257 : Chain :=
  ⟨⟨13737408622354, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13737408622354 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 1455830 (mod 8388608): B = 13738937446162 (mod 79164837199872), clock 43, endpoint 441136959887 + 2541865828329 z. -/
def route1258 : Chain :=
  ⟨⟨13738937446162, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13738937446162 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 1455871 (mod 8388608): B = 13739324370706 (mod 79164837199872), clock 43, endpoint 147049794488 + 847288609443 z. -/
def route1259 : Chain :=
  ⟨⟨13739324370706, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13739324370706 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 1456059 (mod 8388608): B = 13741098561298 (mod 79164837199872), clock 43, endpoint 16340975930 + 94143178827 z. -/
def route1260 : Chain :=
  ⟨⟨13741098561298, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13741098561298 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 1456223 (mod 8388608): B = 13742646259474 (mod 79164837199872), clock 43, endpoint 1815868496 + 10460353203 z. -/
def route1261 : Chain :=
  ⟨⟨13742646259474, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13742646259474 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 1456823 (mod 8388608): B = 13748308569874 (mod 79164837199872), clock 43, endpoint 147145950938 + 847288609443 z. -/
def route1262 : Chain :=
  ⟨⟨13748308569874, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13748308569874 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 1457025 (mod 8388608): B = 13750214881042 (mod 79164837199872), clock 43, endpoint 1816868567 + 10460353203 z. -/
def route1263 : Chain :=
  ⟨⟨13750214881042, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13750214881042 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 1457545 (mod 8388608): B = 13755122216722 (mod 79164837199872), clock 43, endpoint 5452550975 + 31381059609 z. -/
def route1264 : Chain :=
  ⟨⟨13755122216722, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13755122216722 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 1457618 (mod 8388608): B = 13755811131154 (mod 79164837199872), clock 43, endpoint 49075416551 + 282429536481 z. -/
def route1265 : Chain :=
  ⟨⟨13755811131154, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13755811131154 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 1457902 (mod 8388608): B = 13758491291410 (mod 79164837199872), clock 43, endpoint 147254934980 + 847288609443 z. -/
def route1266 : Chain :=
  ⟨⟨13758491291410, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13758491291410 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 1458505 (mod 8388608): B = 13764181913362 (mod 79164837199872), clock 43, endpoint 147315840797 + 847288609443 z. -/
def route1267 : Chain :=
  ⟨⟨13764181913362, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13764181913362 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 1458564 (mod 8388608): B = 13764738707218 (mod 79164837199872), clock 43, endpoint 147321800075 + 847288609443 z. -/
def route1268 : Chain :=
  ⟨⟨13764738707218, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13764738707218 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 1458729 (mod 8388608): B = 13766295842578 (mod 79164837199872), clock 43, endpoint 5456980217 + 31381059609 z. -/
def route1269 : Chain :=
  ⟨⟨13766295842578, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13766295842578 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 1458914 (mod 8388608): B = 13768041721618 (mod 79164837199872), clock 43, endpoint 16373016857 + 94143178827 z. -/
def route1270 : Chain :=
  ⟨⟨13768041721618, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13768041721618 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 1458998 (mod 8388608): B = 13768834445074 (mod 79164837199872), clock 43, endpoint 442096908302 + 2541865828329 z. -/
def route1271 : Chain :=
  ⟨⟨13768834445074, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13768834445074 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 1459051 (mod 8388608): B = 13769334615826 (mod 79164837199872), clock 43, endpoint 147370989350 + 847288609443 z. -/
def route1272 : Chain :=
  ⟨⟨13769334615826, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13769334615826 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 1459127 (mod 8388608): B = 13770051841810 (mod 79164837199872), clock 43, endpoint 16375407302 + 94143178827 z. -/
def route1273 : Chain :=
  ⟨⟨13770051841810, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13770051841810 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 1459149 (mod 8388608): B = 13770259459858 (mod 79164837199872), clock 43, endpoint 5458551401 + 31381059609 z. -/
def route1274 : Chain :=
  ⟨⟨13770259459858, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13770259459858 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 1459229 (mod 8388608): B = 13771014434578 (mod 79164837199872), clock 43, endpoint 16376552021 + 94143178827 z. -/
def route1275 : Chain :=
  ⟨⟨13771014434578, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13771014434578 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 1459331 (mod 8388608): B = 13771977027346 (mod 79164837199872), clock 43, endpoint 16377696740 + 94143178827 z. -/
def route1276 : Chain :=
  ⟨⟨13771977027346, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13771977027346 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 1459591 (mod 8388608): B = 13774430695186 (mod 79164837199872), clock 43, endpoint 49141843958 + 282429536481 z. -/
def route1277 : Chain :=
  ⟨⟨13774430695186, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13774430695186 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 1459648 (mod 8388608): B = 13774968614674 (mod 79164837199872), clock 43, endpoint 49143763046 + 282429536481 z. -/
def route1278 : Chain :=
  ⟨⟨13774968614674, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13774968614674 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 1459888 (mod 8388608): B = 13777233538834 (mod 79164837199872), clock 43, endpoint 16383947807 + 94143178827 z. -/
def route1279 : Chain :=
  ⟨⟨13777233538834, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13777233538834 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 1459926 (mod 8388608): B = 13777592151826 (mod 79164837199872), clock 43, endpoint 442378105310 + 2541865828329 z. -/
def route1280 : Chain :=
  ⟨⟨13777592151826, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13777592151826 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 1460082 (mod 8388608): B = 13779064352530 (mod 79164837199872), clock 43, endpoint 49158375059 + 282429536481 z. -/
def route1281 : Chain :=
  ⟨⟨13779064352530, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13779064352530 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 1460376 (mod 8388608): B = 13781838884626 (mod 79164837199872), clock 43, endpoint 16389424505 + 94143178827 z. -/
def route1282 : Chain :=
  ⟨⟨13781838884626, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13781838884626 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 1460505 (mod 8388608): B = 13783056281362 (mod 79164837199872), clock 43, endpoint 5463624080 + 31381059609 z. -/
def route1283 : Chain :=
  ⟨⟨13783056281362, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13783056281362 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 1460705 (mod 8388608): B = 13784943718162 (mod 79164837199872), clock 43, endpoint 49179350360 + 282429536481 z. -/
def route1284 : Chain :=
  ⟨⟨13784943718162, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13784943718162 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 1460980 (mod 8388608): B = 13787538943762 (mod 79164837199872), clock 43, endpoint 147565827362 + 847288609443 z. -/
def route1285 : Chain :=
  ⟨⟨13787538943762, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13787538943762 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 1461099 (mod 8388608): B = 13788661968658 (mod 79164837199872), clock 43, endpoint 49192615640 + 282429536481 z. -/
def route1286 : Chain :=
  ⟨⟨13788661968658, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13788661968658 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 1461220 (mod 8388608): B = 13789803867922 (mod 79164837199872), clock 43, endpoint 147590068484 + 847288609443 z. -/
def route1287 : Chain :=
  ⟨⟨13789803867922, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13789803867922 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 1461282 (mod 8388608): B = 13790388973330 (mod 79164837199872), clock 43, endpoint 16399592309 + 94143178827 z. -/
def route1288 : Chain :=
  ⟨⟨13790388973330, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13790388973330 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 1461385 (mod 8388608): B = 13791361003282 (mod 79164837199872), clock 43, endpoint 16400748251 + 94143178827 z. -/
def route1289 : Chain :=
  ⟨⟨13791361003282, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13791361003282 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 1461490 (mod 8388608): B = 13792351907602 (mod 79164837199872), clock 43, endpoint 16401926639 + 94143178827 z. -/
def route1290 : Chain :=
  ⟨⟨13792351907602, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13792351907602 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 1461513 (mod 8388608): B = 13792568962834 (mod 79164837199872), clock 43, endpoint 1822464974 + 10460353203 z. -/
def route1291 : Chain :=
  ⟨⟨13792568962834, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13792568962834 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 1461714 (mod 8388608): B = 13794465836818 (mod 79164837199872), clock 43, endpoint 49213321598 + 282429536481 z. -/
def route1292 : Chain :=
  ⟨⟨13794465836818, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13794465836818 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 1461801 (mod 8388608): B = 13795286871826 (mod 79164837199872), clock 43, endpoint 1328838769811 + 7625597484987 z. -/
def route1293 : Chain :=
  ⟨⟨13795286871826, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13795286871826 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 1461911 (mod 8388608): B = 13796324962066 (mod 79164837199872), clock 43, endpoint 49219954238 + 282429536481 z. -/
def route1294 : Chain :=
  ⟨⟨13796324962066, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13796324962066 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 1462306 (mod 8388608): B = 13800052649746 (mod 79164837199872), clock 43, endpoint 49233253187 + 282429536481 z. -/
def route1295 : Chain :=
  ⟨⟨13800052649746, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13800052649746 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 1462504 (mod 8388608): B = 13801921212178 (mod 79164837199872), clock 43, endpoint 147719758484 + 847288609443 z. -/
def route1296 : Chain :=
  ⟨⟨13801921212178, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13801921212178 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 1463427 (mod 8388608): B = 13810631733010 (mod 79164837199872), clock 43, endpoint 5474555030 + 31381059609 z. -/
def route1297 : Chain :=
  ⟨⟨13810631733010, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13810631733010 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 1463640 (mod 8388608): B = 13812641853202 (mod 79164837199872), clock 43, endpoint 49278166598 + 282429536481 z. -/
def route1298 : Chain :=
  ⟨⟨13812641853202, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13812641853202 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 1464093 (mod 8388608): B = 13816916897554 (mod 79164837199872), clock 43, endpoint 49293418304 + 282429536481 z. -/
def route1299 : Chain :=
  ⟨⟨13816916897554, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13816916897554 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 1464241 (mod 8388608): B = 13818313600786 (mod 79164837199872), clock 43, endpoint 16432800401 + 94143178827 z. -/
def route1300 : Chain :=
  ⟨⟨13818313600786, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13818313600786 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 1465404 (mod 8388608): B = 13829289045778 (mod 79164837199872), clock 43, endpoint 49337557346 + 282429536481 z. -/
def route1301 : Chain :=
  ⟨⟨13829289045778, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13829289045778 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 1465544 (mod 8388608): B = 13830610251538 (mod 79164837199872), clock 43, endpoint 49342270898 + 282429536481 z. -/
def route1302 : Chain :=
  ⟨⟨13830610251538, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13830610251538 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 1465902 (mod 8388608): B = 13833988763410 (mod 79164837199872), clock 43, endpoint 444188917091 + 2541865828329 z. -/
def route1303 : Chain :=
  ⟨⟨13833988763410, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13833988763410 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 1465934 (mod 8388608): B = 13834290753298 (mod 79164837199872), clock 43, endpoint 1827977834 + 10460353203 z. -/
def route1304 : Chain :=
  ⟨⟨13834290753298, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13834290753298 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 1466390 (mod 8388608): B = 13838594109202 (mod 79164837199872), clock 43, endpoint 49370754215 + 282429536481 z. -/
def route1305 : Chain :=
  ⟨⟨13838594109202, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13838594109202 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 1466457 (mod 8388608): B = 13839226400530 (mod 79164837199872), clock 43, endpoint 5485889999 + 31381059609 z. -/
def route1306 : Chain :=
  ⟨⟨13839226400530, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13839226400530 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 1466990 (mod 8388608): B = 13844256419602 (mod 79164837199872), clock 43, endpoint 16463651717 + 94143178827 z. -/
def route1307 : Chain :=
  ⟨⟨13844256419602, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13844256419602 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 1467248 (mod 8388608): B = 13846691213074 (mod 79164837199872), clock 43, endpoint 444596773961 + 2541865828329 z. -/
def route1308 : Chain :=
  ⟨⟨13846691213074, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13846691213074 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 1467284 (mod 8388608): B = 13847030951698 (mod 79164837199872), clock 43, endpoint 49400853608 + 282429536481 z. -/
def route1309 : Chain :=
  ⟨⟨13847030951698, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13847030951698 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 1467367 (mod 8388608): B = 13847814237970 (mod 79164837199872), clock 43, endpoint 5489294231 + 31381059609 z. -/
def route1310 : Chain :=
  ⟨⟨13847814237970, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13847814237970 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 1467374 (mod 8388608): B = 13847880298258 (mod 79164837199872), clock 43, endpoint 16467961250 + 94143178827 z. -/
def route1311 : Chain :=
  ⟨⟨13847880298258, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13847880298258 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 1467547 (mod 8388608): B = 13849512931090 (mod 79164837199872), clock 43, endpoint 16469902784 + 94143178827 z. -/
def route1312 : Chain :=
  ⟨⟨13849512931090, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13849512931090 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 1467632 (mod 8388608): B = 13850315091730 (mod 79164837199872), clock 43, endpoint 49412570150 + 282429536481 z. -/
def route1313 : Chain :=
  ⟨⟨13850315091730, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13850315091730 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 1467726 (mod 8388608): B = 13851202187026 (mod 79164837199872), clock 43, endpoint 148247204888 + 847288609443 z. -/
def route1314 : Chain :=
  ⟨⟨13851202187026, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13851202187026 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 1468164 (mod 8388608): B = 13855335673618 (mod 79164837199872), clock 43, endpoint 148291444934 + 847288609443 z. -/
def route1315 : Chain :=
  ⟨⟨13855335673618, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13855335673618 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 1468180 (mod 8388608): B = 13855486668562 (mod 79164837199872), clock 43, endpoint 444879183026 + 2541865828329 z. -/
def route1316 : Chain :=
  ⟨⟨13855486668562, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13855486668562 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 1468415 (mod 8388608): B = 13857704406802 (mod 79164837199872), clock 43, endpoint 148316797109 + 847288609443 z. -/
def route1317 : Chain :=
  ⟨⟨13857704406802, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13857704406802 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 1468542 (mod 8388608): B = 13858902929170 (mod 79164837199872), clock 43, endpoint 148329624701 + 847288609443 z. -/
def route1318 : Chain :=
  ⟨⟨13858902929170, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13858902929170 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 1468545 (mod 8388608): B = 13858931240722 (mod 79164837199872), clock 43, endpoint 5493701027 + 31381059609 z. -/
def route1319 : Chain :=
  ⟨⟨13858931240722, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13858931240722 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 1469148 (mod 8388608): B = 13864621862674 (mod 79164837199872), clock 43, endpoint 16487870393 + 94143178827 z. -/
def route1320 : Chain :=
  ⟨⟨13864621862674, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13864621862674 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 1469810 (mod 8388608): B = 13870869278482 (mod 79164837199872), clock 43, endpoint 16495299848 + 94143178827 z. -/
def route1321 : Chain :=
  ⟨⟨13870869278482, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13870869278482 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 1470139 (mod 8388608): B = 13873974112018 (mod 79164837199872), clock 43, endpoint 49496976389 + 282429536481 z. -/
def route1322 : Chain :=
  ⟨⟨13873974112018, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13873974112018 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 1470225 (mod 8388608): B = 13874785709842 (mod 79164837199872), clock 43, endpoint 148499615567 + 847288609443 z. -/
def route1323 : Chain :=
  ⟨⟨13874785709842, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13874785709842 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 1470227 (mod 8388608): B = 13874804584210 (mod 79164837199872), clock 43, endpoint 16499979731 + 94143178827 z. -/
def route1324 : Chain :=
  ⟨⟨13874804584210, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13874804584210 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 1470881 (mod 8388608): B = 13880976502546 (mod 79164837199872), clock 43, endpoint 5502439802 + 31381059609 z. -/
def route1325 : Chain :=
  ⟨⟨13880976502546, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13880976502546 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 1470890 (mod 8388608): B = 13881061437202 (mod 79164837199872), clock 43, endpoint 5502473471 + 31381059609 z. -/
def route1326 : Chain :=
  ⟨⟨13881061437202, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13881061437202 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 1471968 (mod 8388608): B = 13891234721554 (mod 79164837199872), clock 43, endpoint 16519518524 + 94143178827 z. -/
def route1327 : Chain :=
  ⟨⟨13891234721554, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13891234721554 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 1472097 (mod 8388608): B = 13892452118290 (mod 79164837199872), clock 43, endpoint 5506988753 + 31381059609 z. -/
def route1328 : Chain :=
  ⟨⟨13892452118290, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13892452118290 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 1472193 (mod 8388608): B = 13893358087954 (mod 79164837199872), clock 43, endpoint 49566130922 + 282429536481 z. -/
def route1329 : Chain :=
  ⟨⟨13893358087954, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13893358087954 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 1472298 (mod 8388608): B = 13894348992274 (mod 79164837199872), clock 43, endpoint 49569666086 + 282429536481 z. -/
def route1330 : Chain :=
  ⟨⟨13894348992274, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13894348992274 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 1472349 (mod 8388608): B = 13894830288658 (mod 79164837199872), clock 43, endpoint 148714149494 + 847288609443 z. -/
def route1331 : Chain :=
  ⟨⟨13894830288658, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13894830288658 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 1472580 (mod 8388608): B = 13897010278162 (mod 79164837199872), clock 43, endpoint 148737481571 + 847288609443 z. -/
def route1332 : Chain :=
  ⟨⟨13897010278162, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13897010278162 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 1472656 (mod 8388608): B = 13897727504146 (mod 79164837199872), clock 43, endpoint 49581719309 + 282429536481 z. -/
def route1333 : Chain :=
  ⟨⟨13897727504146, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13897727504146 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 1472785 (mod 8388608): B = 13898944900882 (mod 79164837199872), clock 43, endpoint 49586062511 + 282429536481 z. -/
def route1334 : Chain :=
  ⟨⟨13898944900882, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13898944900882 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 1472819 (mod 8388608): B = 13899265765138 (mod 79164837199872), clock 43, endpoint 49587207230 + 282429536481 z. -/
def route1335 : Chain :=
  ⟨⟨13899265765138, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13899265765138 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 1472896 (mod 8388608): B = 13899992428306 (mod 79164837199872), clock 43, endpoint 5509977743 + 31381059609 z. -/
def route1336 : Chain :=
  ⟨⟨13899992428306, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13899992428306 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 1472971 (mod 8388608): B = 13900700217106 (mod 79164837199872), clock 43, endpoint 1836752771 + 10460353203 z. -/
def route1337 : Chain :=
  ⟨⟨13900700217106, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13900700217106 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 1473071 (mod 8388608): B = 13901643935506 (mod 79164837199872), clock 43, endpoint 5510632403 + 31381059609 z. -/
def route1338 : Chain :=
  ⟨⟨13901643935506, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13901643935506 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 1473097 (mod 8388608): B = 13901889302290 (mod 79164837199872), clock 43, endpoint 446369102966 + 2541865828329 z. -/
def route1339 : Chain :=
  ⟨⟨13901889302290, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13901889302290 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 1473498 (mod 8388608): B = 13905673613074 (mod 79164837199872), clock 43, endpoint 148830203864 + 847288609443 z. -/
def route1340 : Chain :=
  ⟨⟨13905673613074, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13905673613074 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 1473596 (mod 8388608): B = 13906598457106 (mod 79164837199872), clock 43, endpoint 49613367440 + 282429536481 z. -/
def route1341 : Chain :=
  ⟨⟨13906598457106, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13906598457106 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 1473968 (mod 8388608): B = 13910109089554 (mod 79164837199872), clock 43, endpoint 49625892020 + 282429536481 z. -/
def route1342 : Chain :=
  ⟨⟨13910109089554, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13910109089554 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 1474231 (mod 8388608): B = 13912591068946 (mod 79164837199872), clock 43, endpoint 16544915588 + 94143178827 z. -/
def route1343 : Chain :=
  ⟨⟨13912591068946, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13912591068946 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 1474456 (mod 8388608): B = 13914714435346 (mod 79164837199872), clock 43, endpoint 49642322114 + 282429536481 z. -/
def route1344 : Chain :=
  ⟨⟨13914714435346, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13914714435346 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 1474689 (mod 8388608): B = 13916913299218 (mod 79164837199872), clock 43, endpoint 1838895068 + 10460353203 z. -/
def route1345 : Chain :=
  ⟨⟨13916913299218, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13916913299218 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 1474925 (mod 8388608): B = 13919140474642 (mod 79164837199872), clock 43, endpoint 613063118 + 3486784401 z. -/
def route1346 : Chain :=
  ⟨⟨13919140474642, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13919140474642 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 1474986 (mod 8388608): B = 13919716142866 (mod 79164837199872), clock 43, endpoint 1839265418 + 10460353203 z. -/
def route1347 : Chain :=
  ⟨⟨13919716142866, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13919716142866 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 1475439 (mod 8388608): B = 13923991187218 (mod 79164837199872), clock 43, endpoint 5519490887 + 31381059609 z. -/
def route1348 : Chain :=
  ⟨⟨13923991187218, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13923991187218 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 1475824 (mod 8388608): B = 13927624503058 (mod 79164837199872), clock 43, endpoint 49688380244 + 282429536481 z. -/
def route1349 : Chain :=
  ⟨⟨13927624503058, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13927624503058 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 1476168 (mod 8388608): B = 13930870894354 (mod 79164837199872), clock 43, endpoint 5522218013 + 31381059609 z. -/
def route1350 : Chain :=
  ⟨⟨13930870894354, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13930870894354 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 1476315 (mod 8388608): B = 13932258160402 (mod 79164837199872), clock 43, endpoint 49704911342 + 282429536481 z. -/
def route1351 : Chain :=
  ⟨⟨13932258160402, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13932258160402 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 1476426 (mod 8388608): B = 13933305687826 (mod 79164837199872), clock 43, endpoint 16569549506 + 94143178827 z. -/
def route1352 : Chain :=
  ⟨⟨13933305687826, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13933305687826 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 1476698 (mod 8388608): B = 13935872601874 (mod 79164837199872), clock 43, endpoint 49717806272 + 282429536481 z. -/
def route1353 : Chain :=
  ⟨⟨13935872601874, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13935872601874 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 1476795 (mod 8388608): B = 13936788008722 (mod 79164837199872), clock 43, endpoint 5524563566 + 31381059609 z. -/
def route1354 : Chain :=
  ⟨⟨13936788008722, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13936788008722 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 1476926 (mod 8388608): B = 13938024279826 (mod 79164837199872), clock 43, endpoint 447529343645 + 2541865828329 z. -/
def route1355 : Chain :=
  ⟨⟨13938024279826, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13938024279826 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 1477641 (mod 8388608): B = 13944771866386 (mod 79164837199872), clock 43, endpoint 5527728380 + 31381059609 z. -/
def route1356 : Chain :=
  ⟨⟨13944771866386, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13944771866386 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 1477679 (mod 8388608): B = 13945130479378 (mod 79164837199872), clock 43, endpoint 5527870535 + 31381059609 z. -/
def route1357 : Chain :=
  ⟨⟨13945130479378, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13945130479378 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 1477976 (mod 8388608): B = 13947933323026 (mod 79164837199872), clock 43, endpoint 149282502788 + 847288609443 z. -/
def route1358 : Chain :=
  ⟨⟨13947933323026, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13947933323026 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 1478466 (mod 8388608): B = 13952557543186 (mod 79164837199872), clock 43, endpoint 5530814633 + 31381059609 z. -/
def route1359 : Chain :=
  ⟨⟨13952557543186, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13952557543186 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 1478616 (mod 8388608): B = 13953973120786 (mod 79164837199872), clock 43, endpoint 149347145783 + 847288609443 z. -/
def route1360 : Chain :=
  ⟨⟨13953973120786, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13953973120786 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 1478672 (mod 8388608): B = 13954501603090 (mod 79164837199872), clock 43, endpoint 149352802040 + 847288609443 z. -/
def route1361 : Chain :=
  ⟨⟨13954501603090, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13954501603090 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 1478673 (mod 8388608): B = 13954511040274 (mod 79164837199872), clock 43, endpoint 49784301020 + 282429536481 z. -/
def route1362 : Chain :=
  ⟨⟨13954511040274, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13954511040274 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 1478825 (mod 8388608): B = 13955945492242 (mod 79164837199872), clock 43, endpoint 5532157622 + 31381059609 z. -/
def route1363 : Chain :=
  ⟨⟨13955945492242, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13955945492242 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 1479007 (mod 8388608): B = 13957663059730 (mod 79164837199872), clock 43, endpoint 16598515403 + 94143178827 z. -/
def route1364 : Chain :=
  ⟨⟨13957663059730, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13957663059730 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 1479346 (mod 8388608): B = 13960862265106 (mod 79164837199872), clock 43, endpoint 614900738 + 3486784401 z. -/
def route1365 : Chain :=
  ⟨⟨13960862265106, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13960862265106 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 1479612 (mod 8388608): B = 13963372556050 (mod 79164837199872), clock 43, endpoint 149447746433 + 847288609443 z. -/
def route1366 : Chain :=
  ⟨⟨13963372556050, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13963372556050 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 1479650 (mod 8388608): B = 13963731169042 (mod 79164837199872), clock 43, endpoint 5535243875 + 31381059609 z. -/
def route1367 : Chain :=
  ⟨⟨13963731169042, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13963731169042 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 1479965 (mod 8388608): B = 13966703882002 (mod 79164837199872), clock 43, endpoint 5536422263 + 31381059609 z. -/
def route1368 : Chain :=
  ⟨⟨13966703882002, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13966703882002 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 1480320 (mod 8388608): B = 13970054082322 (mod 79164837199872), clock 43, endpoint 149519257742 + 847288609443 z. -/
def route1369 : Chain :=
  ⟨⟨13970054082322, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13970054082322 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 1481332 (mod 8388608): B = 13979604512530 (mod 79164837199872), clock 43, endpoint 16624608275 + 94143178827 z. -/
def route1370 : Chain :=
  ⟨⟨13979604512530, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13979604512530 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 1482380 (mod 8388608): B = 13989494681362 (mod 79164837199872), clock 43, endpoint 49909109123 + 282429536481 z. -/
def route1371 : Chain :=
  ⟨⟨13989494681362, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13989494681362 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 1482749 (mod 8388608): B = 13992977002258 (mod 79164837199872), clock 43, endpoint 1848945656 + 10460353203 z. -/
def route1372 : Chain :=
  ⟨⟨13992977002258, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13992977002258 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 1482774 (mod 8388608): B = 13993212931858 (mod 79164837199872), clock 43, endpoint 449301369629 + 2541865828329 z. -/
def route1373 : Chain :=
  ⟨⟨13993212931858, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13993212931858 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 1482887 (mod 8388608): B = 13994279333650 (mod 79164837199872), clock 43, endpoint 5547353213 + 31381059609 z. -/
def route1374 : Chain :=
  ⟨⟨13994279333650, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13994279333650 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 1482948 (mod 8388608): B = 13994855001874 (mod 79164837199872), clock 43, endpoint 449354094068 + 2541865828329 z. -/
def route1375 : Chain :=
  ⟨⟨13994855001874, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13994855001874 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 1483107 (mod 8388608): B = 13996355514130 (mod 79164837199872), clock 43, endpoint 16644528641 + 94143178827 z. -/
def route1376 : Chain :=
  ⟨⟨13996355514130, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13996355514130 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 1483298 (mod 8388608): B = 13998158016274 (mod 79164837199872), clock 43, endpoint 49940016554 + 282429536481 z. -/
def route1377 : Chain :=
  ⟨⟨13998158016274, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13998158016274 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 1483521 (mod 8388608): B = 14000262508306 (mod 79164837199872), clock 43, endpoint 49947524567 + 282429536481 z. -/
def route1378 : Chain :=
  ⟨⟨14000262508306, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14000262508306 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 1483770 (mod 8388608): B = 14002612367122 (mod 79164837199872), clock 43, endpoint 1850218814 + 10460353203 z. -/
def route1379 : Chain :=
  ⟨⟨14002612367122, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14002612367122 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 1483774 (mod 8388608): B = 14002650115858 (mod 79164837199872), clock 43, endpoint 149868127883 + 847288609443 z. -/
def route1380 : Chain :=
  ⟨⟨14002650115858, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14002650115858 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 1483900 (mod 8388608): B = 14003839201042 (mod 79164837199872), clock 43, endpoint 49960284824 + 282429536481 z. -/
def route1381 : Chain :=
  ⟨⟨14003839201042, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14003839201042 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 1483933 (mod 8388608): B = 14004150628114 (mod 79164837199872), clock 43, endpoint 1850422070 + 10460353203 z. -/
def route1382 : Chain :=
  ⟨⟨14004150628114, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14004150628114 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 1484062 (mod 8388608): B = 14005368024850 (mod 79164837199872), clock 43, endpoint 449691651686 + 2541865828329 z. -/
def route1383 : Chain :=
  ⟨⟨14005368024850, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14005368024850 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 1484219 (mod 8388608): B = 14006849662738 (mod 79164837199872), clock 43, endpoint 149913074963 + 847288609443 z. -/
def route1384 : Chain :=
  ⟨⟨14006849662738, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14006849662738 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 1484221 (mod 8388608): B = 14006868537106 (mod 79164837199872), clock 43, endpoint 149913276977 + 847288609443 z. -/
def route1385 : Chain :=
  ⟨⟨14006868537106, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14006868537106 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 1484361 (mod 8388608): B = 14008189742866 (mod 79164837199872), clock 43, endpoint 16658601959 + 94143178827 z. -/
def route1386 : Chain :=
  ⟨⟨14008189742866, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14008189742866 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 1484416 (mod 8388608): B = 14008708787986 (mod 79164837199872), clock 43, endpoint 149932972883 + 847288609443 z. -/
def route1387 : Chain :=
  ⟨⟨14008708787986, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14008708787986 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 1484968 (mod 8388608): B = 14013918113554 (mod 79164837199872), clock 43, endpoint 49996242488 + 282429536481 z. -/
def route1388 : Chain :=
  ⟨⟨14013918113554, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14013918113554 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 1485325 (mod 8388608): B = 14017287188242 (mod 79164837199872), clock 43, endpoint 5556473561 + 31381059609 z. -/
def route1389 : Chain :=
  ⟨⟨14017287188242, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14017287188242 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 1485636 (mod 8388608): B = 14020222152466 (mod 79164837199872), clock 43, endpoint 450168595751 + 2541865828329 z. -/
def route1390 : Chain :=
  ⟨⟨14020222152466, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14020222152466 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 1486035 (mod 8388608): B = 14023987588882 (mod 79164837199872), clock 43, endpoint 16677388829 + 94143178827 z. -/
def route1391 : Chain :=
  ⟨⟨14023987588882, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14023987588882 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 1486099 (mod 8388608): B = 14024591568658 (mod 79164837199872), clock 43, endpoint 150102963749 + 847288609443 z. -/
def route1392 : Chain :=
  ⟨⟨14024591568658, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14024591568658 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 1486134 (mod 8388608): B = 14024921870098 (mod 79164837199872), clock 43, endpoint 150106498913 + 847288609443 z. -/
def route1393 : Chain :=
  ⟨⟨14024921870098, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14024921870098 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 1486242 (mod 8388608): B = 14025941085970 (mod 79164837199872), clock 43, endpoint 16679711936 + 94143178827 z. -/
def route1394 : Chain :=
  ⟨⟨14025941085970, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14025941085970 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 1486347 (mod 8388608): B = 14026931990290 (mod 79164837199872), clock 43, endpoint 16680890324 + 94143178827 z. -/
def route1395 : Chain :=
  ⟨⟨14026931990290, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14026931990290 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 1486415 (mod 8388608): B = 14027573718802 (mod 79164837199872), clock 43, endpoint 16681653470 + 94143178827 z. -/
def route1396 : Chain :=
  ⟨⟨14027573718802, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14027573718802 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 1486473 (mod 8388608): B = 14028121075474 (mod 79164837199872), clock 43, endpoint 1853589377 + 10460353203 z. -/
def route1397 : Chain :=
  ⟨⟨14028121075474, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14028121075474 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 1486497 (mod 8388608): B = 14028347567890 (mod 79164837199872), clock 43, endpoint 150143163608 + 847288609443 z. -/
def route1398 : Chain :=
  ⟨⟨14028347567890, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14028347567890 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 1486992 (mod 8388608): B = 14033018973970 (mod 79164837199872), clock 43, endpoint 150193160921 + 847288609443 z. -/
def route1399 : Chain :=
  ⟨⟨14033018973970, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14033018973970 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 1487065 (mod 8388608): B = 14033707888402 (mod 79164837199872), clock 43, endpoint 1854327584 + 10460353203 z. -/
def route1400 : Chain :=
  ⟨⟨14033707888402, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14033707888402 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 1487266 (mod 8388608): B = 14035604762386 (mod 79164837199872), clock 43, endpoint 50073612068 + 282429536481 z. -/
def route1401 : Chain :=
  ⟨⟨14035604762386, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14035604762386 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 1487405 (mod 8388608): B = 14036916530962 (mod 79164837199872), clock 43, endpoint 50078291951 + 282429536481 z. -/
def route1402 : Chain :=
  ⟨⟨14036916530962, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14036916530962 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 1487614 (mod 8388608): B = 14038888902418 (mod 79164837199872), clock 43, endpoint 50085328610 + 282429536481 z. -/
def route1403 : Chain :=
  ⟨⟨14038888902418, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14038888902418 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 1487623 (mod 8388608): B = 14038973837074 (mod 79164837199872), clock 43, endpoint 5565070181 + 31381059609 z. -/
def route1404 : Chain :=
  ⟨⟨14038973837074, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14038973837074 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 1487684 (mod 8388608): B = 14039549505298 (mod 79164837199872), clock 43, endpoint 1352367505388 + 7625597484987 z. -/
def route1405 : Chain :=
  ⟨⟨14039549505298, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14039549505298 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 1487804 (mod 8388608): B = 14040681967378 (mod 79164837199872), clock 43, endpoint 1352476590437 + 7625597484987 z. -/
def route1406 : Chain :=
  ⟨⟨14040681967378, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14040681967378 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 1487950 (mod 8388608): B = 14042059796242 (mod 79164837199872), clock 43, endpoint 50096641133 + 282429536481 z. -/
def route1407 : Chain :=
  ⟨⟨14042059796242, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14042059796242 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 1488077 (mod 8388608): B = 14043258318610 (mod 79164837199872), clock 43, endpoint 1855589519 + 10460353203 z. -/
def route1408 : Chain :=
  ⟨⟨14043258318610, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14043258318610 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 1488158 (mod 8388608): B = 14044022730514 (mod 79164837199872), clock 43, endpoint 450932797109 + 2541865828329 z. -/
def route1409 : Chain :=
  ⟨⟨14044022730514, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14044022730514 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 1488356 (mod 8388608): B = 14045891292946 (mod 79164837199872), clock 43, endpoint 50110310432 + 282429536481 z. -/
def route1410 : Chain :=
  ⟨⟨14045891292946, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14045891292946 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 1489441 (mod 8388608): B = 14056130637586 (mod 79164837199872), clock 43, endpoint 150440521367 + 847288609443 z. -/
def route1411 : Chain :=
  ⟨⟨14056130637586, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14056130637586 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 1489482 (mod 8388608): B = 14056517562130 (mod 79164837199872), clock 43, endpoint 16716073619 + 94143178827 z. -/
def route1412 : Chain :=
  ⟨⟨14056517562130, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14056517562130 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 1489505 (mod 8388608): B = 14056734617362 (mod 79164837199872), clock 43, endpoint 50148995222 + 282429536481 z. -/
def route1413 : Chain :=
  ⟨⟨14056734617362, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14056734617362 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 1489625 (mod 8388608): B = 14057867079442 (mod 79164837199872), clock 43, endpoint 16717678472 + 94143178827 z. -/
def route1414 : Chain :=
  ⟨⟨14057867079442, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14057867079442 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 1489684 (mod 8388608): B = 14058423873298 (mod 79164837199872), clock 43, endpoint 150465065501 + 847288609443 z. -/
def route1415 : Chain :=
  ⟨⟨14058423873298, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14058423873298 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 1489689 (mod 8388608): B = 14058471059218 (mod 79164837199872), clock 43, endpoint 16718396726 + 94143178827 z. -/
def route1416 : Chain :=
  ⟨⟨14058471059218, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14058471059218 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 1489791 (mod 8388608): B = 14059433651986 (mod 79164837199872), clock 43, endpoint 16719541445 + 94143178827 z. -/
def route1417 : Chain :=
  ⟨⟨14059433651986, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14059433651986 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 1490157 (mod 8388608): B = 14062887661330 (mod 79164837199872), clock 43, endpoint 50170946906 + 282429536481 z. -/
def route1418 : Chain :=
  ⟨⟨14062887661330, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14062887661330 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 1490766 (mod 8388608): B = 14068634906386 (mod 79164837199872), clock 43, endpoint 16730483618 + 94143178827 z. -/
def route1419 : Chain :=
  ⟨⟨14068634906386, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14068634906386 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 1490871 (mod 8388608): B = 14069625810706 (mod 79164837199872), clock 43, endpoint 16731662006 + 94143178827 z. -/
def route1420 : Chain :=
  ⟨⟨14069625810706, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14069625810706 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 1490894 (mod 8388608): B = 14069842865938 (mod 79164837199872), clock 43, endpoint 1859102237 + 10460353203 z. -/
def route1421 : Chain :=
  ⟨⟨14069842865938, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14069842865938 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 1490932 (mod 8388608): B = 14070201478930 (mod 79164837199872), clock 43, endpoint 50197039778 + 282429536481 z. -/
def route1422 : Chain :=
  ⟨⟨14070201478930, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14070201478930 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 1491806 (mod 8388608): B = 14078449577746 (mod 79164837199872), clock 43, endpoint 50226465806 + 282429536481 z. -/
def route1423 : Chain :=
  ⟨⟨14078449577746, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14078449577746 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 1491860 (mod 8388608): B = 14078959185682 (mod 79164837199872), clock 43, endpoint 452054555012 + 2541865828329 z. -/
def route1424 : Chain :=
  ⟨⟨14078959185682, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14078959185682 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 1492220 (mod 8388608): B = 14082356571922 (mod 79164837199872), clock 43, endpoint 50240404451 + 282429536481 z. -/
def route1425 : Chain :=
  ⟨⟨14082356571922, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14082356571922 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 1492356 (mod 8388608): B = 14083640028946 (mod 79164837199872), clock 43, endpoint 5582775926 + 31381059609 z. -/
def route1426 : Chain :=
  ⟨⟨14083640028946, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14083640028946 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 1492371 (mod 8388608): B = 14083781586706 (mod 79164837199872), clock 43, endpoint 50245488353 + 282429536481 z. -/
def route1427 : Chain :=
  ⟨⟨14083781586706, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14083781586706 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 1492472 (mod 8388608): B = 14084734742290 (mod 79164837199872), clock 43, endpoint 16749629615 + 94143178827 z. -/
def route1428 : Chain :=
  ⟨⟨14084734742290, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14084734742290 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 1492548 (mod 8388608): B = 14085451968274 (mod 79164837199872), clock 43, endpoint 452263028654 + 2541865828329 z. -/
def route1429 : Chain :=
  ⟨⟨14085451968274, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14085451968274 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 1492611 (mod 8388608): B = 14086046510866 (mod 79164837199872), clock 43, endpoint 16751189576 + 94143178827 z. -/
def route1430 : Chain :=
  ⟨⟨14086046510866, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14086046510866 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 1492959 (mod 8388608): B = 14089330650898 (mod 79164837199872), clock 43, endpoint 16755095090 + 94143178827 z. -/
def route1431 : Chain :=
  ⟨⟨14089330650898, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14089330650898 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 1493679 (mod 8388608): B = 14096125423378 (mod 79164837199872), clock 43, endpoint 620858351 + 3486784401 z. -/
def route1432 : Chain :=
  ⟨⟨14096125423378, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14096125423378 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 1493810 (mod 8388608): B = 14097361694482 (mod 79164837199872), clock 43, endpoint 50293936928 + 282429536481 z. -/
def route1433 : Chain :=
  ⟨⟨14097361694482, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14097361694482 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 1494326 (mod 8388608): B = 14102231281426 (mod 79164837199872), clock 43, endpoint 150933929195 + 847288609443 z. -/
def route1434 : Chain :=
  ⟨⟨14102231281426, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14102231281426 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 1494495 (mod 8388608): B = 14103826165522 (mod 79164837199872), clock 43, endpoint 16772333222 + 94143178827 z. -/
def route1435 : Chain :=
  ⟨⟨14103826165522, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14103826165522 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 1494735 (mod 8388608): B = 14106091089682 (mod 79164837199872), clock 43, endpoint 16775026679 + 94143178827 z. -/
def route1436 : Chain :=
  ⟨⟨14106091089682, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14106091089682 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 1495455 (mod 8388608): B = 14112885862162 (mod 79164837199872), clock 43, endpoint 621596558 + 3486784401 z. -/
def route1437 : Chain :=
  ⟨⟨14112885862162, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14112885862162 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 1495744 (mod 8388608): B = 14115613208338 (mod 79164837199872), clock 43, endpoint 16786350425 + 94143178827 z. -/
def route1438 : Chain :=
  ⟨⟨14115613208338, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14115613208338 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 1495794 (mod 8388608): B = 14116085067538 (mod 79164837199872), clock 43, endpoint 453246612167 + 2541865828329 z. -/
def route1439 : Chain :=
  ⟨⟨14116085067538, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14116085067538 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 1495918 (mod 8388608): B = 14117255278354 (mod 79164837199872), clock 43, endpoint 16788303182 + 94143178827 z. -/
def route1440 : Chain :=
  ⟨⟨14117255278354, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14117255278354 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 1495969 (mod 8388608): B = 14117736574738 (mod 79164837199872), clock 43, endpoint 50366626625 + 282429536481 z. -/
def route1441 : Chain :=
  ⟨⟨14117736574738, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14117736574738 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 1496777 (mod 8388608): B = 14125361819410 (mod 79164837199872), clock 43, endpoint 5599314506 + 31381059609 z. -/
def route1442 : Chain :=
  ⟨⟨14125361819410, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14125361819410 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 1496792 (mod 8388608): B = 14125503377170 (mod 79164837199872), clock 43, endpoint 50394335573 + 282429536481 z. -/
def route1443 : Chain :=
  ⟨⟨14125503377170, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14125503377170 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 1497033 (mod 8388608): B = 14127777738514 (mod 79164837199872), clock 43, endpoint 16800816539 + 94143178827 z. -/
def route1444 : Chain :=
  ⟨⟨14127777738514, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14127777738514 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 1497395 (mod 8388608): B = 14131193999122 (mod 79164837199872), clock 43, endpoint 453731737610 + 2541865828329 z. -/
def route1445 : Chain :=
  ⟨⟨14131193999122, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14131193999122 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 1497439 (mod 8388608): B = 14131609235218 (mod 79164837199872), clock 43, endpoint 5601790991 + 31381059609 z. -/
def route1446 : Chain :=
  ⟨⟨14131609235218, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14131609235218 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 1497554 (mod 8388608): B = 14132694511378 (mod 79164837199872), clock 43, endpoint 16806663587 + 94143178827 z. -/
def route1447 : Chain :=
  ⟨⟨14132694511378, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14132694511378 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 1498314 (mod 8388608): B = 14139866771218 (mod 79164837199872), clock 43, endpoint 5605064291 + 31381059609 z. -/
def route1448 : Chain :=
  ⟨⟨14139866771218, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14139866771218 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 1498347 (mod 8388608): B = 14140178198290 (mod 79164837199872), clock 43, endpoint 50446689662 + 282429536481 z. -/
def route1449 : Chain :=
  ⟨⟨14140178198290, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14140178198290 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 1498429 (mod 8388608): B = 14140952047378 (mod 79164837199872), clock 43, endpoint 16816483487 + 94143178827 z. -/
def route1450 : Chain :=
  ⟨⟨14140952047378, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14140952047378 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 1498660 (mod 8388608): B = 14143132036882 (mod 79164837199872), clock 43, endpoint 50457227816 + 282429536481 z. -/
def route1451 : Chain :=
  ⟨⟨14143132036882, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14143132036882 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 1499485 (mod 8388608): B = 14150917713682 (mod 79164837199872), clock 43, endpoint 50485004102 + 282429536481 z. -/
def route1452 : Chain :=
  ⟨⟨14150917713682, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14150917713682 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 1499536 (mod 8388608): B = 14151399010066 (mod 79164837199872), clock 43, endpoint 151460163542 + 847288609443 z. -/
def route1453 : Chain :=
  ⟨⟨14151399010066, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14151399010066 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 1499713 (mod 8388608): B = 14153069391634 (mod 79164837199872), clock 43, endpoint 16830893486 + 94143178827 z. -/
def route1454 : Chain :=
  ⟨⟨14153069391634, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14153069391634 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 1499775 (mod 8388608): B = 14153654497042 (mod 79164837199872), clock 43, endpoint 5610529766 + 31381059609 z. -/
def route1455 : Chain :=
  ⟨⟨14153654497042, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14153654497042 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 1499818 (mod 8388608): B = 14154060295954 (mod 79164837199872), clock 43, endpoint 16832071874 + 94143178827 z. -/
def route1456 : Chain :=
  ⟨⟨14154060295954, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14154060295954 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 1500129 (mod 8388608): B = 14156995260178 (mod 79164837199872), clock 43, endpoint 151520059316 + 847288609443 z. -/
def route1457 : Chain :=
  ⟨⟨14156995260178, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14156995260178 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 1500321 (mod 8388608): B = 14158807199506 (mod 79164837199872), clock 43, endpoint 151539452210 + 847288609443 z. -/
def route1458 : Chain :=
  ⟨⟨14158807199506, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14158807199506 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 1500399 (mod 8388608): B = 14159543299858 (mod 79164837199872), clock 43, endpoint 5612864096 + 31381059609 z. -/
def route1459 : Chain :=
  ⟨⟨14159543299858, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14159543299858 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 1500482 (mod 8388608): B = 14160326586130 (mod 79164837199872), clock 43, endpoint 16839523775 + 94143178827 z. -/
def route1460 : Chain :=
  ⟨⟨14160326586130, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14160326586130 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 1500654 (mod 8388608): B = 14161949781778 (mod 79164837199872), clock 43, endpoint 16841454086 + 94143178827 z. -/
def route1461 : Chain :=
  ⟨⟨14161949781778, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14161949781778 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 1501399 (mod 8388608): B = 14168980483858 (mod 79164837199872), clock 43, endpoint 50549445083 + 282429536481 z. -/
def route1462 : Chain :=
  ⟨⟨14168980483858, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14168980483858 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 1501828 (mod 8388608): B = 14173029035794 (mod 79164837199872), clock 43, endpoint 50563888751 + 282429536481 z. -/
def route1463 : Chain :=
  ⟨⟨14173029035794, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14173029035794 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 1501956 (mod 8388608): B = 14174236995346 (mod 79164837199872), clock 43, endpoint 50568198284 + 282429536481 z. -/
def route1464 : Chain :=
  ⟨⟨14174236995346, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14174236995346 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 1501975 (mod 8388608): B = 14174416301842 (mod 79164837199872), clock 43, endpoint 16856279327 + 94143178827 z. -/
def route1465 : Chain :=
  ⟨⟨14174416301842, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14174416301842 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 1502096 (mod 8388608): B = 14175558201106 (mod 79164837199872), clock 43, endpoint 50572911836 + 282429536481 z. -/
def route1466 : Chain :=
  ⟨⟨14175558201106, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14175558201106 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 1502166 (mod 8388608): B = 14176218803986 (mod 79164837199872), clock 43, endpoint 50575268612 + 282429536481 z. -/
def route1467 : Chain :=
  ⟨⟨14176218803986, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14176218803986 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 1502460 (mod 8388608): B = 14178993336082 (mod 79164837199872), clock 43, endpoint 151755501206 + 847288609443 z. -/
def route1468 : Chain :=
  ⟨⟨14178993336082, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14178993336082 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 1502498 (mod 8388608): B = 14179351949074 (mod 79164837199872), clock 43, endpoint 16862148821 + 94143178827 z. -/
def route1469 : Chain :=
  ⟨⟨14179351949074, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14179351949074 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 1502704 (mod 8388608): B = 14181296008978 (mod 79164837199872), clock 43, endpoint 151780146347 + 847288609443 z. -/
def route1470 : Chain :=
  ⟨⟨14181296008978, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14181296008978 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 1502930 (mod 8388608): B = 14183428812562 (mod 79164837199872), clock 43, endpoint 455408920208 + 2541865828329 z. -/
def route1471 : Chain :=
  ⟨⟨14183428812562, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14183428812562 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 1502942 (mod 8388608): B = 14183542058770 (mod 79164837199872), clock 43, endpoint 50601395153 + 282429536481 z. -/
def route1472 : Chain :=
  ⟨⟨14183542058770, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14183542058770 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 1502985 (mod 8388608): B = 14183947857682 (mod 79164837199872), clock 43, endpoint 16867614296 + 94143178827 z. -/
def route1473 : Chain :=
  ⟨⟨14183947857682, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14183947857682 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 1503327 (mod 8388608): B = 14187175374610 (mod 79164837199872), clock 43, endpoint 5623817492 + 31381059609 z. -/
def route1474 : Chain :=
  ⟨⟨14187175374610, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14187175374610 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 1503426 (mod 8388608): B = 14188109655826 (mod 79164837199872), clock 43, endpoint 5624187842 + 31381059609 z. -/
def route1475 : Chain :=
  ⟨⟨14188109655826, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14188109655826 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 1503577 (mod 8388608): B = 14189534670610 (mod 79164837199872), clock 43, endpoint 16874258159 + 94143178827 z. -/
def route1476 : Chain :=
  ⟨⟨14189534670610, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14189534670610 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 1503994 (mod 8388608): B = 14193469976338 (mod 79164837199872), clock 43, endpoint 16878938042 + 94143178827 z. -/
def route1477 : Chain :=
  ⟨⟨14193469976338, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14193469976338 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 1504082 (mod 8388608): B = 14194300448530 (mod 79164837199872), clock 43, endpoint 50639776931 + 282429536481 z. -/
def route1478 : Chain :=
  ⟨⟨14194300448530, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14194300448530 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 1504400 (mod 8388608): B = 14197301473042 (mod 79164837199872), clock 43, endpoint 5627831492 + 31381059609 z. -/
def route1479 : Chain :=
  ⟨⟨14197301473042, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14197301473042 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 1504531 (mod 8388608): B = 14198537744146 (mod 79164837199872), clock 43, endpoint 4103046410861 + 22876792454961 z. -/
def route1480 : Chain :=
  ⟨⟨14198537744146, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14198537744146 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 1504707 (mod 8388608): B = 14200198688530 (mod 79164837199872), clock 43, endpoint 151982458706 + 847288609443 z. -/
def route1481 : Chain :=
  ⟨⟨14200198688530, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14200198688530 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 1504915 (mod 8388608): B = 14202161622802 (mod 79164837199872), clock 43, endpoint 50667822560 + 282429536481 z. -/
def route1482 : Chain :=
  ⟨⟨14202161622802, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14202161622802 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 1505264 (mod 8388608): B = 14205455200018 (mod 79164837199872), clock 43, endpoint 152038718309 + 847288609443 z. -/
def route1483 : Chain :=
  ⟨⟨14205455200018, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14205455200018 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 1505387 (mod 8388608): B = 14206615973650 (mod 79164837199872), clock 43, endpoint 16894571321 + 94143178827 z. -/
def route1484 : Chain :=
  ⟨⟨14206615973650, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14206615973650 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 1505438 (mod 8388608): B = 14207097270034 (mod 79164837199872), clock 43, endpoint 152056293122 + 847288609443 z. -/
def route1485 : Chain :=
  ⟨⟨14207097270034, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14207097270034 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 1505472 (mod 8388608): B = 14207418134290 (mod 79164837199872), clock 43, endpoint 50686575761 + 282429536481 z. -/
def route1486 : Chain :=
  ⟨⟨14207418134290, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14207418134290 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 1505692 (mod 8388608): B = 14209494314770 (mod 79164837199872), clock 43, endpoint 50693982770 + 282429536481 z. -/
def route1487 : Chain :=
  ⟨⟨14209494314770, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14209494314770 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 1505982 (mod 8388608): B = 14212231098130 (mod 79164837199872), clock 43, endpoint 16901248853 + 94143178827 z. -/
def route1488 : Chain :=
  ⟨⟨14212231098130, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14212231098130 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 1506087 (mod 8388608): B = 14213222002450 (mod 79164837199872), clock 43, endpoint 16902427241 + 94143178827 z. -/
def route1489 : Chain :=
  ⟨⟨14213222002450, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14213222002450 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 1506287 (mod 8388608): B = 14215109439250 (mod 79164837199872), clock 43, endpoint 5634890597 + 31381059609 z. -/
def route1490 : Chain :=
  ⟨⟨14215109439250, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14215109439250 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 1506466 (mod 8388608): B = 14216798695186 (mod 79164837199872), clock 43, endpoint 16906680659 + 94143178827 z. -/
def route1491 : Chain :=
  ⟨⟨14216798695186, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14216798695186 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 1506638 (mod 8388608): B = 14218421890834 (mod 79164837199872), clock 43, endpoint 152177498732 + 847288609443 z. -/
def route1492 : Chain :=
  ⟨⟨14218421890834, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14218421890834 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 1506916 (mod 8388608): B = 14221045427986 (mod 79164837199872), clock 43, endpoint 152205578030 + 847288609443 z. -/
def route1493 : Chain :=
  ⟨⟨14221045427986, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14221045427986 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 1506939 (mod 8388608): B = 14221262483218 (mod 79164837199872), clock 43, endpoint 152207901137 + 847288609443 z. -/
def route1494 : Chain :=
  ⟨⟨14221262483218, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14221262483218 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 1507083 (mod 8388608): B = 14222621437714 (mod 79164837199872), clock 43, endpoint 5637868364 + 31381059609 z. -/
def route1495 : Chain :=
  ⟨⟨14222621437714, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14222621437714 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 1507185 (mod 8388608): B = 14223584030482 (mod 79164837199872), clock 43, endpoint 5638249937 + 31381059609 z. -/
def route1496 : Chain :=
  ⟨⟨14223584030482, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14223584030482 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 1507270 (mod 8388608): B = 14224386191122 (mod 79164837199872), clock 43, endpoint 50747111228 + 282429536481 z. -/
def route1497 : Chain :=
  ⟨⟨14224386191122, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14224386191122 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 1507363 (mod 8388608): B = 14225263849234 (mod 79164837199872), clock 43, endpoint 50750242373 + 282429536481 z. -/
def route1498 : Chain :=
  ⟨⟨14225263849234, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14225263849234 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 1507369 (mod 8388608): B = 14225320472338 (mod 79164837199872), clock 43, endpoint 152251333148 + 847288609443 z. -/
def route1499 : Chain :=
  ⟨⟨14225320472338, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14225320472338 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 1507907 (mod 8388608): B = 14230397677330 (mod 79164837199872), clock 43, endpoint 152305673660 + 847288609443 z. -/
def route1500 : Chain :=
  ⟨⟨14230397677330, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14230397677330 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 1508257 (mod 8388608): B = 14233700691730 (mod 79164837199872), clock 43, endpoint 50780341766 + 282429536481 z. -/
def route1501 : Chain :=
  ⟨⟨14233700691730, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14233700691730 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 1508369 (mod 8388608): B = 14234757656338 (mod 79164837199872), clock 43, endpoint 5642679179 + 31381059609 z. -/
def route1502 : Chain :=
  ⟨⟨14234757656338, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14234757656338 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 1508500 (mod 8388608): B = 14235993927442 (mod 79164837199872), clock 43, endpoint 50788523144 + 282429536481 z. -/
def route1503 : Chain :=
  ⟨⟨14235993927442, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14235993927442 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 1508557 (mod 8388608): B = 14236531846930 (mod 79164837199872), clock 43, endpoint 16930147412 + 94143178827 z. -/
def route1504 : Chain :=
  ⟨⟨14236531846930, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14236531846930 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 1508720 (mod 8388608): B = 14238070107922 (mod 79164837199872), clock 43, endpoint 457163371379 + 2541865828329 z. -/
def route1505 : Chain :=
  ⟨⟨14238070107922, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14238070107922 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 1508856 (mod 8388608): B = 14239353564946 (mod 79164837199872), clock 43, endpoint 5644501004 + 31381059609 z. -/
def route1506 : Chain :=
  ⟨⟨14239353564946, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14239353564946 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 1508961 (mod 8388608): B = 14240344469266 (mod 79164837199872), clock 43, endpoint 5644893800 + 31381059609 z. -/
def route1507 : Chain :=
  ⟨⟨14240344469266, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14240344469266 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 1509320 (mod 8388608): B = 14243732418322 (mod 79164837199872), clock 43, endpoint 16938710363 + 94143178827 z. -/
def route1508 : Chain :=
  ⟨⟨14243732418322, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14243732418322 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 1509425 (mod 8388608): B = 14244723322642 (mod 79164837199872), clock 43, endpoint 16939888751 + 94143178827 z. -/
def route1509 : Chain :=
  ⟨⟨14244723322642, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14244723322642 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 1509546 (mod 8388608): B = 14245865221906 (mod 79164837199872), clock 43, endpoint 50823740108 + 282429536481 z. -/
def route1510 : Chain :=
  ⟨⟨14245865221906, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14245865221906 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 1509840 (mod 8388608): B = 14248639754002 (mod 79164837199872), clock 43, endpoint 1372508241248 + 7625597484987 z. -/
def route1511 : Chain :=
  ⟨⟨14248639754002, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14248639754002 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 1509929 (mod 8388608): B = 14249479663378 (mod 79164837199872), clock 43, endpoint 50836635038 + 282429536481 z. -/
def route1512 : Chain :=
  ⟨⟨14249479663378, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14249479663378 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 1510148 (mod 8388608): B = 14251546406674 (mod 79164837199872), clock 43, endpoint 50844008378 + 282429536481 z. -/
def route1513 : Chain :=
  ⟨⟨14251546406674, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14251546406674 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 1510642 (mod 8388608): B = 14256208375570 (mod 79164837199872), clock 43, endpoint 152581921445 + 847288609443 z. -/
def route1514 : Chain :=
  ⟨⟨14256208375570, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14256208375570 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 1511096 (mod 8388608): B = 14260492857106 (mod 79164837199872), clock 43, endpoint 16958641952 + 94143178827 z. -/
def route1515 : Chain :=
  ⟨⟨14260492857106, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14260492857106 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 1511239 (mod 8388608): B = 14261842374418 (mod 79164837199872), clock 43, endpoint 50880740411 + 282429536481 z. -/
def route1516 : Chain :=
  ⟨⟨14261842374418, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14261842374418 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 1511564 (mod 8388608): B = 14264909459218 (mod 79164837199872), clock 43, endpoint 50891682584 + 282429536481 z. -/
def route1517 : Chain :=
  ⟨⟨14264909459218, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14264909459218 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 1511982 (mod 8388608): B = 14268854202130 (mod 79164837199872), clock 43, endpoint 50905755902 + 282429536481 z. -/
def route1518 : Chain :=
  ⟨⟨14268854202130, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14268854202130 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 1512068 (mod 8388608): B = 14269665799954 (mod 79164837199872), clock 43, endpoint 152725954106 + 847288609443 z. -/
def route1519 : Chain :=
  ⟨⟨14269665799954, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14269665799954 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 1512722 (mod 8388608): B = 14275837718290 (mod 79164837199872), clock 43, endpoint 1886321126 + 10460353203 z. -/
def route1520 : Chain :=
  ⟨⟨14275837718290, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14275837718290 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 1513134 (mod 8388608): B = 14279725838098 (mod 79164837199872), clock 43, endpoint 50944541699 + 282429536481 z. -/
def route1521 : Chain :=
  ⟨⟨14279725838098, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14279725838098 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 1513459 (mod 8388608): B = 14282792922898 (mod 79164837199872), clock 43, endpoint 50955483869 + 282429536481 z. -/
def route1522 : Chain :=
  ⟨⟨14282792922898, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14282792922898 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 1513463 (mod 8388608): B = 14282830671634 (mod 79164837199872), clock 43, endpoint 16985206181 + 94143178827 z. -/
def route1523 : Chain :=
  ⟨⟨14282830671634, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14282830671634 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 1513952 (mod 8388608): B = 14287445454610 (mod 79164837199872), clock 43, endpoint 16990694102 + 94143178827 z. -/
def route1524 : Chain :=
  ⟨⟨14287445454610, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14287445454610 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 1513985 (mod 8388608): B = 14287756881682 (mod 79164837199872), clock 43, endpoint 16991064452 + 94143178827 z. -/
def route1525 : Chain :=
  ⟨⟨14287756881682, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14287756881682 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 1514395 (mod 8388608): B = 14291626127122 (mod 79164837199872), clock 43, endpoint 50986997327 + 282429536481 z. -/
def route1526 : Chain :=
  ⟨⟨14291626127122, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14291626127122 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 1514717 (mod 8388608): B = 14294664900370 (mod 79164837199872), clock 43, endpoint 16999279499 + 94143178827 z. -/
def route1527 : Chain :=
  ⟨⟨14294664900370, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14294664900370 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 1515259 (mod 8388608): B = 14299779854098 (mod 79164837199872), clock 43, endpoint 153048260018 + 847288609443 z. -/
def route1528 : Chain :=
  ⟨⟨14299779854098, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14299779854098 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 1515718 (mod 8388608): B = 14304111521554 (mod 79164837199872), clock 43, endpoint 51031540388 + 282429536481 z. -/
def route1529 : Chain :=
  ⟨⟨14304111521554, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14304111521554 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 1515761 (mod 8388608): B = 14304517320466 (mod 79164837199872), clock 43, endpoint 17010996041 + 94143178827 z. -/
def route1530 : Chain :=
  ⟨⟨14304517320466, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14304517320466 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 1515830 (mod 8388608): B = 14305168486162 (mod 79164837199872), clock 43, endpoint 17011770410 + 94143178827 z. -/
def route1531 : Chain :=
  ⟨⟨14305168486162, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14305168486162 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 1516164 (mod 8388608): B = 14308320505618 (mod 79164837199872), clock 43, endpoint 153139669247 + 847288609443 z. -/
def route1532 : Chain :=
  ⟨⟨14308320505618, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14308320505618 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 1516368 (mod 8388608): B = 14310245691154 (mod 79164837199872), clock 43, endpoint 51053424734 + 282429536481 z. -/
def route1533 : Chain :=
  ⟨⟨14310245691154, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14310245691154 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 1516905 (mod 8388608): B = 14315313458962 (mod 79164837199872), clock 43, endpoint 5674611620 + 31381059609 z. -/
def route1534 : Chain :=
  ⟨⟨14315313458962, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14315313458962 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 1517220 (mod 8388608): B = 14318286171922 (mod 79164837199872), clock 43, endpoint 153246330182 + 847288609443 z. -/
def route1535 : Chain :=
  ⟨⟨14318286171922, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14318286171922 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 1517452 (mod 8388608): B = 14320475598610 (mod 79164837199872), clock 43, endpoint 153269763266 + 847288609443 z. -/
def route1536 : Chain :=
  ⟨⟨14320475598610, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14320475598610 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 1517458 (mod 8388608): B = 14320532221714 (mod 79164837199872), clock 43, endpoint 1892226782 + 10460353203 z. -/
def route1537 : Chain :=
  ⟨⟨14320532221714, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14320532221714 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 1517719 (mod 8388608): B = 14322995326738 (mod 79164837199872), clock 43, endpoint 153296731514 + 847288609443 z. -/
def route1538 : Chain :=
  ⟨⟨14322995326738, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14322995326738 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 1518290 (mod 8388608): B = 14328383958802 (mod 79164837199872), clock 43, endpoint 5679792785 + 31381059609 z. -/
def route1539 : Chain :=
  ⟨⟨14328383958802, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14328383958802 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 1518882 (mod 8388608): B = 14333970771730 (mod 79164837199872), clock 43, endpoint 5682007406 + 31381059609 z. -/
def route1540 : Chain :=
  ⟨⟨14333970771730, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14333970771730 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 1518957 (mod 8388608): B = 14334678560530 (mod 79164837199872), clock 43, endpoint 1894095992 + 10460353203 z. -/
def route1541 : Chain :=
  ⟨⟨14334678560530, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14334678560530 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 1519858 (mod 8388608): B = 14343181463314 (mod 79164837199872), clock 43, endpoint 153512780510 + 847288609443 z. -/
def route1542 : Chain :=
  ⟨⟨14343181463314, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14343181463314 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 1520174 (mod 8388608): B = 14346163613458 (mod 79164837199872), clock 43, endpoint 51181565996 + 282429536481 z. -/
def route1543 : Chain :=
  ⟨⟨14346163613458, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14346163613458 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 1520214 (mod 8388608): B = 14346541100818 (mod 79164837199872), clock 43, endpoint 153548738174 + 847288609443 z. -/
def route1544 : Chain :=
  ⟨⟨14346541100818, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14346541100818 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 1520530 (mod 8388608): B = 14349523250962 (mod 79164837199872), clock 43, endpoint 17064517295 + 94143178827 z. -/
def route1545 : Chain :=
  ⟨⟨14349523250962, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14349523250962 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 1520546 (mod 8388608): B = 14349674245906 (mod 79164837199872), clock 43, endpoint 51194090576 + 282429536481 z. -/
def route1546 : Chain :=
  ⟨⟨14349674245906, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14349674245906 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 1520657 (mod 8388608): B = 14350721773330 (mod 79164837199872), clock 43, endpoint 1896215843 + 10460353203 z. -/
def route1547 : Chain :=
  ⟨⟨14350721773330, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14350721773330 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 1520695 (mod 8388608): B = 14351080386322 (mod 79164837199872), clock 43, endpoint 1896263228 + 10460353203 z. -/
def route1548 : Chain :=
  ⟨⟨14351080386322, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14351080386322 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 1521079 (mod 8388608): B = 14354704264978 (mod 79164837199872), clock 43, endpoint 51212035739 + 282429536481 z. -/
def route1549 : Chain :=
  ⟨⟨14354704264978, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14354704264978 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 1521215 (mod 8388608): B = 14355987722002 (mod 79164837199872), clock 43, endpoint 5690734958 + 31381059609 z. -/
def route1550 : Chain :=
  ⟨⟨14355987722002, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14355987722002 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 1521543 (mod 8388608): B = 14359083118354 (mod 79164837199872), clock 43, endpoint 51227657795 + 282429536481 z. -/
def route1551 : Chain :=
  ⟨⟨14359083118354, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14359083118354 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 1521902 (mod 8388608): B = 14362471067410 (mod 79164837199872), clock 43, endpoint 461157702185 + 2541865828329 z. -/
def route1552 : Chain :=
  ⟨⟨14362471067410, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14362471067410 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 1522076 (mod 8388608): B = 14364113137426 (mod 79164837199872), clock 43, endpoint 461210426624 + 2541865828329 z. -/
def route1553 : Chain :=
  ⟨⟨14364113137426, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14364113137426 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 1522167 (mod 8388608): B = 14364971921170 (mod 79164837199872), clock 43, endpoint 17082888923 + 94143178827 z. -/
def route1554 : Chain :=
  ⟨⟨14364971921170, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14364971921170 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 1522175 (mod 8388608): B = 14365047418642 (mod 79164837199872), clock 43, endpoint 153746808338 + 847288609443 z. -/
def route1555 : Chain :=
  ⟨⟨14365047418642, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14365047418642 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 1522202 (mod 8388608): B = 14365302222610 (mod 79164837199872), clock 43, endpoint 17083281719 + 94143178827 z. -/
def route1556 : Chain :=
  ⟨⟨14365302222610, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14365302222610 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 1522375 (mod 8388608): B = 14366934855442 (mod 79164837199872), clock 43, endpoint 17085223253 + 94143178827 z. -/
def route1557 : Chain :=
  ⟨⟨14366934855442, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14366934855442 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 1522399 (mod 8388608): B = 14367161347858 (mod 79164837199872), clock 43, endpoint 5695164200 + 31381059609 z. -/
def route1558 : Chain :=
  ⟨⟨14367161347858, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14367161347858 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 1522584 (mod 8388608): B = 14368907226898 (mod 79164837199872), clock 43, endpoint 17087568806 + 94143178827 z. -/
def route1559 : Chain :=
  ⟨⟨14368907226898, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14368907226898 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 1522836 (mod 8388608): B = 14371285397266 (mod 79164837199872), clock 43, endpoint 153813572426 + 847288609443 z. -/
def route1560 : Chain :=
  ⟨⟨14371285397266, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14371285397266 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 1523179 (mod 8388608): B = 14374522351378 (mod 79164837199872), clock 43, endpoint 17094246338 + 94143178827 z. -/
def route1561 : Chain :=
  ⟨⟨14374522351378, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14374522351378 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 1523351 (mod 8388608): B = 14376145547026 (mod 79164837199872), clock 43, endpoint 17096176649 + 94143178827 z. -/
def route1562 : Chain :=
  ⟨⟨14376145547026, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14376145547026 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 1523673 (mod 8388608): B = 14379184320274 (mod 79164837199872), clock 43, endpoint 1899976709 + 10460353203 z. -/
def route1563 : Chain :=
  ⟨⟨14379184320274, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14379184320274 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 1524046 (mod 8388608): B = 14382704389906 (mod 79164837199872), clock 43, endpoint 17103976454 + 94143178827 z. -/
def route1564 : Chain :=
  ⟨⟨14382704389906, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14382704389906 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 1524078 (mod 8388608): B = 14383006379794 (mod 79164837199872), clock 43, endpoint 153939020231 + 847288609443 z. -/
def route1565 : Chain :=
  ⟨⟨14383006379794, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14383006379794 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 1524175 (mod 8388608): B = 14383921786642 (mod 79164837199872), clock 43, endpoint 5701808063 + 31381059609 z. -/
def route1566 : Chain :=
  ⟨⟨14383921786642, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14383921786642 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 1524258 (mod 8388608): B = 14384705072914 (mod 79164837199872), clock 43, endpoint 17106355676 + 94143178827 z. -/
def route1567 : Chain :=
  ⟨⟨14384705072914, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14384705072914 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 1524359 (mod 8388608): B = 14385658228498 (mod 79164837199872), clock 43, endpoint 17107489172 + 94143178827 z. -/
def route1568 : Chain :=
  ⟨⟨14385658228498, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14385658228498 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 1524465 (mod 8388608): B = 14386658570002 (mod 79164837199872), clock 43, endpoint 17108678783 + 94143178827 z. -/
def route1569 : Chain :=
  ⟨⟨14386658570002, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14386658570002 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 1524560 (mod 8388608): B = 14387555102482 (mod 79164837199872), clock 43, endpoint 51329234828 + 282429536481 z. -/
def route1570 : Chain :=
  ⟨⟨14387555102482, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14387555102482 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 1524712 (mod 8388608): B = 14388989554450 (mod 79164837199872), clock 43, endpoint 154003057193 + 847288609443 z. -/
def route1571 : Chain :=
  ⟨⟨14388989554450, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14388989554450 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 1524769 (mod 8388608): B = 14389527473938 (mod 79164837199872), clock 43, endpoint 51336271487 + 282429536481 z. -/
def route1572 : Chain :=
  ⟨⟨14389527473938, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14389527473938 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 1524952 (mod 8388608): B = 14391254478610 (mod 79164837199872), clock 43, endpoint 17114144258 + 94143178827 z. -/
def route1573 : Chain :=
  ⟨⟨14391254478610, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14391254478610 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 1525055 (mod 8388608): B = 14392226508562 (mod 79164837199872), clock 43, endpoint 17115300200 + 94143178827 z. -/
def route1574 : Chain :=
  ⟨⟨14392226508562, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14392226508562 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 1525060 (mod 8388608): B = 14392273694482 (mod 79164837199872), clock 43, endpoint 154038206819 + 847288609443 z. -/
def route1575 : Chain :=
  ⟨⟨14392273694482, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14392273694482 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 1525114 (mod 8388608): B = 14392783302418 (mod 79164837199872), clock 43, endpoint 5705320781 + 31381059609 z. -/
def route1576 : Chain :=
  ⟨⟨14392783302418, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14392783302418 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 1525175 (mod 8388608): B = 14393358970642 (mod 79164837199872), clock 43, endpoint 462149467076 + 2541865828329 z. -/
def route1577 : Chain :=
  ⟨⟨14393358970642, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14393358970642 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 1525471 (mod 8388608): B = 14396152377106 (mod 79164837199872), clock 43, endpoint 1386717477680 + 7625597484987 z. -/
def route1578 : Chain :=
  ⟨⟨14396152377106, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14396152377106 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 1525976 (mod 8388608): B = 14400918155026 (mod 79164837199872), clock 43, endpoint 51376909034 + 282429536481 z. -/
def route1579 : Chain :=
  ⟨⟨14400918155026, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14400918155026 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 1526066 (mod 8388608): B = 14401767501586 (mod 79164837199872), clock 43, endpoint 154139817521 + 847288609443 z. -/
def route1580 : Chain :=
  ⟨⟨14401767501586, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14401767501586 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 1526187 (mod 8388608): B = 14402909400850 (mod 79164837199872), clock 43, endpoint 51384013031 + 282429536481 z. -/
def route1581 : Chain :=
  ⟨⟨14402909400850, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14402909400850 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 1526204 (mod 8388608): B = 14403069832978 (mod 79164837199872), clock 43, endpoint 17128195130 + 94143178827 z. -/
def route1582 : Chain :=
  ⟨⟨14403069832978, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14403069832978 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 1526464 (mod 8388608): B = 14405523500818 (mod 79164837199872), clock 43, endpoint 51393339128 + 282429536481 z. -/
def route1583 : Chain :=
  ⟨⟨14405523500818, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14405523500818 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 1526544 (mod 8388608): B = 14406278475538 (mod 79164837199872), clock 43, endpoint 51396032585 + 282429536481 z. -/
def route1584 : Chain :=
  ⟨⟨14406278475538, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14406278475538 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 1527105 (mod 8388608): B = 14411572735762 (mod 79164837199872), clock 43, endpoint 51414920459 + 282429536481 z. -/
def route1585 : Chain :=
  ⟨⟨14411572735762, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14411572735762 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 1527202 (mod 8388608): B = 14412488142610 (mod 79164837199872), clock 43, endpoint 5713131809 + 31381059609 z. -/
def route1586 : Chain :=
  ⟨⟨14412488142610, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14412488142610 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 1527228 (mod 8388608): B = 14412733509394 (mod 79164837199872), clock 43, endpoint 4164943993670 + 22876792454961 z. -/
def route1587 : Chain :=
  ⟨⟨14412733509394, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14412733509394 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 1527310 (mod 8388608): B = 14413507358482 (mod 79164837199872), clock 43, endpoint 51421822445 + 282429536481 z. -/
def route1588 : Chain :=
  ⟨⟨14413507358482, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14413507358482 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 1527318 (mod 8388608): B = 14413582855954 (mod 79164837199872), clock 43, endpoint 17140697264 + 94143178827 z. -/
def route1589 : Chain :=
  ⟨⟨14413582855954, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14413582855954 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 1527485 (mod 8388608): B = 14415158865682 (mod 79164837199872), clock 43, endpoint 51427714385 + 282429536481 z. -/
def route1590 : Chain :=
  ⟨⟨14415158865682, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14415158865682 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 1527517 (mod 8388608): B = 14415460855570 (mod 79164837199872), clock 43, endpoint 5714310197 + 31381059609 z. -/
def route1591 : Chain :=
  ⟨⟨14415460855570, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14415460855570 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 1528399 (mod 8388608): B = 14423784451858 (mod 79164837199872), clock 43, endpoint 17152829048 + 94143178827 z. -/
def route1592 : Chain :=
  ⟨⟨14423784451858, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14423784451858 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 1528765 (mod 8388608): B = 14427238461202 (mod 79164837199872), clock 43, endpoint 51470809715 + 282429536481 z. -/
def route1593 : Chain :=
  ⟨⟨14427238461202, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14427238461202 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 1528873 (mod 8388608): B = 14428257677074 (mod 79164837199872), clock 43, endpoint 5719382876 + 31381059609 z. -/
def route1594 : Chain :=
  ⟨⟨14428257677074, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14428257677074 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 1529374 (mod 8388608): B = 14432985706258 (mod 79164837199872), clock 43, endpoint 154473940979 + 847288609443 z. -/
def route1595 : Chain :=
  ⟨⟨14432985706258, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14432985706258 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 1529423 (mod 8388608): B = 14433448128274 (mod 79164837199872), clock 43, endpoint 51492963404 + 282429536481 z. -/
def route1596 : Chain :=
  ⟨⟨14433448128274, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14433448128274 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 1529853 (mod 8388608): B = 14437506117394 (mod 79164837199872), clock 43, endpoint 5723048972 + 31381059609 z. -/
def route1597 : Chain :=
  ⟨⟨14437506117394, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14437506117394 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 1529875 (mod 8388608): B = 14437713735442 (mod 79164837199872), clock 43, endpoint 51508181441 + 282429536481 z. -/
def route1598 : Chain :=
  ⟨⟨14437713735442, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14437713735442 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 1530057 (mod 8388608): B = 14439431302930 (mod 79164837199872), clock 43, endpoint 5723812118 + 31381059609 z. -/
def route1599 : Chain :=
  ⟨⟨14439431302930, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14439431302930 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 1530127 (mod 8388608): B = 14440091905810 (mod 79164837199872), clock 43, endpoint 5724073982 + 31381059609 z. -/
def route1600 : Chain :=
  ⟨⟨14440091905810, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14440091905810 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 1530432 (mod 8388608): B = 14442970246930 (mod 79164837199872), clock 43, endpoint 51526934642 + 282429536481 z. -/
def route1601 : Chain :=
  ⟨⟨14442970246930, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14442970246930 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 1530573 (mod 8388608): B = 14444300889874 (mod 79164837199872), clock 43, endpoint 51531681863 + 282429536481 z. -/
def route1602 : Chain :=
  ⟨⟨14444300889874, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14444300889874 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 1531066 (mod 8388608): B = 14448953421586 (mod 79164837199872), clock 43, endpoint 5727586700 + 31381059609 z. -/
def route1603 : Chain :=
  ⟨⟨14448953421586, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14448953421586 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 1531580 (mod 8388608): B = 14453804134162 (mod 79164837199872), clock 43, endpoint 51565585763 + 282429536481 z. -/
def route1604 : Chain :=
  ⟨⟨14453804134162, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14453804134162 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 1531581 (mod 8388608): B = 14453813571346 (mod 79164837199872), clock 43, endpoint 51565619432 + 282429536481 z. -/
def route1605 : Chain :=
  ⟨⟨14453813571346, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14453813571346 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 1531741 (mod 8388608): B = 14455323520786 (mod 79164837199872), clock 43, endpoint 17190335450 + 94143178827 z. -/
def route1606 : Chain :=
  ⟨⟨14455323520786, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14455323520786 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 1531843 (mod 8388608): B = 14456286113554 (mod 79164837199872), clock 43, endpoint 17191480169 + 94143178827 z. -/
def route1607 : Chain :=
  ⟨⟨14456286113554, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14456286113554 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 1532068 (mod 8388608): B = 14458409479954 (mod 79164837199872), clock 43, endpoint 51582015857 + 282429536481 z. -/
def route1608 : Chain :=
  ⟨⟨14458409479954, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14458409479954 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 1532114 (mod 8388608): B = 14458843590418 (mod 79164837199872), clock 43, endpoint 51583564595 + 282429536481 z. -/
def route1609 : Chain :=
  ⟨⟨14458843590418, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14458843590418 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 1532145 (mod 8388608): B = 14459136143122 (mod 79164837199872), clock 43, endpoint 5731623146 + 31381059609 z. -/
def route1610 : Chain :=
  ⟨⟨14459136143122, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14459136143122 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 1532212 (mod 8388608): B = 14459768434450 (mod 79164837199872), clock 43, endpoint 154760592242 + 847288609443 z. -/
def route1611 : Chain :=
  ⟨⟨14459768434450, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14459768434450 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 1532215 (mod 8388608): B = 14459796746002 (mod 79164837199872), clock 43, endpoint 5731885010 + 31381059609 z. -/
def route1612 : Chain :=
  ⟨⟨14459796746002, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14459796746002 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 1532416 (mod 8388608): B = 14461693619986 (mod 79164837199872), clock 43, endpoint 51593732399 + 282429536481 z. -/
def route1613 : Chain :=
  ⟨⟨14461693619986, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14461693619986 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 1532508 (mod 8388608): B = 14462561840914 (mod 79164837199872), clock 43, endpoint 17198943293 + 94143178827 z. -/
def route1614 : Chain :=
  ⟨⟨14462561840914, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14462561840914 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 1532804 (mod 8388608): B = 14465355247378 (mod 79164837199872), clock 43, endpoint 154820387009 + 847288609443 z. -/
def route1615 : Chain :=
  ⟨⟨14465355247378, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14465355247378 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 1532947 (mod 8388608): B = 14466704764690 (mod 79164837199872), clock 43, endpoint 154834830677 + 847288609443 z. -/
def route1616 : Chain :=
  ⟨⟨14466704764690, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14466704764690 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 1532985 (mod 8388608): B = 14467063377682 (mod 79164837199872), clock 43, endpoint 5734765514 + 31381059609 z. -/
def route1617 : Chain :=
  ⟨⟨14467063377682, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14467063377682 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 1533202 (mod 8388608): B = 14469111246610 (mod 79164837199872), clock 43, endpoint 17206731875 + 94143178827 z. -/
def route1618 : Chain :=
  ⟨⟨14469111246610, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14469111246610 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 1533616 (mod 8388608): B = 14473018240786 (mod 79164837199872), clock 43, endpoint 1394121625229 + 7625597484987 z. -/
def route1619 : Chain :=
  ⟨⟨14473018240786, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14473018240786 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 1533705 (mod 8388608): B = 14473858150162 (mod 79164837199872), clock 43, endpoint 51637130741 + 282429536481 z. -/
def route1620 : Chain :=
  ⟨⟨14473858150162, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14473858150162 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 1533921 (mod 8388608): B = 14475896581906 (mod 79164837199872), clock 43, endpoint 5738267009 + 31381059609 z. -/
def route1621 : Chain :=
  ⟨⟨14475896581906, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14475896581906 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 1533991 (mod 8388608): B = 14476557184786 (mod 79164837199872), clock 43, endpoint 5738528873 + 31381059609 z. -/
def route1622 : Chain :=
  ⟨⟨14476557184786, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14476557184786 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 1534169 (mod 8388608): B = 14478237003538 (mod 79164837199872), clock 43, endpoint 5739194756 + 31381059609 z. -/
def route1623 : Chain :=
  ⟨⟨14478237003538, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14478237003538 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 1534788 (mod 8388608): B = 14484078620434 (mod 79164837199872), clock 43, endpoint 155020780280 + 847288609443 z. -/
def route1624 : Chain :=
  ⟨⟨14484078620434, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14484078620434 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 1534935 (mod 8388608): B = 14485465886482 (mod 79164837199872), clock 43, endpoint 155035627967 + 847288609443 z. -/
def route1625 : Chain :=
  ⟨⟨14485465886482, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14485465886482 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 1535282 (mod 8388608): B = 14488740589330 (mod 79164837199872), clock 43, endpoint 51690225530 + 282429536481 z. -/
def route1626 : Chain :=
  ⟨⟨14488740589330, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14488740589330 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 1535465 (mod 8388608): B = 14490467594002 (mod 79164837199872), clock 43, endpoint 17232128939 + 94143178827 z. -/
def route1627 : Chain :=
  ⟨⟨14490467594002, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14490467594002 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 1536057 (mod 8388608): B = 14496054406930 (mod 79164837199872), clock 43, endpoint 17238772802 + 94143178827 z. -/
def route1628 : Chain :=
  ⟨⟨14496054406930, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14496054406930 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 1536254 (mod 8388608): B = 14497913532178 (mod 79164837199872), clock 43, endpoint 5746994561 + 31381059609 z. -/
def route1629 : Chain :=
  ⟨⟨14497913532178, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14497913532178 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 1536767 (mod 8388608): B = 14502754807570 (mod 79164837199872), clock 43, endpoint 465662005589 + 2541865828329 z. -/
def route1630 : Chain :=
  ⟨⟨14502754807570, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14502754807570 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 1536856 (mod 8388608): B = 14503594716946 (mod 79164837199872), clock 43, endpoint 17247739772 + 94143178827 z. -/
def route1631 : Chain :=
  ⟨⟨14503594716946, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14503594716946 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 1536985 (mod 8388608): B = 14504812113682 (mod 79164837199872), clock 43, endpoint 1916576390 + 10460353203 z. -/
def route1632 : Chain :=
  ⟨⟨14504812113682, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14504812113682 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 1537263 (mod 8388608): B = 14507435650834 (mod 79164837199872), clock 43, endpoint 5750769143 + 31381059609 z. -/
def route1633 : Chain :=
  ⟨⟨14507435650834, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14507435650834 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 1538126 (mod 8388608): B = 14515579940626 (mod 79164837199872), clock 43, endpoint 51785977961 + 282429536481 z. -/
def route1634 : Chain :=
  ⟨⟨14515579940626, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14515579940626 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 1538423 (mod 8388608): B = 14518382784274 (mod 79164837199872), clock 43, endpoint 17265325808 + 94143178827 z. -/
def route1635 : Chain :=
  ⟨⟨14518382784274, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14518382784274 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 1538648 (mod 8388608): B = 14520506150674 (mod 79164837199872), clock 43, endpoint 51803552774 + 282429536481 z. -/
def route1636 : Chain :=
  ⟨⟨14520506150674, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14520506150674 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 1538752 (mod 8388608): B = 14521487617810 (mod 79164837199872), clock 43, endpoint 51807054269 + 282429536481 z. -/
def route1637 : Chain :=
  ⟨⟨14521487617810, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14521487617810 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 1538875 (mod 8388608): B = 14522648391442 (mod 79164837199872), clock 43, endpoint 17270398487 + 94143178827 z. -/
def route1638 : Chain :=
  ⟨⟨14522648391442, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14522648391442 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 1539017 (mod 8388608): B = 14523988471570 (mod 79164837199872), clock 43, endpoint 17271992117 + 94143178827 z. -/
def route1639 : Chain :=
  ⟨⟨14523988471570, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14523988471570 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 1540126 (mod 8388608): B = 14534454308626 (mod 79164837199872), clock 43, endpoint 155559943226 + 847288609443 z. -/
def route1640 : Chain :=
  ⟨⟨14534454308626, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14534454308626 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 1540212 (mod 8388608): B = 14535265906450 (mod 79164837199872), clock 43, endpoint 155568629627 + 847288609443 z. -/
def route1641 : Chain :=
  ⟨⟨14535265906450, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14535265906450 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 1540464 (mod 8388608): B = 14537644076818 (mod 79164837199872), clock 43, endpoint 466782248414 + 2541865828329 z. -/
def route1642 : Chain :=
  ⟨⟨14537644076818, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14537644076818 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 1540608 (mod 8388608): B = 14539003031314 (mod 79164837199872), clock 43, endpoint 51869542493 + 282429536481 z. -/
def route1643 : Chain :=
  ⟨⟨14539003031314, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14539003031314 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 1540702 (mod 8388608): B = 14539890126610 (mod 79164837199872), clock 43, endpoint 155618121917 + 847288609443 z. -/
def route1644 : Chain :=
  ⟨⟨14539890126610, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14539890126610 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 1540932 (mod 8388608): B = 14542060678930 (mod 79164837199872), clock 43, endpoint 466924058975 + 2541865828329 z. -/
def route1645 : Chain :=
  ⟨⟨14542060678930, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14542060678930 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 1541311 (mod 8388608): B = 14545637371666 (mod 79164837199872), clock 43, endpoint 5765912363 + 31381059609 z. -/
def route1646 : Chain :=
  ⟨⟨14545637371666, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14545637371666 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 1541374 (mod 8388608): B = 14546231914258 (mod 79164837199872), clock 43, endpoint 51895332353 + 282429536481 z. -/
def route1647 : Chain :=
  ⟨⟨14546231914258, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14546231914258 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 1541417 (mod 8388608): B = 14546637713170 (mod 79164837199872), clock 43, endpoint 155690340266 + 847288609443 z. -/
def route1648 : Chain :=
  ⟨⟨14546637713170, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14546637713170 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 1541500 (mod 8388608): B = 14547420999442 (mod 79164837199872), clock 43, endpoint 155698723646 + 847288609443 z. -/
def route1649 : Chain :=
  ⟨⟨14547420999442, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14547420999442 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 1542495 (mod 8388608): B = 14556810997522 (mod 79164837199872), clock 43, endpoint 5770341605 + 31381059609 z. -/
def route1650 : Chain :=
  ⟨⟨14556810997522, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14556810997522 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 1542547 (mod 8388608): B = 14557301731090 (mod 79164837199872), clock 43, endpoint 51934825181 + 282429536481 z. -/
def route1651 : Chain :=
  ⟨⟨14557301731090, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14557301731090 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 1542763 (mod 8388608): B = 14559340162834 (mod 79164837199872), clock 43, endpoint 5771344169 + 31381059609 z. -/
def route1652 : Chain :=
  ⟨⟨14559340162834, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14559340162834 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 1542844 (mod 8388608): B = 14560104574738 (mod 79164837199872), clock 43, endpoint 17314941548 + 94143178827 z. -/
def route1653 : Chain :=
  ⟨⟨14560104574738, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14560104574738 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 1543431 (mod 8388608): B = 14565644201746 (mod 79164837199872), clock 43, endpoint 5773843100 + 31381059609 z. -/
def route1654 : Chain :=
  ⟨⟨14565644201746, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14565644201746 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 1545437 (mod 8388608): B = 14584575192850 (mod 79164837199872), clock 43, endpoint 52032126350 + 282429536481 z. -/
def route1655 : Chain :=
  ⟨⟨14584575192850, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14584575192850 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 1545513 (mod 8388608): B = 14585292418834 (mod 79164837199872), clock 43, endpoint 5781631682 + 31381059609 z. -/
def route1656 : Chain :=
  ⟨⟨14585292418834, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14585292418834 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 1545629 (mod 8388608): B = 14586387132178 (mod 79164837199872), clock 43, endpoint 17346196883 + 94143178827 z. -/
def route1657 : Chain :=
  ⟨⟨14586387132178, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14586387132178 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 1546352 (mod 8388608): B = 14593210216210 (mod 79164837199872), clock 43, endpoint 52062932774 + 282429536481 z. -/
def route1658 : Chain :=
  ⟨⟨14593210216210, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14593210216210 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 1546376 (mod 8388608): B = 14593436708626 (mod 79164837199872), clock 43, endpoint 52063740812 + 282429536481 z. -/
def route1659 : Chain :=
  ⟨⟨14593436708626, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14593436708626 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 1546481 (mod 8388608): B = 14594427612946 (mod 79164837199872), clock 43, endpoint 52067275976 + 282429536481 z. -/
def route1660 : Chain :=
  ⟨⟨14594427612946, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14594427612946 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 1546619 (mod 8388608): B = 14595729944338 (mod 79164837199872), clock 43, endpoint 52071922190 + 282429536481 z. -/
def route1661 : Chain :=
  ⟨⟨14595729944338, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14595729944338 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 1546944 (mod 8388608): B = 14598797029138 (mod 79164837199872), clock 43, endpoint 52082864363 + 282429536481 z. -/
def route1662 : Chain :=
  ⟨⟨14598797029138, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14598797029138 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 1546968 (mod 8388608): B = 14599023521554 (mod 79164837199872), clock 43, endpoint 52083672401 + 282429536481 z. -/
def route1663 : Chain :=
  ⟨⟨14599023521554, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14599023521554 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 1547025 (mod 8388608): B = 14599561441042 (mod 79164837199872), clock 43, endpoint 52085591489 + 282429536481 z. -/
def route1664 : Chain :=
  ⟨⟨14599561441042, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14599561441042 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 1547444 (mod 8388608): B = 14603515621138 (mod 79164837199872), clock 43, endpoint 156299095424 + 847288609443 z. -/
def route1665 : Chain :=
  ⟨⟨14603515621138, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14603515621138 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 1547779 (mod 8388608): B = 14606677077778 (mod 79164837199872), clock 43, endpoint 52110977330 + 282429536481 z. -/
def route1666 : Chain :=
  ⟨⟨14606677077778, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14606677077778 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 1548031 (mod 8388608): B = 14609055248146 (mod 79164837199872), clock 43, endpoint 17373153908 + 94143178827 z. -/
def route1667 : Chain :=
  ⟨⟨14609055248146, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14609055248146 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 1548139 (mod 8388608): B = 14610074464018 (mod 79164837199872), clock 43, endpoint 17374365965 + 94143178827 z. -/
def route1668 : Chain :=
  ⟨⟨14610074464018, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14610074464018 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 1548754 (mod 8388608): B = 14615878332178 (mod 79164837199872), clock 43, endpoint 52143803849 + 282429536481 z. -/
def route1669 : Chain :=
  ⟨⟨14615878332178, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14615878332178 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 1549282 (mod 8388608): B = 14620861165330 (mod 79164837199872), clock 43, endpoint 156484742015 + 847288609443 z. -/
def route1670 : Chain :=
  ⟨⟨14620861165330, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14620861165330 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 1549313 (mod 8388608): B = 14621153718034 (mod 79164837199872), clock 43, endpoint 5795847155 + 31381059609 z. -/
def route1671 : Chain :=
  ⟨⟨14621153718034, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14621153718034 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 1549323 (mod 8388608): B = 14621248089874 (mod 79164837199872), clock 43, endpoint 17387653691 + 94143178827 z. -/
def route1672 : Chain :=
  ⟨⟨14621248089874, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14621248089874 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 1550143 (mod 8388608): B = 14628986580754 (mod 79164837199872), clock 43, endpoint 1932984038 + 10460353203 z. -/
def route1673 : Chain :=
  ⟨⟨14628986580754, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14628986580754 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 1550187 (mod 8388608): B = 14629401816850 (mod 79164837199872), clock 43, endpoint 156576151244 + 847288609443 z. -/
def route1674 : Chain :=
  ⟨⟨14629401816850, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14629401816850 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 1550618 (mod 8388608): B = 14633469243154 (mod 79164837199872), clock 43, endpoint 17402187140 + 94143178827 z. -/
def route1675 : Chain :=
  ⟨⟨14633469243154, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14633469243154 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 1550711 (mod 8388608): B = 14634346901266 (mod 79164837199872), clock 43, endpoint 17403230855 + 94143178827 z. -/
def route1676 : Chain :=
  ⟨⟨14634346901266, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14634346901266 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 1550735 (mod 8388608): B = 14634573393682 (mod 79164837199872), clock 43, endpoint 1933722245 + 10460353203 z. -/
def route1677 : Chain :=
  ⟨⟨14634573393682, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14634573393682 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 1550936 (mod 8388608): B = 14636470267666 (mod 79164837199872), clock 43, endpoint 52217267915 + 282429536481 z. -/
def route1678 : Chain :=
  ⟨⟨14636470267666, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14636470267666 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 1550956 (mod 8388608): B = 14636659011346 (mod 79164837199872), clock 43, endpoint 17405980427 + 94143178827 z. -/
def route1679 : Chain :=
  ⟨⟨14636659011346, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14636659011346 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 1551059 (mod 8388608): B = 14637631041298 (mod 79164837199872), clock 43, endpoint 17407136369 + 94143178827 z. -/
def route1680 : Chain :=
  ⟨⟨14637631041298, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14637631041298 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 1552267 (mod 8388608): B = 14649031159570 (mod 79164837199872), clock 43, endpoint 5806897814 + 31381059609 z. -/
def route1681 : Chain :=
  ⟨⟨14649031159570, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14649031159570 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 1552396 (mod 8388608): B = 14650248556306 (mod 79164837199872), clock 43, endpoint 156799270565 + 847288609443 z. -/
def route1682 : Chain :=
  ⟨⟨14650248556306, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14650248556306 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 1552477 (mod 8388608): B = 14651012968210 (mod 79164837199872), clock 43, endpoint 5807683406 + 31381059609 z. -/
def route1683 : Chain :=
  ⟨⟨14651012968210, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14651012968210 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 1552573 (mod 8388608): B = 14651918937874 (mod 79164837199872), clock 43, endpoint 52272382799 + 282429536481 z. -/
def route1684 : Chain :=
  ⟨⟨14651918937874, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14651918937874 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 1552915 (mod 8388608): B = 14655146454802 (mod 79164837199872), clock 43, endpoint 470555075972 + 2541865828329 z. -/
def route1685 : Chain :=
  ⟨⟨14655146454802, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14655146454802 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 1553136 (mod 8388608): B = 14657232072466 (mod 79164837199872), clock 43, endpoint 5810148668 + 31381059609 z. -/
def route1686 : Chain :=
  ⟨⟨14657232072466, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14657232072466 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 1553175 (mod 8388608): B = 14657600122642 (mod 79164837199872), clock 43, endpoint 52292651069 + 282429536481 z. -/
def route1687 : Chain :=
  ⟨⟨14657600122642, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14657600122642 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 1553295 (mod 8388608): B = 14658732584722 (mod 79164837199872), clock 43, endpoint 17432230421 + 94143178827 z. -/
def route1688 : Chain :=
  ⟨⟨14658732584722, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14658732584722 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 1553485 (mod 8388608): B = 14660525649682 (mod 79164837199872), clock 43, endpoint 1937151416 + 10460353203 z. -/
def route1689 : Chain :=
  ⟨⟨14660525649682, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14660525649682 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 1553651 (mod 8388608): B = 14662092222226 (mod 79164837199872), clock 43, endpoint 52308677144 + 282429536481 z. -/
def route1690 : Chain :=
  ⟨⟨14662092222226, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14662092222226 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 1553668 (mod 8388608): B = 14662252654354 (mod 79164837199872), clock 43, endpoint 156927748511 + 847288609443 z. -/
def route1691 : Chain :=
  ⟨⟨14662252654354, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14662252654354 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 1553686 (mod 8388608): B = 14662422523666 (mod 79164837199872), clock 43, endpoint 52309855532 + 282429536481 z. -/
def route1692 : Chain :=
  ⟨⟨14662422523666, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14662422523666 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 1553906 (mod 8388608): B = 14664498704146 (mod 79164837199872), clock 43, endpoint 52317262541 + 282429536481 z. -/
def route1693 : Chain :=
  ⟨⟨14664498704146, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14664498704146 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 1553938 (mod 8388608): B = 14664800694034 (mod 79164837199872), clock 43, endpoint 5813148881 + 31381059609 z. -/
def route1694 : Chain :=
  ⟨⟨14664800694034, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14664800694034 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 1554174 (mod 8388608): B = 14667027869458 (mod 79164837199872), clock 43, endpoint 52326285626 + 282429536481 z. -/
def route1695 : Chain :=
  ⟨⟨14667027869458, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14667027869458 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 1554285 (mod 8388608): B = 14668075396882 (mod 79164837199872), clock 43, endpoint 5814446978 + 31381059609 z. -/
def route1696 : Chain :=
  ⟨⟨14668075396882, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14668075396882 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 1554451 (mod 8388608): B = 14669641969426 (mod 79164837199872), clock 43, endpoint 471020505509 + 2541865828329 z. -/
def route1697 : Chain :=
  ⟨⟨14669641969426, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14669641969426 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 1554603 (mod 8388608): B = 14671076421394 (mod 79164837199872), clock 43, endpoint 5815636589 + 31381059609 z. -/
def route1698 : Chain :=
  ⟨⟨14671076421394, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14671076421394 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 1554912 (mod 8388608): B = 14673992511250 (mod 79164837199872), clock 43, endpoint 5816792531 + 31381059609 z. -/
def route1699 : Chain :=
  ⟨⟨14673992511250, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14673992511250 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 1555133 (mod 8388608): B = 14676078128914 (mod 79164837199872), clock 43, endpoint 17452857818 + 94143178827 z. -/
def route1700 : Chain :=
  ⟨⟨14676078128914, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14676078128914 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 1555399 (mod 8388608): B = 14678588419858 (mod 79164837199872), clock 43, endpoint 5818614356 + 31381059609 z. -/
def route1701 : Chain :=
  ⟨⟨14678588419858, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14678588419858 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 1555670 (mod 8388608): B = 14681145896722 (mod 79164837199872), clock 43, endpoint 52376653289 + 282429536481 z. -/
def route1702 : Chain :=
  ⟨⟨14681145896722, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14681145896722 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 1555673 (mod 8388608): B = 14681174208274 (mod 79164837199872), clock 43, endpoint 52376754296 + 282429536481 z. -/
def route1703 : Chain :=
  ⟨⟨14681174208274, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14681174208274 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 1556491 (mod 8388608): B = 14688893824786 (mod 79164837199872), clock 43, endpoint 17468098301 + 94143178827 z. -/
def route1704 : Chain :=
  ⟨⟨14688893824786, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14688893824786 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 1556656 (mod 8388608): B = 14690450960146 (mod 79164837199872), clock 43, endpoint 52409850158 + 282429536481 z. -/
def route1705 : Chain :=
  ⟨⟨14690450960146, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14690450960146 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 1556701 (mod 8388608): B = 14690875633426 (mod 79164837199872), clock 43, endpoint 17470455077 + 94143178827 z. -/
def route1706 : Chain :=
  ⟨⟨14690875633426, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14690875633426 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 1557563 (mod 8388608): B = 14699010486034 (mod 79164837199872), clock 43, endpoint 5826709694 + 31381059609 z. -/
def route1707 : Chain :=
  ⟨⟨14699010486034, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14699010486034 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 1558177 (mod 8388608): B = 14704804917010 (mod 79164837199872), clock 43, endpoint 52461059528 + 282429536481 z. -/
def route1708 : Chain :=
  ⟨⟨14704804917010, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14704804917010 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 1558441 (mod 8388608): B = 14707296333586 (mod 79164837199872), clock 43, endpoint 5829994217 + 31381059609 z. -/
def route1709 : Chain :=
  ⟨⟨14707296333586, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14707296333586 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 1558872 (mod 8388608): B = 14711363759890 (mod 79164837199872), clock 43, endpoint 472360130489 + 2541865828329 z. -/
def route1710 : Chain :=
  ⟨⟨14711363759890, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14711363759890 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 1558994 (mod 8388608): B = 14712515096338 (mod 79164837199872), clock 43, endpoint 157465699400 + 847288609443 z. -/
def route1711 : Chain :=
  ⟨⟨14712515096338, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14712515096338 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 1559128 (mod 8388608): B = 14713779678994 (mod 79164837199872), clock 43, endpoint 52493078009 + 282429536481 z. -/
def route1712 : Chain :=
  ⟨⟨14713779678994, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14713779678994 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 1559188 (mod 8388608): B = 14714345910034 (mod 79164837199872), clock 43, endpoint 157485294305 + 847288609443 z. -/
def route1713 : Chain :=
  ⟨⟨14714345910034, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14714345910034 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 1559577 (mod 8388608): B = 14718016974610 (mod 79164837199872), clock 43, endpoint 1944747965 + 10460353203 z. -/
def route1714 : Chain :=
  ⟨⟨14718016974610, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14718016974610 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 1559628 (mod 8388608): B = 14718498270994 (mod 79164837199872), clock 43, endpoint 157529736362 + 847288609443 z. -/
def route1715 : Chain :=
  ⟨⟨14718498270994, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14718498270994 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 1559760 (mod 8388608): B = 14719743979282 (mod 79164837199872), clock 43, endpoint 157543068980 + 847288609443 z. -/
def route1716 : Chain :=
  ⟨⟨14719743979282, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14719743979282 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 1559826 (mod 8388608): B = 14720366833426 (mod 79164837199872), clock 43, endpoint 5835175382 + 31381059609 z. -/
def route1717 : Chain :=
  ⟨⟨14720366833426, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14720366833426 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 1560043 (mod 8388608): B = 14722414702354 (mod 79164837199872), clock 43, endpoint 17507961479 + 94143178827 z. -/
def route1718 : Chain :=
  ⟨⟨14722414702354, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14722414702354 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 1560169 (mod 8388608): B = 14723603787538 (mod 79164837199872), clock 43, endpoint 1945486172 + 10460353203 z. -/
def route1719 : Chain :=
  ⟨⟨14723603787538, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14723603787538 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 1560528 (mod 8388608): B = 14726991736594 (mod 79164837199872), clock 43, endpoint 17513404508 + 94143178827 z. -/
def route1720 : Chain :=
  ⟨⟨14726991736594, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14726991736594 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 1560893 (mod 8388608): B = 14730436308754 (mod 79164837199872), clock 43, endpoint 52552502426 + 282429536481 z. -/
def route1721 : Chain :=
  ⟨⟨14730436308754, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14730436308754 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 1561503 (mod 8388608): B = 14736192990994 (mod 79164837199872), clock 43, endpoint 17524346681 + 94143178827 z. -/
def route1722 : Chain :=
  ⟨⟨14736192990994, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14736192990994 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 1561555 (mod 8388608): B = 14736683724562 (mod 79164837199872), clock 43, endpoint 52574790791 + 282429536481 z. -/
def route1723 : Chain :=
  ⟨⟨14736683724562, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14736683724562 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 1561679 (mod 8388608): B = 14737853935378 (mod 79164837199872), clock 43, endpoint 17526321884 + 94143178827 z. -/
def route1724 : Chain :=
  ⟨⟨14737853935378, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14737853935378 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 1562354 (mod 8388608): B = 14744224034578 (mod 79164837199872), clock 43, endpoint 52601691701 + 282429536481 z. -/
def route1725 : Chain :=
  ⟨⟨14744224034578, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14744224034578 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 1562537 (mod 8388608): B = 14745951039250 (mod 79164837199872), clock 43, endpoint 1948439000 + 10460353203 z. -/
def route1726 : Chain :=
  ⟨⟨14745951039250, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14745951039250 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 1562688 (mod 8388608): B = 14747376054034 (mod 79164837199872), clock 43, endpoint 17537645630 + 94143178827 z. -/
def route1727 : Chain :=
  ⟨⟨14747376054034, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14747376054034 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 1562703 (mod 8388608): B = 14747517611794 (mod 79164837199872), clock 43, endpoint 52613441912 + 282429536481 z. -/
def route1728 : Chain :=
  ⟨⟨14747517611794, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14747517611794 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 1563438 (mod 8388608): B = 14754453942034 (mod 79164837199872), clock 43, endpoint 157914564167 + 847288609443 z. -/
def route1729 : Chain :=
  ⟨⟨14754453942034, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14754453942034 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 1563453 (mod 8388608): B = 14754595499794 (mod 79164837199872), clock 43, endpoint 17546231027 + 94143178827 z. -/
def route1730 : Chain :=
  ⟨⟨14754595499794, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14754595499794 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 1563624 (mod 8388608): B = 14756209258258 (mod 79164837199872), clock 43, endpoint 157933351037 + 847288609443 z. -/
def route1731 : Chain :=
  ⟨⟨14756209258258, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14756209258258 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 1564163 (mod 8388608): B = 14761295900434 (mod 79164837199872), clock 43, endpoint 473963377664 + 2541865828329 z. -/
def route1732 : Chain :=
  ⟨⟨14761295900434, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14761295900434 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 1564164 (mod 8388608): B = 14761305337618 (mod 79164837199872), clock 43, endpoint 52662631187 + 282429536481 z. -/
def route1733 : Chain :=
  ⟨⟨14761305337618, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14761305337618 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 1564359 (mod 8388608): B = 14763145588498 (mod 79164837199872), clock 43, endpoint 17556398831 + 94143178827 z. -/
def route1734 : Chain :=
  ⟨⟨14763145588498, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14763145588498 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 1564580 (mod 8388608): B = 14765231206162 (mod 79164837199872), clock 43, endpoint 158029911503 + 847288609443 z. -/
def route1735 : Chain :=
  ⟨⟨14765231206162, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14765231206162 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 1564847 (mod 8388608): B = 14767750934290 (mod 79164837199872), clock 43, endpoint 1951319504 + 10460353203 z. -/
def route1736 : Chain :=
  ⟨⟨14767750934290, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14767750934290 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 1565298 (mod 8388608): B = 14772007104274 (mod 79164837199872), clock 43, endpoint 158102432867 + 847288609443 z. -/
def route1737 : Chain :=
  ⟨⟨14772007104274, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14772007104274 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 1565486 (mod 8388608): B = 14773781294866 (mod 79164837199872), clock 43, endpoint 474364265213 + 2541865828329 z. -/
def route1738 : Chain :=
  ⟨⟨14773781294866, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14773781294866 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 1565536 (mod 8388608): B = 14774253154066 (mod 79164837199872), clock 43, endpoint 5856536000 + 31381059609 z. -/
def route1739 : Chain :=
  ⟨⟨14774253154066, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14774253154066 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 1565672 (mod 8388608): B = 14775536611090 (mod 79164837199872), clock 43, endpoint 52713402869 + 282429536481 z. -/
def route1740 : Chain :=
  ⟨⟨14775536611090, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14775536611090 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 1566122 (mod 8388608): B = 14779783343890 (mod 79164837199872), clock 43, endpoint 5858728175 + 31381059609 z. -/
def route1741 : Chain :=
  ⟨⟨14779783343890, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14779783343890 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 1566168 (mod 8388608): B = 14780217454354 (mod 79164837199872), clock 43, endpoint 17576700770 + 94143178827 z. -/
def route1742 : Chain :=
  ⟨⟨14780217454354, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14780217454354 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 1566462 (mod 8388608): B = 14782991986450 (mod 79164837199872), clock 43, endpoint 52740000767 + 282429536481 z. -/
def route1743 : Chain :=
  ⟨⟨14782991986450, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14782991986450 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 1566612 (mod 8388608): B = 14784407564050 (mod 79164837199872), clock 43, endpoint 52745051000 + 282429536481 z. -/
def route1744 : Chain :=
  ⟨⟨14784407564050, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14784407564050 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 1566896 (mod 8388608): B = 14787087724306 (mod 79164837199872), clock 43, endpoint 158263838327 + 847288609443 z. -/
def route1745 : Chain :=
  ⟨⟨14787087724306, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14787087724306 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 1567244 (mod 8388608): B = 14790371864338 (mod 79164837199872), clock 43, endpoint 158298987953 + 847288609443 z. -/
def route1746 : Chain :=
  ⟨⟨14790371864338, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14790371864338 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 1567699 (mod 8388608): B = 14794665783058 (mod 79164837199872), clock 43, endpoint 17593882787 + 94143178827 z. -/
def route1747 : Chain :=
  ⟨⟨14794665783058, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14794665783058 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 1567906 (mod 8388608): B = 14796619280146 (mod 79164837199872), clock 43, endpoint 158365853048 + 847288609443 z. -/
def route1748 : Chain :=
  ⟨⟨14796619280146, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14796619280146 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 1568063 (mod 8388608): B = 14798100918034 (mod 79164837199872), clock 43, endpoint 52793903594 + 282429536481 z. -/
def route1749 : Chain :=
  ⟨⟨14798100918034, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14798100918034 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 1568690 (mod 8388608): B = 14804018032402 (mod 79164837199872), clock 43, endpoint 52815013571 + 282429536481 z. -/
def route1750 : Chain :=
  ⟨⟨14804018032402, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14804018032402 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 1568813 (mod 8388608): B = 14805178806034 (mod 79164837199872), clock 43, endpoint 17606384921 + 94143178827 z. -/
def route1751 : Chain :=
  ⟨⟨14805178806034, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14805178806034 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 1568875 (mod 8388608): B = 14805763911442 (mod 79164837199872), clock 43, endpoint 52821242192 + 282429536481 z. -/
def route1752 : Chain :=
  ⟨⟨14805763911442, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14805763911442 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 1569057 (mod 8388608): B = 14807481478930 (mod 79164837199872), clock 43, endpoint 17609123270 + 94143178827 z. -/
def route1753 : Chain :=
  ⟨⟨14807481478930, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14807481478930 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 1569359 (mod 8388608): B = 14810331508498 (mod 79164837199872), clock 43, endpoint 5870837513 + 31381059609 z. -/
def route1754 : Chain :=
  ⟨⟨14810331508498, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14810331508498 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 1569582 (mod 8388608): B = 14812436000530 (mod 79164837199872), clock 43, endpoint 475605410636 + 2541865828329 z. -/
def route1755 : Chain :=
  ⟨⟨14812436000530, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14812436000530 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 1569929 (mod 8388608): B = 14815710703378 (mod 79164837199872), clock 43, endpoint 17618909501 + 94143178827 z. -/
def route1756 : Chain :=
  ⟨⟨14815710703378, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14815710703378 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 1570115 (mod 8388608): B = 14817466019602 (mod 79164837199872), clock 43, endpoint 158588972369 + 847288609443 z. -/
def route1757 : Chain :=
  ⟨⟨14817466019602, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14817466019602 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 1570136 (mod 8388608): B = 14817664200466 (mod 79164837199872), clock 43, endpoint 17621232608 + 94143178827 z. -/
def route1758 : Chain :=
  ⟨⟨14817664200466, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14817664200466 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 1570397 (mod 8388608): B = 14820127305490 (mod 79164837199872), clock 43, endpoint 52872485231 + 282429536481 z. -/
def route1759 : Chain :=
  ⟨⟨14820127305490, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14820127305490 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 1570435 (mod 8388608): B = 14820485918482 (mod 79164837199872), clock 43, endpoint 158621293865 + 847288609443 z. -/
def route1760 : Chain :=
  ⟨⟨14820485918482, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14820485918482 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 1570449 (mod 8388608): B = 14820618039058 (mod 79164837199872), clock 43, endpoint 17624745326 + 94143178827 z. -/
def route1761 : Chain :=
  ⟨⟨14820618039058, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14820618039058 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 1570473 (mod 8388608): B = 14820844531474 (mod 79164837199872), clock 43, endpoint 5875004891 + 31381059609 z. -/
def route1762 : Chain :=
  ⟨⟨14820844531474, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14820844531474 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 1570992 (mod 8388608): B = 14825742429970 (mod 79164837199872), clock 43, endpoint 158677553468 + 847288609443 z. -/
def route1763 : Chain :=
  ⟨⟨14825742429970, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14825742429970 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 1571039 (mod 8388608): B = 14826185977618 (mod 79164837199872), clock 43, endpoint 158682300689 + 847288609443 z. -/
def route1764 : Chain :=
  ⟨⟨14826185977618, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14826185977618 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 1571041 (mod 8388608): B = 14826204851986 (mod 79164837199872), clock 43, endpoint 17631389189 + 94143178827 z. -/
def route1765 : Chain :=
  ⟨⟨14826204851986, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14826204851986 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 1571440 (mod 8388608): B = 14829970288402 (mod 79164837199872), clock 43, endpoint 52907601188 + 282429536481 z. -/
def route1766 : Chain :=
  ⟨⟨14829970288402, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14829970288402 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 1571452 (mod 8388608): B = 14830083534610 (mod 79164837199872), clock 43, endpoint 158724015617 + 847288609443 z. -/
def route1767 : Chain :=
  ⟨⟨14830083534610, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14830083534610 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 1572287 (mod 8388608): B = 14837963583250 (mod 79164837199872), clock 43, endpoint 5881790909 + 31381059609 z. -/
def route1768 : Chain :=
  ⟨⟨14837963583250, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14837963583250 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 1573166 (mod 8388608): B = 14846258867986 (mod 79164837199872), clock 43, endpoint 17655237515 + 94143178827 z. -/
def route1769 : Chain :=
  ⟨⟨14846258867986, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14846258867986 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 1573598 (mod 8388608): B = 14850335731474 (mod 79164837199872), clock 43, endpoint 52980257216 + 282429536481 z. -/
def route1770 : Chain :=
  ⟨⟨14850335731474, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14850335731474 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 1573599 (mod 8388608): B = 14850345168658 (mod 79164837199872), clock 43, endpoint 52980290885 + 282429536481 z. -/
def route1771 : Chain :=
  ⟨⟨14850345168658, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14850345168658 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 1573710 (mod 8388608): B = 14851392696082 (mod 79164837199872), clock 43, endpoint 5887114229 + 31381059609 z. -/
def route1772 : Chain :=
  ⟨⟨14851392696082, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14851392696082 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 1573885 (mod 8388608): B = 14853044203282 (mod 79164837199872), clock 43, endpoint 5887768889 + 31381059609 z. -/
def route1773 : Chain :=
  ⟨⟨14853044203282, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14853044203282 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 1574678 (mod 8388608): B = 14860527890194 (mod 79164837199872), clock 43, endpoint 53016618899 + 282429536481 z. -/
def route1774 : Chain :=
  ⟨⟨14860527890194, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14860527890194 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 1574723 (mod 8388608): B = 14860952563474 (mod 79164837199872), clock 43, endpoint 53018133968 + 282429536481 z. -/
def route1775 : Chain :=
  ⟨⟨14860952563474, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14860952563474 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 1574729 (mod 8388608): B = 14861009186578 (mod 79164837199872), clock 43, endpoint 159055007933 + 847288609443 z. -/
def route1776 : Chain :=
  ⟨⟨14861009186578, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14861009186578 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 1575485 (mod 8388608): B = 14868143697682 (mod 79164837199872), clock 43, endpoint 1964584784 + 10460353203 z. -/
def route1777 : Chain :=
  ⟨⟨14868143697682, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14868143697682 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 1575901 (mod 8388608): B = 14872069566226 (mod 79164837199872), clock 43, endpoint 159173385410 + 847288609443 z. -/
def route1778 : Chain :=
  ⟨⟨14872069566226, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14872069566226 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 1576046 (mod 8388608): B = 14873437957906 (mod 79164837199872), clock 43, endpoint 53062677029 + 282429536481 z. -/
def route1779 : Chain :=
  ⟨⟨14873437957906, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14873437957906 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 1576400 (mod 8388608): B = 14876778721042 (mod 79164837199872), clock 43, endpoint 159223786742 + 847288609443 z. -/
def route1780 : Chain :=
  ⟨⟨14876778721042, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14876778721042 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 1576418 (mod 8388608): B = 14876948590354 (mod 79164837199872), clock 43, endpoint 53075201609 + 282429536481 z. -/
def route1781 : Chain :=
  ⟨⟨14876948590354, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14876948590354 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 1576470 (mod 8388608): B = 14877439323922 (mod 79164837199872), clock 43, endpoint 159230857070 + 847288609443 z. -/
def route1782 : Chain :=
  ⟨⟨14877439323922, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14877439323922 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 1577076 (mod 8388608): B = 14883158257426 (mod 79164837199872), clock 43, endpoint 159292065899 + 847288609443 z. -/
def route1783 : Chain :=
  ⟨⟨14883158257426, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14883158257426 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 1577277 (mod 8388608): B = 14885055131410 (mod 79164837199872), clock 43, endpoint 53104122614 + 282429536481 z. -/
def route1784 : Chain :=
  ⟨⟨14885055131410, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14885055131410 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 1577427 (mod 8388608): B = 14886470709010 (mod 79164837199872), clock 43, endpoint 53109172847 + 282429536481 z. -/
def route1785 : Chain :=
  ⟨⟨14886470709010, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14886470709010 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 1577678 (mod 8388608): B = 14888839442194 (mod 79164837199872), clock 43, endpoint 655773131 + 3486784401 z. -/
def route1786 : Chain :=
  ⟨⟨14888839442194, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14888839442194 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 1578045 (mod 8388608): B = 14892302888722 (mod 79164837199872), clock 43, endpoint 17709993272 + 94143178827 z. -/
def route1787 : Chain :=
  ⟨⟨14892302888722, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14892302888722 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 1578109 (mod 8388608): B = 14892906868498 (mod 79164837199872), clock 43, endpoint 17710711526 + 94143178827 z. -/
def route1788 : Chain :=
  ⟨⟨14892906868498, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14892906868498 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 1578201 (mod 8388608): B = 14893775089426 (mod 79164837199872), clock 43, endpoint 5903914673 + 31381059609 z. -/
def route1789 : Chain :=
  ⟨⟨14893775089426, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14893775089426 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 1578217 (mod 8388608): B = 14893926084370 (mod 79164837199872), clock 43, endpoint 17711923583 + 94143178827 z. -/
def route1790 : Chain :=
  ⟨⟨14893926084370, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14893926084370 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 1578772 (mod 8388608): B = 14899163721490 (mod 79164837199872), clock 43, endpoint 478390109474 + 2541865828329 z. -/
def route1791 : Chain :=
  ⟨⟨14899163721490, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14899163721490 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 1579086 (mod 8388608): B = 14902126997266 (mod 79164837199872), clock 43, endpoint 17721676145 + 94143178827 z. -/
def route1792 : Chain :=
  ⟨⟨14902126997266, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14902126997266 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 1579113 (mod 8388608): B = 14902381801234 (mod 79164837199872), clock 43, endpoint 1969108796 + 10460353203 z. -/
def route1793 : Chain :=
  ⟨⟨14902381801234, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14902381801234 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 1579431 (mod 8388608): B = 14905382825746 (mod 79164837199872), clock 43, endpoint 17725547990 + 94143178827 z. -/
def route1794 : Chain :=
  ⟨⟨14905382825746, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14905382825746 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 1579811 (mod 8388608): B = 14908968955666 (mod 79164837199872), clock 43, endpoint 159568313681 + 847288609443 z. -/
def route1795 : Chain :=
  ⟨⟨14908968955666, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14908968955666 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 1579977 (mod 8388608): B = 14910535528210 (mod 79164837199872), clock 43, endpoint 5910558536 + 31381059609 z. -/
def route1796 : Chain :=
  ⟨⟨14910535528210, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14910535528210 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 1580011 (mod 8388608): B = 14910856392466 (mod 79164837199872), clock 43, endpoint 1970228576 + 10460353203 z. -/
def route1797 : Chain :=
  ⟨⟨14910856392466, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14910856392466 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 1580509 (mod 8388608): B = 14915556110098 (mod 79164837199872), clock 43, endpoint 159638814947 + 847288609443 z. -/
def route1798 : Chain :=
  ⟨⟨14915556110098, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14915556110098 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 1580577 (mod 8388608): B = 14916197838610 (mod 79164837199872), clock 43, endpoint 159645683261 + 847288609443 z. -/
def route1799 : Chain :=
  ⟨⟨14916197838610, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14916197838610 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 1580839 (mod 8388608): B = 14918670380818 (mod 79164837199872), clock 43, endpoint 53224048829 + 282429536481 z. -/
def route1800 : Chain :=
  ⟨⟨14918670380818, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14918670380818 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 1581032 (mod 8388608): B = 14920491757330 (mod 79164837199872), clock 43, endpoint 17743515599 + 94143178827 z. -/
def route1801 : Chain :=
  ⟨⟨14920491757330, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14920491757330 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 1581067 (mod 8388608): B = 14920822058770 (mod 79164837199872), clock 43, endpoint 17743908395 + 94143178827 z. -/
def route1802 : Chain :=
  ⟨⟨14920822058770, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14920822058770 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 1581180 (mod 8388608): B = 14921888460562 (mod 79164837199872), clock 43, endpoint 159706589078 + 847288609443 z. -/
def route1803 : Chain :=
  ⟨⟨14921888460562, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14921888460562 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 1581529 (mod 8388608): B = 14925182037778 (mod 79164837199872), clock 43, endpoint 5916364436 + 31381059609 z. -/
def route1804 : Chain :=
  ⟨⟨14925182037778, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14925182037778 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 1581534 (mod 8388608): B = 14925229223698 (mod 79164837199872), clock 43, endpoint 479227034198 + 2541865828329 z. -/
def route1805 : Chain :=
  ⟨⟨14925229223698, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14925229223698 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 1581744 (mod 8388608): B = 14927211032338 (mod 79164837199872), clock 43, endpoint 53254518572 + 282429536481 z. -/
def route1806 : Chain :=
  ⟨⟨14927211032338, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14927211032338 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 1581803 (mod 8388608): B = 14927767826194 (mod 79164837199872), clock 43, endpoint 159769514990 + 847288609443 z. -/
def route1807 : Chain :=
  ⟨⟨14927767826194, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14927767826194 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 1581937 (mod 8388608): B = 14929032408850 (mod 79164837199872), clock 43, endpoint 17753672180 + 94143178827 z. -/
def route1808 : Chain :=
  ⟨⟨14929032408850, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14929032408850 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 1582094 (mod 8388608): B = 14930514046738 (mod 79164837199872), clock 43, endpoint 53266302452 + 282429536481 z. -/
def route1809 : Chain :=
  ⟨⟨14930514046738, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14930514046738 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 1582183 (mod 8388608): B = 14931353956114 (mod 79164837199872), clock 43, endpoint 17756432975 + 94143178827 z. -/
def route1810 : Chain :=
  ⟨⟨14931353956114, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14931353956114 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 1582348 (mod 8388608): B = 14932911091474 (mod 79164837199872), clock 43, endpoint 159824562536 + 847288609443 z. -/
def route1811 : Chain :=
  ⟨⟨14932911091474, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14932911091474 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 1582552 (mod 8388608): B = 14934836277010 (mod 79164837199872), clock 43, endpoint 5920191389 + 31381059609 z. -/
def route1812 : Chain :=
  ⟨⟨14934836277010, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14934836277010 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 1582635 (mod 8388608): B = 14935619563282 (mod 79164837199872), clock 43, endpoint 17761505654 + 94143178827 z. -/
def route1813 : Chain :=
  ⟨⟨14935619563282, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14935619563282 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 1582921 (mod 8388608): B = 14938318597906 (mod 79164837199872), clock 43, endpoint 159882438215 + 847288609443 z. -/
def route1814 : Chain :=
  ⟨⟨14938318597906, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14938318597906 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 1583211 (mod 8388608): B = 14941055381266 (mod 79164837199872), clock 43, endpoint 159911729570 + 847288609443 z. -/
def route1815 : Chain :=
  ⟨⟨14941055381266, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14941055381266 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 1583227 (mod 8388608): B = 14941206376210 (mod 79164837199872), clock 43, endpoint 17768149517 + 94143178827 z. -/
def route1816 : Chain :=
  ⟨⟨14941206376210, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14941206376210 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 1583556 (mod 8388608): B = 14944311209746 (mod 79164837199872), clock 43, endpoint 159946576181 + 847288609443 z. -/
def route1817 : Chain :=
  ⟨⟨14944311209746, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14944311209746 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 1583571 (mod 8388608): B = 14944452767506 (mod 79164837199872), clock 43, endpoint 159948091253 + 847288609443 z. -/
def route1818 : Chain :=
  ⟨⟨14944452767506, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14944452767506 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 1583773 (mod 8388608): B = 14946359078674 (mod 79164837199872), clock 43, endpoint 1974919682 + 10460353203 z. -/
def route1819 : Chain :=
  ⟨⟨14946359078674, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14946359078674 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 1584304 (mod 8388608): B = 14951370223378 (mod 79164837199872), clock 43, endpoint 17780236409 + 94143178827 z. -/
def route1820 : Chain :=
  ⟨⟨14951370223378, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14951370223378 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 1584327 (mod 8388608): B = 14951587278610 (mod 79164837199872), clock 43, endpoint 1975610504 + 10460353203 z. -/
def route1821 : Chain :=
  ⟨⟨14951587278610, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14951587278610 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 1584599 (mod 8388608): B = 14954154192658 (mod 79164837199872), clock 43, endpoint 53350641353 + 282429536481 z. -/
def route1822 : Chain :=
  ⟨⟨14954154192658, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14954154192658 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 1584750 (mod 8388608): B = 14955579207442 (mod 79164837199872), clock 43, endpoint 160067175761 + 847288609443 z. -/
def route1823 : Chain :=
  ⟨⟨14955579207442, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14955579207442 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 1585271 (mod 8388608): B = 14960495980306 (mod 79164837199872), clock 43, endpoint 53373266399 + 282429536481 z. -/
def route1824 : Chain :=
  ⟨⟨14960495980306, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14960495980306 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 1585273 (mod 8388608): B = 14960514854674 (mod 79164837199872), clock 43, endpoint 5930370416 + 31381059609 z. -/
def route1825 : Chain :=
  ⟨⟨14960514854674, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14960514854674 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 1585302 (mod 8388608): B = 14960788533010 (mod 79164837199872), clock 43, endpoint 5930478902 + 31381059609 z. -/
def route1826 : Chain :=
  ⟨⟨14960788533010, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14960788533010 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 1585488 (mod 8388608): B = 14962543849234 (mod 79164837199872), clock 43, endpoint 17793524135 + 94143178827 z. -/
def route1827 : Chain :=
  ⟨⟨14962543849234, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14962543849234 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 1585555 (mod 8388608): B = 14963176140562 (mod 79164837199872), clock 43, endpoint 160148484524 + 847288609443 z. -/
def route1828 : Chain :=
  ⟨⟨14963176140562, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14963176140562 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 1585619 (mod 8388608): B = 14963780120338 (mod 79164837199872), clock 43, endpoint 53384982941 + 282429536481 z. -/
def route1829 : Chain :=
  ⟨⟨14963780120338, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14963780120338 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 1585662 (mod 8388608): B = 14964185919250 (mod 79164837199872), clock 43, endpoint 17795476892 + 94143178827 z. -/
def route1830 : Chain :=
  ⟨⟨14964185919250, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14964185919250 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 1585782 (mod 8388608): B = 14965318381330 (mod 79164837199872), clock 43, endpoint 53390470862 + 282429536481 z. -/
def route1831 : Chain :=
  ⟨⟨14965318381330, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14965318381330 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 1585872 (mod 8388608): B = 14966167727890 (mod 79164837199872), clock 43, endpoint 17797833668 + 94143178827 z. -/
def route1832 : Chain :=
  ⟨⟨14966167727890, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14966167727890 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 1586497 (mod 8388608): B = 14972065967890 (mod 79164837199872), clock 43, endpoint 17804847881 + 94143178827 z. -/
def route1833 : Chain :=
  ⟨⟨14972065967890, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14972065967890 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 1586567 (mod 8388608): B = 14972726570770 (mod 79164837199872), clock 43, endpoint 17805633473 + 94143178827 z. -/
def route1834 : Chain :=
  ⟨⟨14972726570770, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14972726570770 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 1586602 (mod 8388608): B = 14973056872210 (mod 79164837199872), clock 43, endpoint 17806026269 + 94143178827 z. -/
def route1835 : Chain :=
  ⟨⟨14973056872210, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14973056872210 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 1586931 (mod 8388608): B = 14976161705746 (mod 79164837199872), clock 43, endpoint 53429155652 + 282429536481 z. -/
def route1836 : Chain :=
  ⟨⟨14976161705746, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14976161705746 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 1587305 (mod 8388608): B = 14979691212562 (mod 79164837199872), clock 43, endpoint 1979323985 + 10460353203 z. -/
def route1837 : Chain :=
  ⟨⟨14979691212562, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14979691212562 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 1587611 (mod 8388608): B = 14982578990866 (mod 79164837199872), clock 43, endpoint 17817350015 + 94143178827 z. -/
def route1838 : Chain :=
  ⟨⟨14982578990866, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14982578990866 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 1587680 (mod 8388608): B = 14983230156562 (mod 79164837199872), clock 43, endpoint 160363119458 + 847288609443 z. -/
def route1839 : Chain :=
  ⟨⟨14983230156562, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14983230156562 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 1587928 (mod 8388608): B = 14985570578194 (mod 79164837199872), clock 43, endpoint 17820907625 + 94143178827 z. -/
def route1840 : Chain :=
  ⟨⟨14985570578194, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14985570578194 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 1587940 (mod 8388608): B = 14985683824402 (mod 79164837199872), clock 43, endpoint 53463126890 + 282429536481 z. -/
def route1841 : Chain :=
  ⟨⟨14985683824402, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14985683824402 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 1588135 (mod 8388608): B = 14987524075282 (mod 79164837199872), clock 43, endpoint 17823230732 + 94143178827 z. -/
def route1842 : Chain :=
  ⟨⟨14987524075282, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14987524075282 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 1588795 (mod 8388608): B = 14993752616722 (mod 79164837199872), clock 43, endpoint 17830637741 + 94143178827 z. -/
def route1843 : Chain :=
  ⟨⟨14993752616722, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14993752616722 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 1588862 (mod 8388608): B = 14994384908050 (mod 79164837199872), clock 43, endpoint 160482506978 + 847288609443 z. -/
def route1844 : Chain :=
  ⟨⟨14994384908050, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14994384908050 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 1588865 (mod 8388608): B = 14994413219602 (mod 79164837199872), clock 43, endpoint 17831423333 + 94143178827 z. -/
def route1845 : Chain :=
  ⟨⟨14994413219602, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14994413219602 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 1588897 (mod 8388608): B = 14994715209490 (mod 79164837199872), clock 43, endpoint 160486042142 + 847288609443 z. -/
def route1846 : Chain :=
  ⟨⟨14994715209490, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14994715209490 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 1589417 (mod 8388608): B = 14999622545170 (mod 79164837199872), clock 43, endpoint 5945872763 + 31381059609 z. -/
def route1847 : Chain :=
  ⟨⟨14999622545170, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14999622545170 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 1589616 (mod 8388608): B = 15001500544786 (mod 79164837199872), clock 43, endpoint 160558664501 + 847288609443 z. -/
def route1848 : Chain :=
  ⟨⟨15001500544786, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15001500544786 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 1589723 (mod 8388608): B = 15002510323474 (mod 79164837199872), clock 43, endpoint 5947017482 + 31381059609 z. -/
def route1849 : Chain :=
  ⟨⟨15002510323474, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15002510323474 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 1590830 (mod 8388608): B = 15012957286162 (mod 79164837199872), clock 43, endpoint 53560428059 + 282429536481 z. -/
def route1850 : Chain :=
  ⟨⟨15012957286162, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15012957286162 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 1590887 (mod 8388608): B = 15013495205650 (mod 79164837199872), clock 43, endpoint 5951371907 + 31381059609 z. -/
def route1851 : Chain :=
  ⟨⟨15013495205650, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15013495205650 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 1591082 (mod 8388608): B = 15015335456530 (mod 79164837199872), clock 43, endpoint 5952101384 + 31381059609 z. -/
def route1852 : Chain :=
  ⟨⟨15015335456530, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15015335456530 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 1591283 (mod 8388608): B = 15017232330514 (mod 79164837199872), clock 43, endpoint 53575679765 + 282429536481 z. -/
def route1853 : Chain :=
  ⟨⟨15017232330514, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15017232330514 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 1591369 (mod 8388608): B = 15018043928338 (mod 79164837199872), clock 43, endpoint 160735725695 + 847288609443 z. -/
def route1854 : Chain :=
  ⟨⟨15018043928338, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15018043928338 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 1591394 (mod 8388608): B = 15018279857938 (mod 79164837199872), clock 43, endpoint 5953268549 + 31381059609 z. -/
def route1855 : Chain :=
  ⟨⟨15018279857938, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15018279857938 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 1591433 (mod 8388608): B = 15018647908114 (mod 79164837199872), clock 43, endpoint 53580729998 + 282429536481 z. -/
def route1856 : Chain :=
  ⟨⟨15018647908114, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15018647908114 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 1591664 (mod 8388608): B = 15020827897618 (mod 79164837199872), clock 43, endpoint 482296566215 + 2541865828329 z. -/
def route1857 : Chain :=
  ⟨⟨15020827897618, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15020827897618 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 1591919 (mod 8388608): B = 15023234379538 (mod 79164837199872), clock 43, endpoint 53597092763 + 282429536481 z. -/
def route1858 : Chain :=
  ⟨⟨15023234379538, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15023234379538 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 1592173 (mod 8388608): B = 15025631424274 (mod 79164837199872), clock 43, endpoint 17868548162 + 94143178827 z. -/
def route1859 : Chain :=
  ⟨⟨15025631424274, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15025631424274 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 1592279 (mod 8388608): B = 15026631765778 (mod 79164837199872), clock 43, endpoint 482482919837 + 2541865828329 z. -/
def route1860 : Chain :=
  ⟨⟨15026631765778, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15026631765778 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 1592543 (mod 8388608): B = 15029123182354 (mod 79164837199872), clock 43, endpoint 5957566859 + 31381059609 z. -/
def route1861 : Chain :=
  ⟨⟨15029123182354, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15029123182354 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 1592682 (mod 8388608): B = 15030434950930 (mod 79164837199872), clock 43, endpoint 1986028949 + 10460353203 z. -/
def route1862 : Chain :=
  ⟨⟨15030434950930, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15030434950930 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 1592918 (mod 8388608): B = 15032662126354 (mod 79164837199872), clock 43, endpoint 53630727311 + 282429536481 z. -/
def route1863 : Chain :=
  ⟨⟨15032662126354, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15032662126354 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 1593266 (mod 8388608): B = 15035946266386 (mod 79164837199872), clock 43, endpoint 482781994679 + 2541865828329 z. -/
def route1864 : Chain :=
  ⟨⟨15035946266386, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15035946266386 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 1593274 (mod 8388608): B = 15036021763858 (mod 79164837199872), clock 43, endpoint 1986767156 + 10460353203 z. -/
def route1865 : Chain :=
  ⟨⟨15036021763858, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15036021763858 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 1593533 (mod 8388608): B = 15038465994514 (mod 79164837199872), clock 43, endpoint 17883811091 + 94143178827 z. -/
def route1866 : Chain :=
  ⟨⟨15038465994514, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15038465994514 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 1594227 (mod 8388608): B = 15045015400210 (mod 79164837199872), clock 43, endpoint 17891599673 + 94143178827 z. -/
def route1867 : Chain :=
  ⟨⟨15045015400210, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15045015400210 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 1594354 (mod 8388608): B = 15046213922578 (mod 79164837199872), clock 43, endpoint 5964341654 + 31381059609 z. -/
def route1868 : Chain :=
  ⟨⟨15046213922578, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15046213922578 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 1594887 (mod 8388608): B = 15051243941650 (mod 79164837199872), clock 43, endpoint 17899006682 + 94143178827 z. -/
def route1869 : Chain :=
  ⟨⟨15051243941650, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15051243941650 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 1595588 (mod 8388608): B = 15057859407634 (mod 79164837199872), clock 43, endpoint 161161864409 + 847288609443 z. -/
def route1870 : Chain :=
  ⟨⟨15057859407634, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15057859407634 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 1595784 (mod 8388608): B = 15059709095698 (mod 79164837199872), clock 43, endpoint 53727220442 + 282429536481 z. -/
def route1871 : Chain :=
  ⟨⟨15059709095698, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15059709095698 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 1595815 (mod 8388608): B = 15060001648402 (mod 79164837199872), clock 43, endpoint 5969807129 + 31381059609 z. -/
def route1872 : Chain :=
  ⟨⟨15060001648402, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15060001648402 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 1595931 (mod 8388608): B = 15061096361746 (mod 79164837199872), clock 43, endpoint 17910723224 + 94143178827 z. -/
def route1873 : Chain :=
  ⟨⟨15061096361746, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15061096361746 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 1596001 (mod 8388608): B = 15061756964626 (mod 79164837199872), clock 43, endpoint 17911508816 + 94143178827 z. -/
def route1874 : Chain :=
  ⟨⟨15061756964626, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15061756964626 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 1596132 (mod 8388608): B = 15062993235730 (mod 79164837199872), clock 43, endpoint 53738936984 + 282429536481 z. -/
def route1875 : Chain :=
  ⟨⟨15062993235730, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15062993235730 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 1596350 (mod 8388608): B = 15065050541842 (mod 79164837199872), clock 43, endpoint 17915425553 + 94143178827 z. -/
def route1876 : Chain :=
  ⟨⟨15065050541842, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15065050541842 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 1596404 (mod 8388608): B = 15065560149778 (mod 79164837199872), clock 43, endpoint 161244284222 + 847288609443 z. -/
def route1877 : Chain :=
  ⟨⟨15065560149778, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15065560149778 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 1596721 (mod 8388608): B = 15068551737106 (mod 79164837199872), clock 43, endpoint 1991065466 + 10460353203 z. -/
def route1878 : Chain :=
  ⟨⟨15068551737106, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15068551737106 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 1597072 (mod 8388608): B = 15071864188690 (mod 79164837199872), clock 43, endpoint 53770585115 + 282429536481 z. -/
def route1879 : Chain :=
  ⟨⟨15071864188690, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15071864188690 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 1597223 (mod 8388608): B = 15073289203474 (mod 79164837199872), clock 43, endpoint 53775669017 + 282429536481 z. -/
def route1880 : Chain :=
  ⟨⟨15073289203474, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15073289203474 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 1597270 (mod 8388608): B = 15073732751122 (mod 79164837199872), clock 43, endpoint 53777251424 + 282429536481 z. -/
def route1881 : Chain :=
  ⟨⟨15073732751122, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15073732751122 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 1597496 (mod 8388608): B = 15075865554706 (mod 79164837199872), clock 43, endpoint 161354581328 + 847288609443 z. -/
def route1882 : Chain :=
  ⟨⟨15075865554706, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15075865554706 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 1597661 (mod 8388608): B = 15077422690066 (mod 79164837199872), clock 43, endpoint 5976712856 + 31381059609 z. -/
def route1883 : Chain :=
  ⟨⟨15077422690066, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15077422690066 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 1597732 (mod 8388608): B = 15078092730130 (mod 79164837199872), clock 43, endpoint 161378418428 + 847288609443 z. -/
def route1884 : Chain :=
  ⟨⟨15078092730130, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15078092730130 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 1597742 (mod 8388608): B = 15078187101970 (mod 79164837199872), clock 43, endpoint 17931047609 + 94143178827 z. -/
def route1885 : Chain :=
  ⟨⟨15078187101970, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15078187101970 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 1597776 (mod 8388608): B = 15078507966226 (mod 79164837199872), clock 43, endpoint 17931429182 + 94143178827 z. -/
def route1886 : Chain :=
  ⟨⟨15078507966226, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15078507966226 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 1597839 (mod 8388608): B = 15079102508818 (mod 79164837199872), clock 43, endpoint 5977378739 + 31381059609 z. -/
def route1887 : Chain :=
  ⟨⟨15079102508818, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15079102508818 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 1597971 (mod 8388608): B = 15080348217106 (mod 79164837199872), clock 43, endpoint 161402558546 + 847288609443 z. -/
def route1888 : Chain :=
  ⟨⟨15080348217106, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15080348217106 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 1598253 (mod 8388608): B = 15083009502994 (mod 79164837199872), clock 43, endpoint 5978927477 + 31381059609 z. -/
def route1889 : Chain :=
  ⟨⟨15083009502994, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15083009502994 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 1599271 (mod 8388608): B = 15092616556306 (mod 79164837199872), clock 43, endpoint 161533864622 + 847288609443 z. -/
def route1890 : Chain :=
  ⟨⟨15092616556306, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15092616556306 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 1599561 (mod 8388608): B = 15095353339666 (mod 79164837199872), clock 43, endpoint 161563155977 + 847288609443 z. -/
def route1891 : Chain :=
  ⟨⟨15095353339666, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15095353339666 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 1599689 (mod 8388608): B = 15096561299218 (mod 79164837199872), clock 43, endpoint 161576084576 + 847288609443 z. -/
def route1892 : Chain :=
  ⟨⟨15096561299218, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15096561299218 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 1599830 (mod 8388608): B = 15097891942162 (mod 79164837199872), clock 43, endpoint 17954480693 + 94143178827 z. -/
def route1893 : Chain :=
  ⟨⟨15097891942162, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15097891942162 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 1599932 (mod 8388608): B = 15098854534930 (mod 79164837199872), clock 43, endpoint 161600628710 + 847288609443 z. -/
def route1894 : Chain :=
  ⟨⟨15098854534930, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15098854534930 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 1600209 (mod 8388608): B = 15101468634898 (mod 79164837199872), clock 43, endpoint 53876202335 + 282429536481 z. -/
def route1895 : Chain :=
  ⟨⟨15101468634898, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15101468634898 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 1600370 (mod 8388608): B = 15102988021522 (mod 79164837199872), clock 43, endpoint 53881622921 + 282429536481 z. -/
def route1896 : Chain :=
  ⟨⟨15102988021522, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15102988021522 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 1600655 (mod 8388608): B = 15105677618962 (mod 79164837199872), clock 43, endpoint 1995971051 + 10460353203 z. -/
def route1897 : Chain :=
  ⟨⟨15105677618962, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15105677618962 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 1601185 (mod 8388608): B = 15110679326482 (mod 79164837199872), clock 43, endpoint 1455544688087 + 7625597484987 z. -/
def route1898 : Chain :=
  ⟨⟨15110679326482, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15110679326482 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 1601490 (mod 8388608): B = 15113557667602 (mod 79164837199872), clock 43, endpoint 5991036815 + 31381059609 z. -/
def route1899 : Chain :=
  ⟨⟨15113557667602, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15113557667602 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 1601796 (mod 8388608): B = 15116445445906 (mod 79164837199872), clock 43, endpoint 53929633808 + 282429536481 z. -/
def route1900 : Chain :=
  ⟨⟨15116445445906, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15116445445906 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 1601865 (mod 8388608): B = 15117096611602 (mod 79164837199872), clock 43, endpoint 53931956915 + 282429536481 z. -/
def route1901 : Chain :=
  ⟨⟨15117096611602, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15117096611602 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 1602027 (mod 8388608): B = 15118625435410 (mod 79164837199872), clock 43, endpoint 53937411167 + 282429536481 z. -/
def route1902 : Chain :=
  ⟨⟨15118625435410, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15118625435410 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 1602537 (mod 8388608): B = 15123438399250 (mod 79164837199872), clock 43, endpoint 53954581970 + 282429536481 z. -/
def route1903 : Chain :=
  ⟨⟨15123438399250, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15123438399250 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 1602603 (mod 8388608): B = 15124061253394 (mod 79164837199872), clock 43, endpoint 1998400151 + 10460353203 z. -/
def route1904 : Chain :=
  ⟨⟨15124061253394, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15124061253394 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 1602926 (mod 8388608): B = 15127109463826 (mod 79164837199872), clock 43, endpoint 161903036702 + 847288609443 z. -/
def route1905 : Chain :=
  ⟨⟨15127109463826, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15127109463826 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 1602944 (mod 8388608): B = 15127279333138 (mod 79164837199872), clock 43, endpoint 53968284929 + 282429536481 z. -/
def route1906 : Chain :=
  ⟨⟨15127279333138, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15127279333138 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 1602961 (mod 8388608): B = 15127439765266 (mod 79164837199872), clock 43, endpoint 161906571866 + 847288609443 z. -/
def route1907 : Chain :=
  ⟨⟨15127439765266, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15127439765266 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 1603101 (mod 8388608): B = 15128760971026 (mod 79164837199872), clock 43, endpoint 161920712522 + 847288609443 z. -/
def route1908 : Chain :=
  ⟨⟨15128760971026, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15128760971026 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 1603140 (mod 8388608): B = 15129129021202 (mod 79164837199872), clock 43, endpoint 485773955102 + 2541865828329 z. -/
def route1909 : Chain :=
  ⟨⟨15129129021202, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15129129021202 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 1603175 (mod 8388608): B = 15129459322642 (mod 79164837199872), clock 43, endpoint 1999113419 + 10460353203 z. -/
def route1910 : Chain :=
  ⟨⟨15129459322642, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15129459322642 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 1603346 (mod 8388608): B = 15131073081106 (mod 79164837199872), clock 43, endpoint 17993939852 + 94143178827 z. -/
def route1911 : Chain :=
  ⟨⟨15131073081106, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15131073081106 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 1604058 (mod 8388608): B = 15137792356114 (mod 79164837199872), clock 43, endpoint 54005791331 + 282429536481 z. -/
def route1912 : Chain :=
  ⟨⟨15137792356114, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15137792356114 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 1604170 (mod 8388608): B = 15138849320722 (mod 79164837199872), clock 43, endpoint 6001062464 + 31381059609 z. -/
def route1913 : Chain :=
  ⟨⟨15138849320722, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15138849320722 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 1604207 (mod 8388608): B = 15139198496530 (mod 79164837199872), clock 43, endpoint 2000400293 + 10460353203 z. -/
def route1914 : Chain :=
  ⟨⟨15139198496530, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15139198496530 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 1604418 (mod 8388608): B = 15141189742354 (mod 79164837199872), clock 43, endpoint 6001990211 + 31381059609 z. -/
def route1915 : Chain :=
  ⟨⟨15141189742354, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15141189742354 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 1604580 (mod 8388608): B = 15142718566162 (mod 79164837199872), clock 43, endpoint 54023366144 + 282429536481 z. -/
def route1916 : Chain :=
  ⟨⟨15142718566162, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15142718566162 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 1604843 (mod 8388608): B = 15145200545554 (mod 79164837199872), clock 43, endpoint 18010740296 + 94143178827 z. -/
def route1917 : Chain :=
  ⟨⟨15145200545554, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15145200545554 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 1605042 (mod 8388608): B = 15147078545170 (mod 79164837199872), clock 43, endpoint 6004324541 + 31381059609 z. -/
def route1918 : Chain :=
  ⟨⟨15147078545170, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15147078545170 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 1605087 (mod 8388608): B = 15147503218450 (mod 79164837199872), clock 43, endpoint 162121307807 + 847288609443 z. -/
def route1919 : Chain :=
  ⟨⟨15147503218450, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15147503218450 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 1605249 (mod 8388608): B = 15149032042258 (mod 79164837199872), clock 43, endpoint 6005098910 + 31381059609 z. -/
def route1920 : Chain :=
  ⟨⟨15149032042258, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15149032042258 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 1605319 (mod 8388608): B = 15149692645138 (mod 79164837199872), clock 43, endpoint 6005360774 + 31381059609 z. -/
def route1921 : Chain :=
  ⟨⟨15149692645138, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15149692645138 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 1605325 (mod 8388608): B = 15149749268242 (mod 79164837199872), clock 43, endpoint 6005383220 + 31381059609 z. -/
def route1922 : Chain :=
  ⟨⟨15149749268242, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15149749268242 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 1605504 (mod 8388608): B = 15151438524178 (mod 79164837199872), clock 43, endpoint 18018158528 + 94143178827 z. -/
def route1923 : Chain :=
  ⟨⟨15151438524178, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15151438524178 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 1605520 (mod 8388608): B = 15151589519122 (mod 79164837199872), clock 43, endpoint 54055014275 + 282429536481 z. -/
def route1924 : Chain :=
  ⟨⟨15151589519122, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15151589519122 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 1605698 (mod 8388608): B = 15153269337874 (mod 79164837199872), clock 43, endpoint 54061007222 + 282429536481 z. -/
def route1925 : Chain :=
  ⟨⟨15153269337874, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15153269337874 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 1605784 (mod 8388608): B = 15154080935698 (mod 79164837199872), clock 43, endpoint 18021300896 + 94143178827 z. -/
def route1926 : Chain :=
  ⟨⟨15154080935698, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15154080935698 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 1606621 (mod 8388608): B = 15161979858706 (mod 79164837199872), clock 43, endpoint 18030694331 + 94143178827 z. -/
def route1927 : Chain :=
  ⟨⟨15161979858706, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15161979858706 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 1606656 (mod 8388608): B = 15162310160146 (mod 79164837199872), clock 43, endpoint 486839352395 + 2541865828329 z. -/
def route1928 : Chain :=
  ⟨⟨15162310160146, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15162310160146 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 1606808 (mod 8388608): B = 15163744612114 (mod 79164837199872), clock 43, endpoint 54098378948 + 282429536481 z. -/
def route1929 : Chain :=
  ⟨⟨15163744612114, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15163744612114 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 1606854 (mod 8388608): B = 15164178722578 (mod 79164837199872), clock 43, endpoint 54099927686 + 282429536481 z. -/
def route1930 : Chain :=
  ⟨⟨15164178722578, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15164178722578 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 1607490 (mod 8388608): B = 15170180771602 (mod 79164837199872), clock 43, endpoint 18040446893 + 94143178827 z. -/
def route1931 : Chain :=
  ⟨⟨15170180771602, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15170180771602 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 1607897 (mod 8388608): B = 15174021705490 (mod 79164837199872), clock 43, endpoint 6015004850 + 31381059609 z. -/
def route1932 : Chain :=
  ⟨⟨15174021705490, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15174021705490 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 1608674 (mod 8388608): B = 15181354397458 (mod 79164837199872), clock 43, endpoint 18053734619 + 94143178827 z. -/
def route1933 : Chain :=
  ⟨⟨15181354397458, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15181354397458 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 1608832 (mod 8388608): B = 15182845472530 (mod 79164837199872), clock 43, endpoint 162499570301 + 847288609443 z. -/
def route1934 : Chain :=
  ⟨⟨15182845472530, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15182845472530 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 1608839 (mod 8388608): B = 15182911532818 (mod 79164837199872), clock 43, endpoint 6018528791 + 31381059609 z. -/
def route1935 : Chain :=
  ⟨⟨15182911532818, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15182911532818 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 1609183 (mod 8388608): B = 15186157924114 (mod 79164837199872), clock 43, endpoint 6019815665 + 31381059609 z. -/
def route1936 : Chain :=
  ⟨⟨15186157924114, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15186157924114 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 1609266 (mod 8388608): B = 15186941210386 (mod 79164837199872), clock 43, endpoint 18060378482 + 94143178827 z. -/
def route1937 : Chain :=
  ⟨⟨15186941210386, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15186941210386 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 1609430 (mod 8388608): B = 15188488908562 (mod 79164837199872), clock 43, endpoint 54186657032 + 282429536481 z. -/
def route1938 : Chain :=
  ⟨⟨15188488908562, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15188488908562 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 1609753 (mod 8388608): B = 15191537118994 (mod 79164837199872), clock 43, endpoint 18065843957 + 94143178827 z. -/
def route1939 : Chain :=
  ⟨⟨15191537118994, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15191537118994 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 1609916 (mod 8388608): B = 15193075379986 (mod 79164837199872), clock 43, endpoint 162609059366 + 847288609443 z. -/
def route1940 : Chain :=
  ⟨⟨15193075379986, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15193075379986 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 1610308 (mod 8388608): B = 15196774756114 (mod 79164837199872), clock 43, endpoint 18072072578 + 94143178827 z. -/
def route1941 : Chain :=
  ⟨⟨15196774756114, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15196774756114 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 1611153 (mod 8388608): B = 15204749176594 (mod 79164837199872), clock 43, endpoint 162734002148 + 847288609443 z. -/
def route1942 : Chain :=
  ⟨⟨15204749176594, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15204749176594 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 1611822 (mod 8388608): B = 15211062652690 (mod 79164837199872), clock 43, endpoint 54267191426 + 282429536481 z. -/
def route1943 : Chain :=
  ⟨⟨15211062652690, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15211062652690 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 1611944 (mod 8388608): B = 15212213989138 (mod 79164837199872), clock 43, endpoint 18090432983 + 94143178827 z. -/
def route1944 : Chain :=
  ⟨⟨15212213989138, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15212213989138 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 1612151 (mod 8388608): B = 15214167486226 (mod 79164837199872), clock 43, endpoint 162834804812 + 847288609443 z. -/
def route1945 : Chain :=
  ⟨⟨15214167486226, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15214167486226 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 1612665 (mod 8388608): B = 15219018198802 (mod 79164837199872), clock 43, endpoint 6032841527 + 31381059609 z. -/
def route1946 : Chain :=
  ⟨⟨15219018198802, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15219018198802 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 1613457 (mod 8388608): B = 15226492448530 (mod 79164837199872), clock 43, endpoint 54322238972 + 282429536481 z. -/
def route1947 : Chain :=
  ⟨⟨15226492448530, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15226492448530 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 1613687 (mod 8388608): B = 15228663000850 (mod 79164837199872), clock 43, endpoint 18109994222 + 94143178827 z. -/
def route1948 : Chain :=
  ⟨⟨15228663000850, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15228663000850 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 1613712 (mod 8388608): B = 15228898930450 (mod 79164837199872), clock 43, endpoint 54330824369 + 282429536481 z. -/
def route1949 : Chain :=
  ⟨⟨15228898930450, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15228898930450 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 1613738 (mod 8388608): B = 15229144297234 (mod 79164837199872), clock 43, endpoint 54331699745 + 282429536481 z. -/
def route1950 : Chain :=
  ⟨⟨15229144297234, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15229144297234 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 1613859 (mod 8388608): B = 15230286196498 (mod 79164837199872), clock 43, endpoint 18111924533 + 94143178827 z. -/
def route1951 : Chain :=
  ⟨⟨15230286196498, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15230286196498 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 1614916 (mod 8388608): B = 15240261299986 (mod 79164837199872), clock 43, endpoint 163114082732 + 847288609443 z. -/
def route1952 : Chain :=
  ⟨⟨15240261299986, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15240261299986 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 1614951 (mod 8388608): B = 15240591601426 (mod 79164837199872), clock 43, endpoint 18124179767 + 94143178827 z. -/
def route1953 : Chain :=
  ⟨⟨15240591601426, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15240591601426 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 1615035 (mod 8388608): B = 15241384324882 (mod 79164837199872), clock 43, endpoint 54375367430 + 282429536481 z. -/
def route1954 : Chain :=
  ⟨⟨15241384324882, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15241384324882 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 1615059 (mod 8388608): B = 15241610817298 (mod 79164837199872), clock 43, endpoint 54376175468 + 282429536481 z. -/
def route1955 : Chain :=
  ⟨⟨15241610817298, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15241610817298 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 1615389 (mod 8388608): B = 15244725088018 (mod 79164837199872), clock 43, endpoint 163161857945 + 847288609443 z. -/
def route1956 : Chain :=
  ⟨⟨15244725088018, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15244725088018 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 1618560 (mod 8388608): B = 15274650398482 (mod 79164837199872), clock 43, endpoint 18164682641 + 94143178827 z. -/
def route1957 : Chain :=
  ⟨⟨15274650398482, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15274650398482 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 1619152 (mod 8388608): B = 15280237211410 (mod 79164837199872), clock 43, endpoint 18171326504 + 94143178827 z. -/
def route1958 : Chain :=
  ⟨⟨15280237211410, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15280237211410 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 1619185 (mod 8388608): B = 15280548638482 (mod 79164837199872), clock 43, endpoint 18171696854 + 94143178827 z. -/
def route1959 : Chain :=
  ⟨⟨15280548638482, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15280548638482 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 1619343 (mod 8388608): B = 15282039713554 (mod 79164837199872), clock 43, endpoint 54520410143 + 282429536481 z. -/
def route1960 : Chain :=
  ⟨⟨15282039713554, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15282039713554 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 1619674 (mod 8388608): B = 15285163421458 (mod 79164837199872), clock 43, endpoint 18177184775 + 94143178827 z. -/
def route1961 : Chain :=
  ⟨⟨15285163421458, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15285163421458 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 1620253 (mod 8388608): B = 15290627550994 (mod 79164837199872), clock 43, endpoint 6061227581 + 31381059609 z. -/
def route1962 : Chain :=
  ⟨⟨15290627550994, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15290627550994 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 1620715 (mod 8388608): B = 15294987530002 (mod 79164837199872), clock 43, endpoint 163699808834 + 847288609443 z. -/
def route1963 : Chain :=
  ⟨⟨15294987530002, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15294987530002 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 1621065 (mod 8388608): B = 15298290544402 (mod 79164837199872), clock 43, endpoint 18192795608 + 94143178827 z. -/
def route1964 : Chain :=
  ⟨⟨15298290544402, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15298290544402 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 1622111 (mod 8388608): B = 15308161838866 (mod 79164837199872), clock 43, endpoint 6068178200 + 31381059609 z. -/
def route1965 : Chain :=
  ⟨⟨15308161838866, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15308161838866 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 1622214 (mod 8388608): B = 15309133868818 (mod 79164837199872), clock 43, endpoint 18205690538 + 94143178827 z. -/
def route1966 : Chain :=
  ⟨⟨15309133868818, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15309133868818 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 1622299 (mod 8388608): B = 15309936029458 (mod 79164837199872), clock 43, endpoint 54619933412 + 282429536481 z. -/
def route1967 : Chain :=
  ⟨⟨15309936029458, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15309936029458 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 1622334 (mod 8388608): B = 15310266330898 (mod 79164837199872), clock 43, endpoint 54621111800 + 282429536481 z. -/
def route1968 : Chain :=
  ⟨⟨15310266330898, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15310266330898 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 1622699 (mod 8388608): B = 15313710903058 (mod 79164837199872), clock 43, endpoint 163900202105 + 847288609443 z. -/
def route1969 : Chain :=
  ⟨⟨15313710903058, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15313710903058 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 1622902 (mod 8388608): B = 15315626651410 (mod 79164837199872), clock 43, endpoint 54640235351 + 282429536481 z. -/
def route1970 : Chain :=
  ⟨⟨15315626651410, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15315626651410 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 1623820 (mod 8388608): B = 15324289986322 (mod 79164837199872), clock 43, endpoint 164013428342 + 847288609443 z. -/
def route1971 : Chain :=
  ⟨⟨15324289986322, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15324289986322 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 1624337 (mod 8388608): B = 15329169010450 (mod 79164837199872), clock 43, endpoint 18229516418 + 94143178827 z. -/
def route1972 : Chain :=
  ⟨⟨15329169010450, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15329169010450 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 1624623 (mod 8388608): B = 15331868045074 (mod 79164837199872), clock 43, endpoint 18232726124 + 94143178827 z. -/
def route1973 : Chain :=
  ⟨⟨15331868045074, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15331868045074 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 1624989 (mod 8388608): B = 15335322054418 (mod 79164837199872), clock 43, endpoint 6078944549 + 31381059609 z. -/
def route1974 : Chain :=
  ⟨⟨15335322054418, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15335322054418 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 1625174 (mod 8388608): B = 15337067933458 (mod 79164837199872), clock 43, endpoint 164150188670 + 847288609443 z. -/
def route1975 : Chain :=
  ⟨⟨15337067933458, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15337067933458 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 1625266 (mod 8388608): B = 15337936154386 (mod 79164837199872), clock 43, endpoint 6079980782 + 31381059609 z. -/
def route1976 : Chain :=
  ⟨⟨15337936154386, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15337936154386 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 1625683 (mod 8388608): B = 15341871460114 (mod 79164837199872), clock 43, endpoint 6081540743 + 31381059609 z. -/
def route1977 : Chain :=
  ⟨⟨15341871460114, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15341871460114 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 1625988 (mod 8388608): B = 15344749801234 (mod 79164837199872), clock 43, endpoint 492697219421 + 2541865828329 z. -/
def route1978 : Chain :=
  ⟨⟨15344749801234, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15344749801234 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 1626207 (mod 8388608): B = 15346816544530 (mod 79164837199872), clock 43, endpoint 2027833661 + 10460353203 z. -/
def route1979 : Chain :=
  ⟨⟨15346816544530, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15346816544530 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 1626825 (mod 8388608): B = 15352648724242 (mod 79164837199872), clock 43, endpoint 54772315796 + 282429536481 z. -/
def route1980 : Chain :=
  ⟨⟨15352648724242, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15352648724242 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 1627329 (mod 8388608): B = 15357405064978 (mod 79164837199872), clock 43, endpoint 164367853742 + 847288609443 z. -/
def route1981 : Chain :=
  ⟨⟨15357405064978, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15357405064978 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 1627694 (mod 8388608): B = 15360849637138 (mod 79164837199872), clock 43, endpoint 493214161340 + 2541865828329 z. -/
def route1982 : Chain :=
  ⟨⟨15360849637138, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15360849637138 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 1627819 (mod 8388608): B = 15362029285138 (mod 79164837199872), clock 43, endpoint 18268594004 + 94143178827 z. -/
def route1983 : Chain :=
  ⟨⟨15362029285138, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15362029285138 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 1627822 (mod 8388608): B = 15362057596690 (mod 79164837199872), clock 43, endpoint 18268627673 + 94143178827 z. -/
def route1984 : Chain :=
  ⟨⟨15362057596690, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15362057596690 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 1628740 (mod 8388608): B = 15370720931602 (mod 79164837199872), clock 43, endpoint 164510371334 + 847288609443 z. -/
def route1985 : Chain :=
  ⟨⟨15370720931602, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15370720931602 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 1628796 (mod 8388608): B = 15371249413906 (mod 79164837199872), clock 43, endpoint 493548082787 + 2541865828329 z. -/
def route1986 : Chain :=
  ⟨⟨15371249413906, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15371249413906 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 1629273 (mod 8388608): B = 15375750950674 (mod 79164837199872), clock 43, endpoint 6094970624 + 31381059609 z. -/
def route1987 : Chain :=
  ⟨⟨15375750950674, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15375750950674 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 1629378 (mod 8388608): B = 15376741854994 (mod 79164837199872), clock 43, endpoint 6095363420 + 31381059609 z. -/
def route1988 : Chain :=
  ⟨⟨15376741854994, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15376741854994 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 1629595 (mod 8388608): B = 15378789723922 (mod 79164837199872), clock 43, endpoint 18288525593 + 94143178827 z. -/
def route1989 : Chain :=
  ⟨⟨15378789723922, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15378789723922 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 1629934 (mod 8388608): B = 15381988929298 (mod 79164837199872), clock 43, endpoint 54876990305 + 282429536481 z. -/
def route1990 : Chain :=
  ⟨⟨15381988929298, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15381988929298 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 1630290 (mod 8388608): B = 15385348566802 (mod 79164837199872), clock 43, endpoint 18296325398 + 94143178827 z. -/
def route1991 : Chain :=
  ⟨⟨15385348566802, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15385348566802 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 1630351 (mod 8388608): B = 15385924235026 (mod 79164837199872), clock 43, endpoint 2033001110 + 10460353203 z. -/
def route1992 : Chain :=
  ⟨⟨15385924235026, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15385924235026 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 1630619 (mod 8388608): B = 15388453400338 (mod 79164837199872), clock 43, endpoint 54900053039 + 282429536481 z. -/
def route1993 : Chain :=
  ⟨⟨15388453400338, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15388453400338 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 1630667 (mod 8388608): B = 15388906385170 (mod 79164837199872), clock 43, endpoint 6100185458 + 31381059609 z. -/
def route1994 : Chain :=
  ⟨⟨15388906385170, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15388906385170 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 1631222 (mod 8388608): B = 15394144022290 (mod 79164837199872), clock 43, endpoint 54920354978 + 282429536481 z. -/
def route1995 : Chain :=
  ⟨⟨15394144022290, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15394144022290 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 1631316 (mod 8388608): B = 15395031117586 (mod 79164837199872), clock 43, endpoint 164770559372 + 847288609443 z. -/
def route1996 : Chain :=
  ⟨⟨15395031117586, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15395031117586 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 1632086 (mod 8388608): B = 15402297749266 (mod 79164837199872), clock 43, endpoint 164848332971 + 847288609443 z. -/
def route1997 : Chain :=
  ⟨⟨15402297749266, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15402297749266 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 1632289 (mod 8388608): B = 15404213497618 (mod 79164837199872), clock 43, endpoint 494606510759 + 2541865828329 z. -/
def route1998 : Chain :=
  ⟨⟨15404213497618, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15404213497618 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 1632545 (mod 8388608): B = 15406629416722 (mod 79164837199872), clock 43, endpoint 54964898039 + 282429536481 z. -/
def route1999 : Chain :=
  ⟨⟨15406629416722, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15406629416722 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 1632638 (mod 8388608): B = 15407507074834 (mod 79164837199872), clock 43, endpoint 54968029184 + 282429536481 z. -/
def route2000 : Chain :=
  ⟨⟨15407507074834, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15407507074834 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 1633042 (mod 8388608): B = 15411319697170 (mod 79164837199872), clock 43, endpoint 18327210383 + 94143178827 z. -/
def route2001 : Chain :=
  ⟨⟨15411319697170, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15411319697170 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 1633106 (mod 8388608): B = 15411923676946 (mod 79164837199872), clock 43, endpoint 54983785913 + 282429536481 z. -/
def route2002 : Chain :=
  ⟨⟨15411923676946, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15411923676946 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 1633252 (mod 8388608): B = 15413301505810 (mod 79164837199872), clock 43, endpoint 494898313259 + 2541865828329 z. -/
def route2003 : Chain :=
  ⟨⟨15413301505810, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15413301505810 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 1633806 (mod 8388608): B = 15418529705746 (mod 79164837199872), clock 43, endpoint 18335784557 + 94143178827 z. -/
def route2004 : Chain :=
  ⟨⟨15418529705746, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15418529705746 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 1633927 (mod 8388608): B = 15419671605010 (mod 79164837199872), clock 43, endpoint 55011427526 + 282429536481 z. -/
def route2005 : Chain :=
  ⟨⟨15419671605010, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15419671605010 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 1633970 (mod 8388608): B = 15420077403922 (mod 79164837199872), clock 43, endpoint 2037513899 + 10460353203 z. -/
def route2006 : Chain :=
  ⟨⟨15420077403922, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15420077403922 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 1633972 (mod 8388608): B = 15420096278290 (mod 79164837199872), clock 43, endpoint 55012942595 + 282429536481 z. -/
def route2007 : Chain :=
  ⟨⟨15420096278290, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15420096278290 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 1634122 (mod 8388608): B = 15421511855890 (mod 79164837199872), clock 43, endpoint 2037703439 + 10460353203 z. -/
def route2008 : Chain :=
  ⟨⟨15421511855890, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15421511855890 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 1634143 (mod 8388608): B = 15421710036754 (mod 79164837199872), clock 43, endpoint 6113188874 + 31381059609 z. -/
def route2009 : Chain :=
  ⟨⟨15421710036754, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15421710036754 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 1634390 (mod 8388608): B = 15424041021202 (mod 79164837199872), clock 43, endpoint 55027015913 + 282429536481 z. -/
def route2010 : Chain :=
  ⟨⟨15424041021202, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15424041021202 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 1634711 (mod 8388608): B = 15427070357266 (mod 79164837199872), clock 43, endpoint 18345941138 + 94143178827 z. -/
def route2011 : Chain :=
  ⟨⟨15427070357266, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15427070357266 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 1634832 (mod 8388608): B = 15428212256530 (mod 79164837199872), clock 43, endpoint 165125691803 + 847288609443 z. -/
def route2012 : Chain :=
  ⟨⟨15428212256530, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15428212256530 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 1635521 (mod 8388608): B = 15434714476306 (mod 79164837199872), clock 43, endpoint 165195284024 + 847288609443 z. -/
def route2013 : Chain :=
  ⟨⟨15434714476306, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15434714476306 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 1635919 (mod 8388608): B = 15438470475538 (mod 79164837199872), clock 43, endpoint 6119832737 + 31381059609 z. -/
def route2014 : Chain :=
  ⟨⟨15438470475538, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15438470475538 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 1636156 (mod 8388608): B = 15440707088146 (mod 79164837199872), clock 43, endpoint 165259421990 + 847288609443 z. -/
def route2015 : Chain :=
  ⟨⟨15440707088146, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15440707088146 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 1636279 (mod 8388608): B = 15441867861778 (mod 79164837199872), clock 43, endpoint 18363538397 + 94143178827 z. -/
def route2016 : Chain :=
  ⟨⟨15441867861778, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15441867861778 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 1636310 (mod 8388608): B = 15442160414482 (mod 79164837199872), clock 43, endpoint 165274976711 + 847288609443 z. -/
def route2017 : Chain :=
  ⟨⟨15442160414482, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15442160414482 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 1636559 (mod 8388608): B = 15444510273298 (mod 79164837199872), clock 43, endpoint 18366680765 + 94143178827 z. -/
def route2018 : Chain :=
  ⟨⟨15444510273298, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15444510273298 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 1636782 (mod 8388608): B = 15446614765330 (mod 79164837199872), clock 43, endpoint 55107550307 + 282429536481 z. -/
def route2019 : Chain :=
  ⟨⟨15446614765330, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15446614765330 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 1636833 (mod 8388608): B = 15447096061714 (mod 79164837199872), clock 43, endpoint 165327802157 + 847288609443 z. -/
def route2020 : Chain :=
  ⟨⟨15447096061714, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15447096061714 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 1637268 (mod 8388608): B = 15451201236754 (mod 79164837199872), clock 43, endpoint 55123913063 + 282429536481 z. -/
def route2021 : Chain :=
  ⟨⟨15451201236754, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15451201236754 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 1637338 (mod 8388608): B = 15451861839634 (mod 79164837199872), clock 43, endpoint 55126269839 + 282429536481 z. -/
def route2022 : Chain :=
  ⟨⟨15451861839634, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15451861839634 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 1637598 (mod 8388608): B = 15454315507474 (mod 79164837199872), clock 43, endpoint 165405070730 + 847288609443 z. -/
def route2023 : Chain :=
  ⟨⟨15454315507474, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15454315507474 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 1637635 (mod 8388608): B = 15454664683282 (mod 79164837199872), clock 43, endpoint 18378756434 + 94143178827 z. -/
def route2024 : Chain :=
  ⟨⟨15454664683282, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15454664683282 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 1637880 (mod 8388608): B = 15456976793362 (mod 79164837199872), clock 43, endpoint 18381506006 + 94143178827 z. -/
def route2025 : Chain :=
  ⟨⟨15456976793362, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15456976793362 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 1637915 (mod 8388608): B = 15457307094802 (mod 79164837199872), clock 43, endpoint 18381898802 + 94143178827 z. -/
def route2026 : Chain :=
  ⟨⟨15457307094802, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15457307094802 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 1638087 (mod 8388608): B = 15458930290450 (mod 79164837199872), clock 43, endpoint 165454462019 + 847288609443 z. -/
def route2027 : Chain :=
  ⟨⟨15458930290450, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15458930290450 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 1638123 (mod 8388608): B = 15459270029074 (mod 79164837199872), clock 43, endpoint 18384233132 + 94143178827 z. -/
def route2028 : Chain :=
  ⟨⟨15459270029074, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15459270029074 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 1638384 (mod 8388608): B = 15461733134098 (mod 79164837199872), clock 43, endpoint 165484460402 + 847288609443 z. -/
def route2029 : Chain :=
  ⟨⟨15461733134098, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15461733134098 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 1638399 (mod 8388608): B = 15461874691858 (mod 79164837199872), clock 43, endpoint 165485975474 + 847288609443 z. -/
def route2030 : Chain :=
  ⟨⟨15461874691858, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15461874691858 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 1638574 (mod 8388608): B = 15463526199058 (mod 79164837199872), clock 43, endpoint 165503651294 + 847288609443 z. -/
def route2031 : Chain :=
  ⟨⟨15463526199058, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15463526199058 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 1639202 (mod 8388608): B = 15469452750610 (mod 79164837199872), clock 43, endpoint 18396342470 + 94143178827 z. -/
def route2032 : Chain :=
  ⟨⟨15469452750610, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15469452750610 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 1640385 (mod 8388608): B = 15480616939282 (mod 79164837199872), clock 43, endpoint 18409618973 + 94143178827 z. -/
def route2033 : Chain :=
  ⟨⟨15480616939282, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15480616939282 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 1640400 (mod 8388608): B = 15480758497042 (mod 79164837199872), clock 43, endpoint 497064257471 + 2541865828329 z. -/
def route2034 : Chain :=
  ⟨⟨15480758497042, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15480758497042 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 1640648 (mod 8388608): B = 15483098918674 (mod 79164837199872), clock 43, endpoint 55237711661 + 282429536481 z. -/
def route2035 : Chain :=
  ⟨⟨15483098918674, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15483098918674 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 1640830 (mod 8388608): B = 15484816486162 (mod 79164837199872), clock 43, endpoint 55243839278 + 282429536481 z. -/
def route2036 : Chain :=
  ⟨⟨15484816486162, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15484816486162 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 1640958 (mod 8388608): B = 15486024445714 (mod 79164837199872), clock 43, endpoint 55248148811 + 282429536481 z. -/
def route2037 : Chain :=
  ⟨⟨15486024445714, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15486024445714 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 1641462 (mod 8388608): B = 15490780786450 (mod 79164837199872), clock 43, endpoint 165795352787 + 847288609443 z. -/
def route2038 : Chain :=
  ⟨⟨15490780786450, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15490780786450 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 1641871 (mod 8388608): B = 15494640594706 (mod 79164837199872), clock 43, endpoint 6142098656 + 31381059609 z. -/
def route2039 : Chain :=
  ⟨⟨15494640594706, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15494640594706 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 1641887 (mod 8388608): B = 15494791589650 (mod 79164837199872), clock 43, endpoint 18426475532 + 94143178827 z. -/
def route2040 : Chain :=
  ⟨⟨15494791589650, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15494791589650 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 1641978 (mod 8388608): B = 15495650373394 (mod 79164837199872), clock 43, endpoint 682499882 + 3486784401 z. -/
def route2041 : Chain :=
  ⟨⟨15495650373394, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15495650373394 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 1642057 (mod 8388608): B = 15496395910930 (mod 79164837199872), clock 43, endpoint 18428383397 + 94143178827 z. -/
def route2042 : Chain :=
  ⟨⟨15496395910930, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15496395910930 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 1642095 (mod 8388608): B = 15496754523922 (mod 79164837199872), clock 43, endpoint 2047645541 + 10460353203 z. -/
def route2043 : Chain :=
  ⟨⟨15496754523922, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15496754523922 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 1642154 (mod 8388608): B = 15497311317778 (mod 79164837199872), clock 43, endpoint 6143157335 + 31381059609 z. -/
def route2044 : Chain :=
  ⟨⟨15497311317778, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15497311317778 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 1642282 (mod 8388608): B = 15498519277330 (mod 79164837199872), clock 43, endpoint 55292725541 + 282429536481 z. -/
def route2045 : Chain :=
  ⟨⟨15498519277330, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15498519277330 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 1642336 (mod 8388608): B = 15499028885266 (mod 79164837199872), clock 43, endpoint 18431514542 + 94143178827 z. -/
def route2046 : Chain :=
  ⟨⟨15499028885266, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15499028885266 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 1642938 (mod 8388608): B = 15504710070034 (mod 79164837199872), clock 43, endpoint 18438270632 + 94143178827 z. -/
def route2047 : Chain :=
  ⟨⟨15504710070034, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15504710070034 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 1643136 (mod 8388608): B = 15506578632466 (mod 79164837199872), clock 43, endpoint 18440492735 + 94143178827 z. -/
def route2048 : Chain :=
  ⟨⟨15506578632466, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15506578632466 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 1643309 (mod 8388608): B = 15508211265298 (mod 79164837199872), clock 43, endpoint 6147478091 + 31381059609 z. -/
def route2049 : Chain :=
  ⟨⟨15508211265298, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15508211265298 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 1643324 (mod 8388608): B = 15508352823058 (mod 79164837199872), clock 43, endpoint 497950270463 + 2541865828329 z. -/
def route2050 : Chain :=
  ⟨⟨15508352823058, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15508352823058 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 1643361 (mod 8388608): B = 15508701998866 (mod 79164837199872), clock 43, endpoint 55329053555 + 282429536481 z. -/
def route2051 : Chain :=
  ⟨⟨15508701998866, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15508701998866 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 1643450 (mod 8388608): B = 15509541908242 (mod 79164837199872), clock 43, endpoint 18444016676 + 94143178827 z. -/
def route2052 : Chain :=
  ⟨⟨15509541908242, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15509541908242 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 1644239 (mod 8388608): B = 15516987846418 (mod 79164837199872), clock 43, endpoint 6150957140 + 31381059609 z. -/
def route2053 : Chain :=
  ⟨⟨15516987846418, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15516987846418 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 1644270 (mod 8388608): B = 15517280399122 (mod 79164837199872), clock 43, endpoint 166078973909 + 847288609443 z. -/
def route2054 : Chain :=
  ⟨⟨15517280399122, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15517280399122 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 1645294 (mod 8388608): B = 15526944075538 (mod 79164837199872), clock 43, endpoint 18464711411 + 94143178827 z. -/
def route2055 : Chain :=
  ⟨⟨15526944075538, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15526944075538 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 1645473 (mod 8388608): B = 15528633331474 (mod 79164837199872), clock 43, endpoint 166200482531 + 847288609443 z. -/
def route2056 : Chain :=
  ⟨⟨15528633331474, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15528633331474 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 1645843 (mod 8388608): B = 15532125089554 (mod 79164837199872), clock 43, endpoint 55412618087 + 282429536481 z. -/
def route2057 : Chain :=
  ⟨⟨15532125089554, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15532125089554 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 1645983 (mod 8388608): B = 15533446295314 (mod 79164837199872), clock 43, endpoint 6157481294 + 31381059609 z. -/
def route2058 : Chain :=
  ⟨⟨15533446295314, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15533446295314 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 1646116 (mod 8388608): B = 15534701440786 (mod 79164837199872), clock 43, endpoint 166265428535 + 847288609443 z. -/
def route2059 : Chain :=
  ⟨⟨15534701440786, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15534701440786 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 1646305 (mod 8388608): B = 15536485068562 (mod 79164837199872), clock 43, endpoint 18476057603 + 94143178827 z. -/
def route2060 : Chain :=
  ⟨⟨15536485068562, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15536485068562 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 1646354 (mod 8388608): B = 15536947490578 (mod 79164837199872), clock 43, endpoint 55429822550 + 282429536481 z. -/
def route2061 : Chain :=
  ⟨⟨15536947490578, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15536947490578 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 1646591 (mod 8388608): B = 15539184103186 (mod 79164837199872), clock 43, endpoint 166313405756 + 847288609443 z. -/
def route2062 : Chain :=
  ⟨⟨15539184103186, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15539184103186 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 1646881 (mod 8388608): B = 15541920886546 (mod 79164837199872), clock 43, endpoint 166342697111 + 847288609443 z. -/
def route2063 : Chain :=
  ⟨⟨15541920886546, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15541920886546 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 1647190 (mod 8388608): B = 15544836976402 (mod 79164837199872), clock 43, endpoint 55457969186 + 282429536481 z. -/
def route2064 : Chain :=
  ⟨⟨15544836976402, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15544836976402 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 1647330 (mod 8388608): B = 15546158182162 (mod 79164837199872), clock 43, endpoint 55462682738 + 282429536481 z. -/
def route2065 : Chain :=
  ⟨⟨15546158182162, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15546158182162 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 1647467 (mod 8388608): B = 15547451076370 (mod 79164837199872), clock 43, endpoint 499205657549 + 2541865828329 z. -/
def route2066 : Chain :=
  ⟨⟨15547451076370, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15547451076370 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 1648637 (mod 8388608): B = 15558492581650 (mod 79164837199872), clock 43, endpoint 6167409680 + 31381059609 z. -/
def route2067 : Chain :=
  ⟨⟨15558492581650, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15558492581650 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 1648976 (mod 8388608): B = 15561691787026 (mod 79164837199872), clock 43, endpoint 55518100634 + 282429536481 z. -/
def route2068 : Chain :=
  ⟨⟨15561691787026, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15561691787026 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 1649150 (mod 8388608): B = 15563333857042 (mod 79164837199872), clock 43, endpoint 55523958905 + 282429536481 z. -/
def route2069 : Chain :=
  ⟨⟨15563333857042, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15563333857042 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 1650272 (mod 8388608): B = 15573922377490 (mod 79164837199872), clock 43, endpoint 18520578218 + 94143178827 z. -/
def route2070 : Chain :=
  ⟨⟨15573922377490, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15573922377490 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 1650307 (mod 8388608): B = 15574252678930 (mod 79164837199872), clock 43, endpoint 18520971014 + 94143178827 z. -/
def route2071 : Chain :=
  ⟨⟨15574252678930, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15574252678930 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 1651134 (mod 8388608): B = 15582057230098 (mod 79164837199872), clock 43, endpoint 55590756662 + 282429536481 z. -/
def route2072 : Chain :=
  ⟨⟨15582057230098, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15582057230098 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 1651625 (mod 8388608): B = 15586690887442 (mod 79164837199872), clock 43, endpoint 2059529177 + 10460353203 z. -/
def route2073 : Chain :=
  ⟨⟨15586690887442, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15586690887442 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 1651700 (mod 8388608): B = 15587398676242 (mod 79164837199872), clock 43, endpoint 166829438630 + 847288609443 z. -/
def route2074 : Chain :=
  ⟨⟨15587398676242, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15587398676242 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 1651745 (mod 8388608): B = 15587823349522 (mod 79164837199872), clock 43, endpoint 500501951522 + 2541865828329 z. -/
def route2075 : Chain :=
  ⟨⟨15587823349522, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15587823349522 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 1651998 (mod 8388608): B = 15590210957074 (mod 79164837199872), clock 43, endpoint 166859538023 + 847288609443 z. -/
def route2076 : Chain :=
  ⟨⟨15590210957074, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15590210957074 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 1652203 (mod 8388608): B = 15592145579794 (mod 79164837199872), clock 43, endpoint 55626747995 + 282429536481 z. -/
def route2077 : Chain :=
  ⟨⟨15592145579794, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15592145579794 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 1652535 (mod 8388608): B = 15595278724882 (mod 79164837199872), clock 43, endpoint 18545975282 + 94143178827 z. -/
def route2078 : Chain :=
  ⟨⟨15595278724882, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15595278724882 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 1652690 (mod 8388608): B = 15596741488402 (mod 79164837199872), clock 43, endpoint 55643144420 + 282429536481 z. -/
def route2079 : Chain :=
  ⟨⟨15596741488402, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15596741488402 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 1653081 (mod 8388608): B = 15600431427346 (mod 79164837199872), clock 43, endpoint 6184034300 + 31381059609 z. -/
def route2080 : Chain :=
  ⟨⟨15600431427346, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15600431427346 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 1653087 (mod 8388608): B = 15600488050450 (mod 79164837199872), clock 43, endpoint 6184056746 + 31381059609 z. -/
def route2081 : Chain :=
  ⟨⟨15600488050450, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15600488050450 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 1653527 (mod 8388608): B = 15604640411410 (mod 79164837199872), clock 43, endpoint 55671324725 + 282429536481 z. -/
def route2082 : Chain :=
  ⟨⟨15604640411410, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15604640411410 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 1653729 (mod 8388608): B = 15606546722578 (mod 79164837199872), clock 43, endpoint 501103131338 + 2541865828329 z. -/
def route2083 : Chain :=
  ⟨⟨15606546722578, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15606546722578 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 1654041 (mod 8388608): B = 15609491123986 (mod 79164837199872), clock 43, endpoint 6187625579 + 31381059609 z. -/
def route2084 : Chain :=
  ⟨⟨15609491123986, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15609491123986 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 1654160 (mod 8388608): B = 15610614148882 (mod 79164837199872), clock 43, endpoint 6188070746 + 31381059609 z. -/
def route2085 : Chain :=
  ⟨⟨15610614148882, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15610614148882 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 1654267 (mod 8388608): B = 15611623927570 (mod 79164837199872), clock 43, endpoint 55696239209 + 282429536481 z. -/
def route2086 : Chain :=
  ⟨⟨15611623927570, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15611623927570 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 1654395 (mod 8388608): B = 15612831887122 (mod 79164837199872), clock 43, endpoint 55700548742 + 282429536481 z. -/
def route2087 : Chain :=
  ⟨⟨15612831887122, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15612831887122 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 1654476 (mod 8388608): B = 15613596299026 (mod 79164837199872), clock 43, endpoint 55703275868 + 282429536481 z. -/
def route2088 : Chain :=
  ⟨⟨15613596299026, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15613596299026 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 1654658 (mod 8388608): B = 15615313866514 (mod 79164837199872), clock 43, endpoint 18569801162 + 94143178827 z. -/
def route2089 : Chain :=
  ⟨⟨15615313866514, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15615313866514 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 1654863 (mod 8388608): B = 15617248489234 (mod 79164837199872), clock 43, endpoint 6190700609 + 31381059609 z. -/
def route2090 : Chain :=
  ⟨⟨15617248489234, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15617248489234 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 1655039 (mod 8388608): B = 15618909433618 (mod 79164837199872), clock 43, endpoint 167166693236 + 847288609443 z. -/
def route2091 : Chain :=
  ⟨⟨15618909433618, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15618909433618 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 1655064 (mod 8388608): B = 15619145363218 (mod 79164837199872), clock 43, endpoint 6191452532 + 31381059609 z. -/
def route2092 : Chain :=
  ⟨⟨15619145363218, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15619145363218 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 1655250 (mod 8388608): B = 15620900679442 (mod 79164837199872), clock 43, endpoint 18576445025 + 94143178827 z. -/
def route2093 : Chain :=
  ⟨⟨15620900679442, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15620900679442 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 1656105 (mod 8388608): B = 15628969471762 (mod 79164837199872), clock 43, endpoint 55758121409 + 282429536481 z. -/
def route2094 : Chain :=
  ⟨⟨15628969471762, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15628969471762 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 1656201 (mod 8388608): B = 15629875441426 (mod 79164837199872), clock 43, endpoint 18587117852 + 94143178827 z. -/
def route2095 : Chain :=
  ⟨⟨15629875441426, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15629875441426 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 1656704 (mod 8388608): B = 15634622344978 (mod 79164837199872), clock 43, endpoint 55778288672 + 282429536481 z. -/
def route2096 : Chain :=
  ⟨⟨15634622344978, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15634622344978 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 1656713 (mod 8388608): B = 15634707279634 (mod 79164837199872), clock 43, endpoint 18592863896 + 94143178827 z. -/
def route2097 : Chain :=
  ⟨⟨15634707279634, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15634707279634 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 1657193 (mod 8388608): B = 15639237127954 (mod 79164837199872), clock 43, endpoint 6199416938 + 31381059609 z. -/
def route2098 : Chain :=
  ⟨⟨15639237127954, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15639237127954 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 1658487 (mod 8388608): B = 15651448844050 (mod 79164837199872), clock 43, endpoint 18612773039 + 94143178827 z. -/
def route2099 : Chain :=
  ⟨⟨15651448844050, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15651448844050 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 1658624 (mod 8388608): B = 15652741738258 (mod 79164837199872), clock 43, endpoint 167528794988 + 847288609443 z. -/
def route2100 : Chain :=
  ⟨⟨15652741738258, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15652741738258 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 1658969 (mod 8388608): B = 15655997566738 (mod 79164837199872), clock 43, endpoint 6206060801 + 31381059609 z. -/
def route2101 : Chain :=
  ⟨⟨15655997566738, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15655997566738 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 1659025 (mod 8388608): B = 15656526049042 (mod 79164837199872), clock 43, endpoint 55856432621 + 282429536481 z. -/
def route2102 : Chain :=
  ⟨⟨15656526049042, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15656526049042 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 1659081 (mod 8388608): B = 15657054531346 (mod 79164837199872), clock 43, endpoint 18619439348 + 94143178827 z. -/
def route2103 : Chain :=
  ⟨⟨15657054531346, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15657054531346 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 1659094 (mod 8388608): B = 15657177214738 (mod 79164837199872), clock 43, endpoint 502728801554 + 2541865828329 z. -/
def route2104 : Chain :=
  ⟨⟨15657177214738, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15657177214738 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 1659204 (mod 8388608): B = 15658215304978 (mod 79164837199872), clock 43, endpoint 167587377698 + 847288609443 z. -/
def route2105 : Chain :=
  ⟨⟨15658215304978, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15658215304978 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 1659216 (mod 8388608): B = 15658328551186 (mod 79164837199872), clock 43, endpoint 167588589755 + 847288609443 z. -/
def route2106 : Chain :=
  ⟨⟨15658328551186, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15658328551186 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 1659450 (mod 8388608): B = 15660536852242 (mod 79164837199872), clock 43, endpoint 6207860180 + 31381059609 z. -/
def route2107 : Chain :=
  ⟨⟨15660536852242, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15660536852242 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 1659915 (mod 8388608): B = 15664925142802 (mod 79164837199872), clock 43, endpoint 167659192028 + 847288609443 z. -/
def route2108 : Chain :=
  ⟨⟨15664925142802, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15664925142802 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 1659949 (mod 8388608): B = 15665246007058 (mod 79164837199872), clock 43, endpoint 18629180687 + 94143178827 z. -/
def route2109 : Chain :=
  ⟨⟨15665246007058, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15665246007058 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 1660402 (mod 8388608): B = 15669521051410 (mod 79164837199872), clock 43, endpoint 18634264589 + 94143178827 z. -/
def route2110 : Chain :=
  ⟨⟨15669521051410, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15669521051410 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 1660604 (mod 8388608): B = 15671427362578 (mod 79164837199872), clock 43, endpoint 167728784240 + 847288609443 z. -/
def route2111 : Chain :=
  ⟨⟨15671427362578, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15671427362578 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 1660634 (mod 8388608): B = 15671710478098 (mod 79164837199872), clock 43, endpoint 6212289422 + 31381059609 z. -/
def route2112 : Chain :=
  ⟨⟨15671710478098, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15671710478098 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 1660752 (mod 8388608): B = 15672824065810 (mod 79164837199872), clock 43, endpoint 18638192549 + 94143178827 z. -/
def route2113 : Chain :=
  ⟨⟨15672824065810, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15672824065810 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 1661138 (mod 8388608): B = 15676466818834 (mod 79164837199872), clock 43, endpoint 167782720736 + 847288609443 z. -/
def route2114 : Chain :=
  ⟨⟨15676466818834, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15676466818834 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 1661235 (mod 8388608): B = 15677382225682 (mod 79164837199872), clock 43, endpoint 167792518190 + 847288609443 z. -/
def route2115 : Chain :=
  ⟨⟨15677382225682, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15677382225682 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 1661492 (mod 8388608): B = 15679807581970 (mod 79164837199872), clock 43, endpoint 503455429169 + 2541865828329 z. -/
def route2116 : Chain :=
  ⟨⟨15679807581970, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15679807581970 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 1661517 (mod 8388608): B = 15680043511570 (mod 79164837199872), clock 43, endpoint 2071864217 + 10460353203 z. -/
def route2117 : Chain :=
  ⟨⟨15680043511570, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15680043511570 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 1661624 (mod 8388608): B = 15681053290258 (mod 79164837199872), clock 43, endpoint 18647978780 + 94143178827 z. -/
def route2118 : Chain :=
  ⟨⟨15681053290258, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15681053290258 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 1661777 (mod 8388608): B = 15682497179410 (mod 79164837199872), clock 43, endpoint 55949087576 + 282429536481 z. -/
def route2119 : Chain :=
  ⟨⟨15682497179410, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15682497179410 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 1661966 (mod 8388608): B = 15684280807186 (mod 79164837199872), clock 43, endpoint 167866352606 + 847288609443 z. -/
def route2120 : Chain :=
  ⟨⟨15684280807186, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15684280807186 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 1662355 (mod 8388608): B = 15687951871762 (mod 79164837199872), clock 43, endpoint 55968547808 + 282429536481 z. -/
def route2121 : Chain :=
  ⟨⟨15687951871762, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15687951871762 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 1662448 (mod 8388608): B = 15688829529874 (mod 79164837199872), clock 43, endpoint 55971678953 + 282429536481 z. -/
def route2122 : Chain :=
  ⟨⟨15688829529874, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15688829529874 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 1662769 (mod 8388608): B = 15691858865938 (mod 79164837199872), clock 43, endpoint 6220276274 + 31381059609 z. -/
def route2123 : Chain :=
  ⟨⟨15691858865938, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15691858865938 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 1662785 (mod 8388608): B = 15692009860882 (mod 79164837199872), clock 43, endpoint 55983025145 + 282429536481 z. -/
def route2124 : Chain :=
  ⟨⟨15692009860882, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15692009860882 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 1662897 (mod 8388608): B = 15693066825490 (mod 79164837199872), clock 43, endpoint 6220755110 + 31381059609 z. -/
def route2125 : Chain :=
  ⟨⟨15693066825490, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15693066825490 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 1663231 (mod 8388608): B = 15696218844946 (mod 79164837199872), clock 43, endpoint 167994123518 + 847288609443 z. -/
def route2126 : Chain :=
  ⟨⟨15696218844946, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15696218844946 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 1663879 (mod 8388608): B = 15702334140178 (mod 79164837199872), clock 43, endpoint 56019858182 + 282429536481 z. -/
def route2127 : Chain :=
  ⟨⟨15702334140178, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15702334140178 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 1664011 (mod 8388608): B = 15703579848466 (mod 79164837199872), clock 43, endpoint 6224922488 + 31381059609 z. -/
def route2128 : Chain :=
  ⟨⟨15703579848466, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15703579848466 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 1664107 (mod 8388608): B = 15704485818130 (mod 79164837199872), clock 43, endpoint 504247810835 + 2541865828329 z. -/
def route2129 : Chain :=
  ⟨⟨15704485818130, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15704485818130 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 1664221 (mod 8388608): B = 15705561657106 (mod 79164837199872), clock 43, endpoint 6225708080 + 31381059609 z. -/
def route2130 : Chain :=
  ⟨⟨15705561657106, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15705561657106 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 1664317 (mod 8388608): B = 15706467626770 (mod 79164837199872), clock 43, endpoint 504311443787 + 2541865828329 z. -/
def route2131 : Chain :=
  ⟨⟨15706467626770, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15706467626770 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 1664908 (mod 8388608): B = 15712045002514 (mod 79164837199872), clock 43, endpoint 56054502785 + 282429536481 z. -/
def route2132 : Chain :=
  ⟨⟨15712045002514, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15712045002514 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 1665357 (mod 8388608): B = 15716282298130 (mod 79164837199872), clock 43, endpoint 18689873276 + 94143178827 z. -/
def route2133 : Chain :=
  ⟨⟨15716282298130, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15716282298130 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 1665442 (mod 8388608): B = 15717084458770 (mod 79164837199872), clock 43, endpoint 56072481617 + 282429536481 z. -/
def route2134 : Chain :=
  ⟨⟨15717084458770, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15717084458770 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 1665453 (mod 8388608): B = 15717188267794 (mod 79164837199872), clock 43, endpoint 18690950657 + 94143178827 z. -/
def route2135 : Chain :=
  ⟨⟨15717188267794, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15717188267794 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 1665535 (mod 8388608): B = 15717962116882 (mod 79164837199872), clock 43, endpoint 56075612762 + 282429536481 z. -/
def route2136 : Chain :=
  ⟨⟨15717962116882, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15717962116882 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 1665825 (mod 8388608): B = 15720698900242 (mod 79164837199872), clock 43, endpoint 56085376547 + 282429536481 z. -/
def route2137 : Chain :=
  ⟨⟨15720698900242, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15720698900242 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 1665923 (mod 8388608): B = 15721623744274 (mod 79164837199872), clock 43, endpoint 504798084290 + 2541865828329 z. -/
def route2138 : Chain :=
  ⟨⟨15721623744274, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15721623744274 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 1665988 (mod 8388608): B = 15722237161234 (mod 79164837199872), clock 43, endpoint 56090864468 + 282429536481 z. -/
def route2139 : Chain :=
  ⟨⟨15722237161234, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15722237161234 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 1666162 (mod 8388608): B = 15723879231250 (mod 79164837199872), clock 43, endpoint 56096722739 + 282429536481 z. -/
def route2140 : Chain :=
  ⟨⟨15723879231250, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15723879231250 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 1666217 (mod 8388608): B = 15724398276370 (mod 79164837199872), clock 43, endpoint 18699524831 + 94143178827 z. -/
def route2141 : Chain :=
  ⟨⟨15724398276370, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15724398276370 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 1666656 (mod 8388608): B = 15728541200146 (mod 79164837199872), clock 43, endpoint 6234817205 + 31381059609 z. -/
def route2142 : Chain :=
  ⟨⟨15728541200146, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15728541200146 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 1666971 (mod 8388608): B = 15731513913106 (mod 79164837199872), clock 43, endpoint 168371880995 + 847288609443 z. -/
def route2143 : Chain :=
  ⟨⟨15731513913106, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15731513913106 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 1667382 (mod 8388608): B = 15735392595730 (mod 79164837199872), clock 43, endpoint 56137797974 + 282429536481 z. -/
def route2144 : Chain :=
  ⟨⟨15735392595730, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15735392595730 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 1667437 (mod 8388608): B = 15735911640850 (mod 79164837199872), clock 43, endpoint 2079246287 + 10460353203 z. -/
def route2145 : Chain :=
  ⟨⟨15735911640850, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15735911640850 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 1668321 (mod 8388608): B = 15744254111506 (mod 79164837199872), clock 43, endpoint 56169412436 + 282429536481 z. -/
def route2146 : Chain :=
  ⟨⟨15744254111506, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15744254111506 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 1668919 (mod 8388608): B = 15749897547538 (mod 79164837199872), clock 43, endpoint 6243282893 + 31381059609 z. -/
def route2147 : Chain :=
  ⟨⟨15749897547538, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15749897547538 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 1669938 (mod 8388608): B = 15759514038034 (mod 79164837199872), clock 43, endpoint 168671561861 + 847288609443 z. -/
def route2148 : Chain :=
  ⟨⟨15759514038034, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15759514038034 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 1670173 (mod 8388608): B = 15761731776274 (mod 79164837199872), clock 43, endpoint 6247973999 + 31381059609 z. -/
def route2149 : Chain :=
  ⟨⟨15761731776274, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15761731776274 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 1670637 (mod 8388608): B = 15766110629650 (mod 79164837199872), clock 43, endpoint 18749129348 + 94143178827 z. -/
def route2150 : Chain :=
  ⟨⟨15766110629650, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15766110629650 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 1671567 (mod 8388608): B = 15774887210770 (mod 79164837199872), clock 43, endpoint 6253188833 + 31381059609 z. -/
def route2151 : Chain :=
  ⟨⟨15774887210770, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15774887210770 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 1671651 (mod 8388608): B = 15775679934226 (mod 79164837199872), clock 43, endpoint 168844582865 + 847288609443 z. -/
def route2152 : Chain :=
  ⟨⟨15775679934226, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15775679934226 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 1671750 (mod 8388608): B = 15776614215442 (mod 79164837199872), clock 43, endpoint 18761620259 + 94143178827 z. -/
def route2153 : Chain :=
  ⟨⟨15776614215442, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15776614215442 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 1671959 (mod 8388608): B = 15778586586898 (mod 79164837199872), clock 43, endpoint 18763965812 + 94143178827 z. -/
def route2154 : Chain :=
  ⟨⟨15778586586898, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15778586586898 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 1672029 (mod 8388608): B = 15779247189778 (mod 79164837199872), clock 43, endpoint 18764751404 + 94143178827 z. -/
def route2155 : Chain :=
  ⟨⟨15779247189778, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15779247189778 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 1672193 (mod 8388608): B = 15780794887954 (mod 79164837199872), clock 43, endpoint 2085176882 + 10460353203 z. -/
def route2156 : Chain :=
  ⟨⟨15780794887954, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15780794887954 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 1672311 (mod 8388608): B = 15781908475666 (mod 79164837199872), clock 43, endpoint 56303748650 + 282429536481 z. -/
def route2157 : Chain :=
  ⟨⟨15781908475666, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15781908475666 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 1672831 (mod 8388608): B = 15786815811346 (mod 79164837199872), clock 43, endpoint 18773752043 + 94143178827 z. -/
def route2158 : Chain :=
  ⟨⟨15786815811346, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15786815811346 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 1672969 (mod 8388608): B = 15788118142738 (mod 79164837199872), clock 43, endpoint 18775300781 + 94143178827 z. -/
def route2159 : Chain :=
  ⟨⟨15788118142738, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15788118142738 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 1673054 (mod 8388608): B = 15788920303378 (mod 79164837199872), clock 43, endpoint 56328764141 + 282429536481 z. -/
def route2160 : Chain :=
  ⟨⟨15788920303378, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15788920303378 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 1673100 (mod 8388608): B = 15789354413842 (mod 79164837199872), clock 43, endpoint 56330312879 + 282429536481 z. -/
def route2161 : Chain :=
  ⟨⟨15789354413842, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15789354413842 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 1673423 (mod 8388608): B = 15792402624274 (mod 79164837199872), clock 43, endpoint 18780395906 + 94143178827 z. -/
def route2162 : Chain :=
  ⟨⟨15792402624274, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15792402624274 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 1673561 (mod 8388608): B = 15793704955666 (mod 79164837199872), clock 43, endpoint 18781944644 + 94143178827 z. -/
def route2163 : Chain :=
  ⟨⟨15793704955666, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15793704955666 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 1673820 (mod 8388608): B = 15796149186322 (mod 79164837199872), clock 43, endpoint 56354554001 + 282429536481 z. -/
def route2164 : Chain :=
  ⟨⟨15796149186322, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15796149186322 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 1674002 (mod 8388608): B = 15797866753810 (mod 79164837199872), clock 43, endpoint 6262297958 + 31381059609 z. -/
def route2165 : Chain :=
  ⟨⟨15797866753810, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15797866753810 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 1674034 (mod 8388608): B = 15798168743698 (mod 79164837199872), clock 43, endpoint 169085277002 + 847288609443 z. -/
def route2166 : Chain :=
  ⟨⟨15798168743698, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15798168743698 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 1674666 (mod 8388608): B = 15804133043986 (mod 79164837199872), clock 43, endpoint 2088260642 + 10460353203 z. -/
def route2167 : Chain :=
  ⟨⟨15804133043986, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15804133043986 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 1674672 (mod 8388608): B = 15804189667090 (mod 79164837199872), clock 43, endpoint 169149717983 + 847288609443 z. -/
def route2168 : Chain :=
  ⟨⟨15804189667090, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15804189667090 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 1674973 (mod 8388608): B = 15807030259474 (mod 79164837199872), clock 43, endpoint 56393373467 + 282429536481 z. -/
def route2169 : Chain :=
  ⟨⟨15807030259474, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15807030259474 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 1675127 (mod 8388608): B = 15808483585810 (mod 79164837199872), clock 43, endpoint 18799519457 + 94143178827 z. -/
def route2170 : Chain :=
  ⟨⟨15808483585810, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15808483585810 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 1675264 (mod 8388608): B = 15809776480018 (mod 79164837199872), clock 43, endpoint 169209512750 + 847288609443 z. -/
def route2171 : Chain :=
  ⟨⟨15809776480018, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15809776480018 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 1675371 (mod 8388608): B = 15810786258706 (mod 79164837199872), clock 43, endpoint 18802257806 + 94143178827 z. -/
def route2172 : Chain :=
  ⟨⟨15810786258706, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15810786258706 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 1675422 (mod 8388608): B = 15811267555090 (mod 79164837199872), clock 43, endpoint 169225471487 + 847288609443 z. -/
def route2173 : Chain :=
  ⟨⟨15811267555090, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15811267555090 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 1675699 (mod 8388608): B = 15813881655058 (mod 79164837199872), clock 43, endpoint 507760349348 + 2541865828329 z. -/
def route2174 : Chain :=
  ⟨⟨15813881655058, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15813881655058 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 1675836 (mod 8388608): B = 15815174549266 (mod 79164837199872), clock 43, endpoint 169267287422 + 847288609443 z. -/
def route2175 : Chain :=
  ⟨⟨15815174549266, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15815174549266 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 1676030 (mod 8388608): B = 15817005362962 (mod 79164837199872), clock 43, endpoint 169286882330 + 847288609443 z. -/
def route2176 : Chain :=
  ⟨⟨15817005362962, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15817005362962 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 1676803 (mod 8388608): B = 15824300306194 (mod 79164837199872), clock 43, endpoint 169364958941 + 847288609443 z. -/
def route2177 : Chain :=
  ⟨⟨15824300306194, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15824300306194 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 1677163 (mod 8388608): B = 15827697692434 (mod 79164837199872), clock 43, endpoint 56467106876 + 282429536481 z. -/
def route2178 : Chain :=
  ⟨⟨15827697692434, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15827697692434 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 1678768 (mod 8388608): B = 15842844372754 (mod 79164837199872), clock 43, endpoint 169563433124 + 847288609443 z. -/
def route2179 : Chain :=
  ⟨⟨15842844372754, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15842844372754 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 1678945 (mod 8388608): B = 15844514754322 (mod 79164837199872), clock 43, endpoint 6280789295 + 31381059609 z. -/
def route2180 : Chain :=
  ⟨⟨15844514754322, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15844514754322 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 1679360 (mod 8388608): B = 15848431185682 (mod 79164837199872), clock 43, endpoint 169623227891 + 847288609443 z. -/
def route2181 : Chain :=
  ⟨⟨15848431185682, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15848431185682 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 1679490 (mod 8388608): B = 15849658019602 (mod 79164837199872), clock 43, endpoint 18848484278 + 94143178827 z. -/
def route2182 : Chain :=
  ⟨⟨15849658019602, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15849658019602 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 1679579 (mod 8388608): B = 15850497928978 (mod 79164837199872), clock 43, endpoint 56548449305 + 282429536481 z. -/
def route2183 : Chain :=
  ⟨⟨15850497928978, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15850497928978 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 1679817 (mod 8388608): B = 15852743978770 (mod 79164837199872), clock 43, endpoint 6284051372 + 31381059609 z. -/
def route2184 : Chain :=
  ⟨⟨15852743978770, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15852743978770 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 1679913 (mod 8388608): B = 15853649948434 (mod 79164837199872), clock 43, endpoint 56559694493 + 282429536481 z. -/
def route2185 : Chain :=
  ⟨⟨15853649948434, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15853649948434 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 1679986 (mod 8388608): B = 15854338862866 (mod 79164837199872), clock 43, endpoint 56562152276 + 282429536481 z. -/
def route2186 : Chain :=
  ⟨⟨15854338862866, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15854338862866 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 1680511 (mod 8388608): B = 15859293384466 (mod 79164837199872), clock 43, endpoint 6286647566 + 31381059609 z. -/
def route2187 : Chain :=
  ⟨⟨15859293384466, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15859293384466 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 1680515 (mod 8388608): B = 15859331133202 (mod 79164837199872), clock 43, endpoint 56579962763 + 282429536481 z. -/
def route2188 : Chain :=
  ⟨⟨15859331133202, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15859331133202 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 1680816 (mod 8388608): B = 15862171725586 (mod 79164837199872), clock 43, endpoint 509310872084 + 2541865828329 z. -/
def route2189 : Chain :=
  ⟨⟨15862171725586, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15862171725586 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 1681007 (mod 8388608): B = 15863974227730 (mod 79164837199872), clock 43, endpoint 6288503060 + 31381059609 z. -/
def route2190 : Chain :=
  ⟨⟨15863974227730, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15863974227730 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 1681043 (mod 8388608): B = 15864313966354 (mod 79164837199872), clock 43, endpoint 169793218757 + 847288609443 z. -/
def route2191 : Chain :=
  ⟨⟨15864313966354, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15864313966354 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 1681074 (mod 8388608): B = 15864606519058 (mod 79164837199872), clock 43, endpoint 6288753701 + 31381059609 z. -/
def route2192 : Chain :=
  ⟨⟨15864606519058, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15864606519058 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 1681246 (mod 8388608): B = 15866229714706 (mod 79164837199872), clock 43, endpoint 56604574235 + 282429536481 z. -/
def route2193 : Chain :=
  ⟨⟨15866229714706, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15866229714706 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 1681778 (mod 8388608): B = 15871250296594 (mod 79164837199872), clock 43, endpoint 18874161911 + 94143178827 z. -/
def route2194 : Chain :=
  ⟨⟨15871250296594, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15871250296594 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 1682473 (mod 8388608): B = 15877809139474 (mod 79164837199872), clock 43, endpoint 18881961716 + 94143178827 z. -/
def route2195 : Chain :=
  ⟨⟨15877809139474, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15877809139474 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 1682496 (mod 8388608): B = 15878026194706 (mod 79164837199872), clock 43, endpoint 2098024427 + 10460353203 z. -/
def route2196 : Chain :=
  ⟨⟨15878026194706, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15878026194706 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 1682500 (mod 8388608): B = 15878063943442 (mod 79164837199872), clock 43, endpoint 509821147691 + 2541865828329 z. -/
def route2197 : Chain :=
  ⟨⟨15878063943442, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15878063943442 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 1682542 (mod 8388608): B = 15878460305170 (mod 79164837199872), clock 43, endpoint 18882736085 + 94143178827 z. -/
def route2198 : Chain :=
  ⟨⟨15878460305170, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15878460305170 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 1683393 (mod 8388608): B = 15886491348754 (mod 79164837199872), clock 43, endpoint 56676859913 + 282429536481 z. -/
def route2199 : Chain :=
  ⟨⟨15886491348754, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15886491348754 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 1683719 (mod 8388608): B = 15889567870738 (mod 79164837199872), clock 43, endpoint 6298648418 + 31381059609 z. -/
def route2200 : Chain :=
  ⟨⟨15889567870738, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15889567870738 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 1683758 (mod 8388608): B = 15889935920914 (mod 79164837199872), clock 43, endpoint 1530607017998 + 7625597484987 z. -/
def route2201 : Chain :=
  ⟨⟨15889935920914, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15889935920914 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 1683822 (mod 8388608): B = 15890539900690 (mod 79164837199872), clock 43, endpoint 56691303581 + 282429536481 z. -/
def route2202 : Chain :=
  ⟨⟨15890539900690, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15890539900690 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 1683901 (mod 8388608): B = 15891285438226 (mod 79164837199872), clock 43, endpoint 18897987791 + 94143178827 z. -/
def route2203 : Chain :=
  ⟨⟨15891285438226, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15891285438226 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 1684041 (mod 8388608): B = 15892606643986 (mod 79164837199872), clock 43, endpoint 18899558975 + 94143178827 z. -/
def route2204 : Chain :=
  ⟨⟨15892606643986, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15892606643986 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 1684379 (mod 8388608): B = 15895796412178 (mod 79164837199872), clock 43, endpoint 56710056782 + 282429536481 z. -/
def route2205 : Chain :=
  ⟨⟨15895796412178, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15895796412178 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 1684385 (mod 8388608): B = 15895853035282 (mod 79164837199872), clock 43, endpoint 170130776375 + 847288609443 z. -/
def route2206 : Chain :=
  ⟨⟨15895853035282, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15895853035282 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 1684626 (mod 8388608): B = 15898127396626 (mod 79164837199872), clock 43, endpoint 6302041427 + 31381059609 z. -/
def route2207 : Chain :=
  ⟨⟨15898127396626, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15898127396626 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 1684735 (mod 8388608): B = 15899156049682 (mod 79164837199872), clock 43, endpoint 18907347557 + 94143178827 z. -/
def route2208 : Chain :=
  ⟨⟨15899156049682, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15899156049682 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 1685243 (mod 8388608): B = 15903950139154 (mod 79164837199872), clock 43, endpoint 170217438383 + 847288609443 z. -/
def route2209 : Chain :=
  ⟨⟨15903950139154, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15903950139154 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 1685389 (mod 8388608): B = 15905327968018 (mod 79164837199872), clock 43, endpoint 2101631915 + 10460353203 z. -/
def route2210 : Chain :=
  ⟨⟨15905327968018, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15905327968018 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 1685505 (mod 8388608): B = 15906422681362 (mod 79164837199872), clock 43, endpoint 18915989069 + 94143178827 z. -/
def route2211 : Chain :=
  ⟨⟨15906422681362, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15906422681362 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 1685655 (mod 8388608): B = 15907838258962 (mod 79164837199872), clock 43, endpoint 510777156926 + 2541865828329 z. -/
def route2212 : Chain :=
  ⟨⟨15907838258962, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15907838258962 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 1685745 (mod 8388608): B = 15908687605522 (mod 79164837199872), clock 43, endpoint 18918682526 + 94143178827 z. -/
def route2213 : Chain :=
  ⟨⟨15908687605522, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15908687605522 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 1686651 (mod 8388608): B = 15917237694226 (mod 79164837199872), clock 43, endpoint 18928850330 + 94143178827 z. -/
def route2214 : Chain :=
  ⟨⟨15917237694226, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15917237694226 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 1686785 (mod 8388608): B = 15918502276882 (mod 79164837199872), clock 43, endpoint 56791062530 + 282429536481 z. -/
def route2215 : Chain :=
  ⟨⟨15918502276882, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15918502276882 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 1687262 (mod 8388608): B = 15923003813650 (mod 79164837199872), clock 43, endpoint 170421366818 + 847288609443 z. -/
def route2216 : Chain :=
  ⟨⟨15923003813650, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15923003813650 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 1687265 (mod 8388608): B = 15923032125202 (mod 79164837199872), clock 43, endpoint 6311913698 + 31381059609 z. -/
def route2217 : Chain :=
  ⟨⟨15923032125202, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15923032125202 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 1687329 (mod 8388608): B = 15923636104978 (mod 79164837199872), clock 43, endpoint 56809378046 + 282429536481 z. -/
def route2218 : Chain :=
  ⟨⟨15923636104978, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15923636104978 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 1687346 (mod 8388608): B = 15923796537106 (mod 79164837199872), clock 43, endpoint 18936650135 + 94143178827 z. -/
def route2219 : Chain :=
  ⟨⟨15923796537106, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15923796537106 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 1687787 (mod 8388608): B = 15927958335250 (mod 79164837199872), clock 43, endpoint 6313866455 + 31381059609 z. -/
def route2220 : Chain :=
  ⟨⟨15927958335250, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15927958335250 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 1688007 (mod 8388608): B = 15930034515730 (mod 79164837199872), clock 43, endpoint 18944068367 + 94143178827 z. -/
def route2221 : Chain :=
  ⟨⟨15930034515730, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15930034515730 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 1688233 (mod 8388608): B = 15932167319314 (mod 79164837199872), clock 43, endpoint 56839814120 + 282429536481 z. -/
def route2222 : Chain :=
  ⟨⟨15932167319314, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15932167319314 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 1688511 (mod 8388608): B = 15934790856466 (mod 79164837199872), clock 43, endpoint 56849173886 + 282429536481 z. -/
def route2223 : Chain :=
  ⟨⟨15934790856466, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15934790856466 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 1688724 (mod 8388608): B = 15936800976658 (mod 79164837199872), clock 43, endpoint 170569035650 + 847288609443 z. -/
def route2224 : Chain :=
  ⟨⟨15936800976658, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15936800976658 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 1688895 (mod 8388608): B = 15938414735122 (mod 79164837199872), clock 43, endpoint 56862102485 + 282429536481 z. -/
def route2225 : Chain :=
  ⟨⟨15938414735122, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15938414735122 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 1688986 (mod 8388608): B = 15939273518866 (mod 79164837199872), clock 43, endpoint 56865166292 + 282429536481 z. -/
def route2226 : Chain :=
  ⟨⟨15939273518866, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15939273518866 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 1689611 (mod 8388608): B = 15945171758866 (mod 79164837199872), clock 43, endpoint 18962069645 + 94143178827 z. -/
def route2227 : Chain :=
  ⟨⟨15945171758866, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15945171758866 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 1689751 (mod 8388608): B = 15946492964626 (mod 79164837199872), clock 43, endpoint 512018302349 + 2541865828329 z. -/
def route2228 : Chain :=
  ⟨⟨15946492964626, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15946492964626 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 1689923 (mod 8388608): B = 15948116160274 (mod 79164837199872), clock 43, endpoint 18965571140 + 94143178827 z. -/
def route2229 : Chain :=
  ⟨⟨15948116160274, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15948116160274 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 1690198 (mod 8388608): B = 15950711385874 (mod 79164837199872), clock 43, endpoint 170717916539 + 847288609443 z. -/
def route2230 : Chain :=
  ⟨⟨15950711385874, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15950711385874 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 1690515 (mod 8388608): B = 15953702973202 (mod 79164837199872), clock 43, endpoint 18972215003 + 94143178827 z. -/
def route2231 : Chain :=
  ⟨⟨15953702973202, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15953702973202 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 1690793 (mod 8388608): B = 15956326510354 (mod 79164837199872), clock 43, endpoint 18975334925 + 94143178827 z. -/
def route2232 : Chain :=
  ⟨⟨15956326510354, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15956326510354 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 1691206 (mod 8388608): B = 15960224067346 (mod 79164837199872), clock 43, endpoint 56939909750 + 282429536481 z. -/
def route2233 : Chain :=
  ⟨⟨15960224067346, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15960224067346 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 1691489 (mod 8388608): B = 15962894790418 (mod 79164837199872), clock 43, endpoint 18983145953 + 94143178827 z. -/
def route2234 : Chain :=
  ⟨⟨15962894790418, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15962894790418 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 1692116 (mod 8388608): B = 15968811904786 (mod 79164837199872), clock 43, endpoint 170911643501 + 847288609443 z. -/
def route2235 : Chain :=
  ⟨⟨15968811904786, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15968811904786 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 1692350 (mod 8388608): B = 15971020205842 (mod 79164837199872), clock 43, endpoint 2110312082 + 10460353203 z. -/
def route2236 : Chain :=
  ⟨⟨15971020205842, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15971020205842 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 1692905 (mod 8388608): B = 15976257842962 (mod 79164837199872), clock 43, endpoint 6333012452 + 31381059609 z. -/
def route2237 : Chain :=
  ⟨⟨15976257842962, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15976257842962 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 1692943 (mod 8388608): B = 15976616455954 (mod 79164837199872), clock 43, endpoint 6333154607 + 31381059609 z. -/
def route2238 : Chain :=
  ⟨⟨15976616455954, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15976616455954 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 1693163 (mod 8388608): B = 15978692636434 (mod 79164837199872), clock 43, endpoint 19001932823 + 94143178827 z. -/
def route2239 : Chain :=
  ⟨⟨15978692636434, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15978692636434 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 1693297 (mod 8388608): B = 15979957219090 (mod 79164837199872), clock 43, endpoint 171030930023 + 847288609443 z. -/
def route2240 : Chain :=
  ⟨⟨15979957219090, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15979957219090 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 1693395 (mod 8388608): B = 15980882063122 (mod 79164837199872), clock 43, endpoint 57013609493 + 282429536481 z. -/
def route2241 : Chain :=
  ⟨⟨15980882063122, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15980882063122 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 1693462 (mod 8388608): B = 15981514354450 (mod 79164837199872), clock 43, endpoint 6335096141 + 31381059609 z. -/
def route2242 : Chain :=
  ⟨⟨15981514354450, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15981514354450 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 1693888 (mod 8388608): B = 15985534594834 (mod 79164837199872), clock 43, endpoint 171090623783 + 847288609443 z. -/
def route2243 : Chain :=
  ⟨⟨15985534594834, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15985534594834 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 1693983 (mod 8388608): B = 15986431127314 (mod 79164837199872), clock 43, endpoint 2112348386 + 10460353203 z. -/
def route2244 : Chain :=
  ⟨⟨15986431127314, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15986431127314 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 1694062 (mod 8388608): B = 15987176664850 (mod 79164837199872), clock 43, endpoint 171108198596 + 847288609443 z. -/
def route2245 : Chain :=
  ⟨⟨15987176664850, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15987176664850 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 1694080 (mod 8388608): B = 15987346534162 (mod 79164837199872), clock 43, endpoint 513330050045 + 2541865828329 z. -/
def route2246 : Chain :=
  ⟨⟨15987346534162, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15987346534162 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 1694881 (mod 8388608): B = 15994905718546 (mod 79164837199872), clock 43, endpoint 57063640475 + 282429536481 z. -/
def route2247 : Chain :=
  ⟨⟨15994905718546, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15994905718546 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 1695756 (mod 8388608): B = 16003163254546 (mod 79164837199872), clock 43, endpoint 171279300512 + 847288609443 z. -/
def route2248 : Chain :=
  ⟨⟨16003163254546, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16003163254546 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 1696020 (mod 8388608): B = 16005654671122 (mod 79164837199872), clock 43, endpoint 171305965745 + 847288609443 z. -/
def route2249 : Chain :=
  ⟨⟨16005654671122, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16005654671122 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 1696225 (mod 8388608): B = 16007589293842 (mod 79164837199872), clock 43, endpoint 19036296857 + 94143178827 z. -/
def route2250 : Chain :=
  ⟨⟨16007589293842, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16007589293842 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 1696344 (mod 8388608): B = 16008712318738 (mod 79164837199872), clock 43, endpoint 171338691260 + 847288609443 z. -/
def route2251 : Chain :=
  ⟨⟨16008712318738, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16008712318738 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 1696884 (mod 8388608): B = 16013808398098 (mod 79164837199872), clock 43, endpoint 19043692643 + 94143178827 z. -/
def route2252 : Chain :=
  ⟨⟨16013808398098, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16013808398098 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 1697291 (mod 8388608): B = 16017649331986 (mod 79164837199872), clock 43, endpoint 6349420100 + 31381059609 z. -/
def route2253 : Chain :=
  ⟨⟨16017649331986, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16017649331986 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 1697302 (mod 8388608): B = 16017753141010 (mod 79164837199872), clock 43, endpoint 19048383749 + 94143178827 z. -/
def route2254 : Chain :=
  ⟨⟨16017753141010, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16017753141010 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 1697501 (mod 8388608): B = 16019631140626 (mod 79164837199872), clock 43, endpoint 6350205692 + 31381059609 z. -/
def route2255 : Chain :=
  ⟨⟨16019631140626, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16019631140626 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 1697737 (mod 8388608): B = 16021858316050 (mod 79164837199872), clock 43, endpoint 57159796925 + 282429536481 z. -/
def route2256 : Chain :=
  ⟨⟨16021858316050, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16021858316050 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 1697889 (mod 8388608): B = 16023292768018 (mod 79164837199872), clock 43, endpoint 6351657167 + 31381059609 z. -/
def route2257 : Chain :=
  ⟨⟨16023292768018, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16023292768018 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 1698119 (mod 8388608): B = 16025463320338 (mod 79164837199872), clock 43, endpoint 57172658186 + 282429536481 z. -/
def route2258 : Chain :=
  ⟨⟨16025463320338, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16025463320338 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 1698785 (mod 8388608): B = 16031748484882 (mod 79164837199872), clock 43, endpoint 171585243668 + 847288609443 z. -/
def route2259 : Chain :=
  ⟨⟨16031748484882, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16031748484882 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 1699290 (mod 8388608): B = 16036514262802 (mod 79164837199872), clock 43, endpoint 57212083676 + 282429536481 z. -/
def route2260 : Chain :=
  ⟨⟨16036514262802, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16036514262802 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 1699499 (mod 8388608): B = 16038486634258 (mod 79164837199872), clock 43, endpoint 57219120335 + 282429536481 z. -/
def route2261 : Chain :=
  ⟨⟨16038486634258, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16038486634258 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 1699567 (mod 8388608): B = 16039128362770 (mod 79164837199872), clock 43, endpoint 19073803259 + 94143178827 z. -/
def route2262 : Chain :=
  ⟨⟨16039128362770, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16039128362770 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 1699693 (mod 8388608): B = 16040317447954 (mod 79164837199872), clock 43, endpoint 2119468592 + 10460353203 z. -/
def route2263 : Chain :=
  ⟨⟨16040317447954, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16040317447954 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 1699808 (mod 8388608): B = 16041402724114 (mod 79164837199872), clock 43, endpoint 19076507939 + 94143178827 z. -/
def route2264 : Chain :=
  ⟨⟨16041402724114, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16041402724114 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 1699859 (mod 8388608): B = 16041884020498 (mod 79164837199872), clock 43, endpoint 57231240896 + 282429536481 z. -/
def route2265 : Chain :=
  ⟨⟨16041884020498, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16041884020498 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 1699980 (mod 8388608): B = 16043025919762 (mod 79164837199872), clock 43, endpoint 171705944252 + 847288609443 z. -/
def route2266 : Chain :=
  ⟨⟨16043025919762, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16043025919762 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 1700398 (mod 8388608): B = 16046970662674 (mod 79164837199872), clock 43, endpoint 171748164206 + 847288609443 z. -/
def route2267 : Chain :=
  ⟨⟨16046970662674, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16046970662674 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 1700739 (mod 8388608): B = 16050188742418 (mod 79164837199872), clock 43, endpoint 171782606798 + 847288609443 z. -/
def route2268 : Chain :=
  ⟨⟨16050188742418, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16050188742418 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 1700823 (mod 8388608): B = 16050981465874 (mod 79164837199872), clock 43, endpoint 171791091191 + 847288609443 z. -/
def route2269 : Chain :=
  ⟨⟨16050981465874, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16050981465874 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 1700922 (mod 8388608): B = 16051915747090 (mod 79164837199872), clock 43, endpoint 19089010073 + 94143178827 z. -/
def route2270 : Chain :=
  ⟨⟨16051915747090, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16051915747090 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 1701140 (mod 8388608): B = 16053973053202 (mod 79164837199872), clock 43, endpoint 171823109672 + 847288609443 z. -/
def route2271 : Chain :=
  ⟨⟨16053973053202, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16053973053202 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 1701225 (mod 8388608): B = 16054775213842 (mod 79164837199872), clock 43, endpoint 6364136855 + 31381059609 z. -/
def route2272 : Chain :=
  ⟨⟨16054775213842, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16054775213842 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 1702106 (mod 8388608): B = 16063089372946 (mod 79164837199872), clock 43, endpoint 19102297799 + 94143178827 z. -/
def route2273 : Chain :=
  ⟨⟨16063089372946, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16063089372946 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 1702107 (mod 8388608): B = 16063098810130 (mod 79164837199872), clock 43, endpoint 19102309022 + 94143178827 z. -/
def route2274 : Chain :=
  ⟨⟨16063098810130, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16063098810130 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 1702350 (mod 8388608): B = 16065392045842 (mod 79164837199872), clock 43, endpoint 19105036148 + 94143178827 z. -/
def route2275 : Chain :=
  ⟨⟨16065392045842, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16065392045842 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 1702610 (mod 8388608): B = 16067845713682 (mod 79164837199872), clock 43, endpoint 57323862182 + 282429536481 z. -/
def route2276 : Chain :=
  ⟨⟨16067845713682, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16067845713682 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 1702698 (mod 8388608): B = 16068676185874 (mod 79164837199872), clock 43, endpoint 19108941662 + 94143178827 z. -/
def route2277 : Chain :=
  ⟨⟨16068676185874, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16068676185874 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

/-- n = 1702872 (mod 8388608): B = 16070318255890 (mod 79164837199872), clock 43, endpoint 19110894419 + 94143178827 z. -/
def route2278 : Chain :=
  ⟨⟨16070318255890, 79164837199872⟩, 43, [], 43⟩

theorem line2278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16070318255890 79164837199872 :=
  path (face J) hinv route2278 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23C
