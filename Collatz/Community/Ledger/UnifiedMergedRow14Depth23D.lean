import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 D: 2278 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23D
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1703241 (mod 8388608): B = 16073800576786 (mod 79164837199872), clock 43, endpoint 172035320492 + 847288609443 z. -/
def route0 : Chain :=
  ⟨⟨16073800576786, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16073800576786 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1703328 (mod 8388608): B = 16074621611794 (mod 79164837199872), clock 43, endpoint 57348035966 + 282429536481 z. -/
def route1 : Chain :=
  ⟨⟨16074621611794, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16074621611794 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1703568 (mod 8388608): B = 16076886535954 (mod 79164837199872), clock 43, endpoint 19118705447 + 94143178827 z. -/
def route2 : Chain :=
  ⟨⟨16076886535954, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16076886535954 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1703758 (mod 8388608): B = 16078679600914 (mod 79164837199872), clock 43, endpoint 57362513303 + 282429536481 z. -/
def route3 : Chain :=
  ⟨⟨16078679600914, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16078679600914 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1703794 (mod 8388608): B = 16079019339538 (mod 79164837199872), clock 43, endpoint 57363725360 + 282429536481 z. -/
def route4 : Chain :=
  ⟨⟨16079019339538, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16079019339538 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1703934 (mod 8388608): B = 16080340545298 (mod 79164837199872), clock 43, endpoint 57368438912 + 282429536481 z. -/
def route5 : Chain :=
  ⟨⟨16080340545298, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16080340545298 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1704402 (mod 8388608): B = 16084757147410 (mod 79164837199872), clock 43, endpoint 172152586919 + 847288609443 z. -/
def route6 : Chain :=
  ⟨⟨16084757147410, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16084757147410 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1704617 (mod 8388608): B = 16086786141970 (mod 79164837199872), clock 43, endpoint 57391434308 + 282429536481 z. -/
def route7 : Chain :=
  ⟨⟨16086786141970, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16086786141970 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1704752 (mod 8388608): B = 16088060161810 (mod 79164837199872), clock 43, endpoint 19131993173 + 94143178827 z. -/
def route8 : Chain :=
  ⟨⟨16088060161810, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16088060161810 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1705659 (mod 8388608): B = 16096619687698 (mod 79164837199872), clock 43, endpoint 19142172200 + 94143178827 z. -/
def route9 : Chain :=
  ⟨⟨16096619687698, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16096619687698 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1705727 (mod 8388608): B = 16097261416210 (mod 79164837199872), clock 43, endpoint 19142935346 + 94143178827 z. -/
def route10 : Chain :=
  ⟨⟨16097261416210, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16097261416210 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1705833 (mod 8388608): B = 16098261757714 (mod 79164837199872), clock 43, endpoint 6381374987 + 31381059609 z. -/
def route11 : Chain :=
  ⟨⟨16098261757714, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16098261757714 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1706426 (mod 8388608): B = 16103858007826 (mod 79164837199872), clock 43, endpoint 19150780043 + 94143178827 z. -/
def route12 : Chain :=
  ⟨⟨16103858007826, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16103858007826 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1706738 (mod 8388608): B = 16106802409234 (mod 79164837199872), clock 43, endpoint 19154281538 + 94143178827 z. -/
def route13 : Chain :=
  ⟨⟨16106802409234, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16106802409234 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1706770 (mod 8388608): B = 16107104399122 (mod 79164837199872), clock 43, endpoint 172391765987 + 847288609443 z. -/
def route14 : Chain :=
  ⟨⟨16107104399122, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16107104399122 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1707120 (mod 8388608): B = 16110407413522 (mod 79164837199872), clock 43, endpoint 172427117618 + 847288609443 z. -/
def route15 : Chain :=
  ⟨⟨16110407413522, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16110407413522 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1707188 (mod 8388608): B = 16111049142034 (mod 79164837199872), clock 43, endpoint 19159331771 + 94143178827 z. -/
def route16 : Chain :=
  ⟨⟨16111049142034, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16111049142034 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1707677 (mod 8388608): B = 16115663925010 (mod 79164837199872), clock 43, endpoint 172483377230 + 847288609443 z. -/
def route17 : Chain :=
  ⟨⟨16115663925010, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16115663925010 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1707678 (mod 8388608): B = 16115673362194 (mod 79164837199872), clock 43, endpoint 172483478225 + 847288609443 z. -/
def route18 : Chain :=
  ⟨⟨16115673362194, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16115673362194 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1707753 (mod 8388608): B = 16116381150994 (mod 79164837199872), clock 43, endpoint 19165672622 + 94143178827 z. -/
def route19 : Chain :=
  ⟨⟨16116381150994, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16116381150994 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1707795 (mod 8388608): B = 16116777512722 (mod 79164837199872), clock 43, endpoint 517485887318 + 2541865828329 z. -/
def route20 : Chain :=
  ⟨⟨16116777512722, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16116777512722 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1707940 (mod 8388608): B = 16118145904402 (mod 79164837199872), clock 43, endpoint 172509941450 + 847288609443 z. -/
def route21 : Chain :=
  ⟨⟨16118145904402, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16118145904402 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1708225 (mod 8388608): B = 16120835501842 (mod 79164837199872), clock 43, endpoint 57512909261 + 282429536481 z. -/
def route22 : Chain :=
  ⟨⟨16120835501842, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16120835501842 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 1708736 (mod 8388608): B = 16125657902866 (mod 79164837199872), clock 43, endpoint 57530113724 + 282429536481 z. -/
def route23 : Chain :=
  ⟨⟨16125657902866, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16125657902866 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 1708890 (mod 8388608): B = 16127111229202 (mod 79164837199872), clock 43, endpoint 57535298630 + 282429536481 z. -/
def route24 : Chain :=
  ⟨⟨16127111229202, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16127111229202 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 1709294 (mod 8388608): B = 16130923851538 (mod 79164837199872), clock 43, endpoint 57548900594 + 282429536481 z. -/
def route25 : Chain :=
  ⟨⟨16130923851538, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16130923851538 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 1709310 (mod 8388608): B = 16131074846482 (mod 79164837199872), clock 43, endpoint 172648317854 + 847288609443 z. -/
def route26 : Chain :=
  ⟨⟨16131074846482, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16131074846482 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 1709337 (mod 8388608): B = 16131329650450 (mod 79164837199872), clock 43, endpoint 2131494383 + 10460353203 z. -/
def route27 : Chain :=
  ⟨⟨16131329650450, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16131329650450 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 1709438 (mod 8388608): B = 16132282806034 (mod 79164837199872), clock 43, endpoint 172661246450 + 847288609443 z. -/
def route28 : Chain :=
  ⟨⟨16132282806034, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16132282806034 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 1710250 (mod 8388608): B = 16139945799442 (mod 79164837199872), clock 43, endpoint 172743262247 + 847288609443 z. -/
def route29 : Chain :=
  ⟨⟨16139945799442, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16139945799442 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 1710894 (mod 8388608): B = 16146023345938 (mod 79164837199872), clock 43, endpoint 57602769752 + 282429536481 z. -/
def route30 : Chain :=
  ⟨⟨16146023345938, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16146023345938 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 1711000 (mod 8388608): B = 16147023687442 (mod 79164837199872), clock 43, endpoint 57606338585 + 282429536481 z. -/
def route31 : Chain :=
  ⟨⟨16147023687442, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16147023687442 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 1711036 (mod 8388608): B = 16147363426066 (mod 79164837199872), clock 43, endpoint 518467955753 + 2541865828329 z. -/
def route32 : Chain :=
  ⟨⟨16147363426066, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16147363426066 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 1711086 (mod 8388608): B = 16147835285266 (mod 79164837199872), clock 43, endpoint 172827702155 + 847288609443 z. -/
def route33 : Chain :=
  ⟨⟨16147835285266, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16147835285266 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 1711227 (mod 8388608): B = 16149165928210 (mod 79164837199872), clock 43, endpoint 19204660424 + 94143178827 z. -/
def route34 : Chain :=
  ⟨⟨16149165928210, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16149165928210 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 1711358 (mod 8388608): B = 16150402199314 (mod 79164837199872), clock 43, endpoint 57618391808 + 282429536481 z. -/
def route35 : Chain :=
  ⟨⟨16150402199314, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16150402199314 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 1711486 (mod 8388608): B = 16151610158866 (mod 79164837199872), clock 43, endpoint 57622701341 + 282429536481 z. -/
def route36 : Chain :=
  ⟨⟨16151610158866, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16151610158866 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 1712031 (mod 8388608): B = 16156753424146 (mod 79164837199872), clock 43, endpoint 19213683509 + 94143178827 z. -/
def route37 : Chain :=
  ⟨⟨16156753424146, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16156753424146 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 1713128 (mod 8388608): B = 16167106014994 (mod 79164837199872), clock 43, endpoint 173033953694 + 847288609443 z. -/
def route38 : Chain :=
  ⟨⟨16167106014994, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16167106014994 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 1713629 (mod 8388608): B = 16171834044178 (mod 79164837199872), clock 43, endpoint 19231617449 + 94143178827 z. -/
def route39 : Chain :=
  ⟨⟨16171834044178, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16171834044178 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 1713907 (mod 8388608): B = 16174457581330 (mod 79164837199872), clock 43, endpoint 19234737371 + 94143178827 z. -/
def route40 : Chain :=
  ⟨⟨16174457581330, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16174457581330 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 1714032 (mod 8388608): B = 16175637229330 (mod 79164837199872), clock 43, endpoint 173125261919 + 847288609443 z. -/
def route41 : Chain :=
  ⟨⟨16175637229330, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16175637229330 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 1714847 (mod 8388608): B = 16183328534290 (mod 79164837199872), clock 43, endpoint 19245286748 + 94143178827 z. -/
def route42 : Chain :=
  ⟨⟨16183328534290, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16183328534290 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 1714848 (mod 8388608): B = 16183337971474 (mod 79164837199872), clock 43, endpoint 19245297971 + 94143178827 z. -/
def route43 : Chain :=
  ⟨⟨16183337971474, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16183337971474 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 1714920 (mod 8388608): B = 16184017448722 (mod 79164837199872), clock 43, endpoint 57738318023 + 282429536481 z. -/
def route44 : Chain :=
  ⟨⟨16184017448722, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16184017448722 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 1715295 (mod 8388608): B = 16187556392722 (mod 79164837199872), clock 43, endpoint 2138923838 + 10460353203 z. -/
def route45 : Chain :=
  ⟨⟨16187556392722, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16187556392722 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 1715316 (mod 8388608): B = 16187754573586 (mod 79164837199872), clock 43, endpoint 57751650641 + 282429536481 z. -/
def route46 : Chain :=
  ⟨⟨16187754573586, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16187754573586 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 1715785 (mod 8388608): B = 16192180612882 (mod 79164837199872), clock 43, endpoint 173302323113 + 847288609443 z. -/
def route47 : Chain :=
  ⟨⟨16192180612882, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16192180612882 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 1715940 (mod 8388608): B = 16193643376402 (mod 79164837199872), clock 43, endpoint 173317978835 + 847288609443 z. -/
def route48 : Chain :=
  ⟨⟨16193643376402, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16193643376402 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 1716054 (mod 8388608): B = 16194719215378 (mod 79164837199872), clock 43, endpoint 6419610866 + 31381059609 z. -/
def route49 : Chain :=
  ⟨⟨16194719215378, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16194719215378 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 1716336 (mod 8388608): B = 16197380501266 (mod 79164837199872), clock 43, endpoint 57785992229 + 282429536481 z. -/
def route50 : Chain :=
  ⟨⟨16197380501266, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16197380501266 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 1716475 (mod 8388608): B = 16198692269842 (mod 79164837199872), clock 43, endpoint 57790672112 + 282429536481 z. -/
def route51 : Chain :=
  ⟨⟨16198692269842, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16198692269842 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 1716622 (mod 8388608): B = 16200079535890 (mod 79164837199872), clock 43, endpoint 19265207114 + 94143178827 z. -/
def route52 : Chain :=
  ⟨⟨16200079535890, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16200079535890 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 1716724 (mod 8388608): B = 16201042128658 (mod 79164837199872), clock 43, endpoint 173397166499 + 847288609443 z. -/
def route53 : Chain :=
  ⟨⟨16201042128658, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16201042128658 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 1716961 (mod 8388608): B = 16203278741266 (mod 79164837199872), clock 43, endpoint 6423003875 + 31381059609 z. -/
def route54 : Chain :=
  ⟨⟨16203278741266, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16203278741266 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 1718319 (mod 8388608): B = 16216094437138 (mod 79164837199872), clock 43, endpoint 714231560 + 3486784401 z. -/
def route55 : Chain :=
  ⟨⟨16216094437138, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16216094437138 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 1718465 (mod 8388608): B = 16217472266002 (mod 79164837199872), clock 43, endpoint 173573015636 + 847288609443 z. -/
def route56 : Chain :=
  ⟨⟨16217472266002, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16217472266002 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 1718516 (mod 8388608): B = 16217953562386 (mod 79164837199872), clock 43, endpoint 173578166873 + 847288609443 z. -/
def route57 : Chain :=
  ⟨⟨16217953562386, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16217953562386 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 1718734 (mod 8388608): B = 16220010868498 (mod 79164837199872), clock 43, endpoint 6429636515 + 31381059609 z. -/
def route58 : Chain :=
  ⟨⟨16220010868498, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16220010868498 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 1719086 (mod 8388608): B = 16223332757266 (mod 79164837199872), clock 43, endpoint 57878579846 + 282429536481 z. -/
def route59 : Chain :=
  ⟨⟨16223332757266, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16223332757266 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 1719254 (mod 8388608): B = 16224918204178 (mod 79164837199872), clock 43, endpoint 173652708323 + 847288609443 z. -/
def route60 : Chain :=
  ⟨⟨16224918204178, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16224918204178 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 1719689 (mod 8388608): B = 16229023379218 (mod 79164837199872), clock 43, endpoint 19299627263 + 94143178827 z. -/
def route61 : Chain :=
  ⟨⟨16229023379218, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16229023379218 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 1719775 (mod 8388608): B = 16229834977042 (mod 79164837199872), clock 43, endpoint 57901777256 + 282429536481 z. -/
def route62 : Chain :=
  ⟨⟨16229834977042, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16229834977042 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 1719858 (mod 8388608): B = 16230618263314 (mod 79164837199872), clock 43, endpoint 173713715147 + 847288609443 z. -/
def route63 : Chain :=
  ⟨⟨16230618263314, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16230618263314 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 1719871 (mod 8388608): B = 16230740946706 (mod 79164837199872), clock 43, endpoint 19301669801 + 94143178827 z. -/
def route64 : Chain :=
  ⟨⟨16230740946706, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16230740946706 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 1720106 (mod 8388608): B = 16232958684946 (mod 79164837199872), clock 43, endpoint 19304307146 + 94143178827 z. -/
def route65 : Chain :=
  ⟨⟨16232958684946, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16232958684946 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 1720383 (mod 8388608): B = 16235572784914 (mod 79164837199872), clock 43, endpoint 19307415845 + 94143178827 z. -/
def route66 : Chain :=
  ⟨⟨16235572784914, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16235572784914 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 1720432 (mod 8388608): B = 16236035206930 (mod 79164837199872), clock 43, endpoint 57923897276 + 282429536481 z. -/
def route67 : Chain :=
  ⟨⟨16236035206930, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16236035206930 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 1720468 (mod 8388608): B = 16236374945554 (mod 79164837199872), clock 43, endpoint 173775327995 + 847288609443 z. -/
def route68 : Chain :=
  ⟨⟨16236374945554, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16236374945554 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 1720586 (mod 8388608): B = 16237488533266 (mod 79164837199872), clock 43, endpoint 6436564688 + 31381059609 z. -/
def route69 : Chain :=
  ⟨⟨16237488533266, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16237488533266 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 1720626 (mod 8388608): B = 16237866020626 (mod 79164837199872), clock 43, endpoint 521373860201 + 2541865828329 z. -/
def route70 : Chain :=
  ⟨⟨16237866020626, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16237866020626 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 1720687 (mod 8388608): B = 16238441688850 (mod 79164837199872), clock 43, endpoint 715215836 + 3486784401 z. -/
def route71 : Chain :=
  ⟨⟨16238441688850, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16238441688850 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 1720873 (mod 8388608): B = 16240197005074 (mod 79164837199872), clock 43, endpoint 19312914989 + 94143178827 z. -/
def route72 : Chain :=
  ⟨⟨16240197005074, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16240197005074 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 1721012 (mod 8388608): B = 16241508773650 (mod 79164837199872), clock 43, endpoint 57943424846 + 282429536481 z. -/
def route73 : Chain :=
  ⟨⟨16241508773650, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16241508773650 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 1721293 (mod 8388608): B = 16244160622354 (mod 79164837199872), clock 43, endpoint 19317628541 + 94143178827 z. -/
def route74 : Chain :=
  ⟨⟨16244160622354, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16244160622354 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 1721505 (mod 8388608): B = 16246161305362 (mod 79164837199872), clock 43, endpoint 173880069842 + 847288609443 z. -/
def route75 : Chain :=
  ⟨⟨16246161305362, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16246161305362 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 1721583 (mod 8388608): B = 16246897405714 (mod 79164837199872), clock 43, endpoint 57962649404 + 282429536481 z. -/
def route76 : Chain :=
  ⟨⟨16246897405714, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16246897405714 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 1722210 (mod 8388608): B = 16252814520082 (mod 79164837199872), clock 43, endpoint 57983759381 + 282429536481 z. -/
def route77 : Chain :=
  ⟨⟨16252814520082, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16252814520082 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 1722557 (mod 8388608): B = 16256089222930 (mod 79164837199872), clock 43, endpoint 57995442254 + 282429536481 z. -/
def route78 : Chain :=
  ⟨⟨16256089222930, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16256089222930 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 1722639 (mod 8388608): B = 16256863072018 (mod 79164837199872), clock 43, endpoint 6444244784 + 31381059609 z. -/
def route79 : Chain :=
  ⟨⟨16256863072018, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16256863072018 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 1722649 (mod 8388608): B = 16256957443858 (mod 79164837199872), clock 43, endpoint 19332846578 + 94143178827 z. -/
def route80 : Chain :=
  ⟨⟨16256957443858, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16256957443858 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 1722932 (mod 8388608): B = 16259628166930 (mod 79164837199872), clock 43, endpoint 174024203510 + 847288609443 z. -/
def route81 : Chain :=
  ⟨⟨16259628166930, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16259628166930 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 1723271 (mod 8388608): B = 16262827372306 (mod 79164837199872), clock 43, endpoint 19339827122 + 94143178827 z. -/
def route82 : Chain :=
  ⟨⟨16262827372306, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16262827372306 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 1723408 (mod 8388608): B = 16264120266514 (mod 79164837199872), clock 43, endpoint 174072281735 + 847288609443 z. -/
def route83 : Chain :=
  ⟨⟨16264120266514, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16264120266514 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 1724808 (mod 8388608): B = 16277332324114 (mod 79164837199872), clock 43, endpoint 174213688277 + 847288609443 z. -/
def route84 : Chain :=
  ⟨⟨16277332324114, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16277332324114 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 1724819 (mod 8388608): B = 16277436133138 (mod 79164837199872), clock 43, endpoint 58071599777 + 282429536481 z. -/
def route85 : Chain :=
  ⟨⟨16277436133138, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16277436133138 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 1724946 (mod 8388608): B = 16278634655506 (mod 79164837199872), clock 43, endpoint 58075875641 + 282429536481 z. -/
def route86 : Chain :=
  ⟨⟨16278634655506, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16278634655506 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 1725593 (mod 8388608): B = 16284740513554 (mod 79164837199872), clock 43, endpoint 6455295443 + 31381059609 z. -/
def route87 : Chain :=
  ⟨⟨16284740513554, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16284740513554 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 1726012 (mod 8388608): B = 16288694693650 (mod 79164837199872), clock 43, endpoint 174335297903 + 847288609443 z. -/
def route88 : Chain :=
  ⟨⟨16288694693650, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16288694693650 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 1726455 (mod 8388608): B = 16292875366162 (mod 79164837199872), clock 43, endpoint 58126680992 + 282429536481 z. -/
def route89 : Chain :=
  ⟨⟨16292875366162, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16292875366162 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 1726475 (mod 8388608): B = 16293064109842 (mod 79164837199872), clock 43, endpoint 19375784786 + 94143178827 z. -/
def route90 : Chain :=
  ⟨⟨16293064109842, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16293064109842 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 1726750 (mod 8388608): B = 16295659335442 (mod 79164837199872), clock 43, endpoint 174409839353 + 847288609443 z. -/
def route91 : Chain :=
  ⟨⟨16295659335442, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16295659335442 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 1727137 (mod 8388608): B = 16299311525650 (mod 79164837199872), clock 43, endpoint 19383214241 + 94143178827 z. -/
def route92 : Chain :=
  ⟨⟨16299311525650, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16299311525650 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 1727316 (mod 8388608): B = 16301000781586 (mod 79164837199872), clock 43, endpoint 523401023990 + 2541865828329 z. -/
def route93 : Chain :=
  ⟨⟨16301000781586, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16301000781586 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 1727659 (mod 8388608): B = 16304237735698 (mod 79164837199872), clock 43, endpoint 19389072512 + 94143178827 z. -/
def route94 : Chain :=
  ⟨⟨16304237735698, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16304237735698 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 1727751 (mod 8388608): B = 16305105956626 (mod 79164837199872), clock 43, endpoint 6463368335 + 31381059609 z. -/
def route95 : Chain :=
  ⟨⟨16305105956626, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16305105956626 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 1727777 (mod 8388608): B = 16305351323410 (mod 79164837199872), clock 43, endpoint 523540713458 + 2541865828329 z. -/
def route96 : Chain :=
  ⟨⟨16305351323410, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16305351323410 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 1727794 (mod 8388608): B = 16305511755538 (mod 79164837199872), clock 43, endpoint 1570637594081 + 7625597484987 z. -/
def route97 : Chain :=
  ⟨⟨16305511755538, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16305511755538 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 1728276 (mod 8388608): B = 16310060478226 (mod 79164837199872), clock 43, endpoint 58187990828 + 282429536481 z. -/
def route98 : Chain :=
  ⟨⟨16310060478226, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16310060478226 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 1728367 (mod 8388608): B = 16310919261970 (mod 79164837199872), clock 43, endpoint 6465672740 + 31381059609 z. -/
def route99 : Chain :=
  ⟨⟨16310919261970, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16310919261970 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 1728461 (mod 8388608): B = 16311806357266 (mod 79164837199872), clock 43, endpoint 19398073151 + 94143178827 z. -/
def route100 : Chain :=
  ⟨⟨16311806357266, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16311806357266 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 1728659 (mod 8388608): B = 16313674919698 (mod 79164837199872), clock 43, endpoint 58200885758 + 282429536481 z. -/
def route101 : Chain :=
  ⟨⟨16313674919698, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16313674919698 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 1729466 (mod 8388608): B = 16321290727186 (mod 79164837199872), clock 43, endpoint 174684168047 + 847288609443 z. -/
def route102 : Chain :=
  ⟨⟨16321290727186, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16321290727186 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 1729558 (mod 8388608): B = 16322158948114 (mod 79164837199872), clock 43, endpoint 174693460475 + 847288609443 z. -/
def route103 : Chain :=
  ⟨⟨16322158948114, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16322158948114 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 1729600 (mod 8388608): B = 16322555309842 (mod 79164837199872), clock 43, endpoint 6470285285 + 31381059609 z. -/
def route104 : Chain :=
  ⟨⟨16322555309842, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16322555309842 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 1729604 (mod 8388608): B = 16322593058578 (mod 79164837199872), clock 43, endpoint 1572282960203 + 7625597484987 z. -/
def route105 : Chain :=
  ⟨⟨16322593058578, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16322593058578 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 1729612 (mod 8388608): B = 16322668556050 (mod 79164837199872), clock 43, endpoint 174698914727 + 847288609443 z. -/
def route106 : Chain :=
  ⟨⟨16322668556050, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16322668556050 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 1729705 (mod 8388608): B = 16323546214162 (mod 79164837199872), clock 43, endpoint 6470678081 + 31381059609 z. -/
def route107 : Chain :=
  ⟨⟨16323546214162, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16323546214162 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 1729887 (mod 8388608): B = 16325263781650 (mod 79164837199872), clock 43, endpoint 19414076780 + 94143178827 z. -/
def route108 : Chain :=
  ⟨⟨16325263781650, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16325263781650 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 1729947 (mod 8388608): B = 16325830012690 (mod 79164837199872), clock 43, endpoint 58244250431 + 282429536481 z. -/
def route109 : Chain :=
  ⟨⟨16325830012690, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16325830012690 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 1730059 (mod 8388608): B = 16326886977298 (mod 79164837199872), clock 43, endpoint 174744063821 + 847288609443 z. -/
def route110 : Chain :=
  ⟨⟨16326886977298, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16326886977298 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 1730492 (mod 8388608): B = 16330973277970 (mod 79164837199872), clock 43, endpoint 524363396519 + 2541865828329 z. -/
def route111 : Chain :=
  ⟨⟨16330973277970, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16330973277970 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 1730535 (mod 8388608): B = 16331379076882 (mod 79164837199872), clock 43, endpoint 2157927680 + 10460353203 z. -/
def route112 : Chain :=
  ⟨⟨16331379076882, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16331379076882 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 1731398 (mod 8388608): B = 16339523366674 (mod 79164837199872), clock 43, endpoint 58293103025 + 282429536481 z. -/
def route113 : Chain :=
  ⟨⟨16339523366674, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16339523366674 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 1732349 (mod 8388608): B = 16348498128658 (mod 79164837199872), clock 43, endpoint 2160189686 + 10460353203 z. -/
def route114 : Chain :=
  ⟨⟨16348498128658, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16348498128658 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 1732655 (mod 8388608): B = 16351385906962 (mod 79164837199872), clock 43, endpoint 19445141333 + 94143178827 z. -/
def route115 : Chain :=
  ⟨⟨16351385906962, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16351385906962 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 1732672 (mod 8388608): B = 16351546339090 (mod 79164837199872), clock 43, endpoint 19445332115 + 94143178827 z. -/
def route116 : Chain :=
  ⟨⟨16351546339090, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16351546339090 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 1732860 (mod 8388608): B = 16353320529682 (mod 79164837199872), clock 43, endpoint 58342325969 + 282429536481 z. -/
def route117 : Chain :=
  ⟨⟨16353320529682, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16353320529682 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 1732941 (mod 8388608): B = 16354084941586 (mod 79164837199872), clock 43, endpoint 2160927893 + 10460353203 z. -/
def route118 : Chain :=
  ⟨⟨16354084941586, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16354084941586 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 1733075 (mod 8388608): B = 16355349524242 (mod 79164837199872), clock 43, endpoint 175048693910 + 847288609443 z. -/
def route119 : Chain :=
  ⟨⟨16355349524242, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16355349524242 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 1733124 (mod 8388608): B = 16355811946258 (mod 79164837199872), clock 43, endpoint 19450404794 + 94143178827 z. -/
def route120 : Chain :=
  ⟨⟨16355811946258, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16355811946258 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 1733146 (mod 8388608): B = 16356019564306 (mod 79164837199872), clock 43, endpoint 6483550565 + 31381059609 z. -/
def route121 : Chain :=
  ⟨⟨16356019564306, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16356019564306 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 1733185 (mod 8388608): B = 16356387614482 (mod 79164837199872), clock 43, endpoint 58353268142 + 282429536481 z. -/
def route122 : Chain :=
  ⟨⟨16356387614482, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16356387614482 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 1733364 (mod 8388608): B = 16358076870418 (mod 79164837199872), clock 43, endpoint 175077884261 + 847288609443 z. -/
def route123 : Chain :=
  ⟨⟨16358076870418, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16358076870418 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 1733422 (mod 8388608): B = 16358624227090 (mod 79164837199872), clock 43, endpoint 175083742532 + 847288609443 z. -/
def route124 : Chain :=
  ⟨⟨16358624227090, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16358624227090 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 1733846 (mod 8388608): B = 16362625593106 (mod 79164837199872), clock 43, endpoint 58375522838 + 282429536481 z. -/
def route125 : Chain :=
  ⟨⟨16362625593106, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16362625593106 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 1735310 (mod 8388608): B = 16376441630482 (mod 79164837199872), clock 43, endpoint 6491645903 + 31381059609 z. -/
def route126 : Chain :=
  ⟨⟨16376441630482, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16376441630482 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 1735645 (mod 8388608): B = 16379603087122 (mod 79164837199872), clock 43, endpoint 525924827768 + 2541865828329 z. -/
def route127 : Chain :=
  ⟨⟨16379603087122, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16379603087122 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 1735854 (mod 8388608): B = 16381575458578 (mod 79164837199872), clock 43, endpoint 58443128633 + 282429536481 z. -/
def route128 : Chain :=
  ⟨⟨16381575458578, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16381575458578 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 1736532 (mod 8388608): B = 16387973869330 (mod 79164837199872), clock 43, endpoint 526193601194 + 2541865828329 z. -/
def route129 : Chain :=
  ⟨⟨16387973869330, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16387973869330 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 1736899 (mod 8388608): B = 16391437315858 (mod 79164837199872), clock 43, endpoint 175434935780 + 847288609443 z. -/
def route130 : Chain :=
  ⟨⟨16391437315858, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16391437315858 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 1736979 (mod 8388608): B = 16392192290578 (mod 79164837199872), clock 43, endpoint 58481005385 + 282429536481 z. -/
def route131 : Chain :=
  ⟨⟨16392192290578, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16392192290578 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 1737373 (mod 8388608): B = 16395910541074 (mod 79164837199872), clock 43, endpoint 19498090223 + 94143178827 z. -/
def route132 : Chain :=
  ⟨⟨16395910541074, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16395910541074 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 1737677 (mod 8388608): B = 16398779445010 (mod 79164837199872), clock 43, endpoint 2166833549 + 10460353203 z. -/
def route133 : Chain :=
  ⟨⟨16398779445010, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16398779445010 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 1737890 (mod 8388608): B = 16400789565202 (mod 79164837199872), clock 43, endpoint 175535031413 + 847288609443 z. -/
def route134 : Chain :=
  ⟨⟨16400789565202, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16400789565202 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 1737917 (mod 8388608): B = 16401044369170 (mod 79164837199872), clock 43, endpoint 6501398465 + 31381059609 z. -/
def route135 : Chain :=
  ⟨⟨16401044369170, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16401044369170 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 1738137 (mod 8388608): B = 16403120549650 (mod 79164837199872), clock 43, endpoint 19506664397 + 94143178827 z. -/
def route136 : Chain :=
  ⟨⟨16403120549650, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16403120549650 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 1738674 (mod 8388608): B = 16408188317458 (mod 79164837199872), clock 43, endpoint 58538073026 + 282429536481 z. -/
def route137 : Chain :=
  ⟨⟨16408188317458, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16408188317458 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 1739041 (mod 8388608): B = 16411651763986 (mod 79164837199872), clock 43, endpoint 19516809755 + 94143178827 z. -/
def route138 : Chain :=
  ⟨⟨16411651763986, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16411651763986 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 1739196 (mod 8388608): B = 16413114527506 (mod 79164837199872), clock 43, endpoint 58555647839 + 282429536481 z. -/
def route139 : Chain :=
  ⟨⟨16413114527506, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16413114527506 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 1739378 (mod 8388608): B = 16414832094994 (mod 79164837199872), clock 43, endpoint 6506863940 + 31381059609 z. -/
def route140 : Chain :=
  ⟨⟨16414832094994, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16414832094994 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 1739474 (mod 8388608): B = 16415738064658 (mod 79164837199872), clock 43, endpoint 527085068447 + 2541865828329 z. -/
def route141 : Chain :=
  ⟨⟨16415738064658, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16415738064658 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 1739631 (mod 8388608): B = 16417219702546 (mod 79164837199872), clock 43, endpoint 723090044 + 3486784401 z. -/
def route142 : Chain :=
  ⟨⟨16417219702546, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16417219702546 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 1739718 (mod 8388608): B = 16418040737554 (mod 79164837199872), clock 43, endpoint 58573222652 + 282429536481 z. -/
def route143 : Chain :=
  ⟨⟨16418040737554, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16418040737554 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 1740292 (mod 8388608): B = 16423457681170 (mod 79164837199872), clock 43, endpoint 175777644638 + 847288609443 z. -/
def route144 : Chain :=
  ⟨⟨16423457681170, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16423457681170 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 1740321 (mod 8388608): B = 16423731359506 (mod 79164837199872), clock 43, endpoint 58593524591 + 282429536481 z. -/
def route145 : Chain :=
  ⟨⟨16423731359506, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16423731359506 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 1740435 (mod 8388608): B = 16424807198482 (mod 79164837199872), clock 43, endpoint 19532454257 + 94143178827 z. -/
def route146 : Chain :=
  ⟨⟨16424807198482, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16424807198482 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 1740530 (mod 8388608): B = 16425703730962 (mod 79164837199872), clock 43, endpoint 58600561250 + 282429536481 z. -/
def route147 : Chain :=
  ⟨⟨16425703730962, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16425703730962 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 1740912 (mod 8388608): B = 16429308735250 (mod 79164837199872), clock 43, endpoint 527520802601 + 2541865828329 z. -/
def route148 : Chain :=
  ⟨⟨16429308735250, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16429308735250 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 1741052 (mod 8388608): B = 16430629941010 (mod 79164837199872), clock 43, endpoint 58618136063 + 282429536481 z. -/
def route149 : Chain :=
  ⟨⟨16430629941010, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16430629941010 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 1741095 (mod 8388608): B = 16431035739922 (mod 79164837199872), clock 43, endpoint 19539861266 + 94143178827 z. -/
def route150 : Chain :=
  ⟨⟨16431035739922, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16431035739922 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 1741400 (mod 8388608): B = 16433914081042 (mod 79164837199872), clock 43, endpoint 58629852605 + 282429536481 z. -/
def route151 : Chain :=
  ⟨⟨16433914081042, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16433914081042 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 1741796 (mod 8388608): B = 16437651205906 (mod 79164837199872), clock 43, endpoint 175929555665 + 847288609443 z. -/
def route152 : Chain :=
  ⟨⟨16437651205906, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16437651205906 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 1742109 (mod 8388608): B = 16440605044498 (mod 79164837199872), clock 43, endpoint 19551241127 + 94143178827 z. -/
def route153 : Chain :=
  ⟨⟨16440605044498, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16440605044498 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 1742170 (mod 8388608): B = 16441180712722 (mod 79164837199872), clock 43, endpoint 58655777138 + 282429536481 z. -/
def route154 : Chain :=
  ⟨⟨16441180712722, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16441180712722 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 1742260 (mod 8388608): B = 16442030059282 (mod 79164837199872), clock 43, endpoint 175976421833 + 847288609443 z. -/
def route155 : Chain :=
  ⟨⟨16442030059282, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16442030059282 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 1742278 (mod 8388608): B = 16442199928594 (mod 79164837199872), clock 43, endpoint 19553137769 + 94143178827 z. -/
def route156 : Chain :=
  ⟨⟨16442199928594, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16442199928594 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 1742612 (mod 8388608): B = 16445351948050 (mod 79164837199872), clock 43, endpoint 176011975478 + 847288609443 z. -/
def route157 : Chain :=
  ⟨⟨16445351948050, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16445351948050 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 1742676 (mod 8388608): B = 16445955927826 (mod 79164837199872), clock 43, endpoint 528055319330 + 2541865828329 z. -/
def route158 : Chain :=
  ⟨⟨16445955927826, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16445955927826 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 1742762 (mod 8388608): B = 16446767525650 (mod 79164837199872), clock 43, endpoint 58675708727 + 282429536481 z. -/
def route159 : Chain :=
  ⟨⟨16446767525650, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16446767525650 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 1742835 (mod 8388608): B = 16447456440082 (mod 79164837199872), clock 43, endpoint 19559388836 + 94143178827 z. -/
def route160 : Chain :=
  ⟨⟨16447456440082, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16447456440082 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 1742848 (mod 8388608): B = 16447579123474 (mod 79164837199872), clock 43, endpoint 176035812581 + 847288609443 z. -/
def route161 : Chain :=
  ⟨⟨16447579123474, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16447579123474 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 1743150 (mod 8388608): B = 16450429153042 (mod 79164837199872), clock 43, endpoint 19562924000 + 94143178827 z. -/
def route162 : Chain :=
  ⟨⟨16450429153042, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16450429153042 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 1743160 (mod 8388608): B = 16450523524882 (mod 79164837199872), clock 43, endpoint 19563036227 + 94143178827 z. -/
def route163 : Chain :=
  ⟨⟨16450523524882, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16450523524882 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 1743277 (mod 8388608): B = 16451627675410 (mod 79164837199872), clock 43, endpoint 6521449763 + 31381059609 z. -/
def route164 : Chain :=
  ⟨⟨16451627675410, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16451627675410 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 1743382 (mod 8388608): B = 16452618579730 (mod 79164837199872), clock 43, endpoint 176089749077 + 847288609443 z. -/
def route165 : Chain :=
  ⟨⟨16452618579730, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16452618579730 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 1743583 (mod 8388608): B = 16454515453714 (mod 79164837199872), clock 43, endpoint 58703350340 + 282429536481 z. -/
def route166 : Chain :=
  ⟨⟨16454515453714, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16454515453714 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 1743798 (mod 8388608): B = 16456544448274 (mod 79164837199872), clock 43, endpoint 2174466260 + 10460353203 z. -/
def route167 : Chain :=
  ⟨⟨16456544448274, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16456544448274 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 1744317 (mod 8388608): B = 16461442346770 (mod 79164837199872), clock 43, endpoint 58728062816 + 282429536481 z. -/
def route168 : Chain :=
  ⟨⟨16461442346770, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16461442346770 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 1744369 (mod 8388608): B = 16461933080338 (mod 79164837199872), clock 43, endpoint 19576604522 + 94143178827 z. -/
def route169 : Chain :=
  ⟨⟨16461933080338, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16461933080338 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 1744907 (mod 8388608): B = 16467010285330 (mod 79164837199872), clock 43, endpoint 58747927070 + 282429536481 z. -/
def route170 : Chain :=
  ⟨⟨16467010285330, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16467010285330 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 1746142 (mod 8388608): B = 16478665207570 (mod 79164837199872), clock 43, endpoint 19596502442 + 94143178827 z. -/
def route171 : Chain :=
  ⟨⟨16478665207570, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16478665207570 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 1746143 (mod 8388608): B = 16478674644754 (mod 79164837199872), clock 43, endpoint 19596513665 + 94143178827 z. -/
def route172 : Chain :=
  ⟨⟨16478674644754, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16478674644754 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 1746237 (mod 8388608): B = 16479561740050 (mod 79164837199872), clock 43, endpoint 6532522868 + 31381059609 z. -/
def route173 : Chain :=
  ⟨⟨16479561740050, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16479561740050 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 1746734 (mod 8388608): B = 16484252020498 (mod 79164837199872), clock 43, endpoint 19603146305 + 94143178827 z. -/
def route174 : Chain :=
  ⟨⟨16484252020498, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16484252020498 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 1747711 (mod 8388608): B = 16493472149266 (mod 79164837199872), clock 43, endpoint 19614110924 + 94143178827 z. -/
def route175 : Chain :=
  ⟨⟨16493472149266, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16493472149266 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 1747981 (mod 8388608): B = 16496020188946 (mod 79164837199872), clock 43, endpoint 6539047022 + 31381059609 z. -/
def route176 : Chain :=
  ⟨⟨16496020188946, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16496020188946 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 1748196 (mod 8388608): B = 16498049183506 (mod 79164837199872), clock 43, endpoint 19619553953 + 94143178827 z. -/
def route177 : Chain :=
  ⟨⟨16498049183506, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16498049183506 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 1748290 (mod 8388608): B = 16498936278802 (mod 79164837199872), clock 43, endpoint 6540202964 + 31381059609 z. -/
def route178 : Chain :=
  ⟨⟨16498936278802, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16498936278802 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 1748419 (mod 8388608): B = 16500153675538 (mod 79164837199872), clock 43, endpoint 176598509615 + 847288609443 z. -/
def route179 : Chain :=
  ⟨⟨16500153675538, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16500153675538 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 1748432 (mod 8388608): B = 16500276358930 (mod 79164837199872), clock 43, endpoint 58866607559 + 282429536481 z. -/
def route180 : Chain :=
  ⟨⟨16500276358930, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16500276358930 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 1748573 (mod 8388608): B = 16501607001874 (mod 79164837199872), clock 43, endpoint 6541261643 + 31381059609 z. -/
def route181 : Chain :=
  ⟨⟨16501607001874, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16501607001874 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 1748882 (mod 8388608): B = 16504523091730 (mod 79164837199872), clock 43, endpoint 6542417585 + 31381059609 z. -/
def route182 : Chain :=
  ⟨⟨16504523091730, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16504523091730 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 1748962 (mod 8388608): B = 16505278066450 (mod 79164837199872), clock 43, endpoint 19628150573 + 94143178827 z. -/
def route183 : Chain :=
  ⟨⟨16505278066450, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16505278066450 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 1749275 (mod 8388608): B = 16508231905042 (mod 79164837199872), clock 43, endpoint 19631663291 + 94143178827 z. -/
def route184 : Chain :=
  ⟨⟨16508231905042, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16508231905042 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 1749415 (mod 8388608): B = 16509553110802 (mod 79164837199872), clock 43, endpoint 19633234475 + 94143178827 z. -/
def route185 : Chain :=
  ⟨⟨16509553110802, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16509553110802 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 1749767 (mod 8388608): B = 16512874999570 (mod 79164837199872), clock 43, endpoint 19637184881 + 94143178827 z. -/
def route186 : Chain :=
  ⟨⟨16512874999570, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16512874999570 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 1750230 (mod 8388608): B = 16517244415762 (mod 79164837199872), clock 43, endpoint 530344287236 + 2541865828329 z. -/
def route187 : Chain :=
  ⟨⟨16517244415762, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16517244415762 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 1750459 (mod 8388608): B = 16519405530898 (mod 79164837199872), clock 43, endpoint 19644951017 + 94143178827 z. -/
def route188 : Chain :=
  ⟨⟨16519405530898, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16519405530898 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 1750461 (mod 8388608): B = 16519424405266 (mod 79164837199872), clock 43, endpoint 19644973463 + 94143178827 z. -/
def route189 : Chain :=
  ⟨⟨16519424405266, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16519424405266 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 1750660 (mod 8388608): B = 16521302404882 (mod 79164837199872), clock 43, endpoint 58941620363 + 282429536481 z. -/
def route190 : Chain :=
  ⟨⟨16521302404882, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16521302404882 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 1750754 (mod 8388608): B = 16522189500178 (mod 79164837199872), clock 43, endpoint 58944785177 + 282429536481 z. -/
def route191 : Chain :=
  ⟨⟨16522189500178, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16522189500178 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 1750830 (mod 8388608): B = 16522906726162 (mod 79164837199872), clock 43, endpoint 6549704885 + 31381059609 z. -/
def route192 : Chain :=
  ⟨⟨16522906726162, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16522906726162 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 1750941 (mod 8388608): B = 16523954253586 (mod 79164837199872), clock 43, endpoint 6550120127 + 31381059609 z. -/
def route193 : Chain :=
  ⟨⟨16523954253586, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16523954253586 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 1751218 (mod 8388608): B = 16526568353554 (mod 79164837199872), clock 43, endpoint 6551156360 + 31381059609 z. -/
def route194 : Chain :=
  ⟨⟨16526568353554, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16526568353554 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 1751467 (mod 8388608): B = 16528918212370 (mod 79164837199872), clock 43, endpoint 176906371862 + 847288609443 z. -/
def route195 : Chain :=
  ⟨⟨16528918212370, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16528918212370 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 1751600 (mod 8388608): B = 16530173357842 (mod 79164837199872), clock 43, endpoint 58973268494 + 282429536481 z. -/
def route196 : Chain :=
  ⟨⟨16530173357842, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16530173357842 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 1751675 (mod 8388608): B = 16530881146642 (mod 79164837199872), clock 43, endpoint 176927380832 + 847288609443 z. -/
def route197 : Chain :=
  ⟨⟨16530881146642, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16530881146642 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 1751810 (mod 8388608): B = 16532155166482 (mod 79164837199872), clock 43, endpoint 6553370981 + 31381059609 z. -/
def route198 : Chain :=
  ⟨⟨16532155166482, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16532155166482 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 1751903 (mod 8388608): B = 16533032824594 (mod 79164837199872), clock 43, endpoint 58983469967 + 282429536481 z. -/
def route199 : Chain :=
  ⟨⟨16533032824594, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16533032824594 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 1752110 (mod 8388608): B = 16534986321682 (mod 79164837199872), clock 43, endpoint 530913953594 + 2541865828329 z. -/
def route200 : Chain :=
  ⟨⟨16534986321682, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16534986321682 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 1752329 (mod 8388608): B = 16537053064978 (mod 79164837199872), clock 43, endpoint 6555312515 + 31381059609 z. -/
def route201 : Chain :=
  ⟨⟨16537053064978, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16537053064978 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 1752367 (mod 8388608): B = 16537411677970 (mod 79164837199872), clock 43, endpoint 728383853 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨16537411677970, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16537411677970 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 1752619 (mod 8388608): B = 16539789848338 (mod 79164837199872), clock 43, endpoint 19669192139 + 94143178827 z. -/
def route203 : Chain :=
  ⟨⟨16539789848338, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16539789848338 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 1752644 (mod 8388608): B = 16540025777938 (mod 79164837199872), clock 43, endpoint 59008418120 + 282429536481 z. -/
def route204 : Chain :=
  ⟨⟨16540025777938, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16540025777938 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 1753106 (mod 8388608): B = 16544385756946 (mod 79164837199872), clock 43, endpoint 19674657614 + 94143178827 z. -/
def route205 : Chain :=
  ⟨⟨16544385756946, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16544385756946 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 1754073 (mod 8388608): B = 16553511513874 (mod 79164837199872), clock 43, endpoint 6561836669 + 31381059609 z. -/
def route206 : Chain :=
  ⟨⟨16553511513874, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16553511513874 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 1754130 (mod 8388608): B = 16554049433362 (mod 79164837199872), clock 43, endpoint 59058449102 + 282429536481 z. -/
def route207 : Chain :=
  ⟨⟨16554049433362, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16554049433362 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 1754147 (mod 8388608): B = 16554209865490 (mod 79164837199872), clock 43, endpoint 177177064385 + 847288609443 z. -/
def route208 : Chain :=
  ⟨⟨16554209865490, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16554209865490 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 1754463 (mod 8388608): B = 16557192015634 (mod 79164837199872), clock 43, endpoint 19689886874 + 94143178827 z. -/
def route209 : Chain :=
  ⟨⟨16557192015634, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16557192015634 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 1754487 (mod 8388608): B = 16557418508050 (mod 79164837199872), clock 43, endpoint 6563385407 + 31381059609 z. -/
def route210 : Chain :=
  ⟨⟨16557418508050, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16557418508050 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 1755334 (mod 8388608): B = 16565411802898 (mod 79164837199872), clock 43, endpoint 19699661882 + 94143178827 z. -/
def route211 : Chain :=
  ⟨⟨16565411802898, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16565411802898 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 1755380 (mod 8388608): B = 16565845913362 (mod 79164837199872), clock 43, endpoint 177301603145 + 847288609443 z. -/
def route212 : Chain :=
  ⟨⟨16565845913362, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16565845913362 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 1755566 (mod 8388608): B = 16567601229586 (mod 79164837199872), clock 43, endpoint 6567421853 + 31381059609 z. -/
def route213 : Chain :=
  ⟨⟨16567601229586, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16567601229586 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 1755881 (mod 8388608): B = 16570573942546 (mod 79164837199872), clock 43, endpoint 6568600241 + 31381059609 z. -/
def route214 : Chain :=
  ⟨⟨16570573942546, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16570573942546 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 1756066 (mod 8388608): B = 16572319821586 (mod 79164837199872), clock 43, endpoint 19707876929 + 94143178827 z. -/
def route215 : Chain :=
  ⟨⟨16572319821586, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16572319821586 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 1756750 (mod 8388608): B = 16578774855442 (mod 79164837199872), clock 43, endpoint 6571851095 + 31381059609 z. -/
def route216 : Chain :=
  ⟨⟨16578774855442, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16578774855442 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 1757143 (mod 8388608): B = 16582483668754 (mod 79164837199872), clock 43, endpoint 19719963821 + 94143178827 z. -/
def route217 : Chain :=
  ⟨⟨16582483668754, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16582483668754 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 1757178 (mod 8388608): B = 16582813970194 (mod 79164837199872), clock 43, endpoint 19720356617 + 94143178827 z. -/
def route218 : Chain :=
  ⟨⟨16582813970194, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16582813970194 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 1758040 (mod 8388608): B = 16590948822802 (mod 79164837199872), clock 43, endpoint 59190091859 + 282429536481 z. -/
def route219 : Chain :=
  ⟨⟨16590948822802, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16590948822802 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 1758779 (mod 8388608): B = 16597922901778 (mod 79164837199872), clock 43, endpoint 19738324226 + 94143178827 z. -/
def route220 : Chain :=
  ⟨⟨16597922901778, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16597922901778 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 1758881 (mod 8388608): B = 16598885494546 (mod 79164837199872), clock 43, endpoint 177655220507 + 847288609443 z. -/
def route221 : Chain :=
  ⟨⟨16598885494546, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16598885494546 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 1758919 (mod 8388608): B = 16599244107538 (mod 79164837199872), clock 43, endpoint 19739895410 + 94143178827 z. -/
def route222 : Chain :=
  ⟨⟨16599244107538, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16599244107538 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 1759108 (mod 8388608): B = 16601027735314 (mod 79164837199872), clock 43, endpoint 59226049523 + 282429536481 z. -/
def route223 : Chain :=
  ⟨⟨16601027735314, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16601027735314 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 1759676 (mod 8388608): B = 16606388055826 (mod 79164837199872), clock 43, endpoint 59245173074 + 282429536481 z. -/
def route224 : Chain :=
  ⟨⟨16606388055826, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16606388055826 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 1759790 (mod 8388608): B = 16607463894802 (mod 79164837199872), clock 43, endpoint 19749670418 + 94143178827 z. -/
def route225 : Chain :=
  ⟨⟨16607463894802, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16607463894802 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 1759867 (mod 8388608): B = 16608190557970 (mod 79164837199872), clock 43, endpoint 177754811114 + 847288609443 z. -/
def route226 : Chain :=
  ⟨⟨16608190557970, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16608190557970 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 1760328 (mod 8388608): B = 16612541099794 (mod 79164837199872), clock 43, endpoint 59267124758 + 282429536481 z. -/
def route227 : Chain :=
  ⟨⟨16612541099794, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16612541099794 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 1760366 (mod 8388608): B = 16612899712786 (mod 79164837199872), clock 43, endpoint 177805212446 + 847288609443 z. -/
def route228 : Chain :=
  ⟨⟨16612899712786, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16612899712786 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 1760446 (mod 8388608): B = 16613654687506 (mod 79164837199872), clock 43, endpoint 59271097607 + 282429536481 z. -/
def route229 : Chain :=
  ⟨⟨16613654687506, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16613654687506 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 1760686 (mod 8388608): B = 16615919611666 (mod 79164837199872), clock 43, endpoint 59279177981 + 282429536481 z. -/
def route230 : Chain :=
  ⟨⟨16615919611666, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16615919611666 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 1760939 (mod 8388608): B = 16618307219218 (mod 79164837199872), clock 43, endpoint 19762565348 + 94143178827 z. -/
def route231 : Chain :=
  ⟨⟨16618307219218, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16618307219218 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 1761336 (mod 8388608): B = 16622053781266 (mod 79164837199872), clock 43, endpoint 59301062327 + 282429536481 z. -/
def route232 : Chain :=
  ⟨⟨16622053781266, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16622053781266 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 1761355 (mod 8388608): B = 16622233087762 (mod 79164837199872), clock 43, endpoint 19767234008 + 94143178827 z. -/
def route233 : Chain :=
  ⟨⟨16622233087762, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16622233087762 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 1761963 (mod 8388608): B = 16627970895634 (mod 79164837199872), clock 43, endpoint 59322172304 + 282429536481 z. -/
def route234 : Chain :=
  ⟨⟨16627970895634, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16627970895634 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 1762049 (mod 8388608): B = 16628782493458 (mod 79164837199872), clock 43, endpoint 177975203312 + 847288609443 z. -/
def route235 : Chain :=
  ⟨⟨16628782493458, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16628782493458 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 1762051 (mod 8388608): B = 16628801367826 (mod 79164837199872), clock 43, endpoint 19775045036 + 94143178827 z. -/
def route236 : Chain :=
  ⟨⟨16628801367826, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16628801367826 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 1762180 (mod 8388608): B = 16630018764562 (mod 79164837199872), clock 43, endpoint 177988434923 + 847288609443 z. -/
def route237 : Chain :=
  ⟨⟨16630018764562, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16630018764562 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 1762643 (mod 8388608): B = 16634388180754 (mod 79164837199872), clock 43, endpoint 19781688899 + 94143178827 z. -/
def route238 : Chain :=
  ⟨⟨16634388180754, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16634388180754 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 1762717 (mod 8388608): B = 16635086532370 (mod 79164837199872), clock 43, endpoint 59347558145 + 282429536481 z. -/
def route239 : Chain :=
  ⟨⟨16635086532370, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16635086532370 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 1762768 (mod 8388608): B = 16635567828754 (mod 79164837199872), clock 43, endpoint 178047825671 + 847288609443 z. -/
def route240 : Chain :=
  ⟨⟨16635567828754, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16635567828754 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 1762942 (mod 8388608): B = 16637209898770 (mod 79164837199872), clock 43, endpoint 178065400484 + 847288609443 z. -/
def route241 : Chain :=
  ⟨⟨16637209898770, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16637209898770 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 1763121 (mod 8388608): B = 16638899154706 (mod 79164837199872), clock 43, endpoint 732853829 + 3486784401 z. -/
def route242 : Chain :=
  ⟨⟨16638899154706, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16638899154706 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 1763169 (mod 8388608): B = 16639352139538 (mod 79164837199872), clock 43, endpoint 59362776182 + 282429536481 z. -/
def route243 : Chain :=
  ⟨⟨16639352139538, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16639352139538 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 1763792 (mod 8388608): B = 16645231505170 (mod 79164837199872), clock 43, endpoint 19794583829 + 94143178827 z. -/
def route244 : Chain :=
  ⟨⟨16645231505170, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16645231505170 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 1763866 (mod 8388608): B = 16645929856786 (mod 79164837199872), clock 43, endpoint 59386242935 + 282429536481 z. -/
def route245 : Chain :=
  ⟨⟨16645929856786, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16645929856786 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 1764016 (mod 8388608): B = 16647345434386 (mod 79164837199872), clock 43, endpoint 59391293168 + 282429536481 z. -/
def route246 : Chain :=
  ⟨⟨16647345434386, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16647345434386 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 1764176 (mod 8388608): B = 16648855383826 (mod 79164837199872), clock 43, endpoint 19798893362 + 94143178827 z. -/
def route247 : Chain :=
  ⟨⟨16648855383826, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16648855383826 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 1764314 (mod 8388608): B = 16650157715218 (mod 79164837199872), clock 43, endpoint 19800442100 + 94143178827 z. -/
def route248 : Chain :=
  ⟨⟨16650157715218, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16650157715218 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 1764480 (mod 8388608): B = 16651724287762 (mod 79164837199872), clock 43, endpoint 59406915224 + 282429536481 z. -/
def route249 : Chain :=
  ⟨⟨16651724287762, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16651724287762 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 1764609 (mod 8388608): B = 16652941684498 (mod 79164837199872), clock 43, endpoint 59411258426 + 282429536481 z. -/
def route250 : Chain :=
  ⟨⟨16652941684498, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16652941684498 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 1764666 (mod 8388608): B = 16653479603986 (mod 79164837199872), clock 43, endpoint 59413177514 + 282429536481 z. -/
def route251 : Chain :=
  ⟨⟨16653479603986, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16653479603986 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 1765359 (mod 8388608): B = 16660019572498 (mod 79164837199872), clock 43, endpoint 6604056623 + 31381059609 z. -/
def route252 : Chain :=
  ⟨⟨16660019572498, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16660019572498 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 1766911 (mod 8388608): B = 16674666082066 (mod 79164837199872), clock 43, endpoint 178466288033 + 847288609443 z. -/
def route253 : Chain :=
  ⟨⟨16674666082066, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16674666082066 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 1766941 (mod 8388608): B = 16674949197586 (mod 79164837199872), clock 43, endpoint 59489772725 + 282429536481 z. -/
def route254 : Chain :=
  ⟨⟨16674949197586, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16674949197586 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 1766980 (mod 8388608): B = 16675317247762 (mod 79164837199872), clock 43, endpoint 178473257354 + 847288609443 z. -/
def route255 : Chain :=
  ⟨⟨16675317247762, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16675317247762 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 1767201 (mod 8388608): B = 16677402865426 (mod 79164837199872), clock 43, endpoint 178495579388 + 847288609443 z. -/
def route256 : Chain :=
  ⟨⟨16677402865426, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16677402865426 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 1767254 (mod 8388608): B = 16677903036178 (mod 79164837199872), clock 43, endpoint 59500310879 + 282429536481 z. -/
def route257 : Chain :=
  ⟨⟨16677903036178, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16677903036178 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 1767448 (mod 8388608): B = 16679733849874 (mod 79164837199872), clock 43, endpoint 19835614172 + 94143178827 z. -/
def route258 : Chain :=
  ⟨⟨16679733849874, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16679733849874 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 1768027 (mod 8388608): B = 16685197979410 (mod 79164837199872), clock 43, endpoint 6614037380 + 31381059609 z. -/
def route259 : Chain :=
  ⟨⟨16685197979410, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16685197979410 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 1768237 (mod 8388608): B = 16687179788050 (mod 79164837199872), clock 43, endpoint 6614822972 + 31381059609 z. -/
def route260 : Chain :=
  ⟨⟨16687179788050, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16687179788050 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 1768287 (mod 8388608): B = 16687651647250 (mod 79164837199872), clock 43, endpoint 59535090155 + 282429536481 z. -/
def route261 : Chain :=
  ⟨⟨16687651647250, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16687651647250 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 1768750 (mod 8388608): B = 16692021063442 (mod 79164837199872), clock 43, endpoint 535956106880 + 2541865828329 z. -/
def route262 : Chain :=
  ⟨⟨16692021063442, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16692021063442 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 1768770 (mod 8388608): B = 16692209807122 (mod 79164837199872), clock 43, endpoint 19850450636 + 94143178827 z. -/
def route263 : Chain :=
  ⟨⟨16692209807122, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16692209807122 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 1769030 (mod 8388608): B = 16694663474962 (mod 79164837199872), clock 43, endpoint 59560105646 + 282429536481 z. -/
def route264 : Chain :=
  ⟨⟨16694663474962, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16694663474962 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 1769227 (mod 8388608): B = 16696522600210 (mod 79164837199872), clock 43, endpoint 19855579430 + 94143178827 z. -/
def route265 : Chain :=
  ⟨⟨16696522600210, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16696522600210 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 1769288 (mod 8388608): B = 16697098268434 (mod 79164837199872), clock 43, endpoint 59568792047 + 282429536481 z. -/
def route266 : Chain :=
  ⟨⟨16697098268434, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16697098268434 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 1769421 (mod 8388608): B = 16698353413906 (mod 79164837199872), clock 43, endpoint 6619252214 + 31381059609 z. -/
def route267 : Chain :=
  ⟨⟨16698353413906, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16698353413906 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 1769632 (mod 8388608): B = 16700344659730 (mod 79164837199872), clock 43, endpoint 59580373916 + 282429536481 z. -/
def route268 : Chain :=
  ⟨⟨16700344659730, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16700344659730 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 1769779 (mod 8388608): B = 16701731925778 (mod 79164837199872), clock 43, endpoint 19861774382 + 94143178827 z. -/
def route269 : Chain :=
  ⟨⟨16701731925778, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16701731925778 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 1770496 (mod 8388608): B = 16708498386706 (mod 79164837199872), clock 43, endpoint 178828389785 + 847288609443 z. -/
def route270 : Chain :=
  ⟨⟨16708498386706, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16708498386706 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 1770497 (mod 8388608): B = 16708507823890 (mod 79164837199872), clock 43, endpoint 59609496935 + 282429536481 z. -/
def route271 : Chain :=
  ⟨⟨16708507823890, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16708507823890 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 1770831 (mod 8388608): B = 16711659843346 (mod 79164837199872), clock 43, endpoint 19873580708 + 94143178827 z. -/
def route272 : Chain :=
  ⟨⟨16711659843346, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16711659843346 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 1771474 (mod 8388608): B = 16717727952658 (mod 79164837199872), clock 43, endpoint 6626932310 + 31381059609 z. -/
def route273 : Chain :=
  ⟨⟨16717727952658, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16717727952658 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 1771895 (mod 8388608): B = 16721701007122 (mod 79164837199872), clock 43, endpoint 59656565108 + 282429536481 z. -/
def route274 : Chain :=
  ⟨⟨16721701007122, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16721701007122 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 1772144 (mod 8388608): B = 16724050865938 (mod 79164837199872), clock 43, endpoint 178994845487 + 847288609443 z. -/
def route275 : Chain :=
  ⟨⟨16724050865938, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16724050865938 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 1772617 (mod 8388608): B = 16728514653970 (mod 79164837199872), clock 43, endpoint 59680873568 + 282429536481 z. -/
def route276 : Chain :=
  ⟨⟨16728514653970, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16728514653970 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 1773156 (mod 8388608): B = 16733601296146 (mod 79164837199872), clock 43, endpoint 19899673580 + 94143178827 z. -/
def route277 : Chain :=
  ⟨⟨16733601296146, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16733601296146 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 1773276 (mod 8388608): B = 16734733758226 (mod 79164837199872), clock 43, endpoint 59703060926 + 282429536481 z. -/
def route278 : Chain :=
  ⟨⟨16734733758226, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16734733758226 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 1773323 (mod 8388608): B = 16735177305874 (mod 79164837199872), clock 43, endpoint 6633849260 + 31381059609 z. -/
def route279 : Chain :=
  ⟨⟨16735177305874, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16735177305874 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 1773696 (mod 8388608): B = 16738697375506 (mod 79164837199872), clock 43, endpoint 59717201582 + 282429536481 z. -/
def route280 : Chain :=
  ⟨⟨16738697375506, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16738697375506 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 1773843 (mod 8388608): B = 16740084641554 (mod 79164837199872), clock 43, endpoint 179166452426 + 847288609443 z. -/
def route281 : Chain :=
  ⟨⟨16740084641554, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16740084641554 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 1773853 (mod 8388608): B = 16740179013394 (mod 79164837199872), clock 43, endpoint 19907495831 + 94143178827 z. -/
def route282 : Chain :=
  ⟨⟨16740179013394, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16740179013394 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 1774422 (mod 8388608): B = 16745548771090 (mod 79164837199872), clock 43, endpoint 179224934132 + 847288609443 z. -/
def route283 : Chain :=
  ⟨⟨16745548771090, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16745548771090 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 1774434 (mod 8388608): B = 16745662017298 (mod 79164837199872), clock 43, endpoint 6638005415 + 31381059609 z. -/
def route284 : Chain :=
  ⟨⟨16745662017298, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16745662017298 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 1774603 (mod 8388608): B = 16747256901394 (mod 79164837199872), clock 43, endpoint 59747738663 + 282429536481 z. -/
def route285 : Chain :=
  ⟨⟨16747256901394, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16747256901394 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 1774625 (mod 8388608): B = 16747464519442 (mod 79164837199872), clock 43, endpoint 537736314242 + 2541865828329 z. -/
def route286 : Chain :=
  ⟨⟨16747464519442, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16747464519442 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 1775122 (mod 8388608): B = 16752154799890 (mod 79164837199872), clock 43, endpoint 59765212469 + 282429536481 z. -/
def route287 : Chain :=
  ⟨⟨16752154799890, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16752154799890 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 1775236 (mod 8388608): B = 16753230638866 (mod 79164837199872), clock 43, endpoint 537921455807 + 2541865828329 z. -/
def route288 : Chain :=
  ⟨⟨16753230638866, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16753230638866 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 1775419 (mod 8388608): B = 16754957643538 (mod 79164837199872), clock 43, endpoint 19925070644 + 94143178827 z. -/
def route289 : Chain :=
  ⟨⟨16754957643538, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16754957643538 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 1775594 (mod 8388608): B = 16756609150738 (mod 79164837199872), clock 43, endpoint 2214114959 + 10460353203 z. -/
def route290 : Chain :=
  ⟨⟨16756609150738, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16756609150738 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 1775598 (mod 8388608): B = 16756646899474 (mod 79164837199872), clock 43, endpoint 179343715628 + 847288609443 z. -/
def route291 : Chain :=
  ⟨⟨16756646899474, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16756646899474 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 1775803 (mod 8388608): B = 16758581522194 (mod 79164837199872), clock 43, endpoint 19929380177 + 94143178827 z. -/
def route292 : Chain :=
  ⟨⟨16758581522194, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16758581522194 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 1776124 (mod 8388608): B = 16761610858258 (mod 79164837199872), clock 43, endpoint 179396844086 + 847288609443 z. -/
def route293 : Chain :=
  ⟨⟨16761610858258, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16761610858258 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 1776176 (mod 8388608): B = 16762101591826 (mod 79164837199872), clock 43, endpoint 538206288986 + 2541865828329 z. -/
def route294 : Chain :=
  ⟨⟨16762101591826, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16762101591826 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 1776201 (mod 8388608): B = 16762337521426 (mod 79164837199872), clock 43, endpoint 59801540483 + 282429536481 z. -/
def route295 : Chain :=
  ⟨⟨16762337521426, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16762337521426 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 1776751 (mod 8388608): B = 16767527972626 (mod 79164837199872), clock 43, endpoint 19940019338 + 94143178827 z. -/
def route296 : Chain :=
  ⟨⟨16767527972626, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16767527972626 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 1779250 (mod 8388608): B = 16791111495442 (mod 79164837199872), clock 43, endpoint 19968064967 + 94143178827 z. -/
def route297 : Chain :=
  ⟨⟨16791111495442, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16791111495442 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 1779438 (mod 8388608): B = 16792885686034 (mod 79164837199872), clock 43, endpoint 59910524525 + 282429536481 z. -/
def route298 : Chain :=
  ⟨⟨16792885686034, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16792885686034 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 1779455 (mod 8388608): B = 16793046118162 (mod 79164837199872), clock 43, endpoint 179733290654 + 847288609443 z. -/
def route299 : Chain :=
  ⟨⟨16793046118162, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16793046118162 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 1779840 (mod 8388608): B = 16796679434002 (mod 79164837199872), clock 43, endpoint 19974686384 + 94143178827 z. -/
def route300 : Chain :=
  ⟨⟨16796679434002, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16796679434002 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 1779907 (mod 8388608): B = 16797311725330 (mod 79164837199872), clock 43, endpoint 179778944765 + 847288609443 z. -/
def route301 : Chain :=
  ⟨⟨16797311725330, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16797311725330 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 1779910 (mod 8388608): B = 16797340036882 (mod 79164837199872), clock 43, endpoint 19975471976 + 94143178827 z. -/
def route302 : Chain :=
  ⟨⟨16797340036882, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16797340036882 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 1780019 (mod 8388608): B = 16798368689938 (mod 79164837199872), clock 43, endpoint 179790257288 + 847288609443 z. -/
def route303 : Chain :=
  ⟨⟨16798368689938, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16798368689938 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 1780030 (mod 8388608): B = 16798472498962 (mod 79164837199872), clock 43, endpoint 59930456114 + 282429536481 z. -/
def route304 : Chain :=
  ⟨⟨16798472498962, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16798472498962 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 1780189 (mod 8388608): B = 16799973011218 (mod 79164837199872), clock 43, endpoint 179807428091 + 847288609443 z. -/
def route305 : Chain :=
  ⟨⟨16799973011218, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16799973011218 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 1780211 (mod 8388608): B = 16800180629266 (mod 79164837199872), clock 43, endpoint 6659616674 + 31381059609 z. -/
def route306 : Chain :=
  ⟨⟨16800180629266, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16800180629266 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 1780691 (mod 8388608): B = 16804710477586 (mod 79164837199872), clock 43, endpoint 59952710810 + 282429536481 z. -/
def route307 : Chain :=
  ⟨⟨16804710477586, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16804710477586 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 1780934 (mod 8388608): B = 16807003713298 (mod 79164837199872), clock 43, endpoint 539648029694 + 2541865828329 z. -/
def route308 : Chain :=
  ⟨⟨16807003713298, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16807003713298 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 1781468 (mod 8388608): B = 16812043169554 (mod 79164837199872), clock 43, endpoint 59978871020 + 282429536481 z. -/
def route309 : Chain :=
  ⟨⟨16812043169554, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16812043169554 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 1781546 (mod 8388608): B = 16812779269906 (mod 79164837199872), clock 43, endpoint 19993832381 + 94143178827 z. -/
def route310 : Chain :=
  ⟨⟨16812779269906, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16812779269906 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 1781806 (mod 8388608): B = 16815232937746 (mod 79164837199872), clock 43, endpoint 59990250881 + 282429536481 z. -/
def route311 : Chain :=
  ⟨⟨16815232937746, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16815232937746 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 1781849 (mod 8388608): B = 16815638736658 (mod 79164837199872), clock 43, endpoint 2221914764 + 10460353203 z. -/
def route312 : Chain :=
  ⟨⟨16815638736658, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16815638736658 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 1782135 (mod 8388608): B = 16818337771282 (mod 79164837199872), clock 43, endpoint 180003983177 + 847288609443 z. -/
def route313 : Chain :=
  ⟨⟨16818337771282, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16818337771282 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 1782660 (mod 8388608): B = 16823292292882 (mod 79164837199872), clock 43, endpoint 20006334515 + 94143178827 z. -/
def route314 : Chain :=
  ⟨⟨16823292292882, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16823292292882 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 1783079 (mod 8388608): B = 16827246472978 (mod 79164837199872), clock 43, endpoint 20011036844 + 94143178827 z. -/
def route315 : Chain :=
  ⟨⟨16827246472978, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16827246472978 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 1783359 (mod 8388608): B = 16829888884498 (mod 79164837199872), clock 43, endpoint 20014179212 + 94143178827 z. -/
def route316 : Chain :=
  ⟨⟨16829888884498, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16829888884498 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 1783773 (mod 8388608): B = 16833795878674 (mod 79164837199872), clock 43, endpoint 540508286495 + 2541865828329 z. -/
def route317 : Chain :=
  ⟨⟨16833795878674, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16833795878674 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 1784068 (mod 8388608): B = 16836579847954 (mod 79164837199872), clock 43, endpoint 60066408404 + 282429536481 z. -/
def route318 : Chain :=
  ⟨⟨16836579847954, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16836579847954 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 1784250 (mod 8388608): B = 16838297415442 (mod 79164837199872), clock 43, endpoint 6674726225 + 31381059609 z. -/
def route319 : Chain :=
  ⟨⟨16838297415442, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16838297415442 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 1784414 (mod 8388608): B = 16839845113618 (mod 79164837199872), clock 43, endpoint 180234172826 + 847288609443 z. -/
def route320 : Chain :=
  ⟨⟨16839845113618, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16839845113618 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 1784543 (mod 8388608): B = 16841062510354 (mod 79164837199872), clock 43, endpoint 20027466938 + 94143178827 z. -/
def route321 : Chain :=
  ⟨⟨16841062510354, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16841062510354 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 1786319 (mod 8388608): B = 16857822949138 (mod 79164837199872), clock 43, endpoint 20047398527 + 94143178827 z. -/
def route322 : Chain :=
  ⟨⟨16857822949138, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16857822949138 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 1786586 (mod 8388608): B = 16860342677266 (mod 79164837199872), clock 43, endpoint 6683465000 + 31381059609 z. -/
def route323 : Chain :=
  ⟨⟨16860342677266, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16860342677266 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 1786714 (mod 8388608): B = 16861550636818 (mod 79164837199872), clock 43, endpoint 60155494526 + 282429536481 z. -/
def route324 : Chain :=
  ⟨⟨16861550636818, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16861550636818 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 1786748 (mod 8388608): B = 16861871501074 (mod 79164837199872), clock 43, endpoint 60156639245 + 282429536481 z. -/
def route325 : Chain :=
  ⟨⟨16861871501074, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16861871501074 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 1787011 (mod 8388608): B = 16864353480466 (mod 79164837199872), clock 43, endpoint 20055164663 + 94143178827 z. -/
def route326 : Chain :=
  ⟨⟨16864353480466, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16864353480466 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 1787131 (mod 8388608): B = 16865485942546 (mod 79164837199872), clock 43, endpoint 60169534175 + 282429536481 z. -/
def route327 : Chain :=
  ⟨⟨16865485942546, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16865485942546 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 1787178 (mod 8388608): B = 16865929490194 (mod 79164837199872), clock 43, endpoint 6685679621 + 31381059609 z. -/
def route328 : Chain :=
  ⟨⟨16865929490194, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16865929490194 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 1787707 (mod 8388608): B = 16870921760530 (mod 79164837199872), clock 43, endpoint 20062975691 + 94143178827 z. -/
def route329 : Chain :=
  ⟨⟨16870921760530, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16870921760530 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 1788489 (mod 8388608): B = 16878301638418 (mod 79164837199872), clock 43, endpoint 60215255624 + 282429536481 z. -/
def route330 : Chain :=
  ⟨⟨16878301638418, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16878301638418 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 1788752 (mod 8388608): B = 16880783617810 (mod 79164837199872), clock 43, endpoint 20074703456 + 94143178827 z. -/
def route331 : Chain :=
  ⟨⟨16880783617810, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16880783617810 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 1789263 (mod 8388608): B = 16885606018834 (mod 79164837199872), clock 43, endpoint 6693479426 + 31381059609 z. -/
def route332 : Chain :=
  ⟨⟨16885606018834, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16885606018834 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 1789440 (mod 8388608): B = 16887276400402 (mod 79164837199872), clock 43, endpoint 60247274105 + 282429536481 z. -/
def route333 : Chain :=
  ⟨⟨16887276400402, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16887276400402 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 1789499 (mod 8388608): B = 16887833194258 (mod 79164837199872), clock 43, endpoint 60249260531 + 282429536481 z. -/
def route334 : Chain :=
  ⟨⟨16887833194258, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16887833194258 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 1789661 (mod 8388608): B = 16889362018066 (mod 79164837199872), clock 43, endpoint 20084904929 + 94143178827 z. -/
def route335 : Chain :=
  ⟨⟨16889362018066, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16889362018066 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 1790109 (mod 8388608): B = 16893589876498 (mod 79164837199872), clock 43, endpoint 6696644240 + 31381059609 z. -/
def route336 : Chain :=
  ⟨⟨16893589876498, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16893589876498 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 1790171 (mod 8388608): B = 16894174981906 (mod 79164837199872), clock 43, endpoint 60271885577 + 282429536481 z. -/
def route337 : Chain :=
  ⟨⟨16894174981906, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16894174981906 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 1790292 (mod 8388608): B = 16895316881170 (mod 79164837199872), clock 43, endpoint 180827878295 + 847288609443 z. -/
def route338 : Chain :=
  ⟨⟨16895316881170, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16895316881170 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 1790829 (mod 8388608): B = 16900384648978 (mod 79164837199872), clock 43, endpoint 6699337697 + 31381059609 z. -/
def route339 : Chain :=
  ⟨⟨16900384648978, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16900384648978 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 1791060 (mod 8388608): B = 16902564638482 (mod 79164837199872), clock 43, endpoint 542716349651 + 2541865828329 z. -/
def route340 : Chain :=
  ⟨⟨16902564638482, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16902564638482 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 1791219 (mod 8388608): B = 16904065150738 (mod 79164837199872), clock 43, endpoint 60307169876 + 282429536481 z. -/
def route341 : Chain :=
  ⟨⟨16904065150738, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16904065150738 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 1791360 (mod 8388608): B = 16905395793682 (mod 79164837199872), clock 43, endpoint 180935751287 + 847288609443 z. -/
def route342 : Chain :=
  ⟨⟨16905395793682, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16905395793682 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 1791534 (mod 8388608): B = 16907037863698 (mod 79164837199872), clock 43, endpoint 180953326100 + 847288609443 z. -/
def route343 : Chain :=
  ⟨⟨16907037863698, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16907037863698 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 1791657 (mod 8388608): B = 16908198637330 (mod 79164837199872), clock 43, endpoint 542897249033 + 2541865828329 z. -/
def route344 : Chain :=
  ⟨⟨16908198637330, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16908198637330 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 1791695 (mod 8388608): B = 16908557250322 (mod 79164837199872), clock 43, endpoint 60323195954 + 282429536481 z. -/
def route345 : Chain :=
  ⟨⟨16908557250322, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16908557250322 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 1792318 (mod 8388608): B = 16914436615954 (mod 79164837199872), clock 43, endpoint 60344171255 + 282429536481 z. -/
def route346 : Chain :=
  ⟨⟨16914436615954, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16914436615954 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 1792577 (mod 8388608): B = 16916880846610 (mod 79164837199872), clock 43, endpoint 60352891325 + 282429536481 z. -/
def route347 : Chain :=
  ⟨⟨16916880846610, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16916880846610 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 1793220 (mod 8388608): B = 16922948955922 (mod 79164837199872), clock 43, endpoint 181123619978 + 847288609443 z. -/
def route348 : Chain :=
  ⟨⟨16922948955922, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16922948955922 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 1793375 (mod 8388608): B = 16924411719442 (mod 79164837199872), clock 43, endpoint 6708862064 + 31381059609 z. -/
def route349 : Chain :=
  ⟨⟨16924411719442, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16924411719442 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 1793478 (mod 8388608): B = 16925383749394 (mod 79164837199872), clock 43, endpoint 60383226395 + 282429536481 z. -/
def route350 : Chain :=
  ⟨⟨16925383749394, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16925383749394 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 1793652 (mod 8388608): B = 16927025819410 (mod 79164837199872), clock 43, endpoint 60389084666 + 282429536481 z. -/
def route351 : Chain :=
  ⟨⟨16927025819410, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16927025819410 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 1793687 (mod 8388608): B = 16927356120850 (mod 79164837199872), clock 43, endpoint 60390263054 + 282429536481 z. -/
def route352 : Chain :=
  ⟨⟨16927356120850, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16927356120850 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 1793920 (mod 8388608): B = 16929554984722 (mod 79164837199872), clock 43, endpoint 60398107751 + 282429536481 z. -/
def route353 : Chain :=
  ⟨⟨16929554984722, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16929554984722 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 1794024 (mod 8388608): B = 16930536451858 (mod 79164837199872), clock 43, endpoint 60401609246 + 282429536481 z. -/
def route354 : Chain :=
  ⟨⟨16930536451858, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16930536451858 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 1794110 (mod 8388608): B = 16931348049682 (mod 79164837199872), clock 43, endpoint 181213514138 + 847288609443 z. -/
def route355 : Chain :=
  ⟨⟨16931348049682, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16931348049682 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 1794160 (mod 8388608): B = 16931819908882 (mod 79164837199872), clock 43, endpoint 181218564371 + 847288609443 z. -/
def route356 : Chain :=
  ⟨⟨16931819908882, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16931819908882 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 1794223 (mod 8388608): B = 16932414451474 (mod 79164837199872), clock 43, endpoint 2237344787 + 10460353203 z. -/
def route357 : Chain :=
  ⟨⟨16932414451474, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16932414451474 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 1794287 (mod 8388608): B = 16933018431250 (mod 79164837199872), clock 43, endpoint 20136821330 + 94143178827 z. -/
def route358 : Chain :=
  ⟨⟨16933018431250, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16933018431250 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 1794322 (mod 8388608): B = 16933348732690 (mod 79164837199872), clock 43, endpoint 20137214126 + 94143178827 z. -/
def route359 : Chain :=
  ⟨⟨16933348732690, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16933348732690 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 1794372 (mod 8388608): B = 16933820591890 (mod 79164837199872), clock 43, endpoint 60413325788 + 282429536481 z. -/
def route360 : Chain :=
  ⟨⟨16933820591890, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16933820591890 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 1794763 (mod 8388608): B = 16937510530834 (mod 79164837199872), clock 43, endpoint 6714054452 + 31381059609 z. -/
def route361 : Chain :=
  ⟨⟨16937510530834, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16937510530834 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 1795906 (mod 8388608): B = 16948297232146 (mod 79164837199872), clock 43, endpoint 60464972846 + 282429536481 z. -/
def route362 : Chain :=
  ⟨⟨16948297232146, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16948297232146 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 1796445 (mod 8388608): B = 16953383874322 (mod 79164837199872), clock 43, endpoint 20161040006 + 94143178827 z. -/
def route363 : Chain :=
  ⟨⟨16953383874322, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16953383874322 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 1797092 (mod 8388608): B = 16959489732370 (mod 79164837199872), clock 43, endpoint 181514710073 + 847288609443 z. -/
def route364 : Chain :=
  ⟨⟨16959489732370, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16959489732370 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 1797155 (mod 8388608): B = 16960084274962 (mod 79164837199872), clock 43, endpoint 181521073367 + 847288609443 z. -/
def route365 : Chain :=
  ⟨⟨16960084274962, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16960084274962 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 1797421 (mod 8388608): B = 16962594565906 (mod 79164837199872), clock 43, endpoint 20171993402 + 94143178827 z. -/
def route366 : Chain :=
  ⟨⟨16962594565906, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16962594565906 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 1797988 (mod 8388608): B = 16967945449234 (mod 79164837199872), clock 43, endpoint 20178356696 + 94143178827 z. -/
def route367 : Chain :=
  ⟨⟨16967945449234, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16967945449234 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 1798295 (mod 8388608): B = 16970842664722 (mod 79164837199872), clock 43, endpoint 181636218695 + 847288609443 z. -/
def route368 : Chain :=
  ⟨⟨16970842664722, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16970842664722 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 1798349 (mod 8388608): B = 16971352272658 (mod 79164837199872), clock 43, endpoint 2242489790 + 10460353203 z. -/
def route369 : Chain :=
  ⟨⟨16971352272658, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16971352272658 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 1798398 (mod 8388608): B = 16971814694674 (mod 79164837199872), clock 43, endpoint 20182958021 + 94143178827 z. -/
def route370 : Chain :=
  ⟨⟨16971814694674, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16971814694674 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 1799369 (mod 8388608): B = 16980978200338 (mod 79164837199872), clock 43, endpoint 20193855302 + 94143178827 z. -/
def route371 : Chain :=
  ⟨⟨16980978200338, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16980978200338 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 1799684 (mod 8388608): B = 16983950913298 (mod 79164837199872), clock 43, endpoint 20197390466 + 94143178827 z. -/
def route372 : Chain :=
  ⟨⟨16983950913298, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16983950913298 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 1799787 (mod 8388608): B = 16984922943250 (mod 79164837199872), clock 43, endpoint 20198546408 + 94143178827 z. -/
def route373 : Chain :=
  ⟨⟨16984922943250, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16984922943250 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 1799858 (mod 8388608): B = 16985592983314 (mod 79164837199872), clock 43, endpoint 6733114409 + 31381059609 z. -/
def route374 : Chain :=
  ⟨⟨16985592983314, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16985592983314 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 1800193 (mod 8388608): B = 16988754439954 (mod 79164837199872), clock 43, endpoint 6734367614 + 31381059609 z. -/
def route375 : Chain :=
  ⟨⟨16988754439954, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16988754439954 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 1800446 (mod 8388608): B = 16991142047506 (mod 79164837199872), clock 43, endpoint 181853479748 + 847288609443 z. -/
def route376 : Chain :=
  ⟨⟨16991142047506, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16991142047506 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 1800537 (mod 8388608): B = 16992000831250 (mod 79164837199872), clock 43, endpoint 60620890394 + 282429536481 z. -/
def route377 : Chain :=
  ⟨⟨16992000831250, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16992000831250 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 1800763 (mod 8388608): B = 16994133634834 (mod 79164837199872), clock 43, endpoint 20209499804 + 94143178827 z. -/
def route378 : Chain :=
  ⟨⟨16994133634834, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16994133634834 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 1800812 (mod 8388608): B = 16994596056850 (mod 79164837199872), clock 43, endpoint 60630149153 + 282429536481 z. -/
def route379 : Chain :=
  ⟨⟨16994596056850, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16994596056850 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 1801099 (mod 8388608): B = 16997304528658 (mod 79164837199872), clock 43, endpoint 2245918961 + 10460353203 z. -/
def route380 : Chain :=
  ⟨⟨16997304528658, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16997304528658 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 1801206 (mod 8388608): B = 16998314307346 (mod 79164837199872), clock 43, endpoint 60643414433 + 282429536481 z. -/
def route381 : Chain :=
  ⟨⟨16998314307346, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16998314307346 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 1801319 (mod 8388608): B = 16999380709138 (mod 79164837199872), clock 43, endpoint 6738579884 + 31381059609 z. -/
def route382 : Chain :=
  ⟨⟨16999380709138, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16999380709138 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 1801560 (mod 8388608): B = 17001655070482 (mod 79164837199872), clock 43, endpoint 181965998954 + 847288609443 z. -/
def route383 : Chain :=
  ⟨⟨17001655070482, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17001655070482 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 1801659 (mod 8388608): B = 17002589351698 (mod 79164837199872), clock 43, endpoint 60658666139 + 282429536481 z. -/
def route384 : Chain :=
  ⟨⟨17002589351698, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17002589351698 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 1801787 (mod 8388608): B = 17003797311250 (mod 79164837199872), clock 43, endpoint 60662975672 + 282429536481 z. -/
def route385 : Chain :=
  ⟨⟨17003797311250, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17003797311250 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 1801972 (mod 8388608): B = 17005543190290 (mod 79164837199872), clock 43, endpoint 60669204293 + 282429536481 z. -/
def route386 : Chain :=
  ⟨⟨17005543190290, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17005543190290 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 1802889 (mod 8388608): B = 17014197088018 (mod 79164837199872), clock 43, endpoint 60700078055 + 282429536481 z. -/
def route387 : Chain :=
  ⟨⟨17014197088018, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17014197088018 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 1803328 (mod 8388608): B = 17018340011794 (mod 79164837199872), clock 43, endpoint 6746095379 + 31381059609 z. -/
def route388 : Chain :=
  ⟨⟨17018340011794, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17018340011794 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 1803532 (mod 8388608): B = 17020265197330 (mod 79164837199872), clock 43, endpoint 182165180168 + 847288609443 z. -/
def route389 : Chain :=
  ⟨⟨17020265197330, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17020265197330 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 1803616 (mod 8388608): B = 17021057920786 (mod 79164837199872), clock 43, endpoint 20241518285 + 94143178827 z. -/
def route390 : Chain :=
  ⟨⟨17021057920786, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17021057920786 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 1803954 (mod 8388608): B = 17024247688978 (mod 79164837199872), clock 43, endpoint 2249479064 + 10460353203 z. -/
def route391 : Chain :=
  ⟨⟨17024247688978, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17024247688978 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 1803991 (mod 8388608): B = 17024596864786 (mod 79164837199872), clock 43, endpoint 60737180438 + 282429536481 z. -/
def route392 : Chain :=
  ⟨⟨17024596864786, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17024596864786 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 1804052 (mod 8388608): B = 17025172533010 (mod 79164837199872), clock 43, endpoint 546653107793 + 2541865828329 z. -/
def route393 : Chain :=
  ⟨⟨17025172533010, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17025172533010 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 1804061 (mod 8388608): B = 17025257467666 (mod 79164837199872), clock 43, endpoint 60739537214 + 282429536481 z. -/
def route394 : Chain :=
  ⟨⟨17025257467666, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17025257467666 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 1804382 (mod 8388608): B = 17028286803730 (mod 79164837199872), clock 43, endpoint 20250114905 + 94143178827 z. -/
def route395 : Chain :=
  ⟨⟨17028286803730, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17028286803730 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 1804502 (mod 8388608): B = 17029419265810 (mod 79164837199872), clock 43, endpoint 60754384901 + 282429536481 z. -/
def route396 : Chain :=
  ⟨⟨17029419265810, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17029419265810 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 1804592 (mod 8388608): B = 17030268612370 (mod 79164837199872), clock 43, endpoint 20252471681 + 94143178827 z. -/
def route397 : Chain :=
  ⟨⟨17030268612370, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17030268612370 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 1805095 (mod 8388608): B = 17035015515922 (mod 79164837199872), clock 43, endpoint 60774350159 + 282429536481 z. -/
def route398 : Chain :=
  ⟨⟨17035015515922, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17035015515922 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 1806206 (mod 8388608): B = 17045500227346 (mod 79164837199872), clock 43, endpoint 182435266664 + 847288609443 z. -/
def route399 : Chain :=
  ⟨⟨17045500227346, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17045500227346 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 1806436 (mod 8388608): B = 17047670779666 (mod 79164837199872), clock 43, endpoint 20273166416 + 94143178827 z. -/
def route400 : Chain :=
  ⟨⟨17047670779666, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17047670779666 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 1807310 (mod 8388608): B = 17055918878482 (mod 79164837199872), clock 43, endpoint 60848925275 + 282429536481 z. -/
def route401 : Chain :=
  ⟨⟨17055918878482, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17055918878482 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 1807619 (mod 8388608): B = 17058834968338 (mod 79164837199872), clock 43, endpoint 20286442919 + 94143178827 z. -/
def route402 : Chain :=
  ⟨⟨17058834968338, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17058834968338 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 1807668 (mod 8388608): B = 17059297390354 (mod 79164837199872), clock 43, endpoint 182582935496 + 847288609443 z. -/
def route403 : Chain :=
  ⟨⟨17059297390354, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17059297390354 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 1807975 (mod 8388608): B = 17062194605842 (mod 79164837199872), clock 43, endpoint 20290438217 + 94143178827 z. -/
def route404 : Chain :=
  ⟨⟨17062194605842, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17062194605842 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 1808061 (mod 8388608): B = 17063006203666 (mod 79164837199872), clock 43, endpoint 6763801124 + 31381059609 z. -/
def route405 : Chain :=
  ⟨⟨17063006203666, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17063006203666 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 1808526 (mod 8388608): B = 17067394494226 (mod 79164837199872), clock 43, endpoint 20296621946 + 94143178827 z. -/
def route406 : Chain :=
  ⟨⟨17067394494226, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17067394494226 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 1808609 (mod 8388608): B = 17068177780498 (mod 79164837199872), clock 43, endpoint 548033942684 + 2541865828329 z. -/
def route407 : Chain :=
  ⟨⟨17068177780498, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17068177780498 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 1808865 (mod 8388608): B = 17070593699602 (mod 79164837199872), clock 43, endpoint 60901279364 + 282429536481 z. -/
def route408 : Chain :=
  ⟨⟨17070593699602, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17070593699602 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 1808993 (mod 8388608): B = 17071801659154 (mod 79164837199872), clock 43, endpoint 60905588897 + 282429536481 z. -/
def route409 : Chain :=
  ⟨⟨17071801659154, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17071801659154 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 1809116 (mod 8388608): B = 17072962432786 (mod 79164837199872), clock 43, endpoint 20303243363 + 94143178827 z. -/
def route410 : Chain :=
  ⟨⟨17072962432786, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17072962432786 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 1809186 (mod 8388608): B = 17073623035666 (mod 79164837199872), clock 43, endpoint 20304028955 + 94143178827 z. -/
def route411 : Chain :=
  ⟨⟨17073623035666, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17073623035666 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 1809245 (mod 8388608): B = 17074179829522 (mod 79164837199872), clock 43, endpoint 6768230366 + 31381059609 z. -/
def route412 : Chain :=
  ⟨⟨17074179829522, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17074179829522 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 1809321 (mod 8388608): B = 17074897055506 (mod 79164837199872), clock 43, endpoint 6768514676 + 31381059609 z. -/
def route413 : Chain :=
  ⟨⟨17074897055506, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17074897055506 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 1809455 (mod 8388608): B = 17076161638162 (mod 79164837199872), clock 43, endpoint 60921143624 + 282429536481 z. -/
def route414 : Chain :=
  ⟨⟨17076161638162, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17076161638162 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 1809515 (mod 8388608): B = 17076727869202 (mod 79164837199872), clock 43, endpoint 60923163710 + 282429536481 z. -/
def route415 : Chain :=
  ⟨⟨17076727869202, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17076727869202 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 1809660 (mod 8388608): B = 17078096260882 (mod 79164837199872), clock 43, endpoint 182784136805 + 847288609443 z. -/
def route416 : Chain :=
  ⟨⟨17078096260882, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17078096260882 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 1809725 (mod 8388608): B = 17078709677842 (mod 79164837199872), clock 43, endpoint 60930234038 + 282429536481 z. -/
def route417 : Chain :=
  ⟨⟨17078709677842, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17078709677842 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 1809778 (mod 8388608): B = 17079209848594 (mod 79164837199872), clock 43, endpoint 20310672818 + 94143178827 z. -/
def route418 : Chain :=
  ⟨⟨17079209848594, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17079209848594 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 1810079 (mod 8388608): B = 17082050440978 (mod 79164837199872), clock 43, endpoint 6771350288 + 31381059609 z. -/
def route419 : Chain :=
  ⟨⟨17082050440978, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17082050440978 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 1810420 (mod 8388608): B = 17085268520722 (mod 79164837199872), clock 43, endpoint 60953633453 + 282429536481 z. -/
def route420 : Chain :=
  ⟨⟨17085268520722, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17085268520722 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 1810706 (mod 8388608): B = 17087967555346 (mod 79164837199872), clock 43, endpoint 6773695841 + 31381059609 z. -/
def route421 : Chain :=
  ⟨⟨17087967555346, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17087967555346 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 1810754 (mod 8388608): B = 17088420540178 (mod 79164837199872), clock 43, endpoint 20321626214 + 94143178827 z. -/
def route422 : Chain :=
  ⟨⟨17088420540178, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17088420540178 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 1810977 (mod 8388608): B = 17090525032210 (mod 79164837199872), clock 43, endpoint 60972386654 + 282429536481 z. -/
def route423 : Chain :=
  ⟨⟨17090525032210, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17090525032210 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 1811186 (mod 8388608): B = 17092497403666 (mod 79164837199872), clock 43, endpoint 60979423313 + 282429536481 z. -/
def route424 : Chain :=
  ⟨⟨17092497403666, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17092497403666 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 1811220 (mod 8388608): B = 17092818267922 (mod 79164837199872), clock 43, endpoint 60980568032 + 282429536481 z. -/
def route425 : Chain :=
  ⟨⟨17092818267922, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17092818267922 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 1811674 (mod 8388608): B = 17097102749458 (mod 79164837199872), clock 43, endpoint 60995853407 + 282429536481 z. -/
def route426 : Chain :=
  ⟨⟨17097102749458, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17097102749458 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 1811708 (mod 8388608): B = 17097423613714 (mod 79164837199872), clock 43, endpoint 60996998126 + 282429536481 z. -/
def route427 : Chain :=
  ⟨⟨17097423613714, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17097423613714 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 1811890 (mod 8388608): B = 17099141181202 (mod 79164837199872), clock 43, endpoint 6778125083 + 31381059609 z. -/
def route428 : Chain :=
  ⟨⟨17099141181202, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17099141181202 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 1811960 (mod 8388608): B = 17099801784082 (mod 79164837199872), clock 43, endpoint 6778386947 + 31381059609 z. -/
def route429 : Chain :=
  ⟨⟨17099801784082, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17099801784082 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 1812230 (mod 8388608): B = 17102349823762 (mod 79164837199872), clock 43, endpoint 61014572939 + 282429536481 z. -/
def route430 : Chain :=
  ⟨⟨17102349823762, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17102349823762 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 1812481 (mod 8388608): B = 17104718556946 (mod 79164837199872), clock 43, endpoint 2260111988 + 10460353203 z. -/
def route431 : Chain :=
  ⟨⟨17104718556946, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17104718556946 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 1812519 (mod 8388608): B = 17105077169938 (mod 79164837199872), clock 43, endpoint 2260159373 + 10460353203 z. -/
def route432 : Chain :=
  ⟨⟨17105077169938, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17105077169938 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 1812632 (mod 8388608): B = 17106143571730 (mod 79164837199872), clock 43, endpoint 20342702522 + 94143178827 z. -/
def route433 : Chain :=
  ⟨⟨17106143571730, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17106143571730 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 1813140 (mod 8388608): B = 17110937661202 (mod 79164837199872), clock 43, endpoint 183135633068 + 847288609443 z. -/
def route434 : Chain :=
  ⟨⟨17110937661202, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17110937661202 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 1814144 (mod 8388608): B = 17120412593938 (mod 79164837199872), clock 43, endpoint 549711125282 + 2541865828329 z. -/
def route435 : Chain :=
  ⟨⟨17120412593938, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17120412593938 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 1814199 (mod 8388608): B = 17120931639058 (mod 79164837199872), clock 43, endpoint 20360288558 + 94143178827 z. -/
def route436 : Chain :=
  ⟨⟨17120931639058, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17120931639058 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 1814424 (mod 8388608): B = 17123055005458 (mod 79164837199872), clock 43, endpoint 61088441024 + 282429536481 z. -/
def route437 : Chain :=
  ⟨⟨17123055005458, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17123055005458 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 1814493 (mod 8388608): B = 17123706171154 (mod 79164837199872), clock 43, endpoint 61090764131 + 282429536481 z. -/
def route438 : Chain :=
  ⟨⟨17123706171154, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17123706171154 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 1814504 (mod 8388608): B = 17123809980178 (mod 79164837199872), clock 43, endpoint 61091134481 + 282429536481 z. -/
def route439 : Chain :=
  ⟨⟨17123809980178, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17123809980178 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 1814621 (mod 8388608): B = 17124914130706 (mod 79164837199872), clock 43, endpoint 20365024556 + 94143178827 z. -/
def route440 : Chain :=
  ⟨⟨17124914130706, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17124914130706 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 1814850 (mod 8388608): B = 17127075245842 (mod 79164837199872), clock 43, endpoint 6789198188 + 31381059609 z. -/
def route441 : Chain :=
  ⟨⟨17127075245842, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17127075245842 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 1815210 (mod 8388608): B = 17130472632082 (mod 79164837199872), clock 43, endpoint 20371634750 + 94143178827 z. -/
def route442 : Chain :=
  ⟨⟨17130472632082, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17130472632082 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 1815789 (mod 8388608): B = 17135936761618 (mod 79164837199872), clock 43, endpoint 6792710906 + 31381059609 z. -/
def route443 : Chain :=
  ⟨⟨17135936761618, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17135936761618 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 1816082 (mod 8388608): B = 17138701856530 (mod 79164837199872), clock 43, endpoint 20381420981 + 94143178827 z. -/
def route444 : Chain :=
  ⟨⟨17138701856530, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17138701856530 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 1816465 (mod 8388608): B = 17142316298002 (mod 79164837199872), clock 43, endpoint 61157157869 + 282429536481 z. -/
def route445 : Chain :=
  ⟨⟨17142316298002, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17142316298002 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 1816542 (mod 8388608): B = 17143042961170 (mod 79164837199872), clock 43, endpoint 550437752897 + 2541865828329 z. -/
def route446 : Chain :=
  ⟨⟨17143042961170, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17143042961170 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 1817383 (mod 8388608): B = 17150979632914 (mod 79164837199872), clock 43, endpoint 61188065300 + 282429536481 z. -/
def route447 : Chain :=
  ⟨⟨17150979632914, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17150979632914 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 1817588 (mod 8388608): B = 17152914255634 (mod 79164837199872), clock 43, endpoint 183584901854 + 847288609443 z. -/
def route448 : Chain :=
  ⟨⟨17152914255634, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17152914255634 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 1817835 (mod 8388608): B = 17155245240082 (mod 79164837199872), clock 43, endpoint 61203283337 + 282429536481 z. -/
def route449 : Chain :=
  ⟨⟨17155245240082, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17155245240082 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 1818020 (mod 8388608): B = 17156991119122 (mod 79164837199872), clock 43, endpoint 61209511958 + 282429536481 z. -/
def route450 : Chain :=
  ⟨⟨17156991119122, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17156991119122 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 1818368 (mod 8388608): B = 17160275259154 (mod 79164837199872), clock 43, endpoint 61221228500 + 282429536481 z. -/
def route451 : Chain :=
  ⟨⟨17160275259154, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17160275259154 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 1818550 (mod 8388608): B = 17161992826642 (mod 79164837199872), clock 43, endpoint 20409118706 + 94143178827 z. -/
def route452 : Chain :=
  ⟨⟨17161992826642, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17161992826642 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 1818960 (mod 8388608): B = 17165862072082 (mod 79164837199872), clock 43, endpoint 61241160089 + 282429536481 z. -/
def route453 : Chain :=
  ⟨⟨17165862072082, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17165862072082 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 1819134 (mod 8388608): B = 17167504142098 (mod 79164837199872), clock 43, endpoint 61247018360 + 282429536481 z. -/
def route454 : Chain :=
  ⟨⟨17167504142098, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17167504142098 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 1819169 (mod 8388608): B = 17167834443538 (mod 79164837199872), clock 43, endpoint 61248196748 + 282429536481 z. -/
def route455 : Chain :=
  ⟨⟨17167834443538, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17167834443538 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 1819284 (mod 8388608): B = 17168919719698 (mod 79164837199872), clock 43, endpoint 551268617339 + 2541865828329 z. -/
def route456 : Chain :=
  ⟨⟨17168919719698, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17168919719698 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 1819421 (mod 8388608): B = 17170212613906 (mod 79164837199872), clock 43, endpoint 20418893714 + 94143178827 z. -/
def route457 : Chain :=
  ⟨⟨17170212613906, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17170212613906 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 1819803 (mod 8388608): B = 17173817618194 (mod 79164837199872), clock 43, endpoint 20423180801 + 94143178827 z. -/
def route458 : Chain :=
  ⟨⟨17173817618194, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17173817618194 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 1819933 (mod 8388608): B = 17175044452114 (mod 79164837199872), clock 43, endpoint 6808213253 + 31381059609 z. -/
def route459 : Chain :=
  ⟨⟨17175044452114, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17175044452114 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 1821300 (mod 8388608): B = 17187945082642 (mod 79164837199872), clock 43, endpoint 20439981245 + 94143178827 z. -/
def route460 : Chain :=
  ⟨⟨17187945082642, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17187945082642 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 1821743 (mod 8388608): B = 17192125755154 (mod 79164837199872), clock 43, endpoint 2271661436 + 10460353203 z. -/
def route461 : Chain :=
  ⟨⟨17192125755154, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17192125755154 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 1821986 (mod 8388608): B = 17194418990866 (mod 79164837199872), clock 43, endpoint 6815893349 + 31381059609 z. -/
def route462 : Chain :=
  ⟨⟨17194418990866, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17194418990866 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 1822365 (mod 8388608): B = 17197995683602 (mod 79164837199872), clock 43, endpoint 61355800397 + 282429536481 z. -/
def route463 : Chain :=
  ⟨⟨17197995683602, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17197995683602 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 1822708 (mod 8388608): B = 17201232637714 (mod 79164837199872), clock 43, endpoint 61367348594 + 282429536481 z. -/
def route464 : Chain :=
  ⟨⟨17201232637714, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17201232637714 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 1823350 (mod 8388608): B = 17207291309842 (mod 79164837199872), clock 43, endpoint 61388963594 + 282429536481 z. -/
def route465 : Chain :=
  ⟨⟨17207291309842, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17207291309842 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 1823453 (mod 8388608): B = 17208263339794 (mod 79164837199872), clock 43, endpoint 6821381270 + 31381059609 z. -/
def route466 : Chain :=
  ⟨⟨17208263339794, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17208263339794 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 1823969 (mod 8388608): B = 17213132926738 (mod 79164837199872), clock 43, endpoint 6823311581 + 31381059609 z. -/
def route467 : Chain :=
  ⟨⟨17213132926738, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17213132926738 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 1824039 (mod 8388608): B = 17213793529618 (mod 79164837199872), clock 43, endpoint 6823573445 + 31381059609 z. -/
def route468 : Chain :=
  ⟨⟨17213793529618, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17213793529618 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 1824222 (mod 8388608): B = 17215520534290 (mod 79164837199872), clock 43, endpoint 184254966857 + 847288609443 z. -/
def route469 : Chain :=
  ⟨⟨17215520534290, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17215520534290 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 1824225 (mod 8388608): B = 17215548845842 (mod 79164837199872), clock 43, endpoint 20472807764 + 94143178827 z. -/
def route470 : Chain :=
  ⟨⟨17215548845842, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17215548845842 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 1824240 (mod 8388608): B = 17215690403602 (mod 79164837199872), clock 43, endpoint 61418928314 + 282429536481 z. -/
def route471 : Chain :=
  ⟨⟨17215690403602, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17215690403602 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 1824356 (mod 8388608): B = 17216785116946 (mod 79164837199872), clock 43, endpoint 61422833828 + 282429536481 z. -/
def route472 : Chain :=
  ⟨⟨17216785116946, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17216785116946 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 1824609 (mod 8388608): B = 17219172724498 (mod 79164837199872), clock 43, endpoint 20477117297 + 94143178827 z. -/
def route473 : Chain :=
  ⟨⟨17219172724498, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17219172724498 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 1824744 (mod 8388608): B = 17220446744338 (mod 79164837199872), clock 43, endpoint 184307691296 + 847288609443 z. -/
def route474 : Chain :=
  ⟨⟨17220446744338, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17220446744338 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 1825168 (mod 8388608): B = 17224448110354 (mod 79164837199872), clock 43, endpoint 61450172426 + 282429536481 z. -/
def route475 : Chain :=
  ⟨⟨17224448110354, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17224448110354 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 1825234 (mod 8388608): B = 17225070964498 (mod 79164837199872), clock 43, endpoint 20484131510 + 94143178827 z. -/
def route476 : Chain :=
  ⟨⟨17225070964498, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17225070964498 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 1825408 (mod 8388608): B = 17226713034514 (mod 79164837199872), clock 43, endpoint 20486084267 + 94143178827 z. -/
def route477 : Chain :=
  ⟨⟨17226713034514, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17226713034514 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 1825505 (mod 8388608): B = 17227628441362 (mod 79164837199872), clock 43, endpoint 61461518618 + 282429536481 z. -/
def route478 : Chain :=
  ⟨⟨17227628441362, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17227628441362 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 1825617 (mod 8388608): B = 17228685405970 (mod 79164837199872), clock 43, endpoint 20488429820 + 94143178827 z. -/
def route479 : Chain :=
  ⟨⟨17228685405970, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17228685405970 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 1825826 (mod 8388608): B = 17230657777426 (mod 79164837199872), clock 43, endpoint 20490775373 + 94143178827 z. -/
def route480 : Chain :=
  ⟨⟨17230657777426, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17230657777426 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 1826060 (mod 8388608): B = 17232866078482 (mod 79164837199872), clock 43, endpoint 184440613445 + 847288609443 z. -/
def route481 : Chain :=
  ⟨⟨17232866078482, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17232866078482 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 1826210 (mod 8388608): B = 17234281656082 (mod 79164837199872), clock 43, endpoint 20495084906 + 94143178827 z. -/
def route482 : Chain :=
  ⟨⟨17234281656082, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17234281656082 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 1826612 (mod 8388608): B = 17238075404050 (mod 79164837199872), clock 43, endpoint 184496368025 + 847288609443 z. -/
def route483 : Chain :=
  ⟨⟨17238075404050, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17238075404050 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 1826705 (mod 8388608): B = 17238953062162 (mod 79164837199872), clock 43, endpoint 184505761460 + 847288609443 z. -/
def route484 : Chain :=
  ⟨⟨17238953062162, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17238953062162 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 1827009 (mod 8388608): B = 17241821966098 (mod 79164837199872), clock 43, endpoint 20504051876 + 94143178827 z. -/
def route485 : Chain :=
  ⟨⟨17241821966098, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17241821966098 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 1827591 (mod 8388608): B = 17247314407186 (mod 79164837199872), clock 43, endpoint 6836861171 + 31381059609 z. -/
def route486 : Chain :=
  ⟨⟨17247314407186, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17247314407186 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 1827792 (mod 8388608): B = 17249211281170 (mod 79164837199872), clock 43, endpoint 61538517848 + 282429536481 z. -/
def route487 : Chain :=
  ⟨⟨17249211281170, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17249211281170 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 1827801 (mod 8388608): B = 17249296215826 (mod 79164837199872), clock 43, endpoint 6837646763 + 31381059609 z. -/
def route488 : Chain :=
  ⟨⟨17249296215826, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17249296215826 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 1828078 (mod 8388608): B = 17251910315794 (mod 79164837199872), clock 43, endpoint 6838682996 + 31381059609 z. -/
def route489 : Chain :=
  ⟨⟨17251910315794, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17251910315794 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 1828266 (mod 8388608): B = 17253684506386 (mod 79164837199872), clock 43, endpoint 20518158863 + 94143178827 z. -/
def route490 : Chain :=
  ⟨⟨17253684506386, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17253684506386 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 1828279 (mod 8388608): B = 17253807189778 (mod 79164837199872), clock 43, endpoint 61554914273 + 282429536481 z. -/
def route491 : Chain :=
  ⟨⟨17253807189778, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17253807189778 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 1828318 (mod 8388608): B = 17254175239954 (mod 79164837199872), clock 43, endpoint 184668681998 + 847288609443 z. -/
def route492 : Chain :=
  ⟨⟨17254175239954, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17254175239954 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 1828420 (mod 8388608): B = 17255137832722 (mod 79164837199872), clock 43, endpoint 554036953421 + 2541865828329 z. -/
def route493 : Chain :=
  ⟨⟨17255137832722, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17255137832722 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 1828504 (mod 8388608): B = 17255930556178 (mod 79164837199872), clock 43, endpoint 184687468868 + 847288609443 z. -/
def route494 : Chain :=
  ⟨⟨17255930556178, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17255930556178 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 1828992 (mod 8388608): B = 17260535901970 (mod 79164837199872), clock 43, endpoint 184736759150 + 847288609443 z. -/
def route495 : Chain :=
  ⟨⟨17260535901970, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17260535901970 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 1829028 (mod 8388608): B = 17260875640594 (mod 79164837199872), clock 43, endpoint 20526710591 + 94143178827 z. -/
def route496 : Chain :=
  ⟨⟨17260875640594, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17260875640594 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 1829462 (mod 8388608): B = 17264971378450 (mod 79164837199872), clock 43, endpoint 61594743782 + 282429536481 z. -/
def route497 : Chain :=
  ⟨⟨17264971378450, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17264971378450 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 1829482 (mod 8388608): B = 17265160122130 (mod 79164837199872), clock 43, endpoint 20531805716 + 94143178827 z. -/
def route498 : Chain :=
  ⟨⟨17265160122130, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17265160122130 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 1829584 (mod 8388608): B = 17266122714898 (mod 79164837199872), clock 43, endpoint 184796553917 + 847288609443 z. -/
def route499 : Chain :=
  ⟨⟨17266122714898, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17266122714898 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 1829585 (mod 8388608): B = 17266132152082 (mod 79164837199872), clock 43, endpoint 20532961658 + 94143178827 z. -/
def route500 : Chain :=
  ⟨⟨17266132152082, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17266132152082 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 1829682 (mod 8388608): B = 17267047558930 (mod 79164837199872), clock 43, endpoint 61602150791 + 282429536481 z. -/
def route501 : Chain :=
  ⟨⟨17267047558930, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17267047558930 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 1830871 (mod 8388608): B = 17278268370706 (mod 79164837199872), clock 43, endpoint 184926546929 + 847288609443 z. -/
def route502 : Chain :=
  ⟨⟨17278268370706, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17278268370706 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 1831294 (mod 8388608): B = 17282260299538 (mod 79164837199872), clock 43, endpoint 554907815714 + 2541865828329 z. -/
def route503 : Chain :=
  ⟨⟨17282260299538, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17282260299538 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 1832432 (mod 8388608): B = 17292999814930 (mod 79164837199872), clock 43, endpoint 61694738408 + 282429536481 z. -/
def route504 : Chain :=
  ⟨⟨17292999814930, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17292999814930 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 1832699 (mod 8388608): B = 17295519543058 (mod 79164837199872), clock 43, endpoint 61703727824 + 282429536481 z. -/
def route505 : Chain :=
  ⟨⟨17295519543058, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17295519543058 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 1832786 (mod 8388608): B = 17296340578066 (mod 79164837199872), clock 43, endpoint 185119970879 + 847288609443 z. -/
def route506 : Chain :=
  ⟨⟨17296340578066, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17296340578066 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 1832894 (mod 8388608): B = 17297359793938 (mod 79164837199872), clock 43, endpoint 20570097710 + 94143178827 z. -/
def route507 : Chain :=
  ⟨⟨17297359793938, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17297359793938 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 1833067 (mod 8388608): B = 17298992426770 (mod 79164837199872), clock 43, endpoint 20572039244 + 94143178827 z. -/
def route508 : Chain :=
  ⟨⟨17298992426770, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17298992426770 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 1833198 (mod 8388608): B = 17300228697874 (mod 79164837199872), clock 43, endpoint 61720528268 + 282429536481 z. -/
def route509 : Chain :=
  ⟨⟨17300228697874, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17300228697874 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 1834319 (mod 8388608): B = 17310807781138 (mod 79164837199872), clock 43, endpoint 6862030040 + 31381059609 z. -/
def route510 : Chain :=
  ⟨⟨17310807781138, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17310807781138 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 1834451 (mod 8388608): B = 17312053489426 (mod 79164837199872), clock 43, endpoint 61762714553 + 282429536481 z. -/
def route511 : Chain :=
  ⟨⟨17312053489426, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17312053489426 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 1834911 (mod 8388608): B = 17316394594066 (mod 79164837199872), clock 43, endpoint 6864244661 + 31381059609 z. -/
def route512 : Chain :=
  ⟨⟨17316394594066, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17316394594066 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 1834963 (mod 8388608): B = 17316885327634 (mod 79164837199872), clock 43, endpoint 61779952685 + 282429536481 z. -/
def route513 : Chain :=
  ⟨⟨17316885327634, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17316885327634 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 1835249 (mod 8388608): B = 17319584362258 (mod 79164837199872), clock 43, endpoint 6865509089 + 31381059609 z. -/
def route514 : Chain :=
  ⟨⟨17319584362258, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17319584362258 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 1835292 (mod 8388608): B = 17319990161170 (mod 79164837199872), clock 43, endpoint 556119265763 + 2541865828329 z. -/
def route515 : Chain :=
  ⟨⟨17319990161170, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17319990161170 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 1835330 (mod 8388608): B = 17320348774162 (mod 79164837199872), clock 43, endpoint 20597436308 + 94143178827 z. -/
def route516 : Chain :=
  ⟨⟨17320348774162, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17320348774162 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 1835588 (mod 8388608): B = 17322783567634 (mod 79164837199872), clock 43, endpoint 61800995324 + 282429536481 z. -/
def route517 : Chain :=
  ⟨⟨17322783567634, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17322783567634 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 1835681 (mod 8388608): B = 17323661225746 (mod 79164837199872), clock 43, endpoint 61804126469 + 282429536481 z. -/
def route518 : Chain :=
  ⟨⟨17323661225746, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17323661225746 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 1835774 (mod 8388608): B = 17324538883858 (mod 79164837199872), clock 43, endpoint 61807257614 + 282429536481 z. -/
def route519 : Chain :=
  ⟨⟨17324538883858, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17324538883858 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 1836163 (mod 8388608): B = 17328209948434 (mod 79164837199872), clock 43, endpoint 185461063661 + 847288609443 z. -/
def route520 : Chain :=
  ⟨⟨17328209948434, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17328209948434 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 1836287 (mod 8388608): B = 17329380159250 (mod 79164837199872), clock 43, endpoint 61824529415 + 282429536481 z. -/
def route521 : Chain :=
  ⟨⟨17329380159250, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17329380159250 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 1836452 (mod 8388608): B = 17330937294610 (mod 79164837199872), clock 43, endpoint 185490254009 + 847288609443 z. -/
def route522 : Chain :=
  ⟨⟨17330937294610, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17330937294610 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 1836615 (mod 8388608): B = 17332475555602 (mod 79164837199872), clock 43, endpoint 185506717772 + 847288609443 z. -/
def route523 : Chain :=
  ⟨⟨17332475555602, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17332475555602 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 1837488 (mod 8388608): B = 17340714217234 (mod 79164837199872), clock 43, endpoint 20621654984 + 94143178827 z. -/
def route524 : Chain :=
  ⟨⟨17340714217234, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17340714217234 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 1837508 (mod 8388608): B = 17340902960914 (mod 79164837199872), clock 43, endpoint 185596914944 + 847288609443 z. -/
def route525 : Chain :=
  ⟨⟨17340902960914, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17340902960914 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 1838114 (mod 8388608): B = 17346621894418 (mod 79164837199872), clock 43, endpoint 20628680420 + 94143178827 z. -/
def route526 : Chain :=
  ⟨⟨17346621894418, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17346621894418 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 1838381 (mod 8388608): B = 17349141622546 (mod 79164837199872), clock 43, endpoint 6877225631 + 31381059609 z. -/
def route527 : Chain :=
  ⟨⟨17349141622546, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17349141622546 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 1838843 (mod 8388608): B = 17353501601554 (mod 79164837199872), clock 43, endpoint 185731756184 + 847288609443 z. -/
def route528 : Chain :=
  ⟨⟨17353501601554, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17353501601554 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 1838849 (mod 8388608): B = 17353558224658 (mod 79164837199872), clock 43, endpoint 61910787404 + 282429536481 z. -/
def route529 : Chain :=
  ⟨⟨17353558224658, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17353558224658 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 1839018 (mod 8388608): B = 17355153108754 (mod 79164837199872), clock 43, endpoint 185749432004 + 847288609443 z. -/
def route530 : Chain :=
  ⟨⟨17355153108754, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17355153108754 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 1839156 (mod 8388608): B = 17356455440146 (mod 79164837199872), clock 43, endpoint 185763370646 + 847288609443 z. -/
def route531 : Chain :=
  ⟨⟨17356455440146, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17356455440146 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 1839228 (mod 8388608): B = 17357134917394 (mod 79164837199872), clock 43, endpoint 20641182554 + 94143178827 z. -/
def route532 : Chain :=
  ⟨⟨17357134917394, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17357134917394 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 1839268 (mod 8388608): B = 17357512404754 (mod 79164837199872), clock 43, endpoint 185774683169 + 847288609443 z. -/
def route533 : Chain :=
  ⟨⟨17357512404754, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17357512404754 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 1839453 (mod 8388608): B = 17359258283794 (mod 79164837199872), clock 43, endpoint 61931123012 + 282429536481 z. -/
def route534 : Chain :=
  ⟨⟨17359258283794, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17359258283794 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 1839871 (mod 8388608): B = 17363203026706 (mod 79164837199872), clock 43, endpoint 61945196330 + 282429536481 z. -/
def route535 : Chain :=
  ⟨⟨17363203026706, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17363203026706 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 1839906 (mod 8388608): B = 17363533328146 (mod 79164837199872), clock 43, endpoint 61946374718 + 282429536481 z. -/
def route536 : Chain :=
  ⟨⟨17363533328146, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17363533328146 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 1840316 (mod 8388608): B = 17367402573586 (mod 79164837199872), clock 43, endpoint 185880536066 + 847288609443 z. -/
def route537 : Chain :=
  ⟨⟨17367402573586, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17367402573586 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 1840508 (mod 8388608): B = 17369214512914 (mod 79164837199872), clock 43, endpoint 61966642988 + 282429536481 z. -/
def route538 : Chain :=
  ⟨⟨17369214512914, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17369214512914 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 1840891 (mod 8388608): B = 17372828954386 (mod 79164837199872), clock 43, endpoint 61979537918 + 282429536481 z. -/
def route539 : Chain :=
  ⟨⟨17372828954386, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17372828954386 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 1840918 (mod 8388608): B = 17373083758354 (mod 79164837199872), clock 43, endpoint 61980446963 + 282429536481 z. -/
def route540 : Chain :=
  ⟨⟨17373083758354, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17373083758354 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 1840978 (mod 8388608): B = 17373649989394 (mod 79164837199872), clock 43, endpoint 185947401161 + 847288609443 z. -/
def route541 : Chain :=
  ⟨⟨17373649989394, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17373649989394 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 1841113 (mod 8388608): B = 17374924009234 (mod 79164837199872), clock 43, endpoint 765271757 + 3486784401 z. -/
def route542 : Chain :=
  ⟨⟨17374924009234, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17374924009234 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 1841310 (mod 8388608): B = 17376783134482 (mod 79164837199872), clock 43, endpoint 185980934711 + 847288609443 z. -/
def route543 : Chain :=
  ⟨⟨17376783134482, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17376783134482 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 1841626 (mod 8388608): B = 17379765284626 (mod 79164837199872), clock 43, endpoint 62004284063 + 282429536481 z. -/
def route544 : Chain :=
  ⟨⟨17379765284626, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17379765284626 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 1841680 (mod 8388608): B = 17380274892562 (mod 79164837199872), clock 43, endpoint 62006102147 + 282429536481 z. -/
def route545 : Chain :=
  ⟨⟨17380274892562, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17380274892562 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 1841723 (mod 8388608): B = 17380680691474 (mod 79164837199872), clock 43, endpoint 6889727765 + 31381059609 z. -/
def route546 : Chain :=
  ⟨⟨17380680691474, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17380680691474 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 1841987 (mod 8388608): B = 17383172108050 (mod 79164837199872), clock 43, endpoint 186049314875 + 847288609443 z. -/
def route547 : Chain :=
  ⟨⟨17383172108050, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17383172108050 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 1842525 (mod 8388608): B = 17388249313042 (mod 79164837199872), clock 43, endpoint 6892727978 + 31381059609 z. -/
def route548 : Chain :=
  ⟨⟨17388249313042, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17388249313042 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 1842761 (mod 8388608): B = 17390476488466 (mod 79164837199872), clock 43, endpoint 62042497499 + 282429536481 z. -/
def route549 : Chain :=
  ⟨⟨17390476488466, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17390476488466 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 1843212 (mod 8388608): B = 17394732658450 (mod 79164837199872), clock 43, endpoint 62057681867 + 282429536481 z. -/
def route550 : Chain :=
  ⟨⟨17394732658450, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17394732658450 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 1843282 (mod 8388608): B = 17395393261330 (mod 79164837199872), clock 43, endpoint 62060038643 + 282429536481 z. -/
def route551 : Chain :=
  ⟨⟨17395393261330, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17395393261330 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 1843407 (mod 8388608): B = 17396572909330 (mod 79164837199872), clock 43, endpoint 20688082391 + 94143178827 z. -/
def route552 : Chain :=
  ⟨⟨17396572909330, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17396572909330 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 1843652 (mod 8388608): B = 17398885019410 (mod 79164837199872), clock 43, endpoint 558652462967 + 2541865828329 z. -/
def route553 : Chain :=
  ⟨⟨17398885019410, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17398885019410 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 1844376 (mod 8388608): B = 17405717540626 (mod 79164837199872), clock 43, endpoint 62096871680 + 282429536481 z. -/
def route554 : Chain :=
  ⟨⟨17405717540626, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17405717540626 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 1844532 (mod 8388608): B = 17407189741330 (mod 79164837199872), clock 43, endpoint 186306371768 + 847288609443 z. -/
def route555 : Chain :=
  ⟨⟨17407189741330, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17407189741330 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 1844656 (mod 8388608): B = 17408359952146 (mod 79164837199872), clock 43, endpoint 186318896348 + 847288609443 z. -/
def route556 : Chain :=
  ⟨⟨17408359952146, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17408359952146 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 1844691 (mod 8388608): B = 17408690253586 (mod 79164837199872), clock 43, endpoint 186322431512 + 847288609443 z. -/
def route557 : Chain :=
  ⟨⟨17408690253586, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17408690253586 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 1845309 (mod 8388608): B = 17414522433298 (mod 79164837199872), clock 43, endpoint 2301047561 + 10460353203 z. -/
def route558 : Chain :=
  ⟨⟨17414522433298, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17414522433298 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 1845519 (mod 8388608): B = 17416504241938 (mod 79164837199872), clock 43, endpoint 2301309425 + 10460353203 z. -/
def route559 : Chain :=
  ⟨⟨17416504241938, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17416504241938 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 1845832 (mod 8388608): B = 17419458080530 (mod 79164837199872), clock 43, endpoint 6905099180 + 31381059609 z. -/
def route560 : Chain :=
  ⟨⟨17419458080530, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17419458080530 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 1845891 (mod 8388608): B = 17420014874386 (mod 79164837199872), clock 43, endpoint 186443637119 + 847288609443 z. -/
def route561 : Chain :=
  ⟨⟨17420014874386, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17420014874386 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 1845998 (mod 8388608): B = 17421024653074 (mod 79164837199872), clock 43, endpoint 62151481541 + 282429536481 z. -/
def route562 : Chain :=
  ⟨⟨17421024653074, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17421024653074 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 1846364 (mod 8388608): B = 17424478662418 (mod 79164837199872), clock 43, endpoint 20721268037 + 94143178827 z. -/
def route563 : Chain :=
  ⟨⟨17424478662418, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17424478662418 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 1846606 (mod 8388608): B = 17426762460946 (mod 79164837199872), clock 43, endpoint 186515855462 + 847288609443 z. -/
def route564 : Chain :=
  ⟨⟨17426762460946, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17426762460946 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 1846946 (mod 8388608): B = 17429971103506 (mod 79164837199872), clock 43, endpoint 6909266558 + 31381059609 z. -/
def route565 : Chain :=
  ⟨⟨17429971103506, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17429971103506 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 1847026 (mod 8388608): B = 17430726078226 (mod 79164837199872), clock 43, endpoint 20728697492 + 94143178827 z. -/
def route566 : Chain :=
  ⟨⟨17430726078226, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17430726078226 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 1847201 (mod 8388608): B = 17432377585426 (mod 79164837199872), clock 43, endpoint 20730661472 + 94143178827 z. -/
def route567 : Chain :=
  ⟨⟨17432377585426, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17432377585426 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 1847703 (mod 8388608): B = 17437115051794 (mod 79164837199872), clock 43, endpoint 62208885863 + 282429536481 z. -/
def route568 : Chain :=
  ⟨⟨17437115051794, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17437115051794 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 1848490 (mod 8388608): B = 17444542115602 (mod 79164837199872), clock 43, endpoint 20745127586 + 94143178827 z. -/
def route569 : Chain :=
  ⟨⟨17444542115602, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17444542115602 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 1849147 (mod 8388608): B = 17450742345490 (mod 79164837199872), clock 43, endpoint 186772508336 + 847288609443 z. -/
def route570 : Chain :=
  ⟨⟨17450742345490, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17450742345490 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 1849200 (mod 8388608): B = 17451242516242 (mod 79164837199872), clock 43, endpoint 62259287195 + 282429536481 z. -/
def route571 : Chain :=
  ⟨⟨17451242516242, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17451242516242 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 1849387 (mod 8388608): B = 17453007269650 (mod 79164837199872), clock 43, endpoint 6918398129 + 31381059609 z. -/
def route572 : Chain :=
  ⟨⟨17453007269650, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17453007269650 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 1849514 (mod 8388608): B = 17454205792018 (mod 79164837199872), clock 43, endpoint 62269859018 + 282429536481 z. -/
def route573 : Chain :=
  ⟨⟨17454205792018, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17454205792018 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 1849554 (mod 8388608): B = 17454583279378 (mod 79164837199872), clock 43, endpoint 186813617237 + 847288609443 z. -/
def route574 : Chain :=
  ⟨⟨17454583279378, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17454583279378 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 1849897 (mod 8388608): B = 17457820233490 (mod 79164837199872), clock 43, endpoint 62282753948 + 282429536481 z. -/
def route575 : Chain :=
  ⟨⟨17457820233490, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17457820233490 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 1851011 (mod 8388608): B = 17468333256466 (mod 79164837199872), clock 43, endpoint 62320260350 + 282429536481 z. -/
def route576 : Chain :=
  ⟨⟨17468333256466, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17468333256466 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 1851027 (mod 8388608): B = 17468484251410 (mod 79164837199872), clock 43, endpoint 186962397122 + 847288609443 z. -/
def route577 : Chain :=
  ⟨⟨17468484251410, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17468484251410 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 1851170 (mod 8388608): B = 17469833768722 (mod 79164837199872), clock 43, endpoint 20775204533 + 94143178827 z. -/
def route578 : Chain :=
  ⟨⟨17469833768722, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17469833768722 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 1851401 (mod 8388608): B = 17472013758226 (mod 79164837199872), clock 43, endpoint 2308644110 + 10460353203 z. -/
def route579 : Chain :=
  ⟨⟨17472013758226, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17472013758226 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 1851404 (mod 8388608): B = 17472042069778 (mod 79164837199872), clock 43, endpoint 62333491961 + 282429536481 z. -/
def route580 : Chain :=
  ⟨⟨17472042069778, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17472042069778 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 1851602 (mod 8388608): B = 17473910632210 (mod 79164837199872), clock 43, endpoint 62340158270 + 282429536481 z. -/
def route581 : Chain :=
  ⟨⟨17473910632210, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17473910632210 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 1852159 (mod 8388608): B = 17479167143698 (mod 79164837199872), clock 43, endpoint 62358911471 + 282429536481 z. -/
def route582 : Chain :=
  ⟨⟨17479167143698, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17479167143698 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 1852194 (mod 8388608): B = 17479497445138 (mod 79164837199872), clock 43, endpoint 62360089859 + 282429536481 z. -/
def route583 : Chain :=
  ⟨⟨17479497445138, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17479497445138 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 1852413 (mod 8388608): B = 17481564188434 (mod 79164837199872), clock 43, endpoint 2309906045 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨17481564188434, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17481564188434 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 1852519 (mod 8388608): B = 17482564529938 (mod 79164837199872), clock 43, endpoint 6930114671 + 31381059609 z. -/
def route585 : Chain :=
  ⟨⟨17482564529938, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17482564529938 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 1852562 (mod 8388608): B = 17482970328850 (mod 79164837199872), clock 43, endpoint 20790826589 + 94143178827 z. -/
def route586 : Chain :=
  ⟨⟨17482970328850, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17482970328850 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 1852585 (mod 8388608): B = 17483187384082 (mod 79164837199872), clock 43, endpoint 2310120524 + 10460353203 z. -/
def route587 : Chain :=
  ⟨⟨17483187384082, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17483187384082 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 1852777 (mod 8388608): B = 17484999323410 (mod 79164837199872), clock 43, endpoint 20793239480 + 94143178827 z. -/
def route588 : Chain :=
  ⟨⟨17484999323410, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17484999323410 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 1852788 (mod 8388608): B = 17485103132434 (mod 79164837199872), clock 43, endpoint 561420799049 + 2541865828329 z. -/
def route589 : Chain :=
  ⟨⟨17485103132434, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17485103132434 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 1853075 (mod 8388608): B = 17487811604242 (mod 79164837199872), clock 43, endpoint 62389751564 + 282429536481 z. -/
def route590 : Chain :=
  ⟨⟨17487811604242, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17487811604242 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 1853556 (mod 8388608): B = 17492350889746 (mod 79164837199872), clock 43, endpoint 187217837939 + 847288609443 z. -/
def route591 : Chain :=
  ⟨⟨17492350889746, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17492350889746 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 1853591 (mod 8388608): B = 17492681191186 (mod 79164837199872), clock 43, endpoint 187221373103 + 847288609443 z. -/
def route592 : Chain :=
  ⟨⟨17492681191186, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17492681191186 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 1854352 (mod 8388608): B = 17499862888210 (mod 79164837199872), clock 43, endpoint 62432745887 + 282429536481 z. -/
def route593 : Chain :=
  ⟨⟨17499862888210, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17499862888210 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 1854422 (mod 8388608): B = 17500523491090 (mod 79164837199872), clock 43, endpoint 62435102663 + 282429536481 z. -/
def route594 : Chain :=
  ⟨⟨17500523491090, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17500523491090 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 1855327 (mod 8388608): B = 17509064142610 (mod 79164837199872), clock 43, endpoint 562190151656 + 2541865828329 z. -/
def route595 : Chain :=
  ⟨⟨17509064142610, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17509064142610 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 1855335 (mod 8388608): B = 17509139640082 (mod 79164837199872), clock 43, endpoint 2313549695 + 10460353203 z. -/
def route596 : Chain :=
  ⟨⟨17509139640082, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17509139640082 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 1855396 (mod 8388608): B = 17509715308306 (mod 79164837199872), clock 43, endpoint 62467895513 + 282429536481 z. -/
def route597 : Chain :=
  ⟨⟨17509715308306, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17509715308306 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 1855640 (mod 8388608): B = 17512017981202 (mod 79164837199872), clock 43, endpoint 62476110560 + 282429536481 z. -/
def route598 : Chain :=
  ⟨⟨17512017981202, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17512017981202 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 1856183 (mod 8388608): B = 17517142372114 (mod 79164837199872), clock 43, endpoint 20831464136 + 94143178827 z. -/
def route599 : Chain :=
  ⟨⟨17517142372114, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17517142372114 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 1856247 (mod 8388608): B = 17517746351890 (mod 79164837199872), clock 43, endpoint 62496547172 + 282429536481 z. -/
def route600 : Chain :=
  ⟨⟨17517746351890, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17517746351890 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 1856404 (mod 8388608): B = 17519227989778 (mod 79164837199872), clock 43, endpoint 187505499248 + 847288609443 z. -/
def route601 : Chain :=
  ⟨⟨17519227989778, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17519227989778 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 1856834 (mod 8388608): B = 17523285978898 (mod 79164837199872), clock 43, endpoint 2315418905 + 10460353203 z. -/
def route602 : Chain :=
  ⟨⟨17523285978898, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17523285978898 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 1856894 (mod 8388608): B = 17523852209938 (mod 79164837199872), clock 43, endpoint 187554991538 + 847288609443 z. -/
def route603 : Chain :=
  ⟨⟨17523852209938, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17523852209938 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 1857137 (mod 8388608): B = 17526145445650 (mod 79164837199872), clock 43, endpoint 62526511892 + 282429536481 z. -/
def route604 : Chain :=
  ⟨⟨17526145445650, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17526145445650 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 1857249 (mod 8388608): B = 17527202410258 (mod 79164837199872), clock 43, endpoint 6947809193 + 31381059609 z. -/
def route605 : Chain :=
  ⟨⟨17527202410258, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17527202410258 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 1857354 (mod 8388608): B = 17528193314578 (mod 79164837199872), clock 43, endpoint 6948201989 + 31381059609 z. -/
def route606 : Chain :=
  ⟨⟨17528193314578, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17528193314578 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 1857741 (mod 8388608): B = 17531845504786 (mod 79164837199872), clock 43, endpoint 2316549908 + 10460353203 z. -/
def route607 : Chain :=
  ⟨⟨17531845504786, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17531845504786 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 1858286 (mod 8388608): B = 17536988770066 (mod 79164837199872), clock 43, endpoint 62565196682 + 282429536481 z. -/
def route608 : Chain :=
  ⟨⟨17536988770066, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17536988770066 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 1858543 (mod 8388608): B = 17539414126354 (mod 79164837199872), clock 43, endpoint 2317549979 + 10460353203 z. -/
def route609 : Chain :=
  ⟨⟨17539414126354, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17539414126354 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 1859194 (mod 8388608): B = 17545557733138 (mod 79164837199872), clock 43, endpoint 62595767432 + 282429536481 z. -/
def route610 : Chain :=
  ⟨⟨17545557733138, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17545557733138 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 1859631 (mod 8388608): B = 17549681782546 (mod 79164837199872), clock 43, endpoint 2318906684 + 10460353203 z. -/
def route611 : Chain :=
  ⟨⟨17549681782546, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17549681782546 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 1859678 (mod 8388608): B = 17550125330194 (mod 79164837199872), clock 43, endpoint 62612062850 + 282429536481 z. -/
def route612 : Chain :=
  ⟨⟨17550125330194, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17550125330194 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 1859689 (mod 8388608): B = 17550229139218 (mod 79164837199872), clock 43, endpoint 2318979008 + 10460353203 z. -/
def route613 : Chain :=
  ⟨⟨17550229139218, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17550229139218 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 1860445 (mod 8388608): B = 17557363650322 (mod 79164837199872), clock 43, endpoint 62637886379 + 282429536481 z. -/
def route614 : Chain :=
  ⟨⟨17557363650322, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17557363650322 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 1860584 (mod 8388608): B = 17558675418898 (mod 79164837199872), clock 43, endpoint 187927698782 + 847288609443 z. -/
def route615 : Chain :=
  ⟨⟨17558675418898, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17558675418898 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 1861543 (mod 8388608): B = 17567725678354 (mod 79164837199872), clock 43, endpoint 188024562272 + 847288609443 z. -/
def route616 : Chain :=
  ⟨⟨17567725678354, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17567725678354 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 1861569 (mod 8388608): B = 17567971045138 (mod 79164837199872), clock 43, endpoint 62675729462 + 282429536481 z. -/
def route617 : Chain :=
  ⟨⟨17567971045138, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17567971045138 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 1861658 (mod 8388608): B = 17568810954514 (mod 79164837199872), clock 43, endpoint 20892908645 + 94143178827 z. -/
def route618 : Chain :=
  ⟨⟨17568810954514, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17568810954514 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 1862343 (mod 8388608): B = 17575275425554 (mod 79164837199872), clock 43, endpoint 20900596223 + 94143178827 z. -/
def route619 : Chain :=
  ⟨⟨17575275425554, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17575275425554 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 1862482 (mod 8388608): B = 17576587194130 (mod 79164837199872), clock 43, endpoint 20902156184 + 94143178827 z. -/
def route620 : Chain :=
  ⟨⟨17576587194130, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17576587194130 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 1862672 (mod 8388608): B = 17578380259090 (mod 79164837199872), clock 43, endpoint 62712865514 + 282429536481 z. -/
def route621 : Chain :=
  ⟨⟨17578380259090, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17578380259090 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 1862844 (mod 8388608): B = 17580003454738 (mod 79164837199872), clock 43, endpoint 188155969343 + 847288609443 z. -/
def route622 : Chain :=
  ⟨⟨17580003454738, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17580003454738 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 1863137 (mod 8388608): B = 17582768549650 (mod 79164837199872), clock 43, endpoint 6969835694 + 31381059609 z. -/
def route623 : Chain :=
  ⟨⟨17582768549650, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17582768549650 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 1863145 (mod 8388608): B = 17582844047122 (mod 79164837199872), clock 43, endpoint 20909596862 + 94143178827 z. -/
def route624 : Chain :=
  ⟨⟨17582844047122, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17582844047122 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 1863242 (mod 8388608): B = 17583759453970 (mod 79164837199872), clock 43, endpoint 6970228490 + 31381059609 z. -/
def route625 : Chain :=
  ⟨⟨17583759453970, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17583759453970 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 1863588 (mod 8388608): B = 17587024719634 (mod 79164837199872), clock 43, endpoint 62743705607 + 282429536481 z. -/
def route626 : Chain :=
  ⟨⟨17587024719634, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17587024719634 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 1863803 (mod 8388608): B = 17589053714194 (mod 79164837199872), clock 43, endpoint 188252832827 + 847288609443 z. -/
def route627 : Chain :=
  ⟨⟨17589053714194, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17589053714194 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 1863841 (mod 8388608): B = 17589412327186 (mod 79164837199872), clock 43, endpoint 20917407890 + 94143178827 z. -/
def route628 : Chain :=
  ⟨⟨17589412327186, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17589412327186 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 1863924 (mod 8388608): B = 17590195613458 (mod 79164837199872), clock 43, endpoint 564795163172 + 2541865828329 z. -/
def route629 : Chain :=
  ⟨⟨17590195613458, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17590195613458 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 1863997 (mod 8388608): B = 17590884527890 (mod 79164837199872), clock 43, endpoint 62757475913 + 282429536481 z. -/
def route630 : Chain :=
  ⟨⟨17590884527890, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17590884527890 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 1864455 (mod 8388608): B = 17595206758162 (mod 79164837199872), clock 43, endpoint 6974766218 + 31381059609 z. -/
def route631 : Chain :=
  ⟨⟨17595206758162, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17595206758162 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 1864536 (mod 8388608): B = 17595971170066 (mod 79164837199872), clock 43, endpoint 20925207695 + 94143178827 z. -/
def route632 : Chain :=
  ⟨⟨17595971170066, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17595971170066 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 1865130 (mod 8388608): B = 17601576857362 (mod 79164837199872), clock 43, endpoint 20931874004 + 94143178827 z. -/
def route633 : Chain :=
  ⟨⟨17601576857362, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17601576857362 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 1865257 (mod 8388608): B = 17602775379730 (mod 79164837199872), clock 43, endpoint 6977766431 + 31381059609 z. -/
def route634 : Chain :=
  ⟨⟨17602775379730, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17602775379730 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 1865544 (mod 8388608): B = 17605483851538 (mod 79164837199872), clock 43, endpoint 188428681964 + 847288609443 z. -/
def route635 : Chain :=
  ⟨⟨17605483851538, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17605483851538 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 1865825 (mod 8388608): B = 17608135700242 (mod 79164837199872), clock 43, endpoint 20939673809 + 94143178827 z. -/
def route636 : Chain :=
  ⟨⟨17608135700242, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17608135700242 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 1865887 (mod 8388608): B = 17608720805650 (mod 79164837199872), clock 43, endpoint 6980123207 + 31381059609 z. -/
def route637 : Chain :=
  ⟨⟨17608720805650, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17608720805650 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 1865926 (mod 8388608): B = 17609088855826 (mod 79164837199872), clock 43, endpoint 1696205391725 + 7625597484987 z. -/
def route638 : Chain :=
  ⟨⟨17609088855826, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17609088855826 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 1866326 (mod 8388608): B = 17612863729426 (mod 79164837199872), clock 43, endpoint 565523002847 + 2541865828329 z. -/
def route639 : Chain :=
  ⟨⟨17612863729426, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17612863729426 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 1866559 (mod 8388608): B = 17615062593298 (mod 79164837199872), clock 43, endpoint 62843733902 + 282429536481 z. -/
def route640 : Chain :=
  ⟨⟨17615062593298, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17615062593298 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 1866623 (mod 8388608): B = 17615666573074 (mod 79164837199872), clock 43, endpoint 188537666006 + 847288609443 z. -/
def route641 : Chain :=
  ⟨⟨17615666573074, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17615666573074 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 1866985 (mod 8388608): B = 17619082833682 (mod 79164837199872), clock 43, endpoint 20952692192 + 94143178827 z. -/
def route642 : Chain :=
  ⟨⟨17619082833682, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17619082833682 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 1867186 (mod 8388608): B = 17620979707666 (mod 79164837199872), clock 43, endpoint 20954947961 + 94143178827 z. -/
def route643 : Chain :=
  ⟨⟨17620979707666, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17620979707666 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 1867286 (mod 8388608): B = 17621923426066 (mod 79164837199872), clock 43, endpoint 20956070234 + 94143178827 z. -/
def route644 : Chain :=
  ⟨⟨17621923426066, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17621923426066 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 1867870 (mod 8388608): B = 17627434741522 (mod 79164837199872), clock 43, endpoint 62887872944 + 282429536481 z. -/
def route645 : Chain :=
  ⟨⟨17627434741522, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17627434741522 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 1869345 (mod 8388608): B = 17641354587922 (mod 79164837199872), clock 43, endpoint 188812600724 + 847288609443 z. -/
def route646 : Chain :=
  ⟨⟨17641354587922, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17641354587922 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 1869391 (mod 8388608): B = 17641788698386 (mod 79164837199872), clock 43, endpoint 62939082314 + 282429536481 z. -/
def route647 : Chain :=
  ⟨⟨17641788698386, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17641788698386 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 1870041 (mod 8388608): B = 17647922867986 (mod 79164837199872), clock 43, endpoint 20986988888 + 94143178827 z. -/
def route648 : Chain :=
  ⟨⟨17647922867986, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17647922867986 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 1870617 (mod 8388608): B = 17653358685970 (mod 79164837199872), clock 43, endpoint 6997817729 + 31381059609 z. -/
def route649 : Chain :=
  ⟨⟨17653358685970, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17653358685970 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 1870620 (mod 8388608): B = 17653386997522 (mod 79164837199872), clock 43, endpoint 62980460561 + 282429536481 z. -/
def route650 : Chain :=
  ⟨⟨17653386997522, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17653386997522 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 1870827 (mod 8388608): B = 17655340494610 (mod 79164837199872), clock 43, endpoint 6998603321 + 31381059609 z. -/
def route651 : Chain :=
  ⟨⟨17655340494610, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17655340494610 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 1870896 (mod 8388608): B = 17655991660306 (mod 79164837199872), clock 43, endpoint 188969258972 + 847288609443 z. -/
def route652 : Chain :=
  ⟨⟨17655991660306, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17655991660306 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 1870923 (mod 8388608): B = 17656246464274 (mod 79164837199872), clock 43, endpoint 62990662034 + 282429536481 z. -/
def route653 : Chain :=
  ⟨⟨17656246464274, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17656246464274 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 1871003 (mod 8388608): B = 17657001438994 (mod 79164837199872), clock 43, endpoint 62993355491 + 282429536481 z. -/
def route654 : Chain :=
  ⟨⟨17657001438994, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17657001438994 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 1871314 (mod 8388608): B = 17659936403218 (mod 79164837199872), clock 43, endpoint 189011478926 + 847288609443 z. -/
def route655 : Chain :=
  ⟨⟨17659936403218, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17659936403218 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 1871496 (mod 8388608): B = 17661653970706 (mod 79164837199872), clock 43, endpoint 189029861777 + 847288609443 z. -/
def route656 : Chain :=
  ⟨⟨17661653970706, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17661653970706 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 1871657 (mod 8388608): B = 17663173357330 (mod 79164837199872), clock 43, endpoint 63015374510 + 282429536481 z. -/
def route657 : Chain :=
  ⟨⟨17663173357330, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17663173357330 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 1871746 (mod 8388608): B = 17664013266706 (mod 79164837199872), clock 43, endpoint 63018370982 + 282429536481 z. -/
def route658 : Chain :=
  ⟨⟨17664013266706, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17664013266706 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 1872334 (mod 8388608): B = 17669562330898 (mod 79164837199872), clock 43, endpoint 21012722633 + 94143178827 z. -/
def route659 : Chain :=
  ⟨⟨17669562330898, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17669562330898 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 1872733 (mod 8388608): B = 17673327767314 (mod 79164837199872), clock 43, endpoint 63051601520 + 282429536481 z. -/
def route660 : Chain :=
  ⟨⟨17673327767314, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17673327767314 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 1872856 (mod 8388608): B = 17674488540946 (mod 79164837199872), clock 43, endpoint 21018580904 + 94143178827 z. -/
def route661 : Chain :=
  ⟨⟨17674488540946, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17674488540946 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 1872991 (mod 8388608): B = 17675762560786 (mod 79164837199872), clock 43, endpoint 7006698659 + 31381059609 z. -/
def route662 : Chain :=
  ⟨⟨17675762560786, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17675762560786 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 1873066 (mod 8388608): B = 17676470349586 (mod 79164837199872), clock 43, endpoint 21020937680 + 94143178827 z. -/
def route663 : Chain :=
  ⟨⟨17676470349586, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17676470349586 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 1873185 (mod 8388608): B = 17677593374482 (mod 79164837199872), clock 43, endpoint 63066819557 + 282429536481 z. -/
def route664 : Chain :=
  ⟨⟨17677593374482, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17677593374482 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 1873223 (mod 8388608): B = 17677951987474 (mod 79164837199872), clock 43, endpoint 63068098949 + 282429536481 z. -/
def route665 : Chain :=
  ⟨⟨17677951987474, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17677951987474 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 1873229 (mod 8388608): B = 17678008610578 (mod 79164837199872), clock 43, endpoint 2335862999 + 10460353203 z. -/
def route666 : Chain :=
  ⟨⟨17678008610578, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17678008610578 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 1873275 (mod 8388608): B = 17678442721042 (mod 79164837199872), clock 43, endpoint 21023283233 + 94143178827 z. -/
def route667 : Chain :=
  ⟨⟨17678442721042, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17678442721042 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 1873378 (mod 8388608): B = 17679414750994 (mod 79164837199872), clock 43, endpoint 21024439175 + 94143178827 z. -/
def route668 : Chain :=
  ⟨⟨17679414750994, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17679414750994 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 1873577 (mod 8388608): B = 17681292750610 (mod 79164837199872), clock 43, endpoint 7008890834 + 31381059609 z. -/
def route669 : Chain :=
  ⟨⟨17681292750610, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17681292750610 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 1873821 (mod 8388608): B = 17683595423506 (mod 79164837199872), clock 43, endpoint 2336601206 + 10460353203 z. -/
def route670 : Chain :=
  ⟨⟨17683595423506, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17683595423506 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 1874023 (mod 8388608): B = 17685501734674 (mod 79164837199872), clock 43, endpoint 63095033531 + 282429536481 z. -/
def route671 : Chain :=
  ⟨⟨17685501734674, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17685501734674 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 1874137 (mod 8388608): B = 17686577573650 (mod 79164837199872), clock 43, endpoint 7010985746 + 31381059609 z. -/
def route672 : Chain :=
  ⟨⟨17686577573650, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17686577573650 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 1874264 (mod 8388608): B = 17687776096018 (mod 79164837199872), clock 43, endpoint 63103147571 + 282429536481 z. -/
def route673 : Chain :=
  ⟨⟨17687776096018, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17687776096018 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 1874690 (mod 8388608): B = 17691796336402 (mod 79164837199872), clock 43, endpoint 2337684824 + 10460353203 z. -/
def route674 : Chain :=
  ⟨⟨17691796336402, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17691796336402 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 1875344 (mod 8388608): B = 17697968254738 (mod 79164837199872), clock 43, endpoint 63139509254 + 282429536481 z. -/
def route675 : Chain :=
  ⟨⟨17697968254738, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17697968254738 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 1875606 (mod 8388608): B = 17700440796946 (mod 79164837199872), clock 43, endpoint 21049443443 + 94143178827 z. -/
def route676 : Chain :=
  ⟨⟨17700440796946, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17700440796946 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 1875643 (mod 8388608): B = 17700789972754 (mod 79164837199872), clock 43, endpoint 21049858685 + 94143178827 z. -/
def route677 : Chain :=
  ⟨⟨17700789972754, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17700789972754 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 1875913 (mod 8388608): B = 17703338012434 (mod 79164837199872), clock 43, endpoint 7017629609 + 31381059609 z. -/
def route678 : Chain :=
  ⟨⟨17703338012434, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17703338012434 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 1875951 (mod 8388608): B = 17703696625426 (mod 79164837199872), clock 43, endpoint 7017771764 + 31381059609 z. -/
def route679 : Chain :=
  ⟨⟨17703696625426, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17703696625426 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 1876151 (mod 8388608): B = 17705584062226 (mod 79164837199872), clock 43, endpoint 2339506649 + 10460353203 z. -/
def route680 : Chain :=
  ⟨⟨17705584062226, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17705584062226 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 1876302 (mod 8388608): B = 17707009077010 (mod 79164837199872), clock 43, endpoint 21057254471 + 94143178827 z. -/
def route681 : Chain :=
  ⟨⟨17707009077010, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17707009077010 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 1876720 (mod 8388608): B = 17710953819922 (mod 79164837199872), clock 43, endpoint 21061945577 + 94143178827 z. -/
def route682 : Chain :=
  ⟨⟨17710953819922, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17710953819922 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 1877372 (mod 8388608): B = 17717106863890 (mod 79164837199872), clock 43, endpoint 189623365235 + 847288609443 z. -/
def route683 : Chain :=
  ⟨⟨17717106863890, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17717106863890 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 1877486 (mod 8388608): B = 17718182702866 (mod 79164837199872), clock 43, endpoint 21070542197 + 94143178827 z. -/
def route684 : Chain :=
  ⟨⟨17718182702866, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17718182702866 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 1877747 (mod 8388608): B = 17720645807890 (mod 79164837199872), clock 43, endpoint 63220413998 + 282429536481 z. -/
def route685 : Chain :=
  ⟨⟨17720645807890, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17720645807890 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 1878209 (mod 8388608): B = 17725005786898 (mod 79164837199872), clock 43, endpoint 63235968716 + 282429536481 z. -/
def route686 : Chain :=
  ⟨⟨17725005786898, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17725005786898 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 1878281 (mod 8388608): B = 17725685264146 (mod 79164837199872), clock 43, endpoint 7026488093 + 31381059609 z. -/
def route687 : Chain :=
  ⟨⟨17725685264146, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17725685264146 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 1878391 (mod 8388608): B = 17726723354386 (mod 79164837199872), clock 43, endpoint 21080698778 + 94143178827 z. -/
def route688 : Chain :=
  ⟨⟨17726723354386, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17726723354386 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 1878720 (mod 8388608): B = 17729828187922 (mod 79164837199872), clock 43, endpoint 63253173179 + 282429536481 z. -/
def route689 : Chain :=
  ⟨⟨17729828187922, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17729828187922 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 1878807 (mod 8388608): B = 17730649222930 (mod 79164837199872), clock 43, endpoint 189768306944 + 847288609443 z. -/
def route690 : Chain :=
  ⟨⟨17730649222930, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17730649222930 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 1878880 (mod 8388608): B = 17731338137362 (mod 79164837199872), clock 43, endpoint 21086186699 + 94143178827 z. -/
def route691 : Chain :=
  ⟨⟨17731338137362, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17731338137362 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 1879303 (mod 8388608): B = 17735330066194 (mod 79164837199872), clock 43, endpoint 21090933920 + 94143178827 z. -/
def route692 : Chain :=
  ⟨⟨17735330066194, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17735330066194 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 1879400 (mod 8388608): B = 17736245473042 (mod 79164837199872), clock 43, endpoint 21092022524 + 94143178827 z. -/
def route693 : Chain :=
  ⟨⟨17736245473042, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17736245473042 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 1879991 (mod 8388608): B = 17741822848786 (mod 79164837199872), clock 43, endpoint 189887896478 + 847288609443 z. -/
def route694 : Chain :=
  ⟨⟨17741822848786, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17741822848786 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 1880008 (mod 8388608): B = 17741983280914 (mod 79164837199872), clock 43, endpoint 63296537852 + 282429536481 z. -/
def route695 : Chain :=
  ⟨⟨17741983280914, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17741983280914 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 1880183 (mod 8388608): B = 17743634788114 (mod 79164837199872), clock 43, endpoint 189907289372 + 847288609443 z. -/
def route696 : Chain :=
  ⟨⟨17743634788114, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17743634788114 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 1880531 (mod 8388608): B = 17746918928146 (mod 79164837199872), clock 43, endpoint 189942438998 + 847288609443 z. -/
def route697 : Chain :=
  ⟨⟨17746918928146, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17746918928146 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 1880686 (mod 8388608): B = 17748381691666 (mod 79164837199872), clock 43, endpoint 189958094723 + 847288609443 z. -/
def route698 : Chain :=
  ⟨⟨17748381691666, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17748381691666 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 1880925 (mod 8388608): B = 17750637178642 (mod 79164837199872), clock 43, endpoint 63327411614 + 282429536481 z. -/
def route699 : Chain :=
  ⟨⟨17750637178642, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17750637178642 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 1881053 (mod 8388608): B = 17751845138194 (mod 79164837199872), clock 43, endpoint 63331721147 + 282429536481 z. -/
def route700 : Chain :=
  ⟨⟨17751845138194, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17751845138194 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 1881833 (mod 8388608): B = 17759206141714 (mod 79164837199872), clock 43, endpoint 7039775819 + 31381059609 z. -/
def route701 : Chain :=
  ⟨⟨17759206141714, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17759206141714 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 1882742 (mod 8388608): B = 17767784541970 (mod 79164837199872), clock 43, endpoint 21129528926 + 94143178827 z. -/
def route702 : Chain :=
  ⟨⟨17767784541970, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17767784541970 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 1882755 (mod 8388608): B = 17767907225362 (mod 79164837199872), clock 43, endpoint 190167073391 + 847288609443 z. -/
def route703 : Chain :=
  ⟨⟨17767907225362, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17767907225362 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 1882893 (mod 8388608): B = 17769209556754 (mod 79164837199872), clock 43, endpoint 21131223563 + 94143178827 z. -/
def route704 : Chain :=
  ⟨⟨17769209556754, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17769209556754 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 1882941 (mod 8388608): B = 17769662541586 (mod 79164837199872), clock 43, endpoint 7043920751 + 31381059609 z. -/
def route705 : Chain :=
  ⟨⟨17769662541586, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17769662541586 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 1883218 (mod 8388608): B = 17772276641554 (mod 79164837199872), clock 43, endpoint 7044956984 + 31381059609 z. -/
def route706 : Chain :=
  ⟨⟨17772276641554, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17772276641554 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 1883736 (mod 8388608): B = 17777165102866 (mod 79164837199872), clock 43, endpoint 63422052992 + 282429536481 z. -/
def route707 : Chain :=
  ⟨⟨17777165102866, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17777165102866 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 1883858 (mod 8388608): B = 17778316439314 (mod 79164837199872), clock 43, endpoint 21142053506 + 94143178827 z. -/
def route708 : Chain :=
  ⟨⟨17778316439314, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17778316439314 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 1884090 (mod 8388608): B = 17780505866002 (mod 79164837199872), clock 43, endpoint 7048219061 + 31381059609 z. -/
def route709 : Chain :=
  ⟨⟨17780505866002, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17780505866002 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 1884262 (mod 8388608): B = 17782129061650 (mod 79164837199872), clock 43, endpoint 7048862498 + 31381059609 z. -/
def route710 : Chain :=
  ⟨⟨17782129061650, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17782129061650 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 1884367 (mod 8388608): B = 17783119965970 (mod 79164837199872), clock 43, endpoint 7049255294 + 31381059609 z. -/
def route711 : Chain :=
  ⟨⟨17783119965970, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17783119965970 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 1884472 (mod 8388608): B = 17784110870290 (mod 79164837199872), clock 43, endpoint 7049648090 + 31381059609 z. -/
def route712 : Chain :=
  ⟨⟨17784110870290, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17784110870290 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 1884868 (mod 8388608): B = 17787847995154 (mod 79164837199872), clock 43, endpoint 190380496265 + 847288609443 z. -/
def route713 : Chain :=
  ⟨⟨17787847995154, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17787847995154 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 1884948 (mod 8388608): B = 17788602969874 (mod 79164837199872), clock 43, endpoint 190388576639 + 847288609443 z. -/
def route714 : Chain :=
  ⟨⟨17788602969874, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17788602969874 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 1885042 (mod 8388608): B = 17789490065170 (mod 79164837199872), clock 43, endpoint 21155341232 + 94143178827 z. -/
def route715 : Chain :=
  ⟨⟨17789490065170, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17789490065170 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 1885142 (mod 8388608): B = 17790433783570 (mod 79164837199872), clock 43, endpoint 190408171547 + 847288609443 z. -/
def route716 : Chain :=
  ⟨⟨17790433783570, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17790433783570 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 1885188 (mod 8388608): B = 17790867894034 (mod 79164837199872), clock 43, endpoint 190412817761 + 847288609443 z. -/
def route717 : Chain :=
  ⟨⟨17790867894034, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17790867894034 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 1885597 (mod 8388608): B = 17794727702290 (mod 79164837199872), clock 43, endpoint 21161569853 + 94143178827 z. -/
def route718 : Chain :=
  ⟨⟨17794727702290, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17794727702290 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 1885656 (mod 8388608): B = 17795284496146 (mod 79164837199872), clock 43, endpoint 7054077332 + 31381059609 z. -/
def route719 : Chain :=
  ⟨⟨17795284496146, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17795284496146 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 1885866 (mod 8388608): B = 17797266304786 (mod 79164837199872), clock 43, endpoint 7054862924 + 31381059609 z. -/
def route720 : Chain :=
  ⟨⟨17797266304786, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17797266304786 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 1886178 (mod 8388608): B = 17800210706194 (mod 79164837199872), clock 43, endpoint 7056030089 + 31381059609 z. -/
def route721 : Chain :=
  ⟨⟨17800210706194, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17800210706194 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 1886320 (mod 8388608): B = 17801550786322 (mod 79164837199872), clock 43, endpoint 63509051684 + 282429536481 z. -/
def route722 : Chain :=
  ⟨⟨17801550786322, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17801550786322 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 1886530 (mod 8388608): B = 17803532594962 (mod 79164837199872), clock 43, endpoint 63516122012 + 282429536481 z. -/
def route723 : Chain :=
  ⟨⟨17803532594962, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17803532594962 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 1886864 (mod 8388608): B = 17806684614418 (mod 79164837199872), clock 43, endpoint 190582101593 + 847288609443 z. -/
def route724 : Chain :=
  ⟨⟨17806684614418, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17806684614418 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 1887133 (mod 8388608): B = 17809223216914 (mod 79164837199872), clock 43, endpoint 21178807985 + 94143178827 z. -/
def route725 : Chain :=
  ⟨⟨17809223216914, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17809223216914 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 1887358 (mod 8388608): B = 17811346583314 (mod 79164837199872), clock 43, endpoint 190631997902 + 847288609443 z. -/
def route726 : Chain :=
  ⟨⟨17811346583314, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17811346583314 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 1887639 (mod 8388608): B = 17813998432018 (mod 79164837199872), clock 43, endpoint 7061495564 + 31381059609 z. -/
def route727 : Chain :=
  ⟨⟨17813998432018, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17813998432018 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 1887771 (mod 8388608): B = 17815244140306 (mod 79164837199872), clock 43, endpoint 63557904278 + 282429536481 z. -/
def route728 : Chain :=
  ⟨⟨17815244140306, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17815244140306 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 1887790 (mod 8388608): B = 17815423446802 (mod 79164837199872), clock 43, endpoint 21186181325 + 94143178827 z. -/
def route729 : Chain :=
  ⟨⟨17815423446802, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17815423446802 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 1888269 (mod 8388608): B = 17819943857938 (mod 79164837199872), clock 43, endpoint 7063852340 + 31381059609 z. -/
def route730 : Chain :=
  ⟨⟨17819943857938, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17819943857938 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 1888833 (mod 8388608): B = 17825266429714 (mod 79164837199872), clock 43, endpoint 190780979798 + 847288609443 z. -/
def route731 : Chain :=
  ⟨⟨17825266429714, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17825266429714 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 1889287 (mod 8388608): B = 17829550911250 (mod 79164837199872), clock 43, endpoint 21202981769 + 94143178827 z. -/
def route732 : Chain :=
  ⟨⟨17829550911250, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17829550911250 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 1889476 (mod 8388608): B = 17831334539026 (mod 79164837199872), clock 43, endpoint 63615308600 + 282429536481 z. -/
def route733 : Chain :=
  ⟨⟨17831334539026, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17831334539026 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 1889496 (mod 8388608): B = 17831523282706 (mod 79164837199872), clock 43, endpoint 21205327322 + 94143178827 z. -/
def route734 : Chain :=
  ⟨⟨17831523282706, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17831523282706 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 1890018 (mod 8388608): B = 17836449492754 (mod 79164837199872), clock 43, endpoint 21211185593 + 94143178827 z. -/
def route735 : Chain :=
  ⟨⟨17836449492754, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17836449492754 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 1890057 (mod 8388608): B = 17836817542930 (mod 79164837199872), clock 43, endpoint 63634869839 + 282429536481 z. -/
def route736 : Chain :=
  ⟨⟨17836817542930, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17836817542930 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 1890090 (mod 8388608): B = 17837128970002 (mod 79164837199872), clock 43, endpoint 21211993631 + 94143178827 z. -/
def route737 : Chain :=
  ⟨⟨17837128970002, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17837128970002 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 1890904 (mod 8388608): B = 17844810837778 (mod 79164837199872), clock 43, endpoint 63663386825 + 282429536481 z. -/
def route738 : Chain :=
  ⟨⟨17844810837778, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17844810837778 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 1891654 (mod 8388608): B = 17851888725778 (mod 79164837199872), clock 43, endpoint 21229545998 + 94143178827 z. -/
def route739 : Chain :=
  ⟨⟨17851888725778, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17851888725778 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 1892130 (mod 8388608): B = 17856380825362 (mod 79164837199872), clock 43, endpoint 7078296008 + 31381059609 z. -/
def route740 : Chain :=
  ⟨⟨17856380825362, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17856380825362 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 1892235 (mod 8388608): B = 17857371729682 (mod 79164837199872), clock 43, endpoint 7078688804 + 31381059609 z. -/
def route741 : Chain :=
  ⟨⟨17857371729682, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17857371729682 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 1892336 (mod 8388608): B = 17858324885266 (mod 79164837199872), clock 43, endpoint 191134799165 + 847288609443 z. -/
def route742 : Chain :=
  ⟨⟨17858324885266, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17858324885266 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 1892662 (mod 8388608): B = 17861401407250 (mod 79164837199872), clock 43, endpoint 191167726691 + 847288609443 z. -/
def route743 : Chain :=
  ⟨⟨17861401407250, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17861401407250 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 1892702 (mod 8388608): B = 17861778894610 (mod 79164837199872), clock 43, endpoint 63723922292 + 282429536481 z. -/
def route744 : Chain :=
  ⟨⟨17861778894610, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17861778894610 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 1893444 (mod 8388608): B = 17868781285138 (mod 79164837199872), clock 43, endpoint 573740137028 + 2541865828329 z. -/
def route745 : Chain :=
  ⟨⟨17868781285138, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17868781285138 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 1893827 (mod 8388608): B = 17872395726610 (mod 79164837199872), clock 43, endpoint 573856191398 + 2541865828329 z. -/
def route746 : Chain :=
  ⟨⟨17872395726610, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17872395726610 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 1894096 (mod 8388608): B = 17874934329106 (mod 79164837199872), clock 43, endpoint 191312567390 + 847288609443 z. -/
def route747 : Chain :=
  ⟨⟨17874934329106, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17874934329106 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 1894251 (mod 8388608): B = 17876397092626 (mod 79164837199872), clock 43, endpoint 191328223115 + 847288609443 z. -/
def route748 : Chain :=
  ⟨⟨17876397092626, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17876397092626 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 1894361 (mod 8388608): B = 17877435182866 (mod 79164837199872), clock 43, endpoint 63779777885 + 282429536481 z. -/
def route749 : Chain :=
  ⟨⟨17877435182866, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17877435182866 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 1894877 (mod 8388608): B = 17882304769810 (mod 79164837199872), clock 43, endpoint 63797150684 + 282429536481 z. -/
def route750 : Chain :=
  ⟨⟨17882304769810, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17882304769810 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 1895620 (mod 8388608): B = 17889316597522 (mod 79164837199872), clock 43, endpoint 191466498512 + 847288609443 z. -/
def route751 : Chain :=
  ⟨⟨17889316597522, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17889316597522 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 1896737 (mod 8388608): B = 17899857932050 (mod 79164837199872), clock 43, endpoint 21286591193 + 94143178827 z. -/
def route752 : Chain :=
  ⟨⟨17899857932050, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17899857932050 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 1896792 (mod 8388608): B = 17900376977170 (mod 79164837199872), clock 43, endpoint 191584875989 + 847288609443 z. -/
def route753 : Chain :=
  ⟨⟨17900376977170, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17900376977170 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 1896813 (mod 8388608): B = 17900575158034 (mod 79164837199872), clock 43, endpoint 2365271570 + 10460353203 z. -/
def route754 : Chain :=
  ⟨⟨17900575158034, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17900575158034 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 1896868 (mod 8388608): B = 17901094203154 (mod 79164837199872), clock 43, endpoint 63864184115 + 282429536481 z. -/
def route755 : Chain :=
  ⟨⟨17901094203154, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17901094203154 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 1897143 (mod 8388608): B = 17903689428754 (mod 79164837199872), clock 43, endpoint 7097049209 + 31381059609 z. -/
def route756 : Chain :=
  ⟨⟨17903689428754, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17903689428754 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 1897344 (mod 8388608): B = 17905586302738 (mod 79164837199872), clock 43, endpoint 63880210190 + 282429536481 z. -/
def route757 : Chain :=
  ⟨⟨17905586302738, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17905586302738 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 1897693 (mod 8388608): B = 17908879879954 (mod 79164837199872), clock 43, endpoint 63891960401 + 282429536481 z. -/
def route758 : Chain :=
  ⟨⟨17908879879954, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17908879879954 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 1897726 (mod 8388608): B = 17909191307026 (mod 79164837199872), clock 43, endpoint 575037643061 + 2541865828329 z. -/
def route759 : Chain :=
  ⟨⟨17909191307026, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17909191307026 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 1897923 (mod 8388608): B = 17911050432274 (mod 79164837199872), clock 43, endpoint 575097336821 + 2541865828329 z. -/
def route760 : Chain :=
  ⟨⟨17911050432274, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17911050432274 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 1897936 (mod 8388608): B = 17911173115666 (mod 79164837199872), clock 43, endpoint 63900141779 + 282429536481 z. -/
def route761 : Chain :=
  ⟨⟨17911173115666, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17911173115666 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 1898108 (mod 8388608): B = 17912796311314 (mod 79164837199872), clock 43, endpoint 191717798138 + 847288609443 z. -/
def route762 : Chain :=
  ⟨⟨17912796311314, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17912796311314 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 1898480 (mod 8388608): B = 17916306943762 (mod 79164837199872), clock 43, endpoint 575266115630 + 2541865828329 z. -/
def route763 : Chain :=
  ⟨⟨17916306943762, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17916306943762 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 1898491 (mod 8388608): B = 17916410752786 (mod 79164837199872), clock 43, endpoint 191756482928 + 847288609443 z. -/
def route764 : Chain :=
  ⟨⟨17916410752786, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17916410752786 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 1898654 (mod 8388608): B = 17917949013778 (mod 79164837199872), clock 43, endpoint 575318840069 + 2541865828329 z. -/
def route765 : Chain :=
  ⟨⟨17917949013778, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17917949013778 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 1898772 (mod 8388608): B = 17919062601490 (mod 79164837199872), clock 43, endpoint 191784865241 + 847288609443 z. -/
def route766 : Chain :=
  ⟨⟨17919062601490, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17919062601490 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 1898859 (mod 8388608): B = 17919883636498 (mod 79164837199872), clock 43, endpoint 191793652652 + 847288609443 z. -/
def route767 : Chain :=
  ⟨⟨17919883636498, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17919883636498 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 1898919 (mod 8388608): B = 17920449867538 (mod 79164837199872), clock 43, endpoint 7103693072 + 31381059609 z. -/
def route768 : Chain :=
  ⟨⟨17920449867538, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17920449867538 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 1899097 (mod 8388608): B = 17922129686290 (mod 79164837199872), clock 43, endpoint 7104358955 + 31381059609 z. -/
def route769 : Chain :=
  ⟨⟨17922129686290, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17922129686290 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 1899134 (mod 8388608): B = 17922478862098 (mod 79164837199872), clock 43, endpoint 575464286798 + 2541865828329 z. -/
def route770 : Chain :=
  ⟨⟨17922478862098, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17922478862098 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 1899417 (mod 8388608): B = 17925149585170 (mod 79164837199872), clock 43, endpoint 21316668140 + 94143178827 z. -/
def route771 : Chain :=
  ⟨⟨17925149585170, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17925149585170 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 1899536 (mod 8388608): B = 17926272610066 (mod 79164837199872), clock 43, endpoint 575586098435 + 2541865828329 z. -/
def route772 : Chain :=
  ⟨⟨17926272610066, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17926272610066 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 1899542 (mod 8388608): B = 17926329233170 (mod 79164837199872), clock 43, endpoint 191862638840 + 847288609443 z. -/
def route773 : Chain :=
  ⟨⟨17926329233170, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17926329233170 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 1899554 (mod 8388608): B = 17926442479378 (mod 79164837199872), clock 43, endpoint 191863850897 + 847288609443 z. -/
def route774 : Chain :=
  ⟨⟨17926442479378, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17926442479378 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 1900183 (mod 8388608): B = 17932378468114 (mod 79164837199872), clock 43, endpoint 21325264760 + 94143178827 z. -/
def route775 : Chain :=
  ⟨⟨17932378468114, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17932378468114 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 1900476 (mod 8388608): B = 17935143563026 (mod 79164837199872), clock 43, endpoint 575870931614 + 2541865828329 z. -/
def route776 : Chain :=
  ⟨⟨17935143563026, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17935143563026 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 1900532 (mod 8388608): B = 17935672045330 (mod 79164837199872), clock 43, endpoint 191962633466 + 847288609443 z. -/
def route777 : Chain :=
  ⟨⟨17935672045330, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17935672045330 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 1900670 (mod 8388608): B = 17936974376722 (mod 79164837199872), clock 43, endpoint 21330730235 + 94143178827 z. -/
def route778 : Chain :=
  ⟨⟨17936974376722, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17936974376722 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 1901018 (mod 8388608): B = 17940258516754 (mod 79164837199872), clock 43, endpoint 21334635749 + 94143178827 z. -/
def route779 : Chain :=
  ⟨⟨17940258516754, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17940258516754 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 1901090 (mod 8388608): B = 17940937994002 (mod 79164837199872), clock 43, endpoint 21335443787 + 94143178827 z. -/
def route780 : Chain :=
  ⟨⟨17940937994002, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17940937994002 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 1901312 (mod 8388608): B = 17943033048850 (mod 79164837199872), clock 43, endpoint 64013805704 + 282429536481 z. -/
def route781 : Chain :=
  ⟨⟨17943033048850, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17943033048850 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 1901408 (mod 8388608): B = 17943939018514 (mod 79164837199872), clock 43, endpoint 21339012620 + 94143178827 z. -/
def route782 : Chain :=
  ⟨⟨17943939018514, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17943939018514 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 1901577 (mod 8388608): B = 17945533902610 (mod 79164837199872), clock 43, endpoint 21340909262 + 94143178827 z. -/
def route783 : Chain :=
  ⟨⟨17945533902610, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17945533902610 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 1901784 (mod 8388608): B = 17947487399698 (mod 79164837199872), clock 43, endpoint 21343232369 + 94143178827 z. -/
def route784 : Chain :=
  ⟨⟨17947487399698, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17947487399698 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 1901959 (mod 8388608): B = 17949138906898 (mod 79164837199872), clock 43, endpoint 21345196349 + 94143178827 z. -/
def route785 : Chain :=
  ⟨⟨17949138906898, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17949138906898 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 1903576 (mod 8388608): B = 17964398833426 (mod 79164837199872), clock 43, endpoint 64090030565 + 282429536481 z. -/
def route786 : Chain :=
  ⟨⟨17964398833426, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17964398833426 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 1903833 (mod 8388608): B = 17966824189714 (mod 79164837199872), clock 43, endpoint 7122075923 + 31381059609 z. -/
def route787 : Chain :=
  ⟨⟨17966824189714, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17966824189714 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 1904222 (mod 8388608): B = 17970495254290 (mod 79164837199872), clock 43, endpoint 21370593413 + 94143178827 z. -/
def route788 : Chain :=
  ⟨⟨17970495254290, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17970495254290 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 1904378 (mod 8388608): B = 17971967454994 (mod 79164837199872), clock 43, endpoint 64117032482 + 282429536481 z. -/
def route789 : Chain :=
  ⟨⟨17971967454994, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17971967454994 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 1904433 (mod 8388608): B = 17972486500114 (mod 79164837199872), clock 43, endpoint 2374773491 + 10460353203 z. -/
def route790 : Chain :=
  ⟨⟨17972486500114, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17972486500114 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 1904558 (mod 8388608): B = 17973666148114 (mod 79164837199872), clock 43, endpoint 2374929362 + 10460353203 z. -/
def route791 : Chain :=
  ⟨⟨17973666148114, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17973666148114 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 1904952 (mod 8388608): B = 17977384398610 (mod 79164837199872), clock 43, endpoint 21378786014 + 94143178827 z. -/
def route792 : Chain :=
  ⟨⟨17977384398610, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17977384398610 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 1905129 (mod 8388608): B = 17979054780178 (mod 79164837199872), clock 43, endpoint 21380772440 + 94143178827 z. -/
def route793 : Chain :=
  ⟨⟨17979054780178, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17979054780178 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 1905536 (mod 8388608): B = 17982895714066 (mod 79164837199872), clock 43, endpoint 64156020284 + 282429536481 z. -/
def route794 : Chain :=
  ⟨⟨17982895714066, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17982895714066 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 1906383 (mod 8388608): B = 17990889008914 (mod 79164837199872), clock 43, endpoint 21394845758 + 94143178827 z. -/
def route795 : Chain :=
  ⟨⟨17990889008914, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17990889008914 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 1906428 (mod 8388608): B = 17991313682194 (mod 79164837199872), clock 43, endpoint 192558157019 + 847288609443 z. -/
def route796 : Chain :=
  ⟨⟨17991313682194, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17991313682194 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 1906431 (mod 8388608): B = 17991341993746 (mod 79164837199872), clock 43, endpoint 64186153346 + 282429536481 z. -/
def route797 : Chain :=
  ⟨⟨17991341993746, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17991341993746 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 1906795 (mod 8388608): B = 17994777128722 (mod 79164837199872), clock 43, endpoint 192595225736 + 847288609443 z. -/
def route798 : Chain :=
  ⟨⟨17994777128722, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17994777128722 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 1907475 (mod 8388608): B = 18001194413842 (mod 79164837199872), clock 43, endpoint 64221302972 + 282429536481 z. -/
def route799 : Chain :=
  ⟨⟨18001194413842, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18001194413842 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 1908121 (mod 8388608): B = 18007290834706 (mod 79164837199872), clock 43, endpoint 21414350882 + 94143178827 z. -/
def route800 : Chain :=
  ⟨⟨18007290834706, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18007290834706 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 1908283 (mod 8388608): B = 18008819658514 (mod 79164837199872), clock 43, endpoint 7138722989 + 31381059609 z. -/
def route801 : Chain :=
  ⟨⟨18008819658514, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18008819658514 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 1908353 (mod 8388608): B = 18009480261394 (mod 79164837199872), clock 43, endpoint 7138984853 + 31381059609 z. -/
def route802 : Chain :=
  ⟨⟨18009480261394, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18009480261394 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 1908630 (mod 8388608): B = 18012094361362 (mod 79164837199872), clock 43, endpoint 7140021086 + 31381059609 z. -/
def route803 : Chain :=
  ⟨⟨18012094361362, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18012094361362 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 1908955 (mod 8388608): B = 18015161446162 (mod 79164837199872), clock 43, endpoint 21423710648 + 94143178827 z. -/
def route804 : Chain :=
  ⟨⟨18015161446162, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18015161446162 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 1909065 (mod 8388608): B = 18016199536402 (mod 79164837199872), clock 43, endpoint 192824506343 + 847288609443 z. -/
def route805 : Chain :=
  ⟨⟨18016199536402, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18016199536402 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 1909539 (mod 8388608): B = 18020672761618 (mod 79164837199872), clock 43, endpoint 64290794186 + 282429536481 z. -/
def route806 : Chain :=
  ⟨⟨18020672761618, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18020672761618 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 1909702 (mod 8388608): B = 18022211022610 (mod 79164837199872), clock 43, endpoint 64296282107 + 282429536481 z. -/
def route807 : Chain :=
  ⟨⟨18022211022610, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18022211022610 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 1910276 (mod 8388608): B = 18027627966226 (mod 79164837199872), clock 43, endpoint 192946823003 + 847288609443 z. -/
def route808 : Chain :=
  ⟨⟨18027627966226, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18027627966226 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 1910384 (mod 8388608): B = 18028647182098 (mod 79164837199872), clock 43, endpoint 21439747946 + 94143178827 z. -/
def route809 : Chain :=
  ⟨⟨18028647182098, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18028647182098 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 1910831 (mod 8388608): B = 18032865603346 (mod 79164837199872), clock 43, endpoint 2382751613 + 10460353203 z. -/
def route810 : Chain :=
  ⟨⟨18032865603346, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18032865603346 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 1911280 (mod 8388608): B = 18037102898962 (mod 79164837199872), clock 43, endpoint 64349410565 + 282429536481 z. -/
def route811 : Chain :=
  ⟨⟨18037102898962, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18037102898962 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 1912154 (mod 8388608): B = 18045350997778 (mod 79164837199872), clock 43, endpoint 64378836593 + 282429536481 z. -/
def route812 : Chain :=
  ⟨⟨18045350997778, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18045350997778 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 1912260 (mod 8388608): B = 18046351339282 (mod 79164837199872), clock 43, endpoint 193147216274 + 847288609443 z. -/
def route813 : Chain :=
  ⟨⟨18046351339282, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18046351339282 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 1912324 (mod 8388608): B = 18046955319058 (mod 79164837199872), clock 43, endpoint 64384560191 + 282429536481 z. -/
def route814 : Chain :=
  ⟨⟨18046955319058, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18046955319058 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 1913567 (mod 8388608): B = 18058685738770 (mod 79164837199872), clock 43, endpoint 64426409795 + 282429536481 z. -/
def route815 : Chain :=
  ⟨⟨18058685738770, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18058685738770 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 1913649 (mod 8388608): B = 18059459587858 (mod 79164837199872), clock 43, endpoint 7158796733 + 31381059609 z. -/
def route816 : Chain :=
  ⟨⟨18059459587858, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18059459587858 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 1913688 (mod 8388608): B = 18059827638034 (mod 79164837199872), clock 43, endpoint 193291450949 + 847288609443 z. -/
def route817 : Chain :=
  ⟨⟨18059827638034, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18059827638034 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 1913940 (mod 8388608): B = 18062205808402 (mod 79164837199872), clock 43, endpoint 579950712371 + 2541865828329 z. -/
def route818 : Chain :=
  ⟨⟨18062205808402, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18062205808402 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 1914158 (mod 8388608): B = 18064263114514 (mod 79164837199872), clock 43, endpoint 64446307715 + 282429536481 z. -/
def route819 : Chain :=
  ⟨⟨18064263114514, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18064263114514 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 1914235 (mod 8388608): B = 18064989777682 (mod 79164837199872), clock 43, endpoint 7160988908 + 31381059609 z. -/
def route820 : Chain :=
  ⟨⟨18064989777682, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18064989777682 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 1914375 (mod 8388608): B = 18066310983442 (mod 79164837199872), clock 43, endpoint 7161512636 + 31381059609 z. -/
def route821 : Chain :=
  ⟨⟨18066310983442, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18066310983442 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 1914802 (mod 8388608): B = 18070340661010 (mod 79164837199872), clock 43, endpoint 193403970155 + 847288609443 z. -/
def route822 : Chain :=
  ⟨⟨18070340661010, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18070340661010 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 1914840 (mod 8388608): B = 18070699274002 (mod 79164837199872), clock 43, endpoint 21489756482 + 94143178827 z. -/
def route823 : Chain :=
  ⟨⟨18070699274002, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18070699274002 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 1915005 (mod 8388608): B = 18072256409362 (mod 79164837199872), clock 43, endpoint 7163869412 + 31381059609 z. -/
def route824 : Chain :=
  ⟨⟨18072256409362, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18072256409362 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 1915071 (mod 8388608): B = 18072879263506 (mod 79164837199872), clock 43, endpoint 2388038771 + 10460353203 z. -/
def route825 : Chain :=
  ⟨⟨18072879263506, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18072879263506 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 1915225 (mod 8388608): B = 18074332589842 (mod 79164837199872), clock 43, endpoint 21494077238 + 94143178827 z. -/
def route826 : Chain :=
  ⟨⟨18074332589842, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18074332589842 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 1915307 (mod 8388608): B = 18075106438930 (mod 79164837199872), clock 43, endpoint 64484992505 + 282429536481 z. -/
def route827 : Chain :=
  ⟨⟨18075106438930, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18075106438930 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 1915648 (mod 8388608): B = 18078324518674 (mod 79164837199872), clock 43, endpoint 193489420106 + 847288609443 z. -/
def route828 : Chain :=
  ⟨⟨18078324518674, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18078324518674 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 1915764 (mod 8388608): B = 18079419232018 (mod 79164837199872), clock 43, endpoint 193501136648 + 847288609443 z. -/
def route829 : Chain :=
  ⟨⟨18079419232018, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18079419232018 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 1915864 (mod 8388608): B = 18080362950418 (mod 79164837199872), clock 43, endpoint 64503745706 + 282429536481 z. -/
def route830 : Chain :=
  ⟨⟨18080362950418, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18080362950418 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 1915945 (mod 8388608): B = 18081127362322 (mod 79164837199872), clock 43, endpoint 64506472832 + 282429536481 z. -/
def route831 : Chain :=
  ⟨⟨18081127362322, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18081127362322 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 1916161 (mod 8388608): B = 18083165794066 (mod 79164837199872), clock 43, endpoint 21504581723 + 94143178827 z. -/
def route832 : Chain :=
  ⟨⟨18083165794066, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18083165794066 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 1916189 (mod 8388608): B = 18083430035218 (mod 79164837199872), clock 43, endpoint 7168298654 + 31381059609 z. -/
def route833 : Chain :=
  ⟨⟨18083430035218, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18083430035218 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 1916255 (mod 8388608): B = 18084052889362 (mod 79164837199872), clock 43, endpoint 2389515185 + 10460353203 z. -/
def route834 : Chain :=
  ⟨⟨18084052889362, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18084052889362 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 1916304 (mod 8388608): B = 18084515311378 (mod 79164837199872), clock 43, endpoint 21506186576 + 94143178827 z. -/
def route835 : Chain :=
  ⟨⟨18084515311378, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18084515311378 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 1916356 (mod 8388608): B = 18085006044946 (mod 79164837199872), clock 43, endpoint 193560931415 + 847288609443 z. -/
def route836 : Chain :=
  ⟨⟨18085006044946, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18085006044946 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 1916386 (mod 8388608): B = 18085289160466 (mod 79164837199872), clock 43, endpoint 64521320519 + 282429536481 z. -/
def route837 : Chain :=
  ⟨⟨18085289160466, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18085289160466 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 1917528 (mod 8388608): B = 18096066424594 (mod 79164837199872), clock 43, endpoint 193679308892 + 847288609443 z. -/
def route838 : Chain :=
  ⟨⟨18096066424594, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18096066424594 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 1918995 (mod 8388608): B = 18109910773522 (mod 79164837199872), clock 43, endpoint 193827482747 + 847288609443 z. -/
def route839 : Chain :=
  ⟨⟨18109910773522, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18109910773522 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 1919102 (mod 8388608): B = 18110920552210 (mod 79164837199872), clock 43, endpoint 64612763417 + 282429536481 z. -/
def route840 : Chain :=
  ⟨⟨18110920552210, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18110920552210 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 1919379 (mod 8388608): B = 18113534652178 (mod 79164837199872), clock 43, endpoint 581598805628 + 2541865828329 z. -/
def route841 : Chain :=
  ⟨⟨18113534652178, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18113534652178 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 1919458 (mod 8388608): B = 18114280189714 (mod 79164837199872), clock 43, endpoint 7180527701 + 31381059609 z. -/
def route842 : Chain :=
  ⟨⟨18114280189714, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18114280189714 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 1919471 (mod 8388608): B = 18114402873106 (mod 79164837199872), clock 43, endpoint 21541728998 + 94143178827 z. -/
def route843 : Chain :=
  ⟨⟨18114402873106, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18114402873106 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 1919855 (mod 8388608): B = 18118026751762 (mod 79164837199872), clock 43, endpoint 7182012845 + 31381059609 z. -/
def route844 : Chain :=
  ⟨⟨18118026751762, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18118026751762 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 1920445 (mod 8388608): B = 18123594690322 (mod 79164837199872), clock 43, endpoint 21552659948 + 94143178827 z. -/
def route845 : Chain :=
  ⟨⟨18123594690322, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18123594690322 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 1920582 (mod 8388608): B = 18124887584530 (mod 79164837199872), clock 43, endpoint 21554197463 + 94143178827 z. -/
def route846 : Chain :=
  ⟨⟨18124887584530, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18124887584530 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 1920807 (mod 8388608): B = 18127010950930 (mod 79164837199872), clock 43, endpoint 64670167739 + 282429536481 z. -/
def route847 : Chain :=
  ⟨⟨18127010950930, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18127010950930 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 1920897 (mod 8388608): B = 18127860297490 (mod 79164837199872), clock 43, endpoint 21557732627 + 94143178827 z. -/
def route848 : Chain :=
  ⟨⟨18127860297490, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18127860297490 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 1921129 (mod 8388608): B = 18130049724178 (mod 79164837199872), clock 43, endpoint 7186778768 + 31381059609 z. -/
def route849 : Chain :=
  ⟨⟨18130049724178, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18130049724178 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 1921583 (mod 8388608): B = 18134334205714 (mod 79164837199872), clock 43, endpoint 2396159048 + 10460353203 z. -/
def route850 : Chain :=
  ⟨⟨18134334205714, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18134334205714 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 1921659 (mod 8388608): B = 18135051431698 (mod 79164837199872), clock 43, endpoint 194096559197 + 847288609443 z. -/
def route851 : Chain :=
  ⟨⟨18135051431698, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18135051431698 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 1922094 (mod 8388608): B = 18139156606738 (mod 79164837199872), clock 43, endpoint 582421488689 + 2541865828329 z. -/
def route852 : Chain :=
  ⟨⟨18139156606738, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18139156606738 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 1922210 (mod 8388608): B = 18140251320082 (mod 79164837199872), clock 43, endpoint 582456638315 + 2541865828329 z. -/
def route853 : Chain :=
  ⟨⟨18140251320082, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18140251320082 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 1922964 (mod 8388608): B = 18147366956818 (mod 79164837199872), clock 43, endpoint 582685110884 + 2541865828329 z. -/
def route854 : Chain :=
  ⟨⟨18147366956818, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18147366956818 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 1923246 (mod 8388608): B = 18150028242706 (mod 79164837199872), clock 43, endpoint 64752284540 + 282429536481 z. -/
def route855 : Chain :=
  ⟨⟨18150028242706, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18150028242706 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 1923497 (mod 8388608): B = 18152396975890 (mod 79164837199872), clock 43, endpoint 7195637252 + 31381059609 z. -/
def route856 : Chain :=
  ⟨⟨18152396975890, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18152396975890 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 1923728 (mod 8388608): B = 18154576965394 (mod 79164837199872), clock 43, endpoint 194305537865 + 847288609443 z. -/
def route857 : Chain :=
  ⟨⟨18154576965394, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18154576965394 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 1923785 (mod 8388608): B = 18155114884882 (mod 79164837199872), clock 43, endpoint 21590143904 + 94143178827 z. -/
def route858 : Chain :=
  ⟨⟨18155114884882, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18155114884882 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 1924168 (mod 8388608): B = 18158729326354 (mod 79164837199872), clock 43, endpoint 21594442214 + 94143178827 z. -/
def route859 : Chain :=
  ⟨⟨18158729326354, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18158729326354 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 1924307 (mod 8388608): B = 18160041094930 (mod 79164837199872), clock 43, endpoint 21596002175 + 94143178827 z. -/
def route860 : Chain :=
  ⟨⟨18160041094930, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18160041094930 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 1924462 (mod 8388608): B = 18161503858450 (mod 79164837199872), clock 43, endpoint 64793225099 + 282429536481 z. -/
def route861 : Chain :=
  ⟨⟨18161503858450, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18161503858450 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 1924850 (mod 8388608): B = 18165165485842 (mod 79164837199872), clock 43, endpoint 194418865109 + 847288609443 z. -/
def route862 : Chain :=
  ⟨⟨18165165485842, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18165165485842 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 1924970 (mod 8388608): B = 18166297947922 (mod 79164837199872), clock 43, endpoint 21603442853 + 94143178827 z. -/
def route863 : Chain :=
  ⟨⟨18166297947922, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18166297947922 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 1924971 (mod 8388608): B = 18166307385106 (mod 79164837199872), clock 43, endpoint 21603454076 + 94143178827 z. -/
def route864 : Chain :=
  ⟨⟨18166307385106, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18166307385106 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 1925213 (mod 8388608): B = 18168591183634 (mod 79164837199872), clock 43, endpoint 194455529813 + 847288609443 z. -/
def route865 : Chain :=
  ⟨⟨18168591183634, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18168591183634 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 1925239 (mod 8388608): B = 18168836550418 (mod 79164837199872), clock 43, endpoint 64819385309 + 282429536481 z. -/
def route866 : Chain :=
  ⟨⟨18168836550418, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18168836550418 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 1925289 (mod 8388608): B = 18169308409618 (mod 79164837199872), clock 43, endpoint 21607022909 + 94143178827 z. -/
def route867 : Chain :=
  ⟨⟨18169308409618, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18169308409618 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 1925456 (mod 8388608): B = 18170884419346 (mod 79164837199872), clock 43, endpoint 21608897105 + 94143178827 z. -/
def route868 : Chain :=
  ⟨⟨18170884419346, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18170884419346 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 1925630 (mod 8388608): B = 18172526489362 (mod 79164837199872), clock 43, endpoint 21610849862 + 94143178827 z. -/
def route869 : Chain :=
  ⟨⟨18172526489362, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18172526489362 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 1925751 (mod 8388608): B = 18173668388626 (mod 79164837199872), clock 43, endpoint 64836623441 + 282429536481 z. -/
def route870 : Chain :=
  ⟨⟨18173668388626, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18173668388626 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 1925967 (mod 8388608): B = 18175706820370 (mod 79164837199872), clock 43, endpoint 7204877309 + 31381059609 z. -/
def route871 : Chain :=
  ⟨⟨18175706820370, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18175706820370 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 1926050 (mod 8388608): B = 18176490106642 (mod 79164837199872), clock 43, endpoint 21615563414 + 94143178827 z. -/
def route872 : Chain :=
  ⟨⟨18176490106642, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18176490106642 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 1926223 (mod 8388608): B = 18178122739474 (mod 79164837199872), clock 43, endpoint 21617504948 + 94143178827 z. -/
def route873 : Chain :=
  ⟨⟨18178122739474, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18178122739474 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 1926247 (mod 8388608): B = 18178349231890 (mod 79164837199872), clock 43, endpoint 7205924765 + 31381059609 z. -/
def route874 : Chain :=
  ⟨⟨18178349231890, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18178349231890 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 1926272 (mod 8388608): B = 18178585161490 (mod 79164837199872), clock 43, endpoint 64854164585 + 282429536481 z. -/
def route875 : Chain :=
  ⟨⟨18178585161490, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18178585161490 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 1926535 (mod 8388608): B = 18181067140882 (mod 79164837199872), clock 43, endpoint 21621006443 + 94143178827 z. -/
def route876 : Chain :=
  ⟨⟨18181067140882, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18181067140882 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 1927422 (mod 8388608): B = 18189437923090 (mod 79164837199872), clock 43, endpoint 64892883044 + 282429536481 z. -/
def route877 : Chain :=
  ⟨⟨18189437923090, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18189437923090 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 1927543 (mod 8388608): B = 18190579822354 (mod 79164837199872), clock 43, endpoint 194690870696 + 847288609443 z. -/
def route878 : Chain :=
  ⟨⟨18190579822354, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18190579822354 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 1928103 (mod 8388608): B = 18195864645394 (mod 79164837199872), clock 43, endpoint 21638603702 + 94143178827 z. -/
def route879 : Chain :=
  ⟨⟨18195864645394, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18195864645394 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 1928125 (mod 8388608): B = 18196072263442 (mod 79164837199872), clock 43, endpoint 7212950201 + 31381059609 z. -/
def route880 : Chain :=
  ⟨⟨18196072263442, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18196072263442 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 1928206 (mod 8388608): B = 18196836675346 (mod 79164837199872), clock 43, endpoint 21639759644 + 94143178827 z. -/
def route881 : Chain :=
  ⟨⟨18196836675346, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18196836675346 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 1928577 (mod 8388608): B = 18200337870610 (mod 79164837199872), clock 43, endpoint 7214641094 + 31381059609 z. -/
def route882 : Chain :=
  ⟨⟨18200337870610, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18200337870610 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 1928622 (mod 8388608): B = 18200762543890 (mod 79164837199872), clock 43, endpoint 194799854738 + 847288609443 z. -/
def route883 : Chain :=
  ⟨⟨18200762543890, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18200762543890 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 1928833 (mod 8388608): B = 18202753789714 (mod 79164837199872), clock 43, endpoint 21646796303 + 94143178827 z. -/
def route884 : Chain :=
  ⟨⟨18202753789714, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18202753789714 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 1928902 (mod 8388608): B = 18203404955410 (mod 79164837199872), clock 43, endpoint 21647570672 + 94143178827 z. -/
def route885 : Chain :=
  ⟨⟨18203404955410, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18203404955410 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 1928927 (mod 8388608): B = 18203640885010 (mod 79164837199872), clock 43, endpoint 7215950414 + 31381059609 z. -/
def route886 : Chain :=
  ⟨⟨18203640885010, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18203640885010 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 1929092 (mod 8388608): B = 18205198020370 (mod 79164837199872), clock 43, endpoint 64949108978 + 282429536481 z. -/
def route887 : Chain :=
  ⟨⟨18205198020370, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18205198020370 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 1929219 (mod 8388608): B = 18206396542738 (mod 79164837199872), clock 43, endpoint 64953384842 + 282429536481 z. -/
def route888 : Chain :=
  ⟨⟨18206396542738, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18206396542738 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 1929309 (mod 8388608): B = 18207245889298 (mod 79164837199872), clock 43, endpoint 7217379443 + 31381059609 z. -/
def route889 : Chain :=
  ⟨⟨18207245889298, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18207245889298 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 1929459 (mod 8388608): B = 18208661466898 (mod 79164837199872), clock 43, endpoint 21653821739 + 94143178827 z. -/
def route890 : Chain :=
  ⟨⟨18208661466898, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18208661466898 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 1929911 (mod 8388608): B = 18212927074066 (mod 79164837199872), clock 43, endpoint 194930049764 + 847288609443 z. -/
def route891 : Chain :=
  ⟨⟨18212927074066, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18212927074066 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 1929947 (mod 8388608): B = 18213266812690 (mod 79164837199872), clock 43, endpoint 21659298437 + 94143178827 z. -/
def route892 : Chain :=
  ⟨⟨18213266812690, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18213266812690 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 1930694 (mod 8388608): B = 18220316389138 (mod 79164837199872), clock 43, endpoint 65003045474 + 282429536481 z. -/
def route893 : Chain :=
  ⟨⟨18220316389138, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18220316389138 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 1930787 (mod 8388608): B = 18221194047250 (mod 79164837199872), clock 43, endpoint 195018529853 + 847288609443 z. -/
def route894 : Chain :=
  ⟨⟨18221194047250, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18221194047250 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 1930798 (mod 8388608): B = 18221297856274 (mod 79164837199872), clock 43, endpoint 65006546969 + 282429536481 z. -/
def route895 : Chain :=
  ⟨⟨18221297856274, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18221297856274 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 1930948 (mod 8388608): B = 18222713433874 (mod 79164837199872), clock 43, endpoint 65011597202 + 282429536481 z. -/
def route896 : Chain :=
  ⟨⟨18222713433874, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18222713433874 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 1931026 (mod 8388608): B = 18223449534226 (mod 79164837199872), clock 43, endpoint 21671407775 + 94143178827 z. -/
def route897 : Chain :=
  ⟨⟨18223449534226, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18223449534226 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 1931401 (mod 8388608): B = 18226988478226 (mod 79164837199872), clock 43, endpoint 65026848908 + 282429536481 z. -/
def route898 : Chain :=
  ⟨⟨18226988478226, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18226988478226 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 1931516 (mod 8388608): B = 18228073754386 (mod 79164837199872), clock 43, endpoint 585276486779 + 2541865828329 z. -/
def route899 : Chain :=
  ⟨⟨18228073754386, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18228073754386 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 1932143 (mod 8388608): B = 18233990868754 (mod 79164837199872), clock 43, endpoint 2409327065 + 10460353203 z. -/
def route900 : Chain :=
  ⟨⟨18233990868754, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18233990868754 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 1932172 (mod 8388608): B = 18234264547090 (mod 79164837199872), clock 43, endpoint 195158421326 + 847288609443 z. -/
def route901 : Chain :=
  ⟨⟨18234264547090, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18234264547090 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 1932654 (mod 8388608): B = 18238813269778 (mod 79164837199872), clock 43, endpoint 65069035193 + 282429536481 z. -/
def route902 : Chain :=
  ⟨⟨18238813269778, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18238813269778 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 1932697 (mod 8388608): B = 18239219068690 (mod 79164837199872), clock 43, endpoint 21690160976 + 94143178827 z. -/
def route903 : Chain :=
  ⟨⟨18239219068690, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18239219068690 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 1932782 (mod 8388608): B = 18240021229330 (mod 79164837199872), clock 43, endpoint 65073344726 + 282429536481 z. -/
def route904 : Chain :=
  ⟨⟨18240021229330, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18240021229330 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 1932998 (mod 8388608): B = 18242059661074 (mod 79164837199872), clock 43, endpoint 7231179674 + 31381059609 z. -/
def route905 : Chain :=
  ⟨⟨18242059661074, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18242059661074 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 1933015 (mod 8388608): B = 18242220093202 (mod 79164837199872), clock 43, endpoint 195243568265 + 847288609443 z. -/
def route906 : Chain :=
  ⟨⟨18242220093202, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18242220093202 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 1933211 (mod 8388608): B = 18244069781266 (mod 79164837199872), clock 43, endpoint 65087788394 + 282429536481 z. -/
def route907 : Chain :=
  ⟨⟨18244069781266, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18244069781266 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 1933421 (mod 8388608): B = 18246051589906 (mod 79164837199872), clock 43, endpoint 7232762081 + 31381059609 z. -/
def route908 : Chain :=
  ⟨⟨18246051589906, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18246051589906 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 1933604 (mod 8388608): B = 18247778594578 (mod 79164837199872), clock 43, endpoint 195303060017 + 847288609443 z. -/
def route909 : Chain :=
  ⟨⟨18247778594578, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18247778594578 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 1933711 (mod 8388608): B = 18248788373266 (mod 79164837199872), clock 43, endpoint 21701540837 + 94143178827 z. -/
def route910 : Chain :=
  ⟨⟨18248788373266, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18248788373266 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 1934569 (mod 8388608): B = 18256885477138 (mod 79164837199872), clock 43, endpoint 2412352217 + 10460353203 z. -/
def route911 : Chain :=
  ⟨⟨18256885477138, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18256885477138 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 1934960 (mod 8388608): B = 18260575416082 (mod 79164837199872), clock 43, endpoint 21715558040 + 94143178827 z. -/
def route912 : Chain :=
  ⟨⟨18260575416082, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18260575416082 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 1934974 (mod 8388608): B = 18260707536658 (mod 79164837199872), clock 43, endpoint 586324309259 + 2541865828329 z. -/
def route913 : Chain :=
  ⟨⟨18260707536658, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18260707536658 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 1935327 (mod 8388608): B = 18264038862610 (mod 79164837199872), clock 43, endpoint 65159030357 + 282429536481 z. -/
def route914 : Chain :=
  ⟨⟨18264038862610, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18264038862610 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 1935416 (mod 8388608): B = 18264878771986 (mod 79164837199872), clock 43, endpoint 65162026829 + 282429536481 z. -/
def route915 : Chain :=
  ⟨⟨18264878771986, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18264878771986 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 1935725 (mod 8388608): B = 18267794861842 (mod 79164837199872), clock 43, endpoint 7241381147 + 31381059609 z. -/
def route916 : Chain :=
  ⟨⟨18267794861842, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18267794861842 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 1935983 (mod 8388608): B = 18270229655314 (mod 79164837199872), clock 43, endpoint 21727038908 + 94143178827 z. -/
def route917 : Chain :=
  ⟨⟨18270229655314, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18270229655314 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 1936585 (mod 8388608): B = 18275910840082 (mod 79164837199872), clock 43, endpoint 7244598332 + 31381059609 z. -/
def route918 : Chain :=
  ⟨⟨18275910840082, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18275910840082 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 1936855 (mod 8388608): B = 18278458879762 (mod 79164837199872), clock 43, endpoint 65210475404 + 282429536481 z. -/
def route919 : Chain :=
  ⟨⟨18278458879762, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18278458879762 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 1936865 (mod 8388608): B = 18278553251602 (mod 79164837199872), clock 43, endpoint 7245645788 + 31381059609 z. -/
def route920 : Chain :=
  ⟨⟨18278553251602, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18278553251602 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 1936938 (mod 8388608): B = 18279242166034 (mod 79164837199872), clock 43, endpoint 7245918875 + 31381059609 z. -/
def route921 : Chain :=
  ⟨⟨18279242166034, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18279242166034 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 1937105 (mod 8388608): B = 18280818175762 (mod 79164837199872), clock 43, endpoint 195656677379 + 847288609443 z. -/
def route922 : Chain :=
  ⟨⟨18280818175762, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18280818175762 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 1937247 (mod 8388608): B = 18282158255890 (mod 79164837199872), clock 43, endpoint 7247074817 + 31381059609 z. -/
def route923 : Chain :=
  ⟨⟨18282158255890, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18282158255890 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 1937311 (mod 8388608): B = 18282762235666 (mod 79164837199872), clock 43, endpoint 65225828117 + 282429536481 z. -/
def route924 : Chain :=
  ⟨⟨18282762235666, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18282762235666 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 1937378 (mod 8388608): B = 18283394526994 (mod 79164837199872), clock 43, endpoint 65228083886 + 282429536481 z. -/
def route925 : Chain :=
  ⟨⟨18283394526994, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18283394526994 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 1937807 (mod 8388608): B = 18287443078930 (mod 79164837199872), clock 43, endpoint 7249169729 + 31381059609 z. -/
def route926 : Chain :=
  ⟨⟨18287443078930, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18287443078930 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 1938363 (mod 8388608): B = 18292690153234 (mod 79164837199872), clock 43, endpoint 65261247086 + 282429536481 z. -/
def route927 : Chain :=
  ⟨⟨18292690153234, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18292690153234 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 1938603 (mod 8388608): B = 18294955077394 (mod 79164837199872), clock 43, endpoint 7252147496 + 31381059609 z. -/
def route928 : Chain :=
  ⟨⟨18294955077394, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18294955077394 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 1939206 (mod 8388608): B = 18300645699346 (mod 79164837199872), clock 43, endpoint 21763209800 + 94143178827 z. -/
def route929 : Chain :=
  ⟨⟨18300645699346, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18300645699346 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 1939415 (mod 8388608): B = 18302618070802 (mod 79164837199872), clock 43, endpoint 21765555353 + 94143178827 z. -/
def route930 : Chain :=
  ⟨⟨18302618070802, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18302618070802 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 1939422 (mod 8388608): B = 18302684131090 (mod 79164837199872), clock 43, endpoint 587672115617 + 2541865828329 z. -/
def route931 : Chain :=
  ⟨⟨18302684131090, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18302684131090 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 1939798 (mod 8388608): B = 18306232512274 (mod 79164837199872), clock 43, endpoint 21769853663 + 94143178827 z. -/
def route932 : Chain :=
  ⟨⟨18306232512274, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18306232512274 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 1940144 (mod 8388608): B = 18309497777938 (mod 79164837199872), clock 43, endpoint 195963630581 + 847288609443 z. -/
def route933 : Chain :=
  ⟨⟨18309497777938, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18309497777938 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 1940515 (mod 8388608): B = 18312998973202 (mod 79164837199872), clock 43, endpoint 196001103314 + 847288609443 z. -/
def route934 : Chain :=
  ⟨⟨18312998973202, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18312998973202 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 1940596 (mod 8388608): B = 18313763385106 (mod 79164837199872), clock 43, endpoint 1764083562230 + 7625597484987 z. -/
def route935 : Chain :=
  ⟨⟨18313763385106, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18313763385106 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 1940767 (mod 8388608): B = 18315377143570 (mod 79164837199872), clock 43, endpoint 7260242834 + 31381059609 z. -/
def route936 : Chain :=
  ⟨⟨18315377143570, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18315377143570 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 1940881 (mod 8388608): B = 18316452982546 (mod 79164837199872), clock 43, endpoint 65346023675 + 282429536481 z. -/
def route937 : Chain :=
  ⟨⟨18316452982546, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18316452982546 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 1940974 (mod 8388608): B = 18317330640658 (mod 79164837199872), clock 43, endpoint 65349154820 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨18317330640658, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18317330640658 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 1941181 (mod 8388608): B = 18319284137746 (mod 79164837199872), clock 43, endpoint 196068372428 + 847288609443 z. -/
def route939 : Chain :=
  ⟨⟨18319284137746, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18319284137746 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 1941276 (mod 8388608): B = 18320180670226 (mod 79164837199872), clock 43, endpoint 65359322624 + 282429536481 z. -/
def route940 : Chain :=
  ⟨⟨18320180670226, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18320180670226 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 1941328 (mod 8388608): B = 18320671403794 (mod 79164837199872), clock 43, endpoint 196083220115 + 847288609443 z. -/
def route941 : Chain :=
  ⟨⟨18320671403794, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18320671403794 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 1941961 (mod 8388608): B = 18326645141266 (mod 79164837199872), clock 43, endpoint 21794128454 + 94143178827 z. -/
def route942 : Chain :=
  ⟨⟨18326645141266, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18326645141266 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 1942190 (mod 8388608): B = 18328806256402 (mod 79164837199872), clock 43, endpoint 7265566154 + 31381059609 z. -/
def route943 : Chain :=
  ⟨⟨18328806256402, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18328806256402 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 1942390 (mod 8388608): B = 18330693693202 (mod 79164837199872), clock 43, endpoint 65396829026 + 282429536481 z. -/
def route944 : Chain :=
  ⟨⟨18330693693202, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18330693693202 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 1942471 (mod 8388608): B = 18331458105106 (mod 79164837199872), clock 43, endpoint 65399556152 + 282429536481 z. -/
def route945 : Chain :=
  ⟨⟨18331458105106, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18331458105106 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 1942706 (mod 8388608): B = 18333675843346 (mod 79164837199872), clock 43, endpoint 65407468187 + 282429536481 z. -/
def route946 : Chain :=
  ⟨⟨18333675843346, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18333675843346 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 1942982 (mod 8388608): B = 18336280506130 (mod 79164837199872), clock 43, endpoint 65416760615 + 282429536481 z. -/
def route947 : Chain :=
  ⟨⟨18336280506130, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18336280506130 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 1943129 (mod 8388608): B = 18337667772178 (mod 79164837199872), clock 43, endpoint 7269078872 + 31381059609 z. -/
def route948 : Chain :=
  ⟨⟨18337667772178, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18337667772178 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 1943528 (mod 8388608): B = 18341433208594 (mod 79164837199872), clock 43, endpoint 196305430394 + 847288609443 z. -/
def route949 : Chain :=
  ⟨⟨18341433208594, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18341433208594 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 1943794 (mod 8388608): B = 18343943499538 (mod 79164837199872), clock 43, endpoint 65444099213 + 282429536481 z. -/
def route950 : Chain :=
  ⟨⟨18343943499538, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18343943499538 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 1943876 (mod 8388608): B = 18344717348626 (mod 79164837199872), clock 43, endpoint 196340580020 + 847288609443 z. -/
def route951 : Chain :=
  ⟨⟨18344717348626, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18344717348626 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 1944138 (mod 8388608): B = 18347189890834 (mod 79164837199872), clock 43, endpoint 7272853454 + 31381059609 z. -/
def route952 : Chain :=
  ⟨⟨18347189890834, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18347189890834 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 1944537 (mod 8388608): B = 18350955327250 (mod 79164837199872), clock 43, endpoint 2424782027 + 10460353203 z. -/
def route953 : Chain :=
  ⟨⟨18350955327250, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18350955327250 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 1944548 (mod 8388608): B = 18351059136274 (mod 79164837199872), clock 43, endpoint 65469485054 + 282429536481 z. -/
def route954 : Chain :=
  ⟨⟨18351059136274, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18351059136274 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 1944911 (mod 8388608): B = 18354484834066 (mod 79164837199872), clock 43, endpoint 7275745181 + 31381059609 z. -/
def route955 : Chain :=
  ⟨⟨18354484834066, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18354484834066 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 1945473 (mod 8388608): B = 18359788531474 (mod 79164837199872), clock 43, endpoint 21833542721 + 94143178827 z. -/
def route956 : Chain :=
  ⟨⟨18359788531474, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18359788531474 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 1945933 (mod 8388608): B = 18364129636114 (mod 79164837199872), clock 43, endpoint 21838705184 + 94143178827 z. -/
def route957 : Chain :=
  ⟨⟨18364129636114, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18364129636114 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 1945984 (mod 8388608): B = 18364610932498 (mod 79164837199872), clock 43, endpoint 7279759181 + 31381059609 z. -/
def route958 : Chain :=
  ⟨⟨18364610932498, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18364610932498 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 1946089 (mod 8388608): B = 18365601836818 (mod 79164837199872), clock 43, endpoint 7280151977 + 31381059609 z. -/
def route959 : Chain :=
  ⟨⟨18365601836818, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18365601836818 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 1946333 (mod 8388608): B = 18367904509714 (mod 79164837199872), clock 43, endpoint 2427021587 + 10460353203 z. -/
def route960 : Chain :=
  ⟨⟨18367904509714, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18367904509714 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 1946576 (mod 8388608): B = 18370197745426 (mod 79164837199872), clock 43, endpoint 7281973802 + 31381059609 z. -/
def route961 : Chain :=
  ⟨⟨18370197745426, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18370197745426 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 1946601 (mod 8388608): B = 18370433675026 (mod 79164837199872), clock 43, endpoint 21846201977 + 94143178827 z. -/
def route962 : Chain :=
  ⟨⟨18370433675026, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18370433675026 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 1946649 (mod 8388608): B = 18370886659858 (mod 79164837199872), clock 43, endpoint 7282246889 + 31381059609 z. -/
def route963 : Chain :=
  ⟨⟨18370886659858, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18370886659858 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 1946761 (mod 8388608): B = 18371943624466 (mod 79164837199872), clock 43, endpoint 21847997612 + 94143178827 z. -/
def route964 : Chain :=
  ⟨⟨18371943624466, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18371943624466 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 1947547 (mod 8388608): B = 18379361251090 (mod 79164837199872), clock 43, endpoint 196711368176 + 847288609443 z. -/
def route965 : Chain :=
  ⟨⟨18379361251090, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18379361251090 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 1947794 (mod 8388608): B = 18381692235538 (mod 79164837199872), clock 43, endpoint 2428843412 + 10460353203 z. -/
def route966 : Chain :=
  ⟨⟨18381692235538, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18381692235538 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 1947929 (mod 8388608): B = 18382966255378 (mod 79164837199872), clock 43, endpoint 65583317324 + 282429536481 z. -/
def route967 : Chain :=
  ⟨⟨18382966255378, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18382966255378 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 1948702 (mod 8388608): B = 18390261198610 (mod 79164837199872), clock 43, endpoint 65609342858 + 282429536481 z. -/
def route968 : Chain :=
  ⟨⟨18390261198610, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18390261198610 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 1949603 (mod 8388608): B = 18398764101394 (mod 79164837199872), clock 43, endpoint 7293297548 + 31381059609 z. -/
def route969 : Chain :=
  ⟨⟨18398764101394, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18398764101394 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 1949666 (mod 8388608): B = 18399358643986 (mod 79164837199872), clock 43, endpoint 65641799027 + 282429536481 z. -/
def route970 : Chain :=
  ⟨⟨18399358643986, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18399358643986 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 1950708 (mod 8388608): B = 18409192189714 (mod 79164837199872), clock 43, endpoint 197030643947 + 847288609443 z. -/
def route971 : Chain :=
  ⟨⟨18409192189714, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18409192189714 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 1950832 (mod 8388608): B = 18410362400530 (mod 79164837199872), clock 43, endpoint 197043168530 + 847288609443 z. -/
def route972 : Chain :=
  ⟨⟨18410362400530, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18410362400530 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 1951174 (mod 8388608): B = 18413589917458 (mod 79164837199872), clock 43, endpoint 65692570709 + 282429536481 z. -/
def route973 : Chain :=
  ⟨⟨18413589917458, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18413589917458 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 1951392 (mod 8388608): B = 18415647223570 (mod 79164837199872), clock 43, endpoint 21899970128 + 94143178827 z. -/
def route974 : Chain :=
  ⟨⟨18415647223570, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18415647223570 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 1951696 (mod 8388608): B = 18418516127506 (mod 79164837199872), clock 43, endpoint 65710145522 + 282429536481 z. -/
def route975 : Chain :=
  ⟨⟨18418516127506, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18418516127506 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 1951977 (mod 8388608): B = 18421167976210 (mod 79164837199872), clock 43, endpoint 7302178478 + 31381059609 z. -/
def route976 : Chain :=
  ⟨⟨18421167976210, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18421167976210 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 1952089 (mod 8388608): B = 18422224940818 (mod 79164837199872), clock 43, endpoint 21907792379 + 94143178827 z. -/
def route977 : Chain :=
  ⟨⟨18422224940818, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18422224940818 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 1953341 (mod 8388608): B = 18434040295186 (mod 79164837199872), clock 43, endpoint 2435760362 + 10460353203 z. -/
def route978 : Chain :=
  ⟨⟨18434040295186, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18434040295186 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 1953688 (mod 8388608): B = 18437314998034 (mod 79164837199872), clock 43, endpoint 21925737542 + 94143178827 z. -/
def route979 : Chain :=
  ⟨⟨18437314998034, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18437314998034 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 1954269 (mod 8388608): B = 18442798001938 (mod 79164837199872), clock 43, endpoint 7310752652 + 31381059609 z. -/
def route980 : Chain :=
  ⟨⟨18442798001938, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18442798001938 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 1954909 (mod 8388608): B = 18448837799698 (mod 79164837199872), clock 43, endpoint 21939440510 + 94143178827 z. -/
def route981 : Chain :=
  ⟨⟨18448837799698, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18448837799698 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 1955454 (mod 8388608): B = 18453981064978 (mod 79164837199872), clock 43, endpoint 197510012126 + 847288609443 z. -/
def route982 : Chain :=
  ⟨⟨18453981064978, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18453981064978 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 1955606 (mod 8388608): B = 18455415516946 (mod 79164837199872), clock 43, endpoint 21947262761 + 94143178827 z. -/
def route983 : Chain :=
  ⟨⟨18455415516946, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18455415516946 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 1955670 (mod 8388608): B = 18456019496722 (mod 79164837199872), clock 43, endpoint 197531829137 + 847288609443 z. -/
def route984 : Chain :=
  ⟨⟨18456019496722, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18456019496722 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 1955800 (mod 8388608): B = 18457246330642 (mod 79164837199872), clock 43, endpoint 7316479991 + 31381059609 z. -/
def route985 : Chain :=
  ⟨⟨18457246330642, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18457246330642 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 1955881 (mod 8388608): B = 18458010742546 (mod 79164837199872), clock 43, endpoint 21950349014 + 94143178827 z. -/
def route986 : Chain :=
  ⟨⟨18458010742546, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18458010742546 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 1955918 (mod 8388608): B = 18458359918354 (mod 79164837199872), clock 43, endpoint 21950764256 + 94143178827 z. -/
def route987 : Chain :=
  ⟨⟨18458359918354, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18458359918354 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 1956227 (mod 8388608): B = 18461276008210 (mod 79164837199872), clock 43, endpoint 197588088740 + 847288609443 z. -/
def route988 : Chain :=
  ⟨⟨18461276008210, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18461276008210 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 1956519 (mod 8388608): B = 18464031665938 (mod 79164837199872), clock 43, endpoint 21957509123 + 94143178827 z. -/
def route989 : Chain :=
  ⟨⟨18464031665938, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18464031665938 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 1956540 (mod 8388608): B = 18464229846802 (mod 79164837199872), clock 43, endpoint 197619703202 + 847288609443 z. -/
def route990 : Chain :=
  ⟨⟨18464229846802, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18464229846802 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 1956956 (mod 8388608): B = 18468155715346 (mod 79164837199872), clock 43, endpoint 65887240382 + 282429536481 z. -/
def route991 : Chain :=
  ⟨⟨18468155715346, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18468155715346 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 1957116 (mod 8388608): B = 18469665664786 (mod 79164837199872), clock 43, endpoint 197677881893 + 847288609443 z. -/
def route992 : Chain :=
  ⟨⟨18469665664786, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18469665664786 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 1957810 (mod 8388608): B = 18476215070482 (mod 79164837199872), clock 43, endpoint 197747979137 + 847288609443 z. -/
def route993 : Chain :=
  ⟨⟨18476215070482, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18476215070482 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 1957858 (mod 8388608): B = 18476668055314 (mod 79164837199872), clock 43, endpoint 65917609121 + 282429536481 z. -/
def route994 : Chain :=
  ⟨⟨18476668055314, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18476668055314 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 1958211 (mod 8388608): B = 18479999381266 (mod 79164837199872), clock 43, endpoint 197788482011 + 847288609443 z. -/
def route995 : Chain :=
  ⟨⟨18479999381266, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18479999381266 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 1958480 (mod 8388608): B = 18482537983762 (mod 79164837199872), clock 43, endpoint 7326505640 + 31381059609 z. -/
def route996 : Chain :=
  ⟨⟨18482537983762, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18482537983762 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 1958690 (mod 8388608): B = 18484519792402 (mod 79164837199872), clock 43, endpoint 7327291232 + 31381059609 z. -/
def route997 : Chain :=
  ⟨⟨18484519792402, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18484519792402 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 1959416 (mod 8388608): B = 18491371187986 (mod 79164837199872), clock 43, endpoint 65970064217 + 282429536481 z. -/
def route998 : Chain :=
  ⟨⟨18491371187986, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18491371187986 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 1959645 (mod 8388608): B = 18493532303122 (mod 79164837199872), clock 43, endpoint 21992591414 + 94143178827 z. -/
def route999 : Chain :=
  ⟨⟨18493532303122, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18493532303122 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 1959745 (mod 8388608): B = 18494476021522 (mod 79164837199872), clock 43, endpoint 21993713687 + 94143178827 z. -/
def route1000 : Chain :=
  ⟨⟨18494476021522, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18494476021522 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 1960126 (mod 8388608): B = 18498071588626 (mod 79164837199872), clock 43, endpoint 197981905961 + 847288609443 z. -/
def route1001 : Chain :=
  ⟨⟨18498071588626, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18498071588626 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 1960267 (mod 8388608): B = 18499402231570 (mod 79164837199872), clock 43, endpoint 21999571958 + 94143178827 z. -/
def route1002 : Chain :=
  ⟨⟨18499402231570, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18499402231570 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 1960285 (mod 8388608): B = 18499572100882 (mod 79164837199872), clock 43, endpoint 65999321903 + 282429536481 z. -/
def route1003 : Chain :=
  ⟨⟨18499572100882, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18499572100882 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 1960465 (mod 8388608): B = 18501270794002 (mod 79164837199872), clock 43, endpoint 2444643785 + 10460353203 z. -/
def route1004 : Chain :=
  ⟨⟨18501270794002, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18501270794002 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 1960632 (mod 8388608): B = 18502846803730 (mod 79164837199872), clock 43, endpoint 66011004776 + 282429536481 z. -/
def route1005 : Chain :=
  ⟨⟨18502846803730, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18502846803730 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 1960683 (mod 8388608): B = 18503328100114 (mod 79164837199872), clock 43, endpoint 198038165564 + 847288609443 z. -/
def route1006 : Chain :=
  ⟨⟨18503328100114, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18503328100114 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 1961057 (mod 8388608): B = 18506857606930 (mod 79164837199872), clock 43, endpoint 2445381992 + 10460353203 z. -/
def route1007 : Chain :=
  ⟨⟨18506857606930, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18506857606930 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 1961112 (mod 8388608): B = 18507376652050 (mod 79164837199872), clock 43, endpoint 198081496568 + 847288609443 z. -/
def route1008 : Chain :=
  ⟨⟨18507376652050, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18507376652050 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 1961745 (mod 8388608): B = 18513350389522 (mod 79164837199872), clock 43, endpoint 66048477509 + 282429536481 z. -/
def route1009 : Chain :=
  ⟨⟨18513350389522, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18513350389522 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 1961942 (mod 8388608): B = 18515209514770 (mod 79164837199872), clock 43, endpoint 66055110149 + 282429536481 z. -/
def route1010 : Chain :=
  ⟨⟨18515209514770, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18515209514770 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 1962530 (mod 8388608): B = 18520758578962 (mod 79164837199872), clock 43, endpoint 22024969022 + 94143178827 z. -/
def route1011 : Chain :=
  ⟨⟨18520758578962, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18520758578962 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 1962718 (mod 8388608): B = 18522532769554 (mod 79164837199872), clock 43, endpoint 198243710072 + 847288609443 z. -/
def route1012 : Chain :=
  ⟨⟨18522532769554, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18522532769554 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 1962804 (mod 8388608): B = 18523344367378 (mod 79164837199872), clock 43, endpoint 594757189421 + 2541865828329 z. -/
def route1013 : Chain :=
  ⟨⟨18523344367378, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18523344367378 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 1962825 (mod 8388608): B = 18523542548242 (mod 79164837199872), clock 43, endpoint 66084839192 + 282429536481 z. -/
def route1014 : Chain :=
  ⟨⟨18523542548242, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18523542548242 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 1963224 (mod 8388608): B = 18527307984658 (mod 79164837199872), clock 43, endpoint 198294818438 + 847288609443 z. -/
def route1015 : Chain :=
  ⟨⟨18527307984658, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18527307984658 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 1963475 (mod 8388608): B = 18529676717842 (mod 79164837199872), clock 43, endpoint 198320170610 + 847288609443 z. -/
def route1016 : Chain :=
  ⟨⟨18529676717842, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18529676717842 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 1963476 (mod 8388608): B = 18529686155026 (mod 79164837199872), clock 43, endpoint 198320271614 + 847288609443 z. -/
def route1017 : Chain :=
  ⟨⟨18529686155026, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18529686155026 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 1963627 (mod 8388608): B = 18531111169810 (mod 79164837199872), clock 43, endpoint 66111841109 + 282429536481 z. -/
def route1018 : Chain :=
  ⟨⟨18531111169810, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18531111169810 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 1964340 (mod 8388608): B = 18537839882002 (mod 79164837199872), clock 43, endpoint 22045282184 + 94143178827 z. -/
def route1019 : Chain :=
  ⟨⟨18537839882002, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18537839882002 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 1964496 (mod 8388608): B = 18539312082706 (mod 79164837199872), clock 43, endpoint 66141098795 + 282429536481 z. -/
def route1020 : Chain :=
  ⟨⟨18539312082706, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18539312082706 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 1964617 (mod 8388608): B = 18540453981970 (mod 79164837199872), clock 43, endpoint 198435517949 + 847288609443 z. -/
def route1021 : Chain :=
  ⟨⟨18540453981970, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18540453981970 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 1964647 (mod 8388608): B = 18540737097490 (mod 79164837199872), clock 43, endpoint 2449858619 + 10460353203 z. -/
def route1022 : Chain :=
  ⟨⟨18540737097490, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18540737097490 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 1964760 (mod 8388608): B = 18541803499282 (mod 79164837199872), clock 43, endpoint 22049995736 + 94143178827 z. -/
def route1023 : Chain :=
  ⟨⟨18541803499282, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18541803499282 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 1964925 (mod 8388608): B = 18543360634642 (mod 79164837199872), clock 43, endpoint 7350615830 + 31381059609 z. -/
def route1024 : Chain :=
  ⟨⟨18543360634642, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18543360634642 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 1965247 (mod 8388608): B = 18546399407890 (mod 79164837199872), clock 43, endpoint 22055461211 + 94143178827 z. -/
def route1025 : Chain :=
  ⟨⟨18546399407890, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18546399407890 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 1965315 (mod 8388608): B = 18547041136402 (mod 79164837199872), clock 43, endpoint 22056224357 + 94143178827 z. -/
def route1026 : Chain :=
  ⟨⟨18547041136402, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18547041136402 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 1965696 (mod 8388608): B = 18550636703506 (mod 79164837199872), clock 43, endpoint 198544501991 + 847288609443 z. -/
def route1027 : Chain :=
  ⟨⟨18550636703506, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18550636703506 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 1965735 (mod 8388608): B = 18551004753682 (mod 79164837199872), clock 43, endpoint 2451215324 + 10460353203 z. -/
def route1028 : Chain :=
  ⟨⟨18551004753682, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18551004753682 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 1966793 (mod 8388608): B = 18560989294354 (mod 79164837199872), clock 43, endpoint 66218434706 + 282429536481 z. -/
def route1029 : Chain :=
  ⟨⟨18560989294354, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18560989294354 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 1966966 (mod 8388608): B = 18562621927186 (mod 79164837199872), clock 43, endpoint 596018333774 + 2541865828329 z. -/
def route1030 : Chain :=
  ⟨⟨18562621927186, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18562621927186 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 1967088 (mod 8388608): B = 18563773263634 (mod 79164837199872), clock 43, endpoint 198685100495 + 847288609443 z. -/
def route1031 : Chain :=
  ⟨⟨18563773263634, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18563773263634 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 1967134 (mod 8388608): B = 18564207374098 (mod 79164837199872), clock 43, endpoint 198689746709 + 847288609443 z. -/
def route1032 : Chain :=
  ⟨⟨18564207374098, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18564207374098 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 1967503 (mod 8388608): B = 18567689694994 (mod 79164837199872), clock 43, endpoint 7360259906 + 31381059609 z. -/
def route1033 : Chain :=
  ⟨⟨18567689694994, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18567689694994 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 1967854 (mod 8388608): B = 18571002146578 (mod 79164837199872), clock 43, endpoint 198762470075 + 847288609443 z. -/
def route1034 : Chain :=
  ⟨⟨18571002146578, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18571002146578 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 1967918 (mod 8388608): B = 18571606126354 (mod 79164837199872), clock 43, endpoint 66256311458 + 282429536481 z. -/
def route1035 : Chain :=
  ⟨⟨18571606126354, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18571606126354 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 1968290 (mod 8388608): B = 18575116758802 (mod 79164837199872), clock 43, endpoint 66268836038 + 282429536481 z. -/
def route1036 : Chain :=
  ⟨⟨18575116758802, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18575116758802 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 1968318 (mod 8388608): B = 18575380999954 (mod 79164837199872), clock 43, endpoint 198809336243 + 847288609443 z. -/
def route1037 : Chain :=
  ⟨⟨18575380999954, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18575380999954 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 1968446 (mod 8388608): B = 18576588959506 (mod 79164837199872), clock 43, endpoint 198822264842 + 847288609443 z. -/
def route1038 : Chain :=
  ⟨⟨18576588959506, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18576588959506 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 1968596 (mod 8388608): B = 18578004537106 (mod 79164837199872), clock 43, endpoint 198837415541 + 847288609443 z. -/
def route1039 : Chain :=
  ⟨⟨18578004537106, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18578004537106 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 1968884 (mod 8388608): B = 18580722446098 (mod 79164837199872), clock 43, endpoint 596599514660 + 2541865828329 z. -/
def route1040 : Chain :=
  ⟨⟨18580722446098, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18580722446098 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 1968966 (mod 8388608): B = 18581496295186 (mod 79164837199872), clock 43, endpoint 66291595757 + 282429536481 z. -/
def route1041 : Chain :=
  ⟨⟨18581496295186, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18581496295186 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 1969107 (mod 8388608): B = 18582826938130 (mod 79164837199872), clock 43, endpoint 198889028930 + 847288609443 z. -/
def route1042 : Chain :=
  ⟨⟨18582826938130, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18582826938130 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 1969181 (mod 8388608): B = 18583525289746 (mod 79164837199872), clock 43, endpoint 22099611476 + 94143178827 z. -/
def route1043 : Chain :=
  ⟨⟨18583525289746, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18583525289746 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 1969339 (mod 8388608): B = 18585016364818 (mod 79164837199872), clock 43, endpoint 198912462014 + 847288609443 z. -/
def route1044 : Chain :=
  ⟨⟨18585016364818, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18585016364818 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 1969442 (mod 8388608): B = 18585988394770 (mod 79164837199872), clock 43, endpoint 66307621835 + 282429536481 z. -/
def route1045 : Chain :=
  ⟨⟨18585988394770, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18585988394770 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 1969595 (mod 8388608): B = 18587432283922 (mod 79164837199872), clock 43, endpoint 198938319212 + 847288609443 z. -/
def route1046 : Chain :=
  ⟨⟨18587432283922, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18587432283922 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 1969771 (mod 8388608): B = 18589093228306 (mod 79164837199872), clock 43, endpoint 22106232893 + 94143178827 z. -/
def route1047 : Chain :=
  ⟨⟨18589093228306, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18589093228306 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 1969865 (mod 8388608): B = 18589980323602 (mod 79164837199872), clock 43, endpoint 7369095944 + 31381059609 z. -/
def route1048 : Chain :=
  ⟨⟨18589980323602, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18589980323602 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 1970120 (mod 8388608): B = 18592386805522 (mod 79164837199872), clock 43, endpoint 22110149630 + 94143178827 z. -/
def route1049 : Chain :=
  ⟨⟨18592386805522, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18592386805522 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 1970236 (mod 8388608): B = 18593481518866 (mod 79164837199872), clock 43, endpoint 199003063205 + 847288609443 z. -/
def route1050 : Chain :=
  ⟨⟨18593481518866, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18593481518866 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 1970365 (mod 8388608): B = 18594698915602 (mod 79164837199872), clock 43, endpoint 22112899202 + 94143178827 z. -/
def route1051 : Chain :=
  ⟨⟨18594698915602, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18594698915602 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 1970465 (mod 8388608): B = 18595642634002 (mod 79164837199872), clock 43, endpoint 199026193277 + 847288609443 z. -/
def route1052 : Chain :=
  ⟨⟨18595642634002, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18595642634002 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 1970704 (mod 8388608): B = 18597898120978 (mod 79164837199872), clock 43, endpoint 199050333392 + 847288609443 z. -/
def route1053 : Chain :=
  ⟨⟨18597898120978, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18597898120978 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 1970944 (mod 8388608): B = 18600163045138 (mod 79164837199872), clock 43, endpoint 199074574514 + 847288609443 z. -/
def route1054 : Chain :=
  ⟨⟨18600163045138, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18600163045138 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 1971056 (mod 8388608): B = 18601220009746 (mod 79164837199872), clock 43, endpoint 1791772983335 + 7625597484987 z. -/
def route1055 : Chain :=
  ⟨⟨18601220009746, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18601220009746 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 1971184 (mod 8388608): B = 18602427969298 (mod 79164837199872), clock 43, endpoint 199098815636 + 847288609443 z. -/
def route1056 : Chain :=
  ⟨⟨18602427969298, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18602427969298 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 1971212 (mod 8388608): B = 18602692210450 (mod 79164837199872), clock 43, endpoint 199101643766 + 847288609443 z. -/
def route1057 : Chain :=
  ⟨⟨18602692210450, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18602692210450 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 1971431 (mod 8388608): B = 18604758953746 (mod 79164837199872), clock 43, endpoint 7374954215 + 31381059609 z. -/
def route1058 : Chain :=
  ⟨⟨18604758953746, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18604758953746 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 1971437 (mod 8388608): B = 18604815576850 (mod 79164837199872), clock 43, endpoint 7374976661 + 31381059609 z. -/
def route1059 : Chain :=
  ⟨⟨18604815576850, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18604815576850 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 1971442 (mod 8388608): B = 18604862762770 (mod 79164837199872), clock 43, endpoint 22124986094 + 94143178827 z. -/
def route1060 : Chain :=
  ⟨⟨18604862762770, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18604862762770 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 1971546 (mod 8388608): B = 18605844229906 (mod 79164837199872), clock 43, endpoint 22126153259 + 94143178827 z. -/
def route1061 : Chain :=
  ⟨⟨18605844229906, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18605844229906 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 1971747 (mod 8388608): B = 18607741103890 (mod 79164837199872), clock 43, endpoint 66385227089 + 282429536481 z. -/
def route1062 : Chain :=
  ⟨⟨18607741103890, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18607741103890 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 1972023 (mod 8388608): B = 18610345766674 (mod 79164837199872), clock 43, endpoint 7377168836 + 31381059609 z. -/
def route1063 : Chain :=
  ⟨⟨18610345766674, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18610345766674 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 1972125 (mod 8388608): B = 18611308359442 (mod 79164837199872), clock 43, endpoint 66397953683 + 282429536481 z. -/
def route1064 : Chain :=
  ⟨⟨18611308359442, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18611308359442 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 1972649 (mod 8388608): B = 18616253443858 (mod 79164837199872), clock 43, endpoint 2459836883 + 10460353203 z. -/
def route1065 : Chain :=
  ⟨⟨18616253443858, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18616253443858 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 1972735 (mod 8388608): B = 18617065041682 (mod 79164837199872), clock 43, endpoint 199255473884 + 847288609443 z. -/
def route1066 : Chain :=
  ⟨⟨18617065041682, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18617065041682 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 1973008 (mod 8388608): B = 18619641392914 (mod 79164837199872), clock 43, endpoint 22142560907 + 94143178827 z. -/
def route1067 : Chain :=
  ⟨⟨18619641392914, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18619641392914 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 1973175 (mod 8388608): B = 18621217402642 (mod 79164837199872), clock 43, endpoint 66433305314 + 282429536481 z. -/
def route1068 : Chain :=
  ⟨⟨18621217402642, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18621217402642 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 1974102 (mod 8388608): B = 18629965672210 (mod 79164837199872), clock 43, endpoint 5383625776337 + 22876792454961 z. -/
def route1069 : Chain :=
  ⟨⟨18629965672210, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18629965672210 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 1974486 (mod 8388608): B = 18633589550866 (mod 79164837199872), clock 43, endpoint 66477444356 + 282429536481 z. -/
def route1070 : Chain :=
  ⟨⟨18633589550866, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18633589550866 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 1974608 (mod 8388608): B = 18634740887314 (mod 79164837199872), clock 43, endpoint 199444655639 + 847288609443 z. -/
def route1071 : Chain :=
  ⟨⟨18634740887314, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18634740887314 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 1975043 (mod 8388608): B = 18638846062354 (mod 79164837199872), clock 43, endpoint 66496197557 + 282429536481 z. -/
def route1072 : Chain :=
  ⟨⟨18638846062354, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18638846062354 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 1975337 (mod 8388608): B = 18641620594450 (mod 79164837199872), clock 43, endpoint 66506096015 + 282429536481 z. -/
def route1073 : Chain :=
  ⟨⟨18641620594450, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18641620594450 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 1975564 (mod 8388608): B = 18643762835218 (mod 79164837199872), clock 43, endpoint 598623648311 + 2541865828329 z. -/
def route1074 : Chain :=
  ⟨⟨18643762835218, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18643762835218 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 1976052 (mod 8388608): B = 18648368181010 (mod 79164837199872), clock 43, endpoint 66530168795 + 282429536481 z. -/
def route1075 : Chain :=
  ⟨⟨18648368181010, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18648368181010 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 1976231 (mod 8388608): B = 18650057436946 (mod 79164837199872), clock 43, endpoint 66536195411 + 282429536481 z. -/
def route1076 : Chain :=
  ⟨⟨18650057436946, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18650057436946 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 1976482 (mod 8388608): B = 18652426170130 (mod 79164837199872), clock 43, endpoint 66544646132 + 282429536481 z. -/
def route1077 : Chain :=
  ⟨⟨18652426170130, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18652426170130 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 1976665 (mod 8388608): B = 18654153174802 (mod 79164837199872), clock 43, endpoint 22183602473 + 94143178827 z. -/
def route1078 : Chain :=
  ⟨⟨18654153174802, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18654153174802 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 1976784 (mod 8388608): B = 18655276199698 (mod 79164837199872), clock 43, endpoint 66554813936 + 282429536481 z. -/
def route1079 : Chain :=
  ⟨⟨18655276199698, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18655276199698 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 1977257 (mod 8388608): B = 18659739987730 (mod 79164837199872), clock 43, endpoint 22190246336 + 94143178827 z. -/
def route1080 : Chain :=
  ⟨⟨18659739987730, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18659739987730 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 1977271 (mod 8388608): B = 18659872108306 (mod 79164837199872), clock 43, endpoint 66571210361 + 282429536481 z. -/
def route1081 : Chain :=
  ⟨⟨18659872108306, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18659872108306 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 1977319 (mod 8388608): B = 18660325093138 (mod 79164837199872), clock 43, endpoint 7396980716 + 31381059609 z. -/
def route1082 : Chain :=
  ⟨⟨18660325093138, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18660325093138 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 1977883 (mod 8388608): B = 18665647664914 (mod 79164837199872), clock 43, endpoint 22197271772 + 94143178827 z. -/
def route1083 : Chain :=
  ⟨⟨18665647664914, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18665647664914 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 1978492 (mod 8388608): B = 18671394909970 (mod 79164837199872), clock 43, endpoint 599510873360 + 2541865828329 z. -/
def route1084 : Chain :=
  ⟨⟨18671394909970, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18671394909970 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 1978628 (mod 8388608): B = 18672678366994 (mod 79164837199872), clock 43, endpoint 599552083271 + 2541865828329 z. -/
def route1085 : Chain :=
  ⟨⟨18672678366994, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18672678366994 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 1978858 (mod 8388608): B = 18674848919314 (mod 79164837199872), clock 43, endpoint 22208213945 + 94143178827 z. -/
def route1086 : Chain :=
  ⟨⟨18674848919314, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18674848919314 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 1979067 (mod 8388608): B = 18676821290770 (mod 79164837199872), clock 43, endpoint 22210559498 + 94143178827 z. -/
def route1087 : Chain :=
  ⟨⟨18676821290770, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18676821290770 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 1979105 (mod 8388608): B = 18677179903762 (mod 79164837199872), clock 43, endpoint 22210985963 + 94143178827 z. -/
def route1088 : Chain :=
  ⟨⟨18677179903762, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18677179903762 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 1979406 (mod 8388608): B = 18680020496146 (mod 79164837199872), clock 43, endpoint 66643092020 + 282429536481 z. -/
def route1089 : Chain :=
  ⟨⟨18680020496146, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18680020496146 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 1979499 (mod 8388608): B = 18680898154258 (mod 79164837199872), clock 43, endpoint 66646223165 + 282429536481 z. -/
def route1090 : Chain :=
  ⟨⟨18680898154258, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18680898154258 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 1979532 (mod 8388608): B = 18681209581330 (mod 79164837199872), clock 43, endpoint 199942002647 + 847288609443 z. -/
def route1091 : Chain :=
  ⟨⟨18681209581330, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18681209581330 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 1979537 (mod 8388608): B = 18681256767250 (mod 79164837199872), clock 43, endpoint 66647502557 + 282429536481 z. -/
def route1092 : Chain :=
  ⟨⟨18681256767250, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18681256767250 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 1979615 (mod 8388608): B = 18681992867602 (mod 79164837199872), clock 43, endpoint 66650128679 + 282429536481 z. -/
def route1093 : Chain :=
  ⟨⟨18681992867602, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18681992867602 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 1980273 (mod 8388608): B = 18688202534674 (mod 79164837199872), clock 43, endpoint 7408031375 + 31381059609 z. -/
def route1094 : Chain :=
  ⟨⟨18688202534674, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18688202534674 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 1981198 (mod 8388608): B = 18696931929874 (mod 79164837199872), clock 43, endpoint 200110276433 + 847288609443 z. -/
def route1095 : Chain :=
  ⟨⟨18696931929874, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18696931929874 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 1981425 (mod 8388608): B = 18699074170642 (mod 79164837199872), clock 43, endpoint 7412340908 + 31381059609 z. -/
def route1096 : Chain :=
  ⟨⟨18699074170642, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18699074170642 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 1982295 (mod 8388608): B = 18707284520722 (mod 79164837199872), clock 43, endpoint 66740359520 + 282429536481 z. -/
def route1097 : Chain :=
  ⟨⟨18707284520722, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18707284520722 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 1982376 (mod 8388608): B = 18708048932626 (mod 79164837199872), clock 43, endpoint 66743086646 + 282429536481 z. -/
def route1098 : Chain :=
  ⟨⟨18708048932626, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18708048932626 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 1982596 (mod 8388608): B = 18710125113106 (mod 79164837199872), clock 43, endpoint 600754442897 + 2541865828329 z. -/
def route1099 : Chain :=
  ⟨⟨18710125113106, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18710125113106 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 1982617 (mod 8388608): B = 18710323293970 (mod 79164837199872), clock 43, endpoint 22250400230 + 94143178827 z. -/
def route1100 : Chain :=
  ⟨⟨18710323293970, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18710323293970 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 1982705 (mod 8388608): B = 18711153766162 (mod 79164837199872), clock 43, endpoint 66754163495 + 282429536481 z. -/
def route1101 : Chain :=
  ⟨⟨18711153766162, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18711153766162 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 1982772 (mod 8388608): B = 18711786057490 (mod 79164837199872), clock 43, endpoint 66756419264 + 282429536481 z. -/
def route1102 : Chain :=
  ⟨⟨18711786057490, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18711786057490 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 1982962 (mod 8388608): B = 18713579122450 (mod 79164837199872), clock 43, endpoint 200288448677 + 847288609443 z. -/
def route1103 : Chain :=
  ⟨⟨18713579122450, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18713579122450 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 1983030 (mod 8388608): B = 18714220850962 (mod 79164837199872), clock 43, endpoint 66765105665 + 282429536481 z. -/
def route1104 : Chain :=
  ⟨⟨18714220850962, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18714220850962 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 1983034 (mod 8388608): B = 18714258599698 (mod 79164837199872), clock 43, endpoint 22255080113 + 94143178827 z. -/
def route1105 : Chain :=
  ⟨⟨18714258599698, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18714258599698 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 1983124 (mod 8388608): B = 18715107946258 (mod 79164837199872), clock 43, endpoint 200304811433 + 847288609443 z. -/
def route1106 : Chain :=
  ⟨⟨18715107946258, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18715107946258 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 1983380 (mod 8388608): B = 18717523865362 (mod 79164837199872), clock 43, endpoint 200330668631 + 847288609443 z. -/
def route1107 : Chain :=
  ⟨⟨18717523865362, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18717523865362 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 1984385 (mod 8388608): B = 18727008235282 (mod 79164837199872), clock 43, endpoint 7423414013 + 31381059609 z. -/
def route1108 : Chain :=
  ⟨⟨18727008235282, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18727008235282 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 1984488 (mod 8388608): B = 18727980265234 (mod 79164837199872), clock 43, endpoint 66814193936 + 282429536481 z. -/
def route1109 : Chain :=
  ⟨⟨18727980265234, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18727980265234 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 1984938 (mod 8388608): B = 18732226998034 (mod 79164837199872), clock 43, endpoint 2475160913 + 10460353203 z. -/
def route1110 : Chain :=
  ⟨⟨18732226998034, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18732226998034 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 1985140 (mod 8388608): B = 18734133309202 (mod 79164837199872), clock 43, endpoint 66836145620 + 282429536481 z. -/
def route1111 : Chain :=
  ⟨⟨18734133309202, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18734133309202 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 1985764 (mod 8388608): B = 18740022112018 (mod 79164837199872), clock 43, endpoint 601714391312 + 2541865828329 z. -/
def route1112 : Chain :=
  ⟨⟨18740022112018, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18740022112018 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 1985939 (mod 8388608): B = 18741673619218 (mod 79164837199872), clock 43, endpoint 66863046530 + 282429536481 z. -/
def route1113 : Chain :=
  ⟨⟨18741673619218, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18741673619218 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 1985972 (mod 8388608): B = 18741985046290 (mod 79164837199872), clock 43, endpoint 200592472742 + 847288609443 z. -/
def route1114 : Chain :=
  ⟨⟨18741985046290, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18741985046290 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 1987167 (mod 8388608): B = 18753262481170 (mod 79164837199872), clock 43, endpoint 7433821235 + 31381059609 z. -/
def route1115 : Chain :=
  ⟨⟨18753262481170, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18753262481170 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 1987314 (mod 8388608): B = 18754649747218 (mod 79164837199872), clock 43, endpoint 200728021016 + 847288609443 z. -/
def route1116 : Chain :=
  ⟨⟨18754649747218, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18754649747218 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 1987785 (mod 8388608): B = 18759094660882 (mod 79164837199872), clock 43, endpoint 66925198073 + 282429536481 z. -/
def route1117 : Chain :=
  ⟨⟨18759094660882, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18759094660882 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 1988004 (mod 8388608): B = 18761161404178 (mod 79164837199872), clock 43, endpoint 66932571413 + 282429536481 z. -/
def route1118 : Chain :=
  ⟨⟨18761161404178, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18761161404178 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 1988347 (mod 8388608): B = 18764398358290 (mod 79164837199872), clock 43, endpoint 200832358841 + 847288609443 z. -/
def route1119 : Chain :=
  ⟨⟨18764398358290, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18764398358290 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 1988468 (mod 8388608): B = 18765540257554 (mod 79164837199872), clock 43, endpoint 66948193469 + 282429536481 z. -/
def route1120 : Chain :=
  ⟨⟨18765540257554, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18765540257554 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 1988604 (mod 8388608): B = 18766823714578 (mod 79164837199872), clock 43, endpoint 22317590783 + 94143178827 z. -/
def route1121 : Chain :=
  ⟨⟨18766823714578, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18766823714578 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 1988708 (mod 8388608): B = 18767805181714 (mod 79164837199872), clock 43, endpoint 22318757948 + 94143178827 z. -/
def route1122 : Chain :=
  ⟨⟨18767805181714, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18767805181714 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 1988767 (mod 8388608): B = 18768361975570 (mod 79164837199872), clock 43, endpoint 2479935566 + 10460353203 z. -/
def route1123 : Chain :=
  ⟨⟨18768361975570, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18768361975570 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 1988959 (mod 8388608): B = 18770173914898 (mod 79164837199872), clock 43, endpoint 22321574858 + 94143178827 z. -/
def route1124 : Chain :=
  ⟨⟨18770173914898, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18770173914898 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 1989251 (mod 8388608): B = 18772929572626 (mod 79164837199872), clock 43, endpoint 200923667066 + 847288609443 z. -/
def route1125 : Chain :=
  ⟨⟨18772929572626, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18772929572626 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 1989359 (mod 8388608): B = 18773948788498 (mod 79164837199872), clock 43, endpoint 2480673773 + 10460353203 z. -/
def route1126 : Chain :=
  ⟨⟨18773948788498, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18773948788498 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 1989822 (mod 8388608): B = 18778318204690 (mod 79164837199872), clock 43, endpoint 22331260082 + 94143178827 z. -/
def route1127 : Chain :=
  ⟨⟨18778318204690, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18778318204690 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 1989917 (mod 8388608): B = 18779214737170 (mod 79164837199872), clock 43, endpoint 7444108748 + 31381059609 z. -/
def route1128 : Chain :=
  ⟨⟨18779214737170, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18779214737170 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 1990379 (mod 8388608): B = 18783574716178 (mod 79164837199872), clock 43, endpoint 22337511149 + 94143178827 z. -/
def route1129 : Chain :=
  ⟨⟨18783574716178, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18783574716178 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 1990786 (mod 8388608): B = 18787415650066 (mod 79164837199872), clock 43, endpoint 7447359602 + 31381059609 z. -/
def route1130 : Chain :=
  ⟨⟨18787415650066, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18787415650066 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 1991091 (mod 8388608): B = 18790293991186 (mod 79164837199872), clock 43, endpoint 67036505222 + 282429536481 z. -/
def route1131 : Chain :=
  ⟨⟨18790293991186, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18790293991186 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 1991444 (mod 8388608): B = 18793625317138 (mod 79164837199872), clock 43, endpoint 201145170314 + 847288609443 z. -/
def route1132 : Chain :=
  ⟨⟨18793625317138, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18793625317138 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 1991657 (mod 8388608): B = 18795635437330 (mod 79164837199872), clock 43, endpoint 275948813 + 1162261467 z. -/
def route1133 : Chain :=
  ⟨⟨18795635437330, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18795635437330 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 1991760 (mod 8388608): B = 18796607467282 (mod 79164837199872), clock 43, endpoint 7451003252 + 31381059609 z. -/
def route1134 : Chain :=
  ⟨⟨18796607467282, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18796607467282 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 1991822 (mod 8388608): B = 18797192572690 (mod 79164837199872), clock 43, endpoint 67061116694 + 282429536481 z. -/
def route1135 : Chain :=
  ⟨⟨18797192572690, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18797192572690 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 1991856 (mod 8388608): B = 18797513436946 (mod 79164837199872), clock 43, endpoint 603560352719 + 2541865828329 z. -/
def route1136 : Chain :=
  ⟨⟨18797513436946, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18797513436946 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 1991970 (mod 8388608): B = 18798589275922 (mod 79164837199872), clock 43, endpoint 7451788844 + 31381059609 z. -/
def route1137 : Chain :=
  ⟨⟨18798589275922, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18798589275922 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 1992247 (mod 8388608): B = 18801203375890 (mod 79164837199872), clock 43, endpoint 7452825077 + 31381059609 z. -/
def route1138 : Chain :=
  ⟨⟨18801203375890, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18801203375890 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 1992292 (mod 8388608): B = 18801628049170 (mod 79164837199872), clock 43, endpoint 201230822279 + 847288609443 z. -/
def route1139 : Chain :=
  ⟨⟨18801628049170, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18801628049170 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 1992381 (mod 8388608): B = 18802467958546 (mod 79164837199872), clock 43, endpoint 67079937233 + 282429536481 z. -/
def route1140 : Chain :=
  ⟨⟨18802467958546, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18802467958546 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 1992503 (mod 8388608): B = 18803619294994 (mod 79164837199872), clock 43, endpoint 22361348252 + 94143178827 z. -/
def route1141 : Chain :=
  ⟨⟨18803619294994, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18803619294994 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 1992535 (mod 8388608): B = 18803921284882 (mod 79164837199872), clock 43, endpoint 201255366413 + 847288609443 z. -/
def route1142 : Chain :=
  ⟨⟨18803921284882, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18803921284882 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 1992670 (mod 8388608): B = 18805195304722 (mod 79164837199872), clock 43, endpoint 201269002043 + 847288609443 z. -/
def route1143 : Chain :=
  ⟨⟨18805195304722, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18805195304722 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 1993323 (mod 8388608): B = 18811357785874 (mod 79164837199872), clock 43, endpoint 67111652702 + 282429536481 z. -/
def route1144 : Chain :=
  ⟨⟨18811357785874, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18811357785874 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 1993885 (mod 8388608): B = 18816661483282 (mod 79164837199872), clock 43, endpoint 2486317565 + 10460353203 z. -/
def route1145 : Chain :=
  ⟨⟨18816661483282, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18816661483282 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 1994044 (mod 8388608): B = 18818161995538 (mod 79164837199872), clock 43, endpoint 604223347391 + 2541865828329 z. -/
def route1146 : Chain :=
  ⟨⟨18818161995538, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18818161995538 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 1994128 (mod 8388608): B = 18818954718994 (mod 79164837199872), clock 43, endpoint 7459861736 + 31381059609 z. -/
def route1147 : Chain :=
  ⟨⟨18818954718994, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18818954718994 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 1994131 (mod 8388608): B = 18818983030546 (mod 79164837199872), clock 43, endpoint 67138856624 + 282429536481 z. -/
def route1148 : Chain :=
  ⟨⟨18818983030546, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18818983030546 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 1994206 (mod 8388608): B = 18819690819346 (mod 79164837199872), clock 43, endpoint 201424145222 + 847288609443 z. -/
def route1149 : Chain :=
  ⟨⟨18819690819346, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18819690819346 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 1994626 (mod 8388608): B = 18823654436626 (mod 79164837199872), clock 43, endpoint 22385174132 + 94143178827 z. -/
def route1150 : Chain :=
  ⟨⟨18823654436626, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18823654436626 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 1994673 (mod 8388608): B = 18824097984274 (mod 79164837199872), clock 43, endpoint 22385701601 + 94143178827 z. -/
def route1151 : Chain :=
  ⟨⟨18824097984274, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18824097984274 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 1994696 (mod 8388608): B = 18824315039506 (mod 79164837199872), clock 43, endpoint 22385959724 + 94143178827 z. -/
def route1152 : Chain :=
  ⟨⟨18824315039506, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18824315039506 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 1994717 (mod 8388608): B = 18824513220370 (mod 79164837199872), clock 43, endpoint 201475758611 + 847288609443 z. -/
def route1153 : Chain :=
  ⟨⟨18824513220370, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18824513220370 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 1994898 (mod 8388608): B = 18826221350674 (mod 79164837199872), clock 43, endpoint 7462742240 + 31381059609 z. -/
def route1154 : Chain :=
  ⟨⟨18826221350674, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18826221350674 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 1995042 (mod 8388608): B = 18827580305170 (mod 79164837199872), clock 43, endpoint 1813577266172 + 7625597484987 z. -/
def route1155 : Chain :=
  ⟨⟨18827580305170, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18827580305170 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 1995152 (mod 8388608): B = 18828618395410 (mod 79164837199872), clock 43, endpoint 67173231881 + 282429536481 z. -/
def route1156 : Chain :=
  ⟨⟨18828618395410, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18828618395410 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 1995218 (mod 8388608): B = 18829241249554 (mod 79164837199872), clock 43, endpoint 22391817995 + 94143178827 z. -/
def route1157 : Chain :=
  ⟨⟨18829241249554, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18829241249554 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 1995242 (mod 8388608): B = 18829467741970 (mod 79164837199872), clock 43, endpoint 7464029114 + 31381059609 z. -/
def route1158 : Chain :=
  ⟨⟨18829467741970, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18829467741970 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 1995758 (mod 8388608): B = 18834337328914 (mod 79164837199872), clock 43, endpoint 67193634827 + 282429536481 z. -/
def route1159 : Chain :=
  ⟨⟨18834337328914, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18834337328914 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 1995984 (mod 8388608): B = 18836470132498 (mod 79164837199872), clock 43, endpoint 22400414615 + 94143178827 z. -/
def route1160 : Chain :=
  ⟨⟨18836470132498, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18836470132498 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 1996035 (mod 8388608): B = 18836951428882 (mod 79164837199872), clock 43, endpoint 67202960924 + 282429536481 z. -/
def route1161 : Chain :=
  ⟨⟨18836951428882, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18836951428882 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 1996105 (mod 8388608): B = 18837612031762 (mod 79164837199872), clock 43, endpoint 67205317700 + 282429536481 z. -/
def route1162 : Chain :=
  ⟨⟨18837612031762, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18837612031762 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 1996299 (mod 8388608): B = 18839442845458 (mod 79164837199872), clock 43, endpoint 22403949779 + 94143178827 z. -/
def route1163 : Chain :=
  ⟨⟨18839442845458, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18839442845458 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 1996441 (mod 8388608): B = 18840782925586 (mod 79164837199872), clock 43, endpoint 67216630223 + 282429536481 z. -/
def route1164 : Chain :=
  ⟨⟨18840782925586, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18840782925586 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 1996786 (mod 8388608): B = 18844038754066 (mod 79164837199872), clock 43, endpoint 22409415254 + 94143178827 z. -/
def route1165 : Chain :=
  ⟨⟨18844038754066, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18844038754066 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 1997010 (mod 8388608): B = 18846152683282 (mod 79164837199872), clock 43, endpoint 201707362325 + 847288609443 z. -/
def route1166 : Chain :=
  ⟨⟨18846152683282, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18846152683282 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 1997182 (mod 8388608): B = 18847775878930 (mod 79164837199872), clock 43, endpoint 605174205386 + 2541865828329 z. -/
def route1167 : Chain :=
  ⟨⟨18847775878930, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18847775878930 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 1997473 (mod 8388608): B = 18850522099474 (mod 79164837199872), clock 43, endpoint 67251375830 + 282429536481 z. -/
def route1168 : Chain :=
  ⟨⟨18850522099474, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18850522099474 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 1997483 (mod 8388608): B = 18850616471314 (mod 79164837199872), clock 43, endpoint 22417237505 + 94143178827 z. -/
def route1169 : Chain :=
  ⟨⟨18850616471314, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18850616471314 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 1997566 (mod 8388608): B = 18851399757586 (mod 79164837199872), clock 43, endpoint 67254506975 + 282429536481 z. -/
def route1170 : Chain :=
  ⟨⟨18851399757586, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18851399757586 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 1997725 (mod 8388608): B = 18852900269842 (mod 79164837199872), clock 43, endpoint 201779580674 + 847288609443 z. -/
def route1171 : Chain :=
  ⟨⟨18852900269842, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18852900269842 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 1997785 (mod 8388608): B = 18853466500882 (mod 79164837199872), clock 43, endpoint 7473542258 + 31381059609 z. -/
def route1172 : Chain :=
  ⟨⟨18853466500882, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18853466500882 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 1997830 (mod 8388608): B = 18853891174162 (mod 79164837199872), clock 43, endpoint 22421131796 + 94143178827 z. -/
def route1173 : Chain :=
  ⟨⟨18853891174162, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18853891174162 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 1997897 (mod 8388608): B = 18854523465490 (mod 79164837199872), clock 43, endpoint 201796953473 + 847288609443 z. -/
def route1174 : Chain :=
  ⟨⟨18854523465490, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18854523465490 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 1997914 (mod 8388608): B = 18854683897618 (mod 79164837199872), clock 43, endpoint 67266223517 + 282429536481 z. -/
def route1175 : Chain :=
  ⟨⟨18854683897618, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18854683897618 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 1997970 (mod 8388608): B = 18855212379922 (mod 79164837199872), clock 43, endpoint 22422702980 + 94143178827 z. -/
def route1176 : Chain :=
  ⟨⟨18855212379922, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18855212379922 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 1998263 (mod 8388608): B = 18857977474834 (mod 79164837199872), clock 43, endpoint 67277973728 + 282429536481 z. -/
def route1177 : Chain :=
  ⟨⟨18857977474834, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18857977474834 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 1998432 (mod 8388608): B = 18859572358930 (mod 79164837199872), clock 43, endpoint 22427887886 + 94143178827 z. -/
def route1178 : Chain :=
  ⟨⟨18859572358930, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18859572358930 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 1998644 (mod 8388608): B = 18861573041938 (mod 79164837199872), clock 43, endpoint 605617211882 + 2541865828329 z. -/
def route1179 : Chain :=
  ⟨⟨18861573041938, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18861573041938 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 1998704 (mod 8388608): B = 18862139272978 (mod 79164837199872), clock 43, endpoint 201878464241 + 847288609443 z. -/
def route1180 : Chain :=
  ⟨⟨18862139272978, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18862139272978 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 1999446 (mod 8388608): B = 18869141663506 (mod 79164837199872), clock 43, endpoint 67317803237 + 282429536481 z. -/
def route1181 : Chain :=
  ⟨⟨18869141663506, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18869141663506 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 1999536 (mod 8388608): B = 18869991010066 (mod 79164837199872), clock 43, endpoint 22440277793 + 94143178827 z. -/
def route1182 : Chain :=
  ⟨⟨18869991010066, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18869991010066 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 1999604 (mod 8388608): B = 18870632738578 (mod 79164837199872), clock 43, endpoint 22441040939 + 94143178827 z. -/
def route1183 : Chain :=
  ⟨⟨18870632738578, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18870632738578 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 2000073 (mod 8388608): B = 18875058777874 (mod 79164837199872), clock 43, endpoint 67338913214 + 282429536481 z. -/
def route1184 : Chain :=
  ⟨⟨18875058777874, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18875058777874 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 2000560 (mod 8388608): B = 18879654686482 (mod 79164837199872), clock 43, endpoint 67355309639 + 282429536481 z. -/
def route1185 : Chain :=
  ⟨⟨18879654686482, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18879654686482 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 2000823 (mod 8388608): B = 18882136665874 (mod 79164837199872), clock 43, endpoint 22454721461 + 94143178827 z. -/
def route1186 : Chain :=
  ⟨⟨18882136665874, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18882136665874 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 2000855 (mod 8388608): B = 18882438655762 (mod 79164837199872), clock 43, endpoint 202095725294 + 847288609443 z. -/
def route1187 : Chain :=
  ⟨⟨18882438655762, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18882438655762 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 2001047 (mod 8388608): B = 18884250595090 (mod 79164837199872), clock 43, endpoint 67371706064 + 282429536481 z. -/
def route1188 : Chain :=
  ⟨⟨18884250595090, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18884250595090 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 2001134 (mod 8388608): B = 18885071630098 (mod 79164837199872), clock 43, endpoint 202123905599 + 847288609443 z. -/
def route1189 : Chain :=
  ⟨⟨18885071630098, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18885071630098 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 2001161 (mod 8388608): B = 18885326434066 (mod 79164837199872), clock 43, endpoint 2495390528 + 10460353203 z. -/
def route1190 : Chain :=
  ⟨⟨18885326434066, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18885326434066 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 2001262 (mod 8388608): B = 18886279589650 (mod 79164837199872), clock 43, endpoint 202136834195 + 847288609443 z. -/
def route1191 : Chain :=
  ⟨⟨18886279589650, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18886279589650 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 2001821 (mod 8388608): B = 18891554975506 (mod 79164837199872), clock 43, endpoint 7488640586 + 31381059609 z. -/
def route1192 : Chain :=
  ⟨⟨18891554975506, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18891554975506 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 2001863 (mod 8388608): B = 18891951337234 (mod 79164837199872), clock 43, endpoint 67399179335 + 282429536481 z. -/
def route1193 : Chain :=
  ⟨⟨18891951337234, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18891951337234 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 2002081 (mod 8388608): B = 18894008643346 (mod 79164837199872), clock 43, endpoint 202219557023 + 847288609443 z. -/
def route1194 : Chain :=
  ⟨⟨18894008643346, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18894008643346 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 2002459 (mod 8388608): B = 18897575898898 (mod 79164837199872), clock 43, endpoint 22473081866 + 94143178827 z. -/
def route1195 : Chain :=
  ⟨⟨18897575898898, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18897575898898 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 2002518 (mod 8388608): B = 18898132692754 (mod 79164837199872), clock 43, endpoint 202263696065 + 847288609443 z. -/
def route1196 : Chain :=
  ⟨⟨18898132692754, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18898132692754 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 2002753 (mod 8388608): B = 18900350430994 (mod 79164837199872), clock 43, endpoint 67429144055 + 282429536481 z. -/
def route1197 : Chain :=
  ⟨⟨18900350430994, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18900350430994 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 2002858 (mod 8388608): B = 18901341335314 (mod 79164837199872), clock 43, endpoint 67432679219 + 282429536481 z. -/
def route1198 : Chain :=
  ⟨⟨18901341335314, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18901341335314 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 2003182 (mod 8388608): B = 18904398982930 (mod 79164837199872), clock 43, endpoint 67443587723 + 282429536481 z. -/
def route1199 : Chain :=
  ⟨⟨18904398982930, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18904398982930 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 2003263 (mod 8388608): B = 18905163394834 (mod 79164837199872), clock 43, endpoint 67446314849 + 282429536481 z. -/
def route1200 : Chain :=
  ⟨⟨18905163394834, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18905163394834 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 2003310 (mod 8388608): B = 18905606942482 (mod 79164837199872), clock 43, endpoint 67447897256 + 282429536481 z. -/
def route1201 : Chain :=
  ⟨⟨18905606942482, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18905606942482 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 2003562 (mod 8388608): B = 18907985112850 (mod 79164837199872), clock 43, endpoint 7495153517 + 31381059609 z. -/
def route1202 : Chain :=
  ⟨⟨18907985112850, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18907985112850 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 2003643 (mod 8388608): B = 18908749524754 (mod 79164837199872), clock 43, endpoint 22486369592 + 94143178827 z. -/
def route1203 : Chain :=
  ⟨⟨18908749524754, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18908749524754 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 2004199 (mod 8388608): B = 18913996599058 (mod 79164837199872), clock 43, endpoint 202433484926 + 847288609443 z. -/
def route1204 : Chain :=
  ⟨⟨18913996599058, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18913996599058 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 2004435 (mod 8388608): B = 18916223774482 (mod 79164837199872), clock 43, endpoint 67485774008 + 282429536481 z. -/
def route1205 : Chain :=
  ⟨⟨18916223774482, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18916223774482 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 2005758 (mod 8388608): B = 18928709168914 (mod 79164837199872), clock 43, endpoint 67530317069 + 282429536481 z. -/
def route1206 : Chain :=
  ⟨⟨18928709168914, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18928709168914 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 2006106 (mod 8388608): B = 18931993308946 (mod 79164837199872), clock 43, endpoint 67542033611 + 282429536481 z. -/
def route1207 : Chain :=
  ⟨⟨18931993308946, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18931993308946 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 2006427 (mod 8388608): B = 18935022645010 (mod 79164837199872), clock 43, endpoint 22517613704 + 94143178827 z. -/
def route1208 : Chain :=
  ⟨⟨18935022645010, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18935022645010 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 2006467 (mod 8388608): B = 18935400132370 (mod 79164837199872), clock 43, endpoint 202662563519 + 847288609443 z. -/
def route1209 : Chain :=
  ⟨⟨18935400132370, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18935400132370 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 2006686 (mod 8388608): B = 18937466875666 (mod 79164837199872), clock 43, endpoint 67561561181 + 282429536481 z. -/
def route1210 : Chain :=
  ⟨⟨18937466875666, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18937466875666 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 2006788 (mod 8388608): B = 18938429468434 (mod 79164837199872), clock 43, endpoint 202694986019 + 847288609443 z. -/
def route1211 : Chain :=
  ⟨⟨18938429468434, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18938429468434 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 2007325 (mod 8388608): B = 18943497236242 (mod 79164837199872), clock 43, endpoint 67583075177 + 282429536481 z. -/
def route1212 : Chain :=
  ⟨⟨18943497236242, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18943497236242 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 2007492 (mod 8388608): B = 18945073245970 (mod 79164837199872), clock 43, endpoint 202766093309 + 847288609443 z. -/
def route1213 : Chain :=
  ⟨⟨18945073245970, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18945073245970 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 2007528 (mod 8388608): B = 18945412984594 (mod 79164837199872), clock 43, endpoint 202769729477 + 847288609443 z. -/
def route1214 : Chain :=
  ⟨⟨18945412984594, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18945412984594 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 2007697 (mod 8388608): B = 18947007868690 (mod 79164837199872), clock 43, endpoint 67595599757 + 282429536481 z. -/
def route1215 : Chain :=
  ⟨⟨18947007868690, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18947007868690 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 2007837 (mod 8388608): B = 18948329074450 (mod 79164837199872), clock 43, endpoint 67600313309 + 282429536481 z. -/
def route1216 : Chain :=
  ⟨⟨18948329074450, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18948329074450 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 2008161 (mod 8388608): B = 18951386722066 (mod 79164837199872), clock 43, endpoint 7512357980 + 31381059609 z. -/
def route1217 : Chain :=
  ⟨⟨18951386722066, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18951386722066 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 2008219 (mod 8388608): B = 18951934078738 (mod 79164837199872), clock 43, endpoint 67613174570 + 282429536481 z. -/
def route1218 : Chain :=
  ⟨⟨18951934078738, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18951934078738 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 2008265 (mod 8388608): B = 18952368189202 (mod 79164837199872), clock 43, endpoint 67614723308 + 282429536481 z. -/
def route1219 : Chain :=
  ⟨⟨18952368189202, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18952368189202 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 2008289 (mod 8388608): B = 18952594681618 (mod 79164837199872), clock 43, endpoint 67615531346 + 282429536481 z. -/
def route1220 : Chain :=
  ⟨⟨18952594681618, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18952594681618 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 2008323 (mod 8388608): B = 18952915545874 (mod 79164837199872), clock 43, endpoint 67616676065 + 282429536481 z. -/
def route1221 : Chain :=
  ⟨⟨18952915545874, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18952915545874 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 2008446 (mod 8388608): B = 18954076319506 (mod 79164837199872), clock 43, endpoint 22540272419 + 94143178827 z. -/
def route1222 : Chain :=
  ⟨⟨18954076319506, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18954076319506 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 2008880 (mod 8388608): B = 18958172057362 (mod 79164837199872), clock 43, endpoint 67635429266 + 282429536481 z. -/
def route1223 : Chain :=
  ⟨⟨18958172057362, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18958172057362 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 2008891 (mod 8388608): B = 18958275866386 (mod 79164837199872), clock 43, endpoint 67635799616 + 282429536481 z. -/
def route1224 : Chain :=
  ⟨⟨18958275866386, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18958275866386 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 2009002 (mod 8388608): B = 18959323393810 (mod 79164837199872), clock 43, endpoint 202918610369 + 847288609443 z. -/
def route1225 : Chain :=
  ⟨⟨18959323393810, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18959323393810 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 2009167 (mod 8388608): B = 18960880529170 (mod 79164837199872), clock 43, endpoint 7516121339 + 31381059609 z. -/
def route1226 : Chain :=
  ⟨⟨18960880529170, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18960880529170 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 2009421 (mod 8388608): B = 18963277573906 (mod 79164837199872), clock 43, endpoint 7517071532 + 31381059609 z. -/
def route1227 : Chain :=
  ⟨⟨18963277573906, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18963277573906 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 2009805 (mod 8388608): B = 18966901452562 (mod 79164837199872), clock 43, endpoint 22555524125 + 94143178827 z. -/
def route1228 : Chain :=
  ⟨⟨18966901452562, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18966901452562 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 2010319 (mod 8388608): B = 18971752165138 (mod 79164837199872), clock 43, endpoint 7520430872 + 31381059609 z. -/
def route1229 : Chain :=
  ⟨⟨18971752165138, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18971752165138 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 2010434 (mod 8388608): B = 18972837441298 (mod 79164837199872), clock 43, endpoint 22562583230 + 94143178827 z. -/
def route1230 : Chain :=
  ⟨⟨18972837441298, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18972837441298 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 2010537 (mod 8388608): B = 18973809471250 (mod 79164837199872), clock 43, endpoint 2507082131 + 10460353203 z. -/
def route1231 : Chain :=
  ⟨⟨18973809471250, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18973809471250 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 2010849 (mod 8388608): B = 18976753872658 (mod 79164837199872), clock 43, endpoint 22567240667 + 94143178827 z. -/
def route1232 : Chain :=
  ⟨⟨18976753872658, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18976753872658 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 2010882 (mod 8388608): B = 18977065299730 (mod 79164837199872), clock 43, endpoint 7522537007 + 31381059609 z. -/
def route1233 : Chain :=
  ⟨⟨18977065299730, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18977065299730 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 2011233 (mod 8388608): B = 18980377751314 (mod 79164837199872), clock 43, endpoint 22571550200 + 94143178827 z. -/
def route1234 : Chain :=
  ⟨⟨18980377751314, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18980377751314 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 2011599 (mod 8388608): B = 18983831760658 (mod 79164837199872), clock 43, endpoint 67726973171 + 282429536481 z. -/
def route1235 : Chain :=
  ⟨⟨18983831760658, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18983831760658 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 2011707 (mod 8388608): B = 18984850976530 (mod 79164837199872), clock 43, endpoint 7525623260 + 31381059609 z. -/
def route1236 : Chain :=
  ⟨⟨18984850976530, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18984850976530 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 2012118 (mod 8388608): B = 18988729659154 (mod 79164837199872), clock 43, endpoint 67744446977 + 282429536481 z. -/
def route1237 : Chain :=
  ⟨⟨18988729659154, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18988729659154 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 2012334 (mod 8388608): B = 18990768090898 (mod 79164837199872), clock 43, endpoint 7527968813 + 31381059609 z. -/
def route1238 : Chain :=
  ⟨⟨18990768090898, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18990768090898 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 2012937 (mod 8388608): B = 18996458712850 (mod 79164837199872), clock 43, endpoint 22590673751 + 94143178827 z. -/
def route1239 : Chain :=
  ⟨⟨18996458712850, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18996458712850 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 2013002 (mod 8388608): B = 18997072129810 (mod 79164837199872), clock 43, endpoint 7530467744 + 31381059609 z. -/
def route1240 : Chain :=
  ⟨⟨18997072129810, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18997072129810 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 2013111 (mod 8388608): B = 18998100782866 (mod 79164837199872), clock 43, endpoint 22592626508 + 94143178827 z. -/
def route1241 : Chain :=
  ⟨⟨18998100782866, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18998100782866 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 2013225 (mod 8388608): B = 18999176621842 (mod 79164837199872), clock 43, endpoint 203345153102 + 847288609443 z. -/
def route1242 : Chain :=
  ⟨⟨18999176621842, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18999176621842 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 2013266 (mod 8388608): B = 18999563546386 (mod 79164837199872), clock 43, endpoint 67783098098 + 282429536481 z. -/
def route1243 : Chain :=
  ⟨⟨18999563546386, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18999563546386 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 2013391 (mod 8388608): B = 19000743194386 (mod 79164837199872), clock 43, endpoint 22595768876 + 94143178827 z. -/
def route1244 : Chain :=
  ⟨⟨19000743194386, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19000743194386 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 2013518 (mod 8388608): B = 19001941716754 (mod 79164837199872), clock 43, endpoint 7532398055 + 31381059609 z. -/
def route1245 : Chain :=
  ⟨⟨19001941716754, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19001941716754 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 2013657 (mod 8388608): B = 19003253485330 (mod 79164837199872), clock 43, endpoint 836990894 + 3486784401 z. -/
def route1246 : Chain :=
  ⟨⟨19003253485330, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19003253485330 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 2014034 (mod 8388608): B = 19006811303698 (mod 79164837199872), clock 43, endpoint 67808955296 + 282429536481 z. -/
def route1247 : Chain :=
  ⟨⟨19006811303698, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19006811303698 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 2014473 (mod 8388608): B = 19010954227474 (mod 79164837199872), clock 43, endpoint 22607911883 + 94143178827 z. -/
def route1248 : Chain :=
  ⟨⟨19010954227474, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19010954227474 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 2014610 (mod 8388608): B = 19012247121682 (mod 79164837199872), clock 43, endpoint 22609449398 + 94143178827 z. -/
def route1249 : Chain :=
  ⟨⟨19012247121682, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19012247121682 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 2014756 (mod 8388608): B = 19013624950546 (mod 79164837199872), clock 43, endpoint 203499791255 + 847288609443 z. -/
def route1250 : Chain :=
  ⟨⟨19013624950546, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19013624950546 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 2014948 (mod 8388608): B = 19015436889874 (mod 79164837199872), clock 43, endpoint 67839728051 + 282429536481 z. -/
def route1251 : Chain :=
  ⟨⟨19015436889874, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19015436889874 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 2015232 (mod 8388608): B = 19018117050130 (mod 79164837199872), clock 43, endpoint 203547869480 + 847288609443 z. -/
def route1252 : Chain :=
  ⟨⟨19018117050130, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19018117050130 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 2015339 (mod 8388608): B = 19019126828818 (mod 79164837199872), clock 43, endpoint 22617630776 + 94143178827 z. -/
def route1253 : Chain :=
  ⟨⟨19019126828818, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19019126828818 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 2015476 (mod 8388608): B = 19020419723026 (mod 79164837199872), clock 43, endpoint 203572514621 + 847288609443 z. -/
def route1254 : Chain :=
  ⟨⟨19020419723026, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19020419723026 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 2015609 (mod 8388608): B = 19021674868498 (mod 79164837199872), clock 43, endpoint 7540220306 + 31381059609 z. -/
def route1255 : Chain :=
  ⟨⟨19021674868498, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19021674868498 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 2015647 (mod 8388608): B = 19022033481490 (mod 79164837199872), clock 43, endpoint 7540362461 + 31381059609 z. -/
def route1256 : Chain :=
  ⟨⟨19022033481490, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19022033481490 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 2015812 (mod 8388608): B = 19023590616850 (mod 79164837199872), clock 43, endpoint 203606452190 + 847288609443 z. -/
def route1257 : Chain :=
  ⟨⟨19023590616850, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19023590616850 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 2016097 (mod 8388608): B = 19026280214290 (mod 79164837199872), clock 43, endpoint 67878412841 + 282429536481 z. -/
def route1258 : Chain :=
  ⟨⟨19026280214290, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19026280214290 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 2016190 (mod 8388608): B = 19027157872402 (mod 79164837199872), clock 43, endpoint 67881543986 + 282429536481 z. -/
def route1259 : Chain :=
  ⟨⟨19027157872402, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19027157872402 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 2016515 (mod 8388608): B = 19030224957202 (mod 79164837199872), clock 43, endpoint 67892486159 + 282429536481 z. -/
def route1260 : Chain :=
  ⟨⟨19030224957202, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19030224957202 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 2016627 (mod 8388608): B = 19031281921810 (mod 79164837199872), clock 43, endpoint 22632085667 + 94143178827 z. -/
def route1261 : Chain :=
  ⟨⟨19031281921810, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19031281921810 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 2016631 (mod 8388608): B = 19031319670546 (mod 79164837199872), clock 43, endpoint 22632130559 + 94143178827 z. -/
def route1262 : Chain :=
  ⟨⟨19031319670546, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19031319670546 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 2017358 (mod 8388608): B = 19038180503314 (mod 79164837199872), clock 43, endpoint 22640289491 + 94143178827 z. -/
def route1263 : Chain :=
  ⟨⟨19038180503314, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19038180503314 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 2017687 (mod 8388608): B = 19041285336850 (mod 79164837199872), clock 43, endpoint 67931945318 + 282429536481 z. -/
def route1264 : Chain :=
  ⟨⟨19041285336850, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19041285336850 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 2017710 (mod 8388608): B = 19041502392082 (mod 79164837199872), clock 43, endpoint 22644239897 + 94143178827 z. -/
def route1265 : Chain :=
  ⟨⟨19041502392082, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19041502392082 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 2017977 (mod 8388608): B = 19044022120210 (mod 79164837199872), clock 43, endpoint 7549078790 + 31381059609 z. -/
def route1266 : Chain :=
  ⟨⟨19044022120210, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19044022120210 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 2018025 (mod 8388608): B = 19044475105042 (mod 79164837199872), clock 43, endpoint 22647775061 + 94143178827 z. -/
def route1267 : Chain :=
  ⟨⟨19044475105042, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19044475105042 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 2018055 (mod 8388608): B = 19044758220562 (mod 79164837199872), clock 43, endpoint 22648111742 + 94143178827 z. -/
def route1268 : Chain :=
  ⟨⟨19044758220562, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19044758220562 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 2018116 (mod 8388608): B = 19045333888786 (mod 79164837199872), clock 43, endpoint 67946388986 + 282429536481 z. -/
def route1269 : Chain :=
  ⟨⟨19045333888786, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19045333888786 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 2018894 (mod 8388608): B = 19052676017938 (mod 79164837199872), clock 43, endpoint 22657527623 + 94143178827 z. -/
def route1270 : Chain :=
  ⟨⟨19052676017938, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19052676017938 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 2018983 (mod 8388608): B = 19053515927314 (mod 79164837199872), clock 43, endpoint 7552842149 + 31381059609 z. -/
def route1271 : Chain :=
  ⟨⟨19053515927314, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19053515927314 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 2019124 (mod 8388608): B = 19054846570258 (mod 79164837199872), clock 43, endpoint 203940979667 + 847288609443 z. -/
def route1272 : Chain :=
  ⟨⟨19054846570258, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19054846570258 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 2019131 (mod 8388608): B = 19054912630546 (mod 79164837199872), clock 43, endpoint 203941686701 + 847288609443 z. -/
def route1273 : Chain :=
  ⟨⟨19054912630546, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19054912630546 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 2019551 (mod 8388608): B = 19058876247826 (mod 79164837199872), clock 43, endpoint 22664900963 + 94143178827 z. -/
def route1274 : Chain :=
  ⟨⟨19058876247826, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19058876247826 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 2019648 (mod 8388608): B = 19059791654674 (mod 79164837199872), clock 43, endpoint 7555329857 + 31381059609 z. -/
def route1275 : Chain :=
  ⟨⟨19059791654674, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19059791654674 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 2019714 (mod 8388608): B = 19060414508818 (mod 79164837199872), clock 43, endpoint 2518525586 + 10460353203 z. -/
def route1276 : Chain :=
  ⟨⟨19060414508818, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19060414508818 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 2019746 (mod 8388608): B = 19060716498706 (mod 79164837199872), clock 43, endpoint 204003804575 + 847288609443 z. -/
def route1277 : Chain :=
  ⟨⟨19060716498706, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19060716498706 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 2019887 (mod 8388608): B = 19062047141650 (mod 79164837199872), clock 43, endpoint 68006015417 + 282429536481 z. -/
def route1278 : Chain :=
  ⟨⟨19062047141650, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19062047141650 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 2020002 (mod 8388608): B = 19063132417810 (mod 79164837199872), clock 43, endpoint 204029661773 + 847288609443 z. -/
def route1279 : Chain :=
  ⟨⟨19063132417810, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19063132417810 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 2020318 (mod 8388608): B = 19066114567954 (mod 79164837199872), clock 43, endpoint 204061579247 + 847288609443 z. -/
def route1280 : Chain :=
  ⟨⟨19066114567954, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19066114567954 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 2020328 (mod 8388608): B = 19066208939794 (mod 79164837199872), clock 43, endpoint 612187767881 + 2541865828329 z. -/
def route1281 : Chain :=
  ⟨⟨19066208939794, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19066208939794 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 2020507 (mod 8388608): B = 19067898195730 (mod 79164837199872), clock 43, endpoint 68026889711 + 282429536481 z. -/
def route1282 : Chain :=
  ⟨⟨19067898195730, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19067898195730 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 2020630 (mod 8388608): B = 19069058969362 (mod 79164837199872), clock 43, endpoint 22677010301 + 94143178827 z. -/
def route1283 : Chain :=
  ⟨⟨19069058969362, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19069058969362 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 2020937 (mod 8388608): B = 19071956184850 (mod 79164837199872), clock 43, endpoint 7560151895 + 31381059609 z. -/
def route1284 : Chain :=
  ⟨⟨19071956184850, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19071956184850 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 2020995 (mod 8388608): B = 19072503541522 (mod 79164837199872), clock 43, endpoint 68043319805 + 282429536481 z. -/
def route1285 : Chain :=
  ⟨⟨19072503541522, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19072503541522 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 2021231 (mod 8388608): B = 19074730716946 (mod 79164837199872), clock 43, endpoint 2520417242 + 10460353203 z. -/
def route1286 : Chain :=
  ⟨⟨19074730716946, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19074730716946 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 2021290 (mod 8388608): B = 19075287510802 (mod 79164837199872), clock 43, endpoint 204159755792 + 847288609443 z. -/
def route1287 : Chain :=
  ⟨⟨19075287510802, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19075287510802 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 2021711 (mod 8388608): B = 19079260565266 (mod 79164837199872), clock 43, endpoint 22689142085 + 94143178827 z. -/
def route1288 : Chain :=
  ⟨⟨19079260565266, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19079260565266 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 2021838 (mod 8388608): B = 19080459087634 (mod 79164837199872), clock 43, endpoint 7563522458 + 31381059609 z. -/
def route1289 : Chain :=
  ⟨⟨19080459087634, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19080459087634 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 2021904 (mod 8388608): B = 19081081941778 (mod 79164837199872), clock 43, endpoint 204221772659 + 847288609443 z. -/
def route1290 : Chain :=
  ⟨⟨19081081941778, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19081081941778 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 2021953 (mod 8388608): B = 19081544363794 (mod 79164837199872), clock 43, endpoint 22691857988 + 94143178827 z. -/
def route1291 : Chain :=
  ⟨⟨19081544363794, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19081544363794 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 2021956 (mod 8388608): B = 19081572675346 (mod 79164837199872), clock 43, endpoint 612681074705 + 2541865828329 z. -/
def route1292 : Chain :=
  ⟨⟨19081572675346, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19081572675346 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 2022108 (mod 8388608): B = 19083007127314 (mod 79164837199872), clock 43, endpoint 68080792538 + 282429536481 z. -/
def route1293 : Chain :=
  ⟨⟨19083007127314, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19083007127314 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 2022360 (mod 8388608): B = 19085385297682 (mod 79164837199872), clock 43, endpoint 7565475215 + 31381059609 z. -/
def route1294 : Chain :=
  ⟨⟨19085385297682, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19085385297682 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 2022486 (mod 8388608): B = 19086574382866 (mod 79164837199872), clock 43, endpoint 612841672136 + 2541865828329 z. -/
def route1295 : Chain :=
  ⟨⟨19086574382866, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19086574382866 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 2022524 (mod 8388608): B = 19086932995858 (mod 79164837199872), clock 43, endpoint 204284395556 + 847288609443 z. -/
def route1296 : Chain :=
  ⟨⟨19086932995858, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19086932995858 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 2022526 (mod 8388608): B = 19086951870226 (mod 79164837199872), clock 43, endpoint 68094865856 + 282429536481 z. -/
def route1297 : Chain :=
  ⟨⟨19086951870226, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19086951870226 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 2022746 (mod 8388608): B = 19089028050706 (mod 79164837199872), clock 43, endpoint 68102272865 + 282429536481 z. -/
def route1298 : Chain :=
  ⟨⟨19089028050706, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19089028050706 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 2023222 (mod 8388608): B = 19093520150290 (mod 79164837199872), clock 43, endpoint 68118298940 + 282429536481 z. -/
def route1299 : Chain :=
  ⟨⟨19093520150290, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19093520150290 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 2023616 (mod 8388608): B = 19097238400786 (mod 79164837199872), clock 43, endpoint 68131564220 + 282429536481 z. -/
def route1300 : Chain :=
  ⟨⟨19097238400786, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19097238400786 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 2023735 (mod 8388608): B = 19098361425682 (mod 79164837199872), clock 43, endpoint 22711856915 + 94143178827 z. -/
def route1301 : Chain :=
  ⟨⟨19098361425682, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19098361425682 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 2024009 (mod 8388608): B = 19100947214098 (mod 79164837199872), clock 43, endpoint 22714931945 + 94143178827 z. -/
def route1302 : Chain :=
  ⟨⟨19100947214098, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19100947214098 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 2024022 (mod 8388608): B = 19101069897490 (mod 79164837199872), clock 43, endpoint 613307101673 + 2541865828329 z. -/
def route1303 : Chain :=
  ⟨⟨19101069897490, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19101069897490 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 2024353 (mod 8388608): B = 19104193605394 (mod 79164837199872), clock 43, endpoint 204469133105 + 847288609443 z. -/
def route1304 : Chain :=
  ⟨⟨19104193605394, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19104193605394 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 2024532 (mod 8388608): B = 19105882861330 (mod 79164837199872), clock 43, endpoint 613461638819 + 2541865828329 z. -/
def route1305 : Chain :=
  ⟨⟨19105882861330, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19105882861330 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 2024564 (mod 8388608): B = 19106184851218 (mod 79164837199872), clock 43, endpoint 22721160566 + 94143178827 z. -/
def route1306 : Chain :=
  ⟨⟨19106184851218, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19106184851218 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 2024782 (mod 8388608): B = 19108242157330 (mod 79164837199872), clock 43, endpoint 204512464109 + 847288609443 z. -/
def route1307 : Chain :=
  ⟨⟨19108242157330, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19108242157330 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 2025033 (mod 8388608): B = 19110610890514 (mod 79164837199872), clock 43, endpoint 68179272095 + 282429536481 z. -/
def route1308 : Chain :=
  ⟨⟨19110610890514, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19110610890514 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 2025612 (mod 8388608): B = 19116075020050 (mod 79164837199872), clock 43, endpoint 68198765996 + 282429536481 z. -/
def route1309 : Chain :=
  ⟨⟨19116075020050, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19116075020050 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 2026154 (mod 8388608): B = 19121189973778 (mod 79164837199872), clock 43, endpoint 7579668242 + 31381059609 z. -/
def route1310 : Chain :=
  ⟨⟨19121189973778, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19121189973778 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 2026189 (mod 8388608): B = 19121520275218 (mod 79164837199872), clock 43, endpoint 7579799174 + 31381059609 z. -/
def route1311 : Chain :=
  ⟨⟨19121520275218, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19121520275218 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 2026200 (mod 8388608): B = 19121624084242 (mod 79164837199872), clock 43, endpoint 22739520971 + 94143178827 z. -/
def route1312 : Chain :=
  ⟨⟨19121624084242, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19121624084242 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 2026231 (mod 8388608): B = 19121916636946 (mod 79164837199872), clock 43, endpoint 68219606627 + 282429536481 z. -/
def route1313 : Chain :=
  ⟨⟨19121916636946, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19121916636946 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 2026265 (mod 8388608): B = 19122237501202 (mod 79164837199872), clock 43, endpoint 7580083484 + 31381059609 z. -/
def route1314 : Chain :=
  ⟨⟨19122237501202, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19122237501202 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 2026321 (mod 8388608): B = 19122765983506 (mod 79164837199872), clock 43, endpoint 68222636768 + 282429536481 z. -/
def route1315 : Chain :=
  ⟨⟨19122765983506, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19122765983506 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 2026495 (mod 8388608): B = 19124408053522 (mod 79164837199872), clock 43, endpoint 68228495039 + 282429536481 z. -/
def route1316 : Chain :=
  ⟨⟨19124408053522, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19124408053522 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 2026781 (mod 8388608): B = 19127107088146 (mod 79164837199872), clock 43, endpoint 7582013795 + 31381059609 z. -/
def route1317 : Chain :=
  ⟨⟨19127107088146, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19127107088146 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 2028048 (mod 8388608): B = 19139064000274 (mod 79164837199872), clock 43, endpoint 614527036112 + 2541865828329 z. -/
def route1318 : Chain :=
  ⟨⟨19139064000274, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19139064000274 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 2028287 (mod 8388608): B = 19141319487250 (mod 79164837199872), clock 43, endpoint 204866485490 + 847288609443 z. -/
def route1319 : Chain :=
  ⟨⟨19141319487250, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19141319487250 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 2028443 (mod 8388608): B = 19142791687954 (mod 79164837199872), clock 43, endpoint 614646726653 + 2541865828329 z. -/
def route1320 : Chain :=
  ⟨⟨19142791687954, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19142791687954 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 2028498 (mod 8388608): B = 19143310733074 (mod 79164837199872), clock 43, endpoint 22765310831 + 94143178827 z. -/
def route1321 : Chain :=
  ⟨⟨19143310733074, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19143310733074 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 2028699 (mod 8388608): B = 19145207607058 (mod 79164837199872), clock 43, endpoint 68302699805 + 282429536481 z. -/
def route1322 : Chain :=
  ⟨⟨19145207607058, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19145207607058 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 2029331 (mod 8388608): B = 19151171907346 (mod 79164837199872), clock 43, endpoint 204971934368 + 847288609443 z. -/
def route1323 : Chain :=
  ⟨⟨19151171907346, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19151171907346 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 2029384 (mod 8388608): B = 19151672078098 (mod 79164837199872), clock 43, endpoint 68325762539 + 282429536481 z. -/
def route1324 : Chain :=
  ⟨⟨19151672078098, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19151672078098 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 2029474 (mod 8388608): B = 19152521424658 (mod 79164837199872), clock 43, endpoint 22776264227 + 94143178827 z. -/
def route1325 : Chain :=
  ⟨⟨19152521424658, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19152521424658 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 2029501 (mod 8388608): B = 19152776228626 (mod 79164837199872), clock 43, endpoint 2530729694 + 10460353203 z. -/
def route1326 : Chain :=
  ⟨⟨19152776228626, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19152776228626 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 2029522 (mod 8388608): B = 19152974409490 (mod 79164837199872), clock 43, endpoint 5534763109013 + 22876792454961 z. -/
def route1327 : Chain :=
  ⟨⟨19152974409490, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19152974409490 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 2029682 (mod 8388608): B = 19154484358930 (mod 79164837199872), clock 43, endpoint 22778598557 + 94143178827 z. -/
def route1328 : Chain :=
  ⟨⟨19154484358930, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19154484358930 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 2030224 (mod 8388608): B = 19159599312658 (mod 79164837199872), clock 43, endpoint 205062131540 + 847288609443 z. -/
def route1329 : Chain :=
  ⟨⟨19159599312658, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19159599312658 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 2030381 (mod 8388608): B = 19161080950546 (mod 79164837199872), clock 43, endpoint 22786443254 + 94143178827 z. -/
def route1330 : Chain :=
  ⟨⟨19161080950546, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19161080950546 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 2030463 (mod 8388608): B = 19161854799634 (mod 79164837199872), clock 43, endpoint 68362090553 + 282429536481 z. -/
def route1331 : Chain :=
  ⟨⟨19161854799634, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19161854799634 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 2030868 (mod 8388608): B = 19165676859154 (mod 79164837199872), clock 43, endpoint 615381535646 + 2541865828329 z. -/
def route1332 : Chain :=
  ⟨⟨19165676859154, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19165676859154 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 2030996 (mod 8388608): B = 19166884818706 (mod 79164837199872), clock 43, endpoint 68380035716 + 282429536481 z. -/
def route1333 : Chain :=
  ⟨⟨19166884818706, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19166884818706 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 2031126 (mod 8388608): B = 19168111652626 (mod 79164837199872), clock 43, endpoint 68384412587 + 282429536481 z. -/
def route1334 : Chain :=
  ⟨⟨19168111652626, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19168111652626 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 2031217 (mod 8388608): B = 19168970436370 (mod 79164837199872), clock 43, endpoint 68387476394 + 282429536481 z. -/
def route1335 : Chain :=
  ⟨⟨19168970436370, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19168970436370 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 2031250 (mod 8388608): B = 19169281863442 (mod 79164837199872), clock 43, endpoint 22796195816 + 94143178827 z. -/
def route1336 : Chain :=
  ⟨⟨19169281863442, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19169281863442 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 2031275 (mod 8388608): B = 19169517793042 (mod 79164837199872), clock 43, endpoint 68389429151 + 282429536481 z. -/
def route1337 : Chain :=
  ⟨⟨19169517793042, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19169517793042 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 2031517 (mod 8388608): B = 19171801591570 (mod 79164837199872), clock 43, endpoint 7599730763 + 31381059609 z. -/
def route1338 : Chain :=
  ⟨⟨19171801591570, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19171801591570 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 2031559 (mod 8388608): B = 19172197953298 (mod 79164837199872), clock 43, endpoint 205196972780 + 847288609443 z. -/
def route1339 : Chain :=
  ⟨⟨19172197953298, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19172197953298 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 2031565 (mod 8388608): B = 19172254576402 (mod 79164837199872), clock 43, endpoint 22799730980 + 94143178827 z. -/
def route1340 : Chain :=
  ⟨⟨19172254576402, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19172254576402 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 2031805 (mod 8388608): B = 19174519500562 (mod 79164837199872), clock 43, endpoint 22802424437 + 94143178827 z. -/
def route1341 : Chain :=
  ⟨⟨19174519500562, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19174519500562 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 2031979 (mod 8388608): B = 19176161570578 (mod 79164837199872), clock 43, endpoint 22804377194 + 94143178827 z. -/
def route1342 : Chain :=
  ⟨⟨19176161570578, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19176161570578 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 2032042 (mod 8388608): B = 19176756113170 (mod 79164837199872), clock 43, endpoint 7601694743 + 31381059609 z. -/
def route1343 : Chain :=
  ⟨⟨19176756113170, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19176756113170 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 2032444 (mod 8388608): B = 19180549861138 (mod 79164837199872), clock 43, endpoint 205286361914 + 847288609443 z. -/
def route1344 : Chain :=
  ⟨⟨19180549861138, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19180549861138 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 2033112 (mod 8388608): B = 19186853900050 (mod 79164837199872), clock 43, endpoint 68451277682 + 282429536481 z. -/
def route1345 : Chain :=
  ⟨⟨19186853900050, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19186853900050 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 2033719 (mod 8388608): B = 19192582270738 (mod 79164837199872), clock 43, endpoint 22823904764 + 94143178827 z. -/
def route1346 : Chain :=
  ⟨⟨19192582270738, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19192582270738 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 2033771 (mod 8388608): B = 19193073004306 (mod 79164837199872), clock 43, endpoint 68473465040 + 282429536481 z. -/
def route1347 : Chain :=
  ⟨⟨19193073004306, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19193073004306 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 2034084 (mod 8388608): B = 19196026842898 (mod 79164837199872), clock 43, endpoint 205452009578 + 847288609443 z. -/
def route1348 : Chain :=
  ⟨⟨19196026842898, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19196026842898 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 2034115 (mod 8388608): B = 19196319395602 (mod 79164837199872), clock 43, endpoint 205455140723 + 847288609443 z. -/
def route1349 : Chain :=
  ⟨⟨19196319395602, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19196319395602 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 2034417 (mod 8388608): B = 19199169425170 (mod 79164837199872), clock 43, endpoint 22831738238 + 94143178827 z. -/
def route1350 : Chain :=
  ⟨⟨19199169425170, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19199169425170 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 2034439 (mod 8388608): B = 19199377043218 (mod 79164837199872), clock 43, endpoint 7610661713 + 31381059609 z. -/
def route1351 : Chain :=
  ⟨⟨19199377043218, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19199377043218 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 2034791 (mod 8388608): B = 19202698931986 (mod 79164837199872), clock 43, endpoint 2537326172 + 10460353203 z. -/
def route1352 : Chain :=
  ⟨⟨19202698931986, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19202698931986 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 2035101 (mod 8388608): B = 19205624459026 (mod 79164837199872), clock 43, endpoint 7613138198 + 31381059609 z. -/
def route1353 : Chain :=
  ⟨⟨19205624459026, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19205624459026 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 2036319 (mod 8388608): B = 19217118949138 (mod 79164837199872), clock 43, endpoint 2539231544 + 10460353203 z. -/
def route1354 : Chain :=
  ⟨⟨19217118949138, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19217118949138 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 2036486 (mod 8388608): B = 19218694958866 (mod 79164837199872), clock 43, endpoint 68564874269 + 282429536481 z. -/
def route1355 : Chain :=
  ⟨⟨19218694958866, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19218694958866 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 2036578 (mod 8388608): B = 19219563179794 (mod 79164837199872), clock 43, endpoint 22855990583 + 94143178827 z. -/
def route1356 : Chain :=
  ⟨⟨19219563179794, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19219563179794 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 2036740 (mod 8388608): B = 19221092003602 (mod 79164837199872), clock 43, endpoint 68573425997 + 282429536481 z. -/
def route1357 : Chain :=
  ⟨⟨19221092003602, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19221092003602 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 2037218 (mod 8388608): B = 19225602977554 (mod 79164837199872), clock 43, endpoint 68589519410 + 282429536481 z. -/
def route1358 : Chain :=
  ⟨⟨19225602977554, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19225602977554 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 2037270 (mod 8388608): B = 19226093711122 (mod 79164837199872), clock 43, endpoint 22863756719 + 94143178827 z. -/
def route1359 : Chain :=
  ⟨⟨19226093711122, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19226093711122 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 2037609 (mod 8388608): B = 19229292916498 (mod 79164837199872), clock 43, endpoint 68602683692 + 282429536481 z. -/
def route1360 : Chain :=
  ⟨⟨19229292916498, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19229292916498 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 2037634 (mod 8388608): B = 19229528846098 (mod 79164837199872), clock 43, endpoint 68603525390 + 282429536481 z. -/
def route1361 : Chain :=
  ⟨⟨19229528846098, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19229528846098 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 2037746 (mod 8388608): B = 19230585810706 (mod 79164837199872), clock 43, endpoint 7623032915 + 31381059609 z. -/
def route1362 : Chain :=
  ⟨⟨19230585810706, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19230585810706 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 2037854 (mod 8388608): B = 19231605026578 (mod 79164837199872), clock 43, endpoint 68610932399 + 282429536481 z. -/
def route1363 : Chain :=
  ⟨⟨19231605026578, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19231605026578 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 2038456 (mod 8388608): B = 19237286211346 (mod 79164837199872), clock 43, endpoint 22877066891 + 94143178827 z. -/
def route1364 : Chain :=
  ⟨⟨19237286211346, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19237286211346 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 2038714 (mod 8388608): B = 19239721004818 (mod 79164837199872), clock 43, endpoint 68639887073 + 282429536481 z. -/
def route1365 : Chain :=
  ⟨⟨19239721004818, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19239721004818 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 2038930 (mod 8388608): B = 19241759436562 (mod 79164837199872), clock 43, endpoint 7627462157 + 31381059609 z. -/
def route1366 : Chain :=
  ⟨⟨19241759436562, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19241759436562 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 2039007 (mod 8388608): B = 19242486099730 (mod 79164837199872), clock 43, endpoint 68649751862 + 282429536481 z. -/
def route1367 : Chain :=
  ⟨⟨19242486099730, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19242486099730 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 2039108 (mod 8388608): B = 19243439255314 (mod 79164837199872), clock 43, endpoint 617878371167 + 2541865828329 z. -/
def route1368 : Chain :=
  ⟨⟨19243439255314, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19243439255314 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 2039707 (mod 8388608): B = 19249092128530 (mod 79164837199872), clock 43, endpoint 22891106540 + 94143178827 z. -/
def route1369 : Chain :=
  ⟨⟨19249092128530, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19249092128530 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 2039751 (mod 8388608): B = 19249507364626 (mod 79164837199872), clock 43, endpoint 206024403062 + 847288609443 z. -/
def route1370 : Chain :=
  ⟨⟨19249507364626, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19249507364626 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 2039901 (mod 8388608): B = 19250922942226 (mod 79164837199872), clock 43, endpoint 68679851258 + 282429536481 z. -/
def route1371 : Chain :=
  ⟨⟨19250922942226, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19250922942226 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 2040275 (mod 8388608): B = 19254452449042 (mod 79164837199872), clock 43, endpoint 618231988529 + 2541865828329 z. -/
def route1372 : Chain :=
  ⟨⟨19254452449042, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19254452449042 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 2040927 (mod 8388608): B = 19260605493010 (mod 79164837199872), clock 43, endpoint 22904798285 + 94143178827 z. -/
def route1373 : Chain :=
  ⟨⟨19260605493010, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19260605493010 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 2040989 (mod 8388608): B = 19261190598418 (mod 79164837199872), clock 43, endpoint 7635164699 + 31381059609 z. -/
def route1374 : Chain :=
  ⟨⟨19261190598418, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19261190598418 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 2041309 (mod 8388608): B = 19264210497298 (mod 79164837199872), clock 43, endpoint 22909085372 + 94143178827 z. -/
def route1375 : Chain :=
  ⟨⟨19264210497298, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19264210497298 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 2041858 (mod 8388608): B = 19269391511314 (mod 79164837199872), clock 43, endpoint 7638415553 + 31381059609 z. -/
def route1376 : Chain :=
  ⟨⟨19269391511314, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19269391511314 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 2041890 (mod 8388608): B = 19269693501202 (mod 79164837199872), clock 43, endpoint 7638535262 + 31381059609 z. -/
def route1377 : Chain :=
  ⟨⟨19269693501202, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19269693501202 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 2041935 (mod 8388608): B = 19270118174482 (mod 79164837199872), clock 43, endpoint 206244997274 + 847288609443 z. -/
def route1378 : Chain :=
  ⟨⟨19270118174482, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19270118174482 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 2042173 (mod 8388608): B = 19272364224274 (mod 79164837199872), clock 43, endpoint 7639593941 + 31381059609 z. -/
def route1379 : Chain :=
  ⟨⟨19272364224274, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19272364224274 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 2042283 (mod 8388608): B = 19273402314514 (mod 79164837199872), clock 43, endpoint 22920016322 + 94143178827 z. -/
def route1380 : Chain :=
  ⟨⟨19273402314514, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19273402314514 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 2042526 (mod 8388608): B = 19275695550226 (mod 79164837199872), clock 43, endpoint 618914073086 + 2541865828329 z. -/
def route1381 : Chain :=
  ⟨⟨19275695550226, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19275695550226 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 2042647 (mod 8388608): B = 19276837449490 (mod 79164837199872), clock 43, endpoint 68772304199 + 282429536481 z. -/
def route1382 : Chain :=
  ⟨⟨19276837449490, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19276837449490 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 2042692 (mod 8388608): B = 19277262122770 (mod 79164837199872), clock 43, endpoint 618964373414 + 2541865828329 z. -/
def route1383 : Chain :=
  ⟨⟨19277262122770, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19277262122770 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 2042756 (mod 8388608): B = 19277866102546 (mod 79164837199872), clock 43, endpoint 206327922104 + 847288609443 z. -/
def route1384 : Chain :=
  ⟨⟨19277866102546, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19277866102546 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 2043169 (mod 8388608): B = 19281763659538 (mod 79164837199872), clock 43, endpoint 68789879012 + 282429536481 z. -/
def route1385 : Chain :=
  ⟨⟨19281763659538, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19281763659538 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 2043529 (mod 8388608): B = 19285161045778 (mod 79164837199872), clock 43, endpoint 7644666620 + 31381059609 z. -/
def route1386 : Chain :=
  ⟨⟨19285161045778, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19285161045778 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 2043727 (mod 8388608): B = 19287029608210 (mod 79164837199872), clock 43, endpoint 68808665882 + 282429536481 z. -/
def route1387 : Chain :=
  ⟨⟨19287029608210, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19287029608210 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 2043954 (mod 8388608): B = 19289171848978 (mod 79164837199872), clock 43, endpoint 22938769523 + 94143178827 z. -/
def route1388 : Chain :=
  ⟨⟨19289171848978, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19289171848978 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 2044248 (mod 8388608): B = 19291946381074 (mod 79164837199872), clock 43, endpoint 68826207026 + 282429536481 z. -/
def route1389 : Chain :=
  ⟨⟨19291946381074, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19291946381074 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 2044864 (mod 8388608): B = 19297759686418 (mod 79164837199872), clock 43, endpoint 206540839955 + 847288609443 z. -/
def route1390 : Chain :=
  ⟨⟨19297759686418, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19297759686418 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 2045060 (mod 8388608): B = 19299609374482 (mod 79164837199872), clock 43, endpoint 68853545624 + 282429536481 z. -/
def route1391 : Chain :=
  ⟨⟨19299609374482, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19299609374482 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 2045153 (mod 8388608): B = 19300487032594 (mod 79164837199872), clock 43, endpoint 619710090923 + 2541865828329 z. -/
def route1392 : Chain :=
  ⟨⟨19300487032594, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19300487032594 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 2045188 (mod 8388608): B = 19300817334034 (mod 79164837199872), clock 43, endpoint 68857855157 + 282429536481 z. -/
def route1393 : Chain :=
  ⟨⟨19300817334034, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19300817334034 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 2045927 (mod 8388608): B = 19307791413010 (mod 79164837199872), clock 43, endpoint 7653637331 + 31381059609 z. -/
def route1394 : Chain :=
  ⟨⟨19307791413010, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19307791413010 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 2045963 (mod 8388608): B = 19308131151634 (mod 79164837199872), clock 43, endpoint 2551257335 + 10460353203 z. -/
def route1395 : Chain :=
  ⟨⟨19308131151634, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19308131151634 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 2045971 (mod 8388608): B = 19308206649106 (mod 79164837199872), clock 43, endpoint 206652652130 + 847288609443 z. -/
def route1396 : Chain :=
  ⟨⟨19308206649106, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19308206649106 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 2046287 (mod 8388608): B = 19311188799250 (mod 79164837199872), clock 43, endpoint 22964952179 + 94143178827 z. -/
def route1397 : Chain :=
  ⟨⟨19311188799250, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19311188799250 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 2046375 (mod 8388608): B = 19312019271442 (mod 79164837199872), clock 43, endpoint 68897819342 + 282429536481 z. -/
def route1398 : Chain :=
  ⟨⟨19312019271442, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19312019271442 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 2046937 (mod 8388608): B = 19317322968850 (mod 79164837199872), clock 43, endpoint 2552471885 + 10460353203 z. -/
def route1399 : Chain :=
  ⟨⟨19317322968850, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19317322968850 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 2046998 (mod 8388608): B = 19317898637074 (mod 79164837199872), clock 43, endpoint 68918794643 + 282429536481 z. -/
def route1400 : Chain :=
  ⟨⟨19317898637074, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19317898637074 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 2047138 (mod 8388608): B = 19319219842834 (mod 79164837199872), clock 43, endpoint 68923508195 + 282429536481 z. -/
def route1401 : Chain :=
  ⟨⟨19319219842834, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19319219842834 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 2047298 (mod 8388608): B = 19320729792274 (mod 79164837199872), clock 43, endpoint 22976298371 + 94143178827 z. -/
def route1402 : Chain :=
  ⟨⟨19320729792274, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19320729792274 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 2047378 (mod 8388608): B = 19321484766994 (mod 79164837199872), clock 43, endpoint 22977196190 + 94143178827 z. -/
def route1403 : Chain :=
  ⟨⟨19321484766994, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19321484766994 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 2047427 (mod 8388608): B = 19321947189010 (mod 79164837199872), clock 43, endpoint 68933238311 + 282429536481 z. -/
def route1404 : Chain :=
  ⟨⟨19321947189010, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19321947189010 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 2047785 (mod 8388608): B = 19325325700882 (mod 79164837199872), clock 43, endpoint 22981763846 + 94143178827 z. -/
def route1405 : Chain :=
  ⟨⟨19325325700882, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19325325700882 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 2047950 (mod 8388608): B = 19326882836242 (mod 79164837199872), clock 43, endpoint 7661205200 + 31381059609 z. -/
def route1406 : Chain :=
  ⟨⟨19326882836242, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19326882836242 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 2048775 (mod 8388608): B = 19334668513042 (mod 79164837199872), clock 43, endpoint 68978623079 + 282429536481 z. -/
def route1407 : Chain :=
  ⟨⟨19334668513042, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19334668513042 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 2049672 (mod 8388608): B = 19343133667090 (mod 79164837199872), clock 43, endpoint 207026470424 + 847288609443 z. -/
def route1408 : Chain :=
  ⟨⟨19343133667090, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19343133667090 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 2049780 (mod 8388608): B = 19344152882962 (mod 79164837199872), clock 43, endpoint 207037378928 + 847288609443 z. -/
def route1409 : Chain :=
  ⟨⟨19344152882962, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19344152882962 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 2049897 (mod 8388608): B = 19345257033490 (mod 79164837199872), clock 43, endpoint 2556162920 + 10460353203 z. -/
def route1410 : Chain :=
  ⟨⟨19345257033490, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19345257033490 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 2050014 (mod 8388608): B = 19346361184018 (mod 79164837199872), clock 43, endpoint 621183042065 + 2541865828329 z. -/
def route1411 : Chain :=
  ⟨⟨19346361184018, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19346361184018 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 2050046 (mod 8388608): B = 19346663173906 (mod 79164837199872), clock 43, endpoint 23007138464 + 94143178827 z. -/
def route1412 : Chain :=
  ⟨⟨19346663173906, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19346663173906 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 2050392 (mod 8388608): B = 19349928439570 (mod 79164837199872), clock 43, endpoint 207099193790 + 847288609443 z. -/
def route1413 : Chain :=
  ⟨⟨19349928439570, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19349928439570 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 2050743 (mod 8388608): B = 19353240891154 (mod 79164837199872), clock 43, endpoint 23014960715 + 94143178827 z. -/
def route1414 : Chain :=
  ⟨⟨19353240891154, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19353240891154 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 2051037 (mod 8388608): B = 19356015423250 (mod 79164837199872), clock 43, endpoint 69054780602 + 282429536481 z. -/
def route1415 : Chain :=
  ⟨⟨19356015423250, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19356015423250 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 2051195 (mod 8388608): B = 19357506498322 (mod 79164837199872), clock 43, endpoint 23020033394 + 94143178827 z. -/
def route1416 : Chain :=
  ⟨⟨19357506498322, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19357506498322 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 2051280 (mod 8388608): B = 19358308658962 (mod 79164837199872), clock 43, endpoint 69062961980 + 282429536481 z. -/
def route1417 : Chain :=
  ⟨⟨19358308658962, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19358308658962 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 2051454 (mod 8388608): B = 19359950728978 (mod 79164837199872), clock 43, endpoint 69068820251 + 282429536481 z. -/
def route1418 : Chain :=
  ⟨⟨19359950728978, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19359950728978 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 2052016 (mod 8388608): B = 19365254426386 (mod 79164837199872), clock 43, endpoint 207263225378 + 847288609443 z. -/
def route1419 : Chain :=
  ⟨⟨19365254426386, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19365254426386 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 2052028 (mod 8388608): B = 19365367672594 (mod 79164837199872), clock 43, endpoint 207264437435 + 847288609443 z. -/
def route1420 : Chain :=
  ⟨⟨19365367672594, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19365367672594 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 2052051 (mod 8388608): B = 19365584727826 (mod 79164837199872), clock 43, endpoint 207266760542 + 847288609443 z. -/
def route1421 : Chain :=
  ⟨⟨19365584727826, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19365584727826 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 2052193 (mod 8388608): B = 19366924807954 (mod 79164837199872), clock 43, endpoint 7677077897 + 31381059609 z. -/
def route1422 : Chain :=
  ⟨⟨19366924807954, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19366924807954 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 2052553 (mod 8388608): B = 19370322194194 (mod 79164837199872), clock 43, endpoint 207317464895 + 847288609443 z. -/
def route1423 : Chain :=
  ⟨⟨19370322194194, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19370322194194 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 2052788 (mod 8388608): B = 19372539932434 (mod 79164837199872), clock 43, endpoint 69113733662 + 282429536481 z. -/
def route1424 : Chain :=
  ⟨⟨19372539932434, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19372539932434 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 2053142 (mod 8388608): B = 19375880695570 (mod 79164837199872), clock 43, endpoint 207376956641 + 847288609443 z. -/
def route1425 : Chain :=
  ⟨⟨19375880695570, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19375880695570 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 2053179 (mod 8388608): B = 19376229871378 (mod 79164837199872), clock 43, endpoint 23042299313 + 94143178827 z. -/
def route1426 : Chain :=
  ⟨⟨19376229871378, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19376229871378 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 2053875 (mod 8388608): B = 19382798151442 (mod 79164837199872), clock 43, endpoint 23050110341 + 94143178827 z. -/
def route1427 : Chain :=
  ⟨⟨19382798151442, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19382798151442 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 2053995 (mod 8388608): B = 19383930613522 (mod 79164837199872), clock 43, endpoint 622389340883 + 2541865828329 z. -/
def route1428 : Chain :=
  ⟨⟨19383930613522, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19383930613522 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 2054050 (mod 8388608): B = 19384449658642 (mod 79164837199872), clock 43, endpoint 23052074321 + 94143178827 z. -/
def route1429 : Chain :=
  ⟨⟨19384449658642, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19384449658642 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 2054155 (mod 8388608): B = 19385440562962 (mod 79164837199872), clock 43, endpoint 23053252709 + 94143178827 z. -/
def route1430 : Chain :=
  ⟨⟨19385440562962, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19385440562962 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 2054463 (mod 8388608): B = 19388347215634 (mod 79164837199872), clock 43, endpoint 69170127938 + 282429536481 z. -/
def route1431 : Chain :=
  ⟨⟨19388347215634, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19388347215634 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 2054468 (mod 8388608): B = 19388394401554 (mod 79164837199872), clock 43, endpoint 207510888836 + 847288609443 z. -/
def route1432 : Chain :=
  ⟨⟨19388394401554, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19388394401554 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 2054529 (mod 8388608): B = 19388970069778 (mod 79164837199872), clock 43, endpoint 7685816672 + 31381059609 z. -/
def route1433 : Chain :=
  ⟨⟨19388970069778, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19388970069778 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 2054766 (mod 8388608): B = 19391206682386 (mod 79164837199872), clock 43, endpoint 207540988229 + 847288609443 z. -/
def route1434 : Chain :=
  ⟨⟨19391206682386, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19391206682386 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 2055059 (mod 8388608): B = 19393971777298 (mod 79164837199872), clock 43, endpoint 23063398067 + 94143178827 z. -/
def route1435 : Chain :=
  ⟨⟨19393971777298, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19393971777298 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 2055098 (mod 8388608): B = 19394339827474 (mod 79164837199872), clock 43, endpoint 69191507261 + 282429536481 z. -/
def route1436 : Chain :=
  ⟨⟨19394339827474, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19394339827474 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 2055126 (mod 8388608): B = 19394604068626 (mod 79164837199872), clock 43, endpoint 207577349912 + 847288609443 z. -/
def route1437 : Chain :=
  ⟨⟨19394604068626, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19394604068626 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 2055144 (mod 8388608): B = 19394773937938 (mod 79164837199872), clock 43, endpoint 69193055999 + 282429536481 z. -/
def route1438 : Chain :=
  ⟨⟨19394773937938, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19394773937938 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 2055190 (mod 8388608): B = 19395208048402 (mod 79164837199872), clock 43, endpoint 69194604737 + 282429536481 z. -/
def route1439 : Chain :=
  ⟨⟨19395208048402, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19395208048402 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 2055465 (mod 8388608): B = 19397803274002 (mod 79164837199872), clock 43, endpoint 7689318167 + 31381059609 z. -/
def route1440 : Chain :=
  ⟨⟨19397803274002, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19397803274002 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 2055640 (mod 8388608): B = 19399454781202 (mod 79164837199872), clock 43, endpoint 7689972827 + 31381059609 z. -/
def route1441 : Chain :=
  ⟨⟨19399454781202, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19399454781202 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 2055723 (mod 8388608): B = 19400238067474 (mod 79164837199872), clock 43, endpoint 23070849968 + 94143178827 z. -/
def route1442 : Chain :=
  ⟨⟨19400238067474, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19400238067474 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 2055809 (mod 8388608): B = 19401049665298 (mod 79164837199872), clock 43, endpoint 69215445371 + 282429536481 z. -/
def route1443 : Chain :=
  ⟨⟨19401049665298, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19401049665298 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 2055923 (mod 8388608): B = 19402125504274 (mod 79164837199872), clock 43, endpoint 7691031506 + 31381059609 z. -/
def route1444 : Chain :=
  ⟨⟨19402125504274, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19402125504274 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 2056173 (mod 8388608): B = 19404484800274 (mod 79164837199872), clock 43, endpoint 23075900201 + 94143178827 z. -/
def route1445 : Chain :=
  ⟨⟨19404484800274, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19404484800274 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 2056266 (mod 8388608): B = 19405362458386 (mod 79164837199872), clock 43, endpoint 2564104880 + 10460353203 z. -/
def route1446 : Chain :=
  ⟨⟨19405362458386, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19405362458386 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 2056416 (mod 8388608): B = 19406778035986 (mod 79164837199872), clock 43, endpoint 23078627327 + 94143178827 z. -/
def route1447 : Chain :=
  ⟨⟨19406778035986, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19406778035986 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 2056502 (mod 8388608): B = 19407589633810 (mod 79164837199872), clock 43, endpoint 69238777448 + 282429536481 z. -/
def route1448 : Chain :=
  ⟨⟨19407589633810, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19407589633810 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 2056643 (mod 8388608): B = 19408920276754 (mod 79164837199872), clock 43, endpoint 207730574000 + 847288609443 z. -/
def route1449 : Chain :=
  ⟨⟨19408920276754, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19408920276754 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 2056649 (mod 8388608): B = 19408976899858 (mod 79164837199872), clock 43, endpoint 7693747409 + 31381059609 z. -/
def route1450 : Chain :=
  ⟨⟨19408976899858, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19408976899858 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 2056783 (mod 8388608): B = 19410241482514 (mod 79164837199872), clock 43, endpoint 69248238221 + 282429536481 z. -/
def route1451 : Chain :=
  ⟨⟨19410241482514, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19410241482514 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 2056907 (mod 8388608): B = 19411411693330 (mod 79164837199872), clock 43, endpoint 23084137694 + 94143178827 z. -/
def route1452 : Chain :=
  ⟨⟨19411411693330, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19411411693330 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 2057748 (mod 8388608): B = 19419348365074 (mod 79164837199872), clock 43, endpoint 207842184164 + 847288609443 z. -/
def route1453 : Chain :=
  ⟨⟨19419348365074, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19419348365074 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 2057755 (mod 8388608): B = 19419414425362 (mod 79164837199872), clock 43, endpoint 69280963733 + 282429536481 z. -/
def route1454 : Chain :=
  ⟨⟨19419414425362, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19419414425362 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 2057761 (mod 8388608): B = 19419471048466 (mod 79164837199872), clock 43, endpoint 207843497225 + 847288609443 z. -/
def route1455 : Chain :=
  ⟨⟨19419471048466, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19419471048466 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 2058343 (mod 8388608): B = 19424963489554 (mod 79164837199872), clock 43, endpoint 23100253550 + 94143178827 z. -/
def route1456 : Chain :=
  ⟨⟨19424963489554, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19424963489554 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 2058712 (mod 8388608): B = 19428445810450 (mod 79164837199872), clock 43, endpoint 1871455974041 + 7625597484987 z. -/
def route1457 : Chain :=
  ⟨⟨19428445810450, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19428445810450 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 2058950 (mod 8388608): B = 19430691860242 (mod 79164837199872), clock 43, endpoint 7702355252 + 31381059609 z. -/
def route1458 : Chain :=
  ⟨⟨19430691860242, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19430691860242 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 2059298 (mod 8388608): B = 19433976000274 (mod 79164837199872), clock 43, endpoint 69332913803 + 282429536481 z. -/
def route1459 : Chain :=
  ⟨⟨19433976000274, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19433976000274 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 2059472 (mod 8388608): B = 19435618070290 (mod 79164837199872), clock 43, endpoint 69338772074 + 282429536481 z. -/
def route1460 : Chain :=
  ⟨⟨19435618070290, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19435618070290 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 2059774 (mod 8388608): B = 19438468099858 (mod 79164837199872), clock 43, endpoint 69348939878 + 282429536481 z. -/
def route1461 : Chain :=
  ⟨⟨19438468099858, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19438468099858 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 2059775 (mod 8388608): B = 19438477537042 (mod 79164837199872), clock 43, endpoint 69348973547 + 282429536481 z. -/
def route1462 : Chain :=
  ⟨⟨19438477537042, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19438477537042 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 2059809 (mod 8388608): B = 19438798401298 (mod 79164837199872), clock 43, endpoint 69350118266 + 282429536481 z. -/
def route1463 : Chain :=
  ⟨⟨19438798401298, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19438798401298 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 2059851 (mod 8388608): B = 19439194763026 (mod 79164837199872), clock 43, endpoint 7705725815 + 31381059609 z. -/
def route1464 : Chain :=
  ⟨⟨19439194763026, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19439194763026 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 2060111 (mod 8388608): B = 19441648430866 (mod 79164837199872), clock 43, endpoint 69360286070 + 282429536481 z. -/
def route1465 : Chain :=
  ⟨⟨19441648430866, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19441648430866 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 2060680 (mod 8388608): B = 19447018188562 (mod 79164837199872), clock 43, endpoint 208138329866 + 847288609443 z. -/
def route1466 : Chain :=
  ⟨⟨19447018188562, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19447018188562 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 2060854 (mod 8388608): B = 19448660258578 (mod 79164837199872), clock 43, endpoint 69385301561 + 282429536481 z. -/
def route1467 : Chain :=
  ⟨⟨19448660258578, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19448660258578 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 2061079 (mod 8388608): B = 19450783624978 (mod 79164837199872), clock 43, endpoint 208178630732 + 847288609443 z. -/
def route1468 : Chain :=
  ⟨⟨19450783624978, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19450783624978 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 2061255 (mod 8388608): B = 19452444569362 (mod 79164837199872), clock 43, endpoint 23132934173 + 94143178827 z. -/
def route1469 : Chain :=
  ⟨⟨19452444569362, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19452444569362 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 2061567 (mod 8388608): B = 19455388970770 (mod 79164837199872), clock 43, endpoint 208227921014 + 847288609443 z. -/
def route1470 : Chain :=
  ⟨⟨19455388970770, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19455388970770 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 2062114 (mod 8388608): B = 19460551110418 (mod 79164837199872), clock 43, endpoint 7714191503 + 31381059609 z. -/
def route1471 : Chain :=
  ⟨⟨19460551110418, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19460551110418 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 2062320 (mod 8388608): B = 19462495170322 (mod 79164837199872), clock 43, endpoint 208303977530 + 847288609443 z. -/
def route1472 : Chain :=
  ⟨⟨19462495170322, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19462495170322 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 2062873 (mod 8388608): B = 19467713933074 (mod 79164837199872), clock 43, endpoint 69453277706 + 282429536481 z. -/
def route1473 : Chain :=
  ⟨⟨19467713933074, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19467713933074 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 2063065 (mod 8388608): B = 19469525872402 (mod 79164837199872), clock 43, endpoint 7717749113 + 31381059609 z. -/
def route1474 : Chain :=
  ⟨⟨19469525872402, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19469525872402 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 2063193 (mod 8388608): B = 19470733831954 (mod 79164837199872), clock 43, endpoint 7718227949 + 31381059609 z. -/
def route1475 : Chain :=
  ⟨⟨19470733831954, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19470733831954 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 2063336 (mod 8388608): B = 19472083349266 (mod 79164837199872), clock 43, endpoint 69468866093 + 282429536481 z. -/
def route1476 : Chain :=
  ⟨⟨19472083349266, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19472083349266 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 2063680 (mod 8388608): B = 19475329740562 (mod 79164837199872), clock 43, endpoint 7720049774 + 31381059609 z. -/
def route1477 : Chain :=
  ⟨⟨19475329740562, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19475329740562 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 2063798 (mod 8388608): B = 19476443328274 (mod 79164837199872), clock 43, endpoint 23161473605 + 94143178827 z. -/
def route1478 : Chain :=
  ⟨⟨19476443328274, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19476443328274 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 2063849 (mod 8388608): B = 19476924624658 (mod 79164837199872), clock 43, endpoint 69486137894 + 282429536481 z. -/
def route1479 : Chain :=
  ⟨⟨19476924624658, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19476924624658 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 2063901 (mod 8388608): B = 19477415358226 (mod 79164837199872), clock 43, endpoint 23162629547 + 94143178827 z. -/
def route1480 : Chain :=
  ⟨⟨19477415358226, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19477415358226 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 2064718 (mod 8388608): B = 19485125537554 (mod 79164837199872), clock 43, endpoint 69515395580 + 282429536481 z. -/
def route1481 : Chain :=
  ⟨⟨19485125537554, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19485125537554 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 2065168 (mod 8388608): B = 19489372270354 (mod 79164837199872), clock 43, endpoint 208591638839 + 847288609443 z. -/
def route1482 : Chain :=
  ⟨⟨19489372270354, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19489372270354 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 2065436 (mod 8388608): B = 19491901435666 (mod 79164837199872), clock 43, endpoint 69539569364 + 282429536481 z. -/
def route1483 : Chain :=
  ⟨⟨19491901435666, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19491901435666 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 2065472 (mod 8388608): B = 19492241174290 (mod 79164837199872), clock 43, endpoint 23180260475 + 94143178827 z. -/
def route1484 : Chain :=
  ⟨⟨19492241174290, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19492241174290 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 2066443 (mod 8388608): B = 19501404679954 (mod 79164837199872), clock 43, endpoint 23191157756 + 94143178827 z. -/
def route1485 : Chain :=
  ⟨⟨19501404679954, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19501404679954 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 2066492 (mod 8388608): B = 19501867101970 (mod 79164837199872), clock 43, endpoint 69575123009 + 282429536481 z. -/
def route1486 : Chain :=
  ⟨⟨19501867101970, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19501867101970 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 2066717 (mod 8388608): B = 19503990468370 (mod 79164837199872), clock 43, endpoint 69582698360 + 282429536481 z. -/
def route1487 : Chain :=
  ⟨⟨19503990468370, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19503990468370 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 2066755 (mod 8388608): B = 19504349081362 (mod 79164837199872), clock 43, endpoint 23194659251 + 94143178827 z. -/
def route1488 : Chain :=
  ⟨⟨19504349081362, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19504349081362 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 2066910 (mod 8388608): B = 19505811844882 (mod 79164837199872), clock 43, endpoint 69589196327 + 282429536481 z. -/
def route1489 : Chain :=
  ⟨⟨19505811844882, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19505811844882 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 2067347 (mod 8388608): B = 19509935894290 (mod 79164837199872), clock 43, endpoint 23201303114 + 94143178827 z. -/
def route1490 : Chain :=
  ⟨⟨19509935894290, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19509935894290 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 2067542 (mod 8388608): B = 19511776145170 (mod 79164837199872), clock 43, endpoint 208831423934 + 847288609443 z. -/
def route1491 : Chain :=
  ⟨⟨19511776145170, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19511776145170 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 2067869 (mod 8388608): B = 19514862104338 (mod 79164837199872), clock 43, endpoint 208864452467 + 847288609443 z. -/
def route1492 : Chain :=
  ⟨⟨19514862104338, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19514862104338 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 2068130 (mod 8388608): B = 19517325209362 (mod 79164837199872), clock 43, endpoint 69630271562 + 282429536481 z. -/
def route1493 : Chain :=
  ⟨⟨19517325209362, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19517325209362 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 2068173 (mod 8388608): B = 19517731008274 (mod 79164837199872), clock 43, endpoint 2578952567 + 10460353203 z. -/
def route1494 : Chain :=
  ⟨⟨19517731008274, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19517731008274 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 2068626 (mod 8388608): B = 19522006052626 (mod 79164837199872), clock 43, endpoint 7738552334 + 31381059609 z. -/
def route1495 : Chain :=
  ⟨⟨19522006052626, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19522006052626 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 2069027 (mod 8388608): B = 19525790363410 (mod 79164837199872), clock 43, endpoint 208981415873 + 847288609443 z. -/
def route1496 : Chain :=
  ⟨⟨19525790363410, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19525790363410 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 2069172 (mod 8388608): B = 19527158755090 (mod 79164837199872), clock 43, endpoint 626988184652 + 2541865828329 z. -/
def route1497 : Chain :=
  ⟨⟨19527158755090, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19527158755090 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 2069538 (mod 8388608): B = 19530612764434 (mod 79164837199872), clock 43, endpoint 209033029262 + 847288609443 z. -/
def route1498 : Chain :=
  ⟨⟨19530612764434, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19530612764434 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 2069568 (mod 8388608): B = 19530895879954 (mod 79164837199872), clock 43, endpoint 7742076275 + 31381059609 z. -/
def route1499 : Chain :=
  ⟨⟨19530895879954, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19530895879954 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 2069700 (mod 8388608): B = 19532141588242 (mod 79164837199872), clock 43, endpoint 209049392018 + 847288609443 z. -/
def route1500 : Chain :=
  ⟨⟨19532141588242, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19532141588242 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 2069995 (mod 8388608): B = 19534925557522 (mod 79164837199872), clock 43, endpoint 23231020934 + 94143178827 z. -/
def route1501 : Chain :=
  ⟨⟨19534925557522, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19534925557522 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 2071271 (mod 8388608): B = 19546967404306 (mod 79164837199872), clock 43, endpoint 7748447051 + 31381059609 z. -/
def route1502 : Chain :=
  ⟨⟨19546967404306, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19546967404306 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 2071593 (mod 8388608): B = 19550006177554 (mod 79164837199872), clock 43, endpoint 209240593868 + 847288609443 z. -/
def route1503 : Chain :=
  ⟨⟨19550006177554, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19550006177554 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 2071730 (mod 8388608): B = 19551299071762 (mod 79164837199872), clock 43, endpoint 69751477169 + 282429536481 z. -/
def route1504 : Chain :=
  ⟨⟨19551299071762, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19551299071762 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 2072153 (mod 8388608): B = 19555291000594 (mod 79164837199872), clock 43, endpoint 23255239610 + 94143178827 z. -/
def route1505 : Chain :=
  ⟨⟨19555291000594, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19555291000594 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 2072423 (mod 8388608): B = 19557839040274 (mod 79164837199872), clock 43, endpoint 7752756584 + 31381059609 z. -/
def route1506 : Chain :=
  ⟨⟨19557839040274, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19557839040274 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 2072489 (mod 8388608): B = 19558461894418 (mod 79164837199872), clock 43, endpoint 2584334495 + 10460353203 z. -/
def route1507 : Chain :=
  ⟨⟨19558461894418, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19558461894418 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 2072944 (mod 8388608): B = 19562755813138 (mod 79164837199872), clock 43, endpoint 69792350393 + 282429536481 z. -/
def route1508 : Chain :=
  ⟨⟨19562755813138, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19562755813138 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 2073083 (mod 8388608): B = 19564067581714 (mod 79164837199872), clock 43, endpoint 69797030276 + 282429536481 z. -/
def route1509 : Chain :=
  ⟨⟨19564067581714, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19564067581714 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 2073646 (mod 8388608): B = 19569380716306 (mod 79164837199872), clock 43, endpoint 209447956460 + 847288609443 z. -/
def route1510 : Chain :=
  ⟨⟨19569380716306, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19569380716306 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 2074104 (mod 8388608): B = 19573702946578 (mod 79164837199872), clock 43, endpoint 23277135179 + 94143178827 z. -/
def route1511 : Chain :=
  ⟨⟨19573702946578, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19573702946578 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 2074207 (mod 8388608): B = 19574674976530 (mod 79164837199872), clock 43, endpoint 2586476792 + 10460353203 z. -/
def route1512 : Chain :=
  ⟨⟨19574674976530, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19574674976530 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 2074311 (mod 8388608): B = 19575656443666 (mod 79164837199872), clock 43, endpoint 23279458286 + 94143178827 z. -/
def route1513 : Chain :=
  ⟨⟨19575656443666, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19575656443666 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 2074414 (mod 8388608): B = 19576628473618 (mod 79164837199872), clock 43, endpoint 23280614228 + 94143178827 z. -/
def route1514 : Chain :=
  ⟨⟨19576628473618, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19576628473618 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 2074551 (mod 8388608): B = 19577921367826 (mod 79164837199872), clock 43, endpoint 209539365689 + 847288609443 z. -/
def route1515 : Chain :=
  ⟨⟨19577921367826, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19577921367826 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 2074552 (mod 8388608): B = 19577930805010 (mod 79164837199872), clock 43, endpoint 7760720990 + 31381059609 z. -/
def route1516 : Chain :=
  ⟨⟨19577930805010, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19577930805010 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 2075038 (mod 8388608): B = 19582517276434 (mod 79164837199872), clock 43, endpoint 209588554964 + 847288609443 z. -/
def route1517 : Chain :=
  ⟨⟨19582517276434, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19582517276434 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 2075091 (mod 8388608): B = 19583017447186 (mod 79164837199872), clock 43, endpoint 69864636071 + 282429536481 z. -/
def route1518 : Chain :=
  ⟨⟨19583017447186, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19583017447186 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 2075355 (mod 8388608): B = 19585508863762 (mod 79164837199872), clock 43, endpoint 23291174828 + 94143178827 z. -/
def route1519 : Chain :=
  ⟨⟨19585508863762, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19585508863762 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 2075377 (mod 8388608): B = 19585716481810 (mod 79164837199872), clock 43, endpoint 7763807243 + 31381059609 z. -/
def route1520 : Chain :=
  ⟨⟨19585716481810, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19585716481810 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 2076031 (mod 8388608): B = 19591888400146 (mod 79164837199872), clock 43, endpoint 69896284202 + 282429536481 z. -/
def route1521 : Chain :=
  ⟨⟨19591888400146, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19591888400146 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 2076074 (mod 8388608): B = 19592294199058 (mod 79164837199872), clock 43, endpoint 7766414660 + 31381059609 z. -/
def route1522 : Chain :=
  ⟨⟨19592294199058, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19592294199058 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 2076286 (mod 8388608): B = 19594294882066 (mod 79164837199872), clock 43, endpoint 69904869599 + 282429536481 z. -/
def route1523 : Chain :=
  ⟨⟨19594294882066, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19594294882066 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 2076379 (mod 8388608): B = 19595172540178 (mod 79164837199872), clock 43, endpoint 69908000744 + 282429536481 z. -/
def route1524 : Chain :=
  ⟨⟨19595172540178, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19595172540178 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 2076607 (mod 8388608): B = 19597324218130 (mod 79164837199872), clock 43, endpoint 23305225700 + 94143178827 z. -/
def route1525 : Chain :=
  ⟨⟨19597324218130, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19597324218130 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 2076666 (mod 8388608): B = 19597881011986 (mod 79164837199872), clock 43, endpoint 7768629281 + 31381059609 z. -/
def route1526 : Chain :=
  ⟨⟨19597881011986, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19597881011986 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 2076895 (mod 8388608): B = 19600042127122 (mod 79164837199872), clock 43, endpoint 209776120643 + 847288609443 z. -/
def route1527 : Chain :=
  ⟨⟨19600042127122, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19600042127122 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 2077006 (mod 8388608): B = 19601089654546 (mod 79164837199872), clock 43, endpoint 69929110721 + 282429536481 z. -/
def route1528 : Chain :=
  ⟨⟨19601089654546, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19601089654546 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 2077050 (mod 8388608): B = 19601504890642 (mod 79164837199872), clock 43, endpoint 863340644 + 3486784401 z. -/
def route1529 : Chain :=
  ⟨⟨19601504890642, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19601504890642 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 2077167 (mod 8388608): B = 19602609041170 (mod 79164837199872), clock 43, endpoint 2590167827 + 10460353203 z. -/
def route1530 : Chain :=
  ⟨⟨19602609041170, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19602609041170 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 2077756 (mod 8388608): B = 19608167542546 (mod 79164837199872), clock 43, endpoint 23318120630 + 94143178827 z. -/
def route1531 : Chain :=
  ⟨⟨19608167542546, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19608167542546 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 2078034 (mod 8388608): B = 19610791079698 (mod 79164837199872), clock 43, endpoint 23321240552 + 94143178827 z. -/
def route1532 : Chain :=
  ⟨⟨19610791079698, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19610791079698 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 2078140 (mod 8388608): B = 19611791421202 (mod 79164837199872), clock 43, endpoint 23322430163 + 94143178827 z. -/
def route1533 : Chain :=
  ⟨⟨19611791421202, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19611791421202 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 2078337 (mod 8388608): B = 19613650546450 (mod 79164837199872), clock 43, endpoint 7774880348 + 31381059609 z. -/
def route1534 : Chain :=
  ⟨⟨19613650546450, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19613650546450 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 2079009 (mod 8388608): B = 19619992334098 (mod 79164837199872), clock 43, endpoint 23332182725 + 94143178827 z. -/
def route1535 : Chain :=
  ⟨⟨19619992334098, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19619992334098 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 2079346 (mod 8388608): B = 19623172665106 (mod 79164837199872), clock 43, endpoint 7778654930 + 31381059609 z. -/
def route1536 : Chain :=
  ⟨⟨19623172665106, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19623172665106 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 2079706 (mod 8388608): B = 19626570051346 (mod 79164837199872), clock 43, endpoint 23340004976 + 94143178827 z. -/
def route1537 : Chain :=
  ⟨⟨19626570051346, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19626570051346 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 2081369 (mod 8388608): B = 19642264088338 (mod 79164837199872), clock 43, endpoint 2595407600 + 10460353203 z. -/
def route1538 : Chain :=
  ⟨⟨19642264088338, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19642264088338 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 2081401 (mod 8388608): B = 19642566078226 (mod 79164837199872), clock 43, endpoint 2595447503 + 10460353203 z. -/
def route1539 : Chain :=
  ⟨⟨19642566078226, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19642566078226 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 2081536 (mod 8388608): B = 19643840098066 (mod 79164837199872), clock 43, endpoint 210244883330 + 847288609443 z. -/
def route1540 : Chain :=
  ⟨⟨19643840098066, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19643840098066 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 2081725 (mod 8388608): B = 19645623725842 (mod 79164837199872), clock 43, endpoint 23362663691 + 94143178827 z. -/
def route1541 : Chain :=
  ⟨⟨19645623725842, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19645623725842 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 2081889 (mod 8388608): B = 19647171424018 (mod 79164837199872), clock 43, endpoint 7788168074 + 31381059609 z. -/
def route1542 : Chain :=
  ⟨⟨19647171424018, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19647171424018 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 2082077 (mod 8388608): B = 19648945614610 (mod 79164837199872), clock 43, endpoint 23366614097 + 94143178827 z. -/
def route1543 : Chain :=
  ⟨⟨19648945614610, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19648945614610 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 2082244 (mod 8388608): B = 19650521624338 (mod 79164837199872), clock 43, endpoint 210316394639 + 847288609443 z. -/
def route1544 : Chain :=
  ⟨⟨19650521624338, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19650521624338 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 2082249 (mod 8388608): B = 19650568810258 (mod 79164837199872), clock 43, endpoint 23368544408 + 94143178827 z. -/
def route1545 : Chain :=
  ⟨⟨19650568810258, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19650568810258 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 2082620 (mod 8388608): B = 19654070005522 (mod 79164837199872), clock 43, endpoint 210354372395 + 847288609443 z. -/
def route1546 : Chain :=
  ⟨⟨19654070005522, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19654070005522 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 2082664 (mod 8388608): B = 19654485241618 (mod 79164837199872), clock 43, endpoint 23373201845 + 94143178827 z. -/
def route1547 : Chain :=
  ⟨⟨19654485241618, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19654485241618 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 2083217 (mod 8388608): B = 19659704004370 (mod 79164837199872), clock 43, endpoint 70138224062 + 282429536481 z. -/
def route1548 : Chain :=
  ⟨⟨19659704004370, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19659704004370 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 2083258 (mod 8388608): B = 19660090928914 (mod 79164837199872), clock 43, endpoint 23379868154 + 94143178827 z. -/
def route1549 : Chain :=
  ⟨⟨19660090928914, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19660090928914 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 2083283 (mod 8388608): B = 19660326858514 (mod 79164837199872), clock 43, endpoint 70140446165 + 282429536481 z. -/
def route1550 : Chain :=
  ⟨⟨19660326858514, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19660326858514 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 2083823 (mod 8388608): B = 19665422937874 (mod 79164837199872), clock 43, endpoint 7795403003 + 31381059609 z. -/
def route1551 : Chain :=
  ⟨⟨19665422937874, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19665422937874 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 2083987 (mod 8388608): B = 19666970636050 (mod 79164837199872), clock 43, endpoint 23388049532 + 94143178827 z. -/
def route1552 : Chain :=
  ⟨⟨19666970636050, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19666970636050 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 2083998 (mod 8388608): B = 19667074445074 (mod 79164837199872), clock 43, endpoint 631480670504 + 2541865828329 z. -/
def route1553 : Chain :=
  ⟨⟨19667074445074, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19667074445074 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 2084002 (mod 8388608): B = 19667112193810 (mod 79164837199872), clock 43, endpoint 631481882564 + 2541865828329 z. -/
def route1554 : Chain :=
  ⟨⟨19667112193810, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19667112193810 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 2084038 (mod 8388608): B = 19667451932434 (mod 79164837199872), clock 43, endpoint 70165865675 + 282429536481 z. -/
def route1555 : Chain :=
  ⟨⟨19667451932434, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19667451932434 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 2084130 (mod 8388608): B = 19668320153362 (mod 79164837199872), clock 43, endpoint 23389654385 + 94143178827 z. -/
def route1556 : Chain :=
  ⟨⟨19668320153362, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19668320153362 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 2084142 (mod 8388608): B = 19668433399570 (mod 79164837199872), clock 43, endpoint 70169367170 + 282429536481 z. -/
def route1557 : Chain :=
  ⟨⟨19668433399570, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19668433399570 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 2084219 (mod 8388608): B = 19669160062738 (mod 79164837199872), clock 43, endpoint 7796884403 + 31381059609 z. -/
def route1558 : Chain :=
  ⟨⟨19669160062738, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19669160062738 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 2084606 (mod 8388608): B = 19672812252946 (mod 79164837199872), clock 43, endpoint 70184989226 + 282429536481 z. -/
def route1559 : Chain :=
  ⟨⟨19672812252946, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19672812252946 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 2084607 (mod 8388608): B = 19672821690130 (mod 79164837199872), clock 43, endpoint 7798335878 + 31381059609 z. -/
def route1560 : Chain :=
  ⟨⟨19672821690130, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19672821690130 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 2084630 (mod 8388608): B = 19673038745362 (mod 79164837199872), clock 43, endpoint 70185797264 + 282429536481 z. -/
def route1561 : Chain :=
  ⟨⟨19673038745362, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19673038745362 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 2084786 (mod 8388608): B = 19674510946066 (mod 79164837199872), clock 43, endpoint 210573148520 + 847288609443 z. -/
def route1562 : Chain :=
  ⟨⟨19674510946066, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19674510946066 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 2085034 (mod 8388608): B = 19676851367698 (mod 79164837199872), clock 43, endpoint 23399799743 + 94143178827 z. -/
def route1563 : Chain :=
  ⟨⟨19676851367698, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19676851367698 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 2085085 (mod 8388608): B = 19677332664082 (mod 79164837199872), clock 43, endpoint 70201116308 + 282429536481 z. -/
def route1564 : Chain :=
  ⟨⟨19677332664082, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19677332664082 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 2085198 (mod 8388608): B = 19678399065874 (mod 79164837199872), clock 43, endpoint 70204920815 + 282429536481 z. -/
def route1565 : Chain :=
  ⟨⟨19678399065874, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19678399065874 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 2085199 (mod 8388608): B = 19678408503058 (mod 79164837199872), clock 43, endpoint 7800550499 + 31381059609 z. -/
def route1566 : Chain :=
  ⟨⟨19678408503058, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19678408503058 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 2085291 (mod 8388608): B = 19679276723986 (mod 79164837199872), clock 43, endpoint 70208051960 + 282429536481 z. -/
def route1567 : Chain :=
  ⟨⟨19679276723986, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19679276723986 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 2085391 (mod 8388608): B = 19680220442386 (mod 79164837199872), clock 43, endpoint 23403806261 + 94143178827 z. -/
def route1568 : Chain :=
  ⟨⟨19680220442386, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19680220442386 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 2086033 (mod 8388608): B = 19686279114514 (mod 79164837199872), clock 43, endpoint 70233033782 + 282429536481 z. -/
def route1569 : Chain :=
  ⟨⟨19686279114514, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19686279114514 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 2086352 (mod 8388608): B = 19689289576210 (mod 79164837199872), clock 43, endpoint 210731321837 + 847288609443 z. -/
def route1570 : Chain :=
  ⟨⟨19689289576210, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19689289576210 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 2087625 (mod 8388608): B = 19701303111442 (mod 79164837199872), clock 43, endpoint 70286633597 + 282429536481 z. -/
def route1571 : Chain :=
  ⟨⟨19701303111442, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19701303111442 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 2087679 (mod 8388608): B = 19701812719378 (mod 79164837199872), clock 43, endpoint 23429483894 + 94143178827 z. -/
def route1572 : Chain :=
  ⟨⟨19701812719378, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19701812719378 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 2087785 (mod 8388608): B = 19702813060882 (mod 79164837199872), clock 43, endpoint 2603408168 + 10460353203 z. -/
def route1573 : Chain :=
  ⟨⟨19702813060882, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19702813060882 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 2087796 (mod 8388608): B = 19702916869906 (mod 79164837199872), clock 43, endpoint 632631517751 + 2541865828329 z. -/
def route1574 : Chain :=
  ⟨⟨19702916869906, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19702916869906 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 2087971 (mod 8388608): B = 19704568377106 (mod 79164837199872), clock 43, endpoint 70298282801 + 282429536481 z. -/
def route1575 : Chain :=
  ⟨⟨19704568377106, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19704568377106 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 2088390 (mod 8388608): B = 19708522557202 (mod 79164837199872), clock 43, endpoint 210937169360 + 847288609443 z. -/
def route1576 : Chain :=
  ⟨⟨19708522557202, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19708522557202 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 2088596 (mod 8388608): B = 19710466617106 (mod 79164837199872), clock 43, endpoint 210957976322 + 847288609443 z. -/
def route1577 : Chain :=
  ⟨⟨19710466617106, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19710466617106 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 2088703 (mod 8388608): B = 19711476395794 (mod 79164837199872), clock 43, endpoint 70322927942 + 282429536481 z. -/
def route1578 : Chain :=
  ⟨⟨19711476395794, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19711476395794 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 2088723 (mod 8388608): B = 19711665139474 (mod 79164837199872), clock 43, endpoint 23441200436 + 94143178827 z. -/
def route1579 : Chain :=
  ⟨⟨19711665139474, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19711665139474 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 2089067 (mod 8388608): B = 19714911530770 (mod 79164837199872), clock 43, endpoint 1899049945718 + 7625597484987 z. -/
def route1580 : Chain :=
  ⟨⟨19714911530770, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19714911530770 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 2089290 (mod 8388608): B = 19717016022802 (mod 79164837199872), clock 43, endpoint 23447563730 + 94143178827 z. -/
def route1581 : Chain :=
  ⟨⟨19717016022802, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19717016022802 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 2089348 (mod 8388608): B = 19717563379474 (mod 79164837199872), clock 43, endpoint 23448214649 + 94143178827 z. -/
def route1582 : Chain :=
  ⟨⟨19717563379474, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19717563379474 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 2089659 (mod 8388608): B = 19720498343698 (mod 79164837199872), clock 43, endpoint 1899588098621 + 7625597484987 z. -/
def route1583 : Chain :=
  ⟨⟨19720498343698, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19720498343698 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 2089723 (mod 8388608): B = 19721102323474 (mod 79164837199872), clock 43, endpoint 70357269530 + 282429536481 z. -/
def route1584 : Chain :=
  ⟨⟨19721102323474, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19721102323474 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 2089728 (mod 8388608): B = 19721149509394 (mod 79164837199872), clock 43, endpoint 1899650822510 + 7625597484987 z. -/
def route1585 : Chain :=
  ⟨⟨19721149509394, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19721149509394 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 2089945 (mod 8388608): B = 19723197378322 (mod 79164837199872), clock 43, endpoint 23454914627 + 94143178827 z. -/
def route1586 : Chain :=
  ⟨⟨19723197378322, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19723197378322 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 2090222 (mod 8388608): B = 19725811478290 (mod 79164837199872), clock 43, endpoint 23458023326 + 94143178827 z. -/
def route1587 : Chain :=
  ⟨⟨19725811478290, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19725811478290 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 2090375 (mod 8388608): B = 19727255367442 (mod 79164837199872), clock 43, endpoint 70379221214 + 282429536481 z. -/
def route1588 : Chain :=
  ⟨⟨19727255367442, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19727255367442 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 2090427 (mod 8388608): B = 19727746101010 (mod 79164837199872), clock 43, endpoint 23460323987 + 94143178827 z. -/
def route1589 : Chain :=
  ⟨⟨19727746101010, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19727746101010 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 2090791 (mod 8388608): B = 19731181235986 (mod 79164837199872), clock 43, endpoint 70393227194 + 282429536481 z. -/
def route1590 : Chain :=
  ⟨⟨19731181235986, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19731181235986 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 2090912 (mod 8388608): B = 19732323135250 (mod 79164837199872), clock 43, endpoint 211191903146 + 847288609443 z. -/
def route1591 : Chain :=
  ⟨⟨19732323135250, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19732323135250 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 2091555 (mod 8388608): B = 19738391244562 (mod 79164837199872), clock 43, endpoint 211256849150 + 847288609443 z. -/
def route1592 : Chain :=
  ⟨⟨19738391244562, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19738391244562 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 2091742 (mod 8388608): B = 19740155997970 (mod 79164837199872), clock 43, endpoint 70425245675 + 282429536481 z. -/
def route1593 : Chain :=
  ⟨⟨19740155997970, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19740155997970 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 2091870 (mod 8388608): B = 19741363957522 (mod 79164837199872), clock 43, endpoint 70429555208 + 282429536481 z. -/
def route1594 : Chain :=
  ⟨⟨19741363957522, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19741363957522 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 2091916 (mod 8388608): B = 19741798067986 (mod 79164837199872), clock 43, endpoint 70431103946 + 282429536481 z. -/
def route1595 : Chain :=
  ⟨⟨19741798067986, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19741798067986 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 2092270 (mod 8388608): B = 19745138831122 (mod 79164837199872), clock 43, endpoint 211329067493 + 847288609443 z. -/
def route1596 : Chain :=
  ⟨⟨19745138831122, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19745138831122 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 2092587 (mod 8388608): B = 19748130418450 (mod 79164837199872), clock 43, endpoint 23484565109 + 94143178827 z. -/
def route1597 : Chain :=
  ⟨⟨19748130418450, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19748130418450 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 2092829 (mod 8388608): B = 19750414216978 (mod 79164837199872), clock 43, endpoint 23487281012 + 94143178827 z. -/
def route1598 : Chain :=
  ⟨⟨19750414216978, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19750414216978 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 2093067 (mod 8388608): B = 19752660266770 (mod 79164837199872), clock 43, endpoint 7829984009 + 31381059609 z. -/
def route1599 : Chain :=
  ⟨⟨19752660266770, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19752660266770 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 2093362 (mod 8388608): B = 19755444236050 (mod 79164837199872), clock 43, endpoint 634318093784 + 2541865828329 z. -/
def route1600 : Chain :=
  ⟨⟨19755444236050, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19755444236050 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 2093376 (mod 8388608): B = 19755576356626 (mod 79164837199872), clock 43, endpoint 7831139951 + 31381059609 z. -/
def route1601 : Chain :=
  ⟨⟨19755576356626, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19755576356626 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 2093725 (mod 8388608): B = 19758869933842 (mod 79164837199872), clock 43, endpoint 2610815177 + 10460353203 z. -/
def route1602 : Chain :=
  ⟨⟨19758869933842, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19758869933842 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 2093758 (mod 8388608): B = 19759181360914 (mod 79164837199872), clock 43, endpoint 7832568980 + 31381059609 z. -/
def route1603 : Chain :=
  ⟨⟨19759181360914, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19759181360914 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 2093844 (mod 8388608): B = 19759992958738 (mod 79164837199872), clock 43, endpoint 634464146540 + 2541865828329 z. -/
def route1604 : Chain :=
  ⟨⟨19759992958738, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19759992958738 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 2094041 (mod 8388608): B = 19761852083986 (mod 79164837199872), clock 43, endpoint 7833627659 + 31381059609 z. -/
def route1605 : Chain :=
  ⟨⟨19761852083986, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19761852083986 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 2094068 (mod 8388608): B = 19762106887954 (mod 79164837199872), clock 43, endpoint 211510673894 + 847288609443 z. -/
def route1606 : Chain :=
  ⟨⟨19762106887954, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19762106887954 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 2094099 (mod 8388608): B = 19762399440658 (mod 79164837199872), clock 43, endpoint 70504601681 + 282429536481 z. -/
def route1607 : Chain :=
  ⟨⟨19762399440658, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19762399440658 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 2094100 (mod 8388608): B = 19762408877842 (mod 79164837199872), clock 43, endpoint 211513906043 + 847288609443 z. -/
def route1608 : Chain :=
  ⟨⟨19762408877842, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19762408877842 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 2094115 (mod 8388608): B = 19762550435602 (mod 79164837199872), clock 43, endpoint 211515421115 + 847288609443 z. -/
def route1609 : Chain :=
  ⟨⟨19762550435602, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19762550435602 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 2094705 (mod 8388608): B = 19768118374162 (mod 79164837199872), clock 43, endpoint 70525004624 + 282429536481 z. -/
def route1610 : Chain :=
  ⟨⟨19768118374162, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19768118374162 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 2094875 (mod 8388608): B = 19769722695442 (mod 79164837199872), clock 43, endpoint 70530728222 + 282429536481 z. -/
def route1611 : Chain :=
  ⟨⟨19769722695442, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19769722695442 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 2094945 (mod 8388608): B = 19770383298322 (mod 79164837199872), clock 43, endpoint 70533084998 + 282429536481 z. -/
def route1612 : Chain :=
  ⟨⟨19770383298322, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19770383298322 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 2095254 (mod 8388608): B = 19773299388178 (mod 79164837199872), clock 43, endpoint 7838165387 + 31381059609 z. -/
def route1613 : Chain :=
  ⟨⟨19773299388178, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19773299388178 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 2095440 (mod 8388608): B = 19775054704402 (mod 79164837199872), clock 43, endpoint 23516583590 + 94143178827 z. -/
def route1614 : Chain :=
  ⟨⟨19775054704402, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19775054704402 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 2095849 (mod 8388608): B = 19778914512658 (mod 79164837199872), clock 43, endpoint 7840391231 + 31381059609 z. -/
def route1615 : Chain :=
  ⟨⟨19778914512658, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19778914512658 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 2096163 (mod 8388608): B = 19781877788434 (mod 79164837199872), clock 43, endpoint 70574092895 + 282429536481 z. -/
def route1616 : Chain :=
  ⟨⟨19781877788434, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19781877788434 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 2096326 (mod 8388608): B = 19783416049426 (mod 79164837199872), clock 43, endpoint 70579580816 + 282429536481 z. -/
def route1617 : Chain :=
  ⟨⟨19783416049426, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19783416049426 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 2097218 (mod 8388608): B = 19791834017554 (mod 79164837199872), clock 43, endpoint 23536537625 + 94143178827 z. -/
def route1618 : Chain :=
  ⟨⟨19791834017554, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19791834017554 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 2097393 (mod 8388608): B = 19793485524754 (mod 79164837199872), clock 43, endpoint 23538501605 + 94143178827 z. -/
def route1619 : Chain :=
  ⟨⟨19793485524754, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19793485524754 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 2097404 (mod 8388608): B = 19793589333778 (mod 79164837199872), clock 43, endpoint 635542876451 + 2541865828329 z. -/
def route1620 : Chain :=
  ⟨⟨19793589333778, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19793589333778 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 2097441 (mod 8388608): B = 19793938509586 (mod 79164837199872), clock 43, endpoint 70617120887 + 282429536481 z. -/
def route1621 : Chain :=
  ⟨⟨19793938509586, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19793938509586 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 2097520 (mod 8388608): B = 19794684047122 (mod 79164837199872), clock 43, endpoint 635578026077 + 2541865828329 z. -/
def route1622 : Chain :=
  ⟨⟨19794684047122, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19794684047122 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 2097584 (mod 8388608): B = 19795288026898 (mod 79164837199872), clock 43, endpoint 211865806325 + 847288609443 z. -/
def route1623 : Chain :=
  ⟨⟨19795288026898, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19795288026898 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 2097705 (mod 8388608): B = 19796429926162 (mod 79164837199872), clock 43, endpoint 23542003100 + 94143178827 z. -/
def route1624 : Chain :=
  ⟨⟨19796429926162, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19796429926162 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 2098008 (mod 8388608): B = 19799289392914 (mod 79164837199872), clock 43, endpoint 70636210769 + 282429536481 z. -/
def route1625 : Chain :=
  ⟨⟨19799289392914, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19799289392914 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 2098030 (mod 8388608): B = 19799497010962 (mod 79164837199872), clock 43, endpoint 211910854409 + 847288609443 z. -/
def route1626 : Chain :=
  ⟨⟨19799497010962, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19799497010962 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 2098109 (mod 8388608): B = 19800242548498 (mod 79164837199872), clock 43, endpoint 7848845696 + 31381059609 z. -/
def route1627 : Chain :=
  ⟨⟨19800242548498, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19800242548498 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 2098118 (mod 8388608): B = 19800327483154 (mod 79164837199872), clock 43, endpoint 211919742821 + 847288609443 z. -/
def route1628 : Chain :=
  ⟨⟨19800327483154, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19800327483154 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 2098119 (mod 8388608): B = 19800336920338 (mod 79164837199872), clock 43, endpoint 211919843828 + 847288609443 z. -/
def route1629 : Chain :=
  ⟨⟨19800336920338, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19800336920338 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 2098292 (mod 8388608): B = 19801969553170 (mod 79164837199872), clock 43, endpoint 211937317634 + 847288609443 z. -/
def route1630 : Chain :=
  ⟨⟨19801969553170, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19801969553170 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 2098539 (mod 8388608): B = 19804300537618 (mod 79164837199872), clock 43, endpoint 211962265796 + 847288609443 z. -/
def route1631 : Chain :=
  ⟨⟨19804300537618, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19804300537618 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 2098771 (mod 8388608): B = 19806489964306 (mod 79164837199872), clock 43, endpoint 7851322181 + 31381059609 z. -/
def route1632 : Chain :=
  ⟨⟨19806489964306, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19806489964306 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 2099369 (mod 8388608): B = 19812133400338 (mod 79164837199872), clock 43, endpoint 7853559248 + 31381059609 z. -/
def route1633 : Chain :=
  ⟨⟨19812133400338, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19812133400338 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 2099443 (mod 8388608): B = 19812831751954 (mod 79164837199872), clock 43, endpoint 23561508224 + 94143178827 z. -/
def route1634 : Chain :=
  ⟨⟨19812831751954, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19812831751954 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 2099465 (mod 8388608): B = 19813039370002 (mod 79164837199872), clock 43, endpoint 70685265377 + 282429536481 z. -/
def route1635 : Chain :=
  ⟨⟨19813039370002, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19813039370002 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 2099492 (mod 8388608): B = 19813294173970 (mod 79164837199872), clock 43, endpoint 212058523241 + 847288609443 z. -/
def route1636 : Chain :=
  ⟨⟨19813294173970, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19813294173970 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 2099888 (mod 8388608): B = 19817031298834 (mod 79164837199872), clock 43, endpoint 70699507031 + 282429536481 z. -/
def route1637 : Chain :=
  ⟨⟨19817031298834, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19817031298834 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 2099896 (mod 8388608): B = 19817106796306 (mod 79164837199872), clock 43, endpoint 23566592126 + 94143178827 z. -/
def route1638 : Chain :=
  ⟨⟨19817106796306, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19817106796306 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 2099963 (mod 8388608): B = 19817739087634 (mod 79164837199872), clock 43, endpoint 212106096443 + 847288609443 z. -/
def route1639 : Chain :=
  ⟨⟨19817739087634, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19817739087634 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 2101010 (mod 8388608): B = 19827619819282 (mod 79164837199872), clock 43, endpoint 23579094260 + 94143178827 z. -/
def route1640 : Chain :=
  ⟨⟨19827619819282, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19827619819282 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 2101367 (mod 8388608): B = 19830988893970 (mod 79164837199872), clock 43, endpoint 212247907004 + 847288609443 z. -/
def route1641 : Chain :=
  ⟨⟨19830988893970, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19830988893970 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 2101907 (mod 8388608): B = 19836084973330 (mod 79164837199872), clock 43, endpoint 70767483176 + 282429536481 z. -/
def route1642 : Chain :=
  ⟨⟨19836084973330, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19836084973330 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 2101988 (mod 8388608): B = 19836849385234 (mod 79164837199872), clock 43, endpoint 70770210302 + 282429536481 z. -/
def route1643 : Chain :=
  ⟨⟨19836849385234, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19836849385234 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 2102123 (mod 8388608): B = 19838123405074 (mod 79164837199872), clock 43, endpoint 636972799610 + 2541865828329 z. -/
def route1644 : Chain :=
  ⟨⟨19838123405074, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19838123405074 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 2102194 (mod 8388608): B = 19838793445138 (mod 79164837199872), clock 43, endpoint 23592381986 + 94143178827 z. -/
def route1645 : Chain :=
  ⟨⟨19838793445138, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19838793445138 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 2102605 (mod 8388608): B = 19842672127762 (mod 79164837199872), clock 43, endpoint 2621888282 + 10460353203 z. -/
def route1646 : Chain :=
  ⟨⟨19842672127762, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19842672127762 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 2103044 (mod 8388608): B = 19846815051538 (mod 79164837199872), clock 43, endpoint 70805763947 + 282429536481 z. -/
def route1647 : Chain :=
  ⟨⟨19846815051538, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19846815051538 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 2103969 (mod 8388608): B = 19855544446738 (mod 79164837199872), clock 43, endpoint 23612302352 + 94143178827 z. -/
def route1648 : Chain :=
  ⟨⟨19855544446738, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19855544446738 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 2104282 (mod 8388608): B = 19858498285330 (mod 79164837199872), clock 43, endpoint 23615815070 + 94143178827 z. -/
def route1649 : Chain :=
  ⟨⟨19858498285330, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19858498285330 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 2104432 (mod 8388608): B = 19859913862930 (mod 79164837199872), clock 43, endpoint 637672458980 + 2541865828329 z. -/
def route1650 : Chain :=
  ⟨⟨19859913862930, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19859913862930 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 2104500 (mod 8388608): B = 19860555591442 (mod 79164837199872), clock 43, endpoint 212564354645 + 847288609443 z. -/
def route1651 : Chain :=
  ⟨⟨19860555591442, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19860555591442 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 2104669 (mod 8388608): B = 19862150475538 (mod 79164837199872), clock 43, endpoint 23620158272 + 94143178827 z. -/
def route1652 : Chain :=
  ⟨⟨19862150475538, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19862150475538 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 2104964 (mod 8388608): B = 19864934444818 (mod 79164837199872), clock 43, endpoint 212611220813 + 847288609443 z. -/
def route1653 : Chain :=
  ⟨⟨19864934444818, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19864934444818 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 2105214 (mod 8388608): B = 19867293740818 (mod 79164837199872), clock 43, endpoint 70878823994 + 282429536481 z. -/
def route1654 : Chain :=
  ⟨⟨19867293740818, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19867293740818 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 2105560 (mod 8388608): B = 19870559006482 (mod 79164837199872), clock 43, endpoint 7876719245 + 31381059609 z. -/
def route1655 : Chain :=
  ⟨⟨19870559006482, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19870559006482 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 2105770 (mod 8388608): B = 19872540815122 (mod 79164837199872), clock 43, endpoint 7877504837 + 31381059609 z. -/
def route1656 : Chain :=
  ⟨⟨19872540815122, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19872540815122 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 2105953 (mod 8388608): B = 19874267819794 (mod 79164837199872), clock 43, endpoint 23634568271 + 94143178827 z. -/
def route1657 : Chain :=
  ⟨⟨19874267819794, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19874267819794 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 2106196 (mod 8388608): B = 19876561055506 (mod 79164837199872), clock 43, endpoint 638206975709 + 2541865828329 z. -/
def route1658 : Chain :=
  ⟨⟨19876561055506, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19876561055506 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 2106909 (mod 8388608): B = 19883289767698 (mod 79164837199872), clock 43, endpoint 70935891635 + 282429536481 z. -/
def route1659 : Chain :=
  ⟨⟨19883289767698, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19883289767698 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 2107199 (mod 8388608): B = 19886026551058 (mod 79164837199872), clock 43, endpoint 7882850603 + 31381059609 z. -/
def route1660 : Chain :=
  ⟨⟨19886026551058, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19886026551058 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 2107206 (mod 8388608): B = 19886092611346 (mod 79164837199872), clock 43, endpoint 23648630366 + 94143178827 z. -/
def route1661 : Chain :=
  ⟨⟨19886092611346, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19886092611346 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 2107265 (mod 8388608): B = 19886649405202 (mod 79164837199872), clock 43, endpoint 2627699168 + 10460353203 z. -/
def route1662 : Chain :=
  ⟨⟨19886649405202, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19886649405202 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 2107420 (mod 8388608): B = 19888112168722 (mod 79164837199872), clock 43, endpoint 212859288290 + 847288609443 z. -/
def route1663 : Chain :=
  ⟨⟨19888112168722, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19888112168722 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 2107451 (mod 8388608): B = 19888404721426 (mod 79164837199872), clock 43, endpoint 23651379938 + 94143178827 z. -/
def route1664 : Chain :=
  ⟨⟨19888404721426, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19888404721426 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 2107892 (mod 8388608): B = 19892566519570 (mod 79164837199872), clock 43, endpoint 212906962496 + 847288609443 z. -/
def route1665 : Chain :=
  ⟨⟨19892566519570, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19892566519570 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 2108075 (mod 8388608): B = 19894293524242 (mod 79164837199872), clock 43, endpoint 212925446354 + 847288609443 z. -/
def route1666 : Chain :=
  ⟨⟨19894293524242, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19894293524242 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 2108078 (mod 8388608): B = 19894321835794 (mod 79164837199872), clock 43, endpoint 23658416597 + 94143178827 z. -/
def route1667 : Chain :=
  ⟨⟨19894321835794, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19894321835794 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 2108177 (mod 8388608): B = 19895256117010 (mod 79164837199872), clock 43, endpoint 70978582943 + 282429536481 z. -/
def route1668 : Chain :=
  ⟨⟨19895256117010, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19895256117010 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 2108276 (mod 8388608): B = 19896190398226 (mod 79164837199872), clock 43, endpoint 212945748290 + 847288609443 z. -/
def route1669 : Chain :=
  ⟨⟨19896190398226, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19896190398226 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 2108347 (mod 8388608): B = 19896860438290 (mod 79164837199872), clock 43, endpoint 70984306541 + 282429536481 z. -/
def route1670 : Chain :=
  ⟨⟨19896860438290, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19896860438290 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 2108382 (mod 8388608): B = 19897190739730 (mod 79164837199872), clock 43, endpoint 70985484929 + 282429536481 z. -/
def route1671 : Chain :=
  ⟨⟨19897190739730, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19897190739730 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 2108495 (mod 8388608): B = 19898257141522 (mod 79164837199872), clock 43, endpoint 23663096480 + 94143178827 z. -/
def route1672 : Chain :=
  ⟨⟨19898257141522, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19898257141522 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 2108668 (mod 8388608): B = 19899889774354 (mod 79164837199872), clock 43, endpoint 23665038014 + 94143178827 z. -/
def route1673 : Chain :=
  ⟨⟨19899889774354, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19899889774354 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 2108742 (mod 8388608): B = 19900588125970 (mod 79164837199872), clock 43, endpoint 70997605490 + 282429536481 z. -/
def route1674 : Chain :=
  ⟨⟨19900588125970, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19900588125970 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 2109090 (mod 8388608): B = 19903872266002 (mod 79164837199872), clock 43, endpoint 23669774012 + 94143178827 z. -/
def route1675 : Chain :=
  ⟨⟨19903872266002, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19903872266002 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 2109284 (mod 8388608): B = 19905703079698 (mod 79164837199872), clock 43, endpoint 7890650408 + 31381059609 z. -/
def route1676 : Chain :=
  ⟨⟨19905703079698, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19905703079698 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 2109296 (mod 8388608): B = 19905816325906 (mod 79164837199872), clock 43, endpoint 213048773057 + 847288609443 z. -/
def route1677 : Chain :=
  ⟨⟨19905816325906, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19905816325906 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 2109389 (mod 8388608): B = 19906693984018 (mod 79164837199872), clock 43, endpoint 7891043204 + 31381059609 z. -/
def route1678 : Chain :=
  ⟨⟨19906693984018, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19906693984018 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 2109971 (mod 8388608): B = 19912186425106 (mod 79164837199872), clock 43, endpoint 639350853635 + 2541865828329 z. -/
def route1679 : Chain :=
  ⟨⟨19912186425106, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19912186425106 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 2110163 (mod 8388608): B = 19913998364434 (mod 79164837199872), clock 43, endpoint 213136344110 + 847288609443 z. -/
def route1680 : Chain :=
  ⟨⟨19913998364434, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19913998364434 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 2110223 (mod 8388608): B = 19914564595474 (mod 79164837199872), clock 43, endpoint 7894163126 + 31381059609 z. -/
def route1681 : Chain :=
  ⟨⟨19914564595474, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19914564595474 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 2110258 (mod 8388608): B = 19914894896914 (mod 79164837199872), clock 43, endpoint 7894294058 + 31381059609 z. -/
def route1682 : Chain :=
  ⟨⟨19914894896914, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19914894896914 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 2110497 (mod 8388608): B = 19917150383890 (mod 79164837199872), clock 43, endpoint 639510239009 + 2541865828329 z. -/
def route1683 : Chain :=
  ⟨⟨19917150383890, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19917150383890 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 2110541 (mod 8388608): B = 19917565619986 (mod 79164837199872), clock 43, endpoint 7895352737 + 31381059609 z. -/
def route1684 : Chain :=
  ⟨⟨19917565619986, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19917565619986 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 2110958 (mod 8388608): B = 19921500925714 (mod 79164837199872), clock 43, endpoint 71072214275 + 282429536481 z. -/
def route1685 : Chain :=
  ⟨⟨19921500925714, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19921500925714 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 2111001 (mod 8388608): B = 19921906724626 (mod 79164837199872), clock 43, endpoint 23691220670 + 94143178827 z. -/
def route1686 : Chain :=
  ⟨⟨19921906724626, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19921906724626 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 2111048 (mod 8388608): B = 19922350272274 (mod 79164837199872), clock 43, endpoint 23691748139 + 94143178827 z. -/
def route1687 : Chain :=
  ⟨⟨19922350272274, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19922350272274 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 2111261 (mod 8388608): B = 19924360392466 (mod 79164837199872), clock 43, endpoint 71082415748 + 282429536481 z. -/
def route1688 : Chain :=
  ⟨⟨19924360392466, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19924360392466 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 2111455 (mod 8388608): B = 19926191206162 (mod 79164837199872), clock 43, endpoint 23696315795 + 94143178827 z. -/
def route1689 : Chain :=
  ⟨⟨19926191206162, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19926191206162 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 2112147 (mod 8388608): B = 19932721737490 (mod 79164837199872), clock 43, endpoint 213336737381 + 847288609443 z. -/
def route1690 : Chain :=
  ⟨⟨19932721737490, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19932721737490 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 2112413 (mod 8388608): B = 19935232028434 (mod 79164837199872), clock 43, endpoint 71121201545 + 282429536481 z. -/
def route1691 : Chain :=
  ⟨⟨19935232028434, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19935232028434 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 2112445 (mod 8388608): B = 19935534018322 (mod 79164837199872), clock 43, endpoint 71122278926 + 282429536481 z. -/
def route1692 : Chain :=
  ⟨⟨19935534018322, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19935534018322 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 2112626 (mod 8388608): B = 19937242148626 (mod 79164837199872), clock 43, endpoint 7903152542 + 31381059609 z. -/
def route1693 : Chain :=
  ⟨⟨19937242148626, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19937242148626 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 2113124 (mod 8388608): B = 19941941866258 (mod 79164837199872), clock 43, endpoint 23715046550 + 94143178827 z. -/
def route1694 : Chain :=
  ⟨⟨19941941866258, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19941941866258 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 2113127 (mod 8388608): B = 19941970177810 (mod 79164837199872), clock 43, endpoint 2635008914 + 10460353203 z. -/
def route1695 : Chain :=
  ⟨⟨19941970177810, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19941970177810 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 2113159 (mod 8388608): B = 19942272167698 (mod 79164837199872), clock 43, endpoint 23715439346 + 94143178827 z. -/
def route1696 : Chain :=
  ⟨⟨19942272167698, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19942272167698 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 2113684 (mod 8388608): B = 19947226689298 (mod 79164837199872), clock 43, endpoint 640475944688 + 2541865828329 z. -/
def route1697 : Chain :=
  ⟨⟨19947226689298, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19947226689298 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 2113778 (mod 8388608): B = 19948113784594 (mod 79164837199872), clock 43, endpoint 71167158668 + 282429536481 z. -/
def route1698 : Chain :=
  ⟨⟨19948113784594, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19948113784594 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 2113810 (mod 8388608): B = 19948415774482 (mod 79164837199872), clock 43, endpoint 7907581784 + 31381059609 z. -/
def route1699 : Chain :=
  ⟨⟨19948415774482, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19948415774482 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 2114205 (mod 8388608): B = 19952143462162 (mod 79164837199872), clock 43, endpoint 23727178334 + 94143178827 z. -/
def route1700 : Chain :=
  ⟨⟨19952143462162, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19952143462162 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 2114256 (mod 8388608): B = 19952624758546 (mod 79164837199872), clock 43, endpoint 71183252081 + 282429536481 z. -/
def route1701 : Chain :=
  ⟨⟨19952624758546, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19952624758546 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 2114308 (mod 8388608): B = 19953115492114 (mod 79164837199872), clock 43, endpoint 23728334276 + 94143178827 z. -/
def route1702 : Chain :=
  ⟨⟨19953115492114, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19953115492114 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 2115387 (mod 8388608): B = 19963298213650 (mod 79164837199872), clock 43, endpoint 23740443614 + 94143178827 z. -/
def route1703 : Chain :=
  ⟨⟨19963298213650, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19963298213650 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 2115414 (mod 8388608): B = 19963553017618 (mod 79164837199872), clock 43, endpoint 71222239883 + 282429536481 z. -/
def route1704 : Chain :=
  ⟨⟨19963553017618, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19963553017618 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 2116110 (mod 8388608): B = 19970121297682 (mod 79164837199872), clock 43, endpoint 71245672967 + 282429536481 z. -/
def route1705 : Chain :=
  ⟨⟨19970121297682, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19970121297682 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 2116146 (mod 8388608): B = 19970461036306 (mod 79164837199872), clock 43, endpoint 7916320559 + 31381059609 z. -/
def route1706 : Chain :=
  ⟨⟨19970461036306, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19970461036306 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 2116505 (mod 8388608): B = 19973848985362 (mod 79164837199872), clock 43, endpoint 71258971916 + 282429536481 z. -/
def route1707 : Chain :=
  ⟨⟨19973848985362, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19973848985362 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 2116633 (mod 8388608): B = 19975056944914 (mod 79164837199872), clock 43, endpoint 7918142384 + 31381059609 z. -/
def route1708 : Chain :=
  ⟨⟨19975056944914, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19975056944914 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 2116684 (mod 8388608): B = 19975538241298 (mod 79164837199872), clock 43, endpoint 213794995583 + 847288609443 z. -/
def route1709 : Chain :=
  ⟨⟨19975538241298, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19975538241298 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 2116795 (mod 8388608): B = 19976585768722 (mod 79164837199872), clock 43, endpoint 71268735701 + 282429536481 z. -/
def route1710 : Chain :=
  ⟨⟨19976585768722, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19976585768722 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 2116992 (mod 8388608): B = 19978444893970 (mod 79164837199872), clock 43, endpoint 71275368341 + 282429536481 z. -/
def route1711 : Chain :=
  ⟨⟨19978444893970, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19978444893970 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 2117639 (mod 8388608): B = 19984550752018 (mod 79164837199872), clock 43, endpoint 7921905743 + 31381059609 z. -/
def route1712 : Chain :=
  ⟨⟨19984550752018, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19984550752018 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 2117650 (mod 8388608): B = 19984654561042 (mod 79164837199872), clock 43, endpoint 23765840678 + 94143178827 z. -/
def route1713 : Chain :=
  ⟨⟨19984654561042, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19984654561042 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 2117763 (mod 8388608): B = 19985720962834 (mod 79164837199872), clock 43, endpoint 213903979625 + 847288609443 z. -/
def route1714 : Chain :=
  ⟨⟨19985720962834, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19985720962834 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 2118199 (mod 8388608): B = 19989835575058 (mod 79164837199872), clock 43, endpoint 7924000655 + 31381059609 z. -/
def route1715 : Chain :=
  ⟨⟨19989835575058, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19989835575058 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 2118547 (mod 8388608): B = 19993119715090 (mod 79164837199872), clock 43, endpoint 71327722430 + 282429536481 z. -/
def route1716 : Chain :=
  ⟨⟨19993119715090, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19993119715090 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 2118686 (mod 8388608): B = 19994431483666 (mod 79164837199872), clock 43, endpoint 71332402313 + 282429536481 z. -/
def route1717 : Chain :=
  ⟨⟨19994431483666, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19994431483666 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 2118814 (mod 8388608): B = 19995639443218 (mod 79164837199872), clock 43, endpoint 71336711846 + 282429536481 z. -/
def route1718 : Chain :=
  ⟨⟨19995639443218, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19995639443218 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 2119135 (mod 8388608): B = 19998668779282 (mod 79164837199872), clock 43, endpoint 7927502150 + 31381059609 z. -/
def route1719 : Chain :=
  ⟨⟨19998668779282, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19998668779282 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 2119203 (mod 8388608): B = 19999310507794 (mod 79164837199872), clock 43, endpoint 214049426354 + 847288609443 z. -/
def route1720 : Chain :=
  ⟨⟨19999310507794, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19999310507794 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 2119216 (mod 8388608): B = 19999433191186 (mod 79164837199872), clock 43, endpoint 23783415491 + 94143178827 z. -/
def route1721 : Chain :=
  ⟨⟨19999433191186, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19999433191186 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 2119479 (mod 8388608): B = 20001915170578 (mod 79164837199872), clock 43, endpoint 71359101218 + 282429536481 z. -/
def route1722 : Chain :=
  ⟨⟨20001915170578, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20001915170578 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 2119593 (mod 8388608): B = 20002991009554 (mod 79164837199872), clock 43, endpoint 7929215489 + 31381059609 z. -/
def route1723 : Chain :=
  ⟨⟨20002991009554, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20002991009554 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 2119632 (mod 8388608): B = 20003359059730 (mod 79164837199872), clock 43, endpoint 214092757361 + 847288609443 z. -/
def route1724 : Chain :=
  ⟨⟨20003359059730, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20003359059730 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 2119808 (mod 8388608): B = 20005020004114 (mod 79164837199872), clock 43, endpoint 23790059354 + 94143178827 z. -/
def route1725 : Chain :=
  ⟨⟨20005020004114, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20005020004114 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 2120009 (mod 8388608): B = 20006916878098 (mod 79164837199872), clock 43, endpoint 71376945374 + 282429536481 z. -/
def route1726 : Chain :=
  ⟨⟨20006916878098, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20006916878098 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 2120013 (mod 8388608): B = 20006954626834 (mod 79164837199872), clock 43, endpoint 7930786673 + 31381059609 z. -/
def route1727 : Chain :=
  ⟨⟨20006954626834, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20006954626834 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 2120244 (mod 8388608): B = 20009134616338 (mod 79164837199872), clock 43, endpoint 642463716656 + 2541865828329 z. -/
def route1728 : Chain :=
  ⟨⟨20009134616338, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20009134616338 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 2121012 (mod 8388608): B = 20016382373650 (mod 79164837199872), clock 43, endpoint 214232143808 + 847288609443 z. -/
def route1729 : Chain :=
  ⟨⟨20016382373650, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20016382373650 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 2121182 (mod 8388608): B = 20017986694930 (mod 79164837199872), clock 43, endpoint 71416438202 + 282429536481 z. -/
def route1730 : Chain :=
  ⟨⟨20017986694930, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20017986694930 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 2121239 (mod 8388608): B = 20018524614418 (mod 79164837199872), clock 43, endpoint 71418357290 + 282429536481 z. -/
def route1731 : Chain :=
  ⟨⟨20018524614418, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20018524614418 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 2121680 (mod 8388608): B = 20022686412562 (mod 79164837199872), clock 43, endpoint 71433204977 + 282429536481 z. -/
def route1732 : Chain :=
  ⟨⟨20022686412562, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20022686412562 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 2121774 (mod 8388608): B = 20023573507858 (mod 79164837199872), clock 43, endpoint 71436369791 + 282429536481 z. -/
def route1733 : Chain :=
  ⟨⟨20023573507858, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20023573507858 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 2122968 (mod 8388608): B = 20034841505554 (mod 79164837199872), clock 43, endpoint 71476569650 + 282429536481 z. -/
def route1734 : Chain :=
  ⟨⟨20034841505554, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20034841505554 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 2123098 (mod 8388608): B = 20036068339474 (mod 79164837199872), clock 43, endpoint 71480946521 + 282429536481 z. -/
def route1735 : Chain :=
  ⟨⟨20036068339474, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20036068339474 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 2123118 (mod 8388608): B = 20036257083154 (mod 79164837199872), clock 43, endpoint 643334578949 + 2541865828329 z. -/
def route1736 : Chain :=
  ⟨⟨20036257083154, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20036257083154 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 2123566 (mod 8388608): B = 20040484941586 (mod 79164837199872), clock 43, endpoint 214490109746 + 847288609443 z. -/
def route1737 : Chain :=
  ⟨⟨20040484941586, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20040484941586 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 2123585 (mod 8388608): B = 20040664248082 (mod 79164837199872), clock 43, endpoint 71497342946 + 282429536481 z. -/
def route1738 : Chain :=
  ⟨⟨20040664248082, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20040664248082 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 2123838 (mod 8388608): B = 20043051855634 (mod 79164837199872), clock 43, endpoint 71505861005 + 282429536481 z. -/
def route1739 : Chain :=
  ⟨⟨20043051855634, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20043051855634 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 2124266 (mod 8388608): B = 20047090970386 (mod 79164837199872), clock 43, endpoint 23840090336 + 94143178827 z. -/
def route1740 : Chain :=
  ⟨⟨20047090970386, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20047090970386 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 2124434 (mod 8388608): B = 20048676417298 (mod 79164837199872), clock 43, endpoint 7947325253 + 31381059609 z. -/
def route1741 : Chain :=
  ⟨⟨20048676417298, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20048676417298 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 2124777 (mod 8388608): B = 20051913371410 (mod 79164837199872), clock 43, endpoint 2649536129 + 10460353203 z. -/
def route1742 : Chain :=
  ⟨⟨20051913371410, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20051913371410 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 2124959 (mod 8388608): B = 20053630938898 (mod 79164837199872), clock 43, endpoint 7949289233 + 31381059609 z. -/
def route1743 : Chain :=
  ⟨⟨20053630938898, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20053630938898 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 2124987 (mod 8388608): B = 20053895180050 (mod 79164837199872), clock 43, endpoint 71544545795 + 282429536481 z. -/
def route1744 : Chain :=
  ⟨⟨20053895180050, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20053895180050 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 2125031 (mod 8388608): B = 20054310416146 (mod 79164837199872), clock 43, endpoint 23848675733 + 94143178827 z. -/
def route1745 : Chain :=
  ⟨⟨20054310416146, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20054310416146 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 2125065 (mod 8388608): B = 20054631280402 (mod 79164837199872), clock 43, endpoint 214641515756 + 847288609443 z. -/
def route1746 : Chain :=
  ⟨⟨20054631280402, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20054631280402 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 2125617 (mod 8388608): B = 20059840605970 (mod 79164837199872), clock 43, endpoint 2650583585 + 10460353203 z. -/
def route1747 : Chain :=
  ⟨⟨20059840605970, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20059840605970 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 2125713 (mod 8388608): B = 20060746575634 (mod 79164837199872), clock 43, endpoint 214706966777 + 847288609443 z. -/
def route1748 : Chain :=
  ⟨⟨20060746575634, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20060746575634 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 2125784 (mod 8388608): B = 20061416615698 (mod 79164837199872), clock 43, endpoint 7952375486 + 31381059609 z. -/
def route1749 : Chain :=
  ⟨⟨20061416615698, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20061416615698 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 2125892 (mod 8388608): B = 20062435831570 (mod 79164837199872), clock 43, endpoint 71575015538 + 282429536481 z. -/
def route1750 : Chain :=
  ⟨⟨20062435831570, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20062435831570 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 2126004 (mod 8388608): B = 20063492796178 (mod 79164837199872), clock 43, endpoint 23859595460 + 94143178827 z. -/
def route1751 : Chain :=
  ⟨⟨20063492796178, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20063492796178 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 2126240 (mod 8388608): B = 20065719971602 (mod 79164837199872), clock 43, endpoint 71586732080 + 282429536481 z. -/
def route1752 : Chain :=
  ⟨⟨20065719971602, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20065719971602 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 2126562 (mod 8388608): B = 20068758744850 (mod 79164837199872), clock 43, endpoint 23865857750 + 94143178827 z. -/
def route1753 : Chain :=
  ⟨⟨20068758744850, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20068758744850 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 2126697 (mod 8388608): B = 20070032764690 (mod 79164837199872), clock 43, endpoint 7955790941 + 31381059609 z. -/
def route1754 : Chain :=
  ⟨⟨20070032764690, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20070032764690 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 2126735 (mod 8388608): B = 20070391377682 (mod 79164837199872), clock 43, endpoint 7955933096 + 31381059609 z. -/
def route1755 : Chain :=
  ⟨⟨20070391377682, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20070391377682 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 2126863 (mod 8388608): B = 20071599337234 (mod 79164837199872), clock 43, endpoint 7956411932 + 31381059609 z. -/
def route1756 : Chain :=
  ⟨⟨20071599337234, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20071599337234 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 2127006 (mod 8388608): B = 20072948854546 (mod 79164837199872), clock 43, endpoint 71612521940 + 282429536481 z. -/
def route1757 : Chain :=
  ⟨⟨20072948854546, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20072948854546 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 2127385 (mod 8388608): B = 20076525547282 (mod 79164837199872), clock 43, endpoint 7958364689 + 31381059609 z. -/
def route1758 : Chain :=
  ⟨⟨20076525547282, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20076525547282 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 2127595 (mod 8388608): B = 20078507355922 (mod 79164837199872), clock 43, endpoint 7959150281 + 31381059609 z. -/
def route1759 : Chain :=
  ⟨⟨20078507355922, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20078507355922 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 2127598 (mod 8388608): B = 20078535667474 (mod 79164837199872), clock 43, endpoint 71632453529 + 282429536481 z. -/
def route1760 : Chain :=
  ⟨⟨20078535667474, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20078535667474 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 2128111 (mod 8388608): B = 20083376942866 (mod 79164837199872), clock 43, endpoint 71649725330 + 282429536481 z. -/
def route1761 : Chain :=
  ⟨⟨20083376942866, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20083376942866 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 2128307 (mod 8388608): B = 20085226630930 (mod 79164837199872), clock 43, endpoint 214968972899 + 847288609443 z. -/
def route1762 : Chain :=
  ⟨⟨20085226630930, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20085226630930 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 2128508 (mod 8388608): B = 20087123504914 (mod 79164837199872), clock 43, endpoint 214989274838 + 847288609443 z. -/
def route1763 : Chain :=
  ⟨⟨20087123504914, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20087123504914 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 2128631 (mod 8388608): B = 20088284278546 (mod 79164837199872), clock 43, endpoint 71667232805 + 282429536481 z. -/
def route1764 : Chain :=
  ⟨⟨20088284278546, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20088284278546 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 2128720 (mod 8388608): B = 20089124187922 (mod 79164837199872), clock 43, endpoint 23890076426 + 94143178827 z. -/
def route1765 : Chain :=
  ⟨⟨20089124187922, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20089124187922 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 2128752 (mod 8388608): B = 20089426177810 (mod 79164837199872), clock 43, endpoint 215013919979 + 847288609443 z. -/
def route1766 : Chain :=
  ⟨⟨20089426177810, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20089426177810 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 2128787 (mod 8388608): B = 20089756479250 (mod 79164837199872), clock 43, endpoint 215017455143 + 847288609443 z. -/
def route1767 : Chain :=
  ⟨⟨20089756479250, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20089756479250 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 2129161 (mod 8388608): B = 20093285986066 (mod 79164837199872), clock 43, endpoint 7965008552 + 31381059609 z. -/
def route1768 : Chain :=
  ⟨⟨20093285986066, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20093285986066 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 2129408 (mod 8388608): B = 20095616970514 (mod 79164837199872), clock 43, endpoint 71693393015 + 282429536481 z. -/
def route1769 : Chain :=
  ⟨⟨20095616970514, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20095616970514 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 2129486 (mod 8388608): B = 20096353070866 (mod 79164837199872), clock 43, endpoint 215088057416 + 847288609443 z. -/
def route1770 : Chain :=
  ⟨⟨20096353070866, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20096353070866 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 2129694 (mod 8388608): B = 20098316005138 (mod 79164837199872), clock 43, endpoint 23901007376 + 94143178827 z. -/
def route1771 : Chain :=
  ⟨⟨20098316005138, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20098316005138 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 2129938 (mod 8388608): B = 20100618678034 (mod 79164837199872), clock 43, endpoint 23903745725 + 94143178827 z. -/
def route1772 : Chain :=
  ⟨⟨20100618678034, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20100618678034 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 2130287 (mod 8388608): B = 20103912255250 (mod 79164837199872), clock 43, endpoint 7969220822 + 31381059609 z. -/
def route1773 : Chain :=
  ⟨⟨20103912255250, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20103912255250 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 2130323 (mod 8388608): B = 20104251993874 (mod 79164837199872), clock 43, endpoint 23908066481 + 94143178827 z. -/
def route1774 : Chain :=
  ⟨⟨20104251993874, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20104251993874 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 2130616 (mod 8388608): B = 20107017088786 (mod 79164837199872), clock 43, endpoint 71734064231 + 282429536481 z. -/
def route1775 : Chain :=
  ⟨⟨20107017088786, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20107017088786 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 2130705 (mod 8388608): B = 20107856998162 (mod 79164837199872), clock 43, endpoint 23912353568 + 94143178827 z. -/
def route1776 : Chain :=
  ⟨⟨20107856998162, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20107856998162 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 2130806 (mod 8388608): B = 20108810153746 (mod 79164837199872), clock 43, endpoint 215221383578 + 847288609443 z. -/
def route1777 : Chain :=
  ⟨⟨20108810153746, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20108810153746 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 2130913 (mod 8388608): B = 20109819932434 (mod 79164837199872), clock 43, endpoint 23914687898 + 94143178827 z. -/
def route1778 : Chain :=
  ⟨⟨20109819932434, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20109819932434 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 2131435 (mod 8388608): B = 20114746142482 (mod 79164837199872), clock 43, endpoint 23920546169 + 94143178827 z. -/
def route1779 : Chain :=
  ⟨⟨20114746142482, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20114746142482 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 2131730 (mod 8388608): B = 20117530111762 (mod 79164837199872), clock 43, endpoint 71771570633 + 282429536481 z. -/
def route1780 : Chain :=
  ⟨⟨20117530111762, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20117530111762 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 2131926 (mod 8388608): B = 20119379799826 (mod 79164837199872), clock 43, endpoint 71778169604 + 282429536481 z. -/
def route1781 : Chain :=
  ⟨⟨20119379799826, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20119379799826 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 2131944 (mod 8388608): B = 20119549669138 (mod 79164837199872), clock 43, endpoint 215336326895 + 847288609443 z. -/
def route1782 : Chain :=
  ⟨⟨20119549669138, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20119549669138 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 2132843 (mod 8388608): B = 20128033697554 (mod 79164837199872), clock 43, endpoint 71809043366 + 282429536481 z. -/
def route1783 : Chain :=
  ⟨⟨20128033697554, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20128033697554 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 2132971 (mod 8388608): B = 20129241657106 (mod 79164837199872), clock 43, endpoint 23937784301 + 94143178827 z. -/
def route1784 : Chain :=
  ⟨⟨20129241657106, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20129241657106 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 2133208 (mod 8388608): B = 20131478269714 (mod 79164837199872), clock 43, endpoint 215463996803 + 847288609443 z. -/
def route1785 : Chain :=
  ⟨⟨20131478269714, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20131478269714 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 2133308 (mod 8388608): B = 20132421988114 (mod 79164837199872), clock 43, endpoint 215474097269 + 847288609443 z. -/
def route1786 : Chain :=
  ⟨⟨20132421988114, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20132421988114 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 2133446 (mod 8388608): B = 20133724319506 (mod 79164837199872), clock 43, endpoint 71829345305 + 282429536481 z. -/
def route1787 : Chain :=
  ⟨⟨20133724319506, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20133724319506 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 2133582 (mod 8388608): B = 20135007776530 (mod 79164837199872), clock 43, endpoint 7981547132 + 31381059609 z. -/
def route1788 : Chain :=
  ⟨⟨20135007776530, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20135007776530 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 2133611 (mod 8388608): B = 20135281454866 (mod 79164837199872), clock 43, endpoint 71834900564 + 282429536481 z. -/
def route1789 : Chain :=
  ⟨⟨20135281454866, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20135281454866 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 2133663 (mod 8388608): B = 20135772188434 (mod 79164837199872), clock 43, endpoint 23945550437 + 94143178827 z. -/
def route1790 : Chain :=
  ⟨⟨20135772188434, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20135772188434 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 2133809 (mod 8388608): B = 20137150017298 (mod 79164837199872), clock 43, endpoint 2660798774 + 10460353203 z. -/
def route1791 : Chain :=
  ⟨⟨20137150017298, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20137150017298 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 2133992 (mod 8388608): B = 20138877021970 (mod 79164837199872), clock 43, endpoint 71847728156 + 282429536481 z. -/
def route1792 : Chain :=
  ⟨⟨20138877021970, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20138877021970 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 2134266 (mod 8388608): B = 20141462810386 (mod 79164837199872), clock 43, endpoint 23952317750 + 94143178827 z. -/
def route1793 : Chain :=
  ⟨⟨20141462810386, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20141462810386 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 2134688 (mod 8388608): B = 20145445302034 (mod 79164837199872), clock 43, endpoint 71871161240 + 282429536481 z. -/
def route1794 : Chain :=
  ⟨⟨20145445302034, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20145445302034 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 2134916 (mod 8388608): B = 20147596979986 (mod 79164837199872), clock 43, endpoint 23959612532 + 94143178827 z. -/
def route1795 : Chain :=
  ⟨⟨20147596979986, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20147596979986 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 2135177 (mod 8388608): B = 20150060085010 (mod 79164837199872), clock 43, endpoint 71887625003 + 282429536481 z. -/
def route1796 : Chain :=
  ⟨⟨20150060085010, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20150060085010 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 2135263 (mod 8388608): B = 20150871682834 (mod 79164837199872), clock 43, endpoint 215671561409 + 847288609443 z. -/
def route1797 : Chain :=
  ⟨⟨20150871682834, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20150871682834 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 2135803 (mod 8388608): B = 20155967762194 (mod 79164837199872), clock 43, endpoint 215726103929 + 847288609443 z. -/
def route1798 : Chain :=
  ⟨⟨20155967762194, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20155967762194 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 2136159 (mod 8388608): B = 20159327399698 (mod 79164837199872), clock 43, endpoint 2663729156 + 10460353203 z. -/
def route1799 : Chain :=
  ⟨⟨20159327399698, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20159327399698 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 2136356 (mod 8388608): B = 20161186524946 (mod 79164837199872), clock 43, endpoint 215781959513 + 847288609443 z. -/
def route1800 : Chain :=
  ⟨⟨20161186524946, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20161186524946 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 2136622 (mod 8388608): B = 20163696815890 (mod 79164837199872), clock 43, endpoint 23978758529 + 94143178827 z. -/
def route1801 : Chain :=
  ⟨⟨20163696815890, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20163696815890 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 2136943 (mod 8388608): B = 20166726151954 (mod 79164837199872), clock 43, endpoint 23982361031 + 94143178827 z. -/
def route1802 : Chain :=
  ⟨⟨20166726151954, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20166726151954 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 2137072 (mod 8388608): B = 20167943548690 (mod 79164837199872), clock 43, endpoint 215854278860 + 847288609443 z. -/
def route1803 : Chain :=
  ⟨⟨20167943548690, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20167943548690 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 2137107 (mod 8388608): B = 20168273850130 (mod 79164837199872), clock 43, endpoint 215857814024 + 847288609443 z. -/
def route1804 : Chain :=
  ⟨⟨20168273850130, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20168273850130 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 2137145 (mod 8388608): B = 20168632463122 (mod 79164837199872), clock 43, endpoint 23984628023 + 94143178827 z. -/
def route1805 : Chain :=
  ⟨⟨20168632463122, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20168632463122 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 2137771 (mod 8388608): B = 20174540140306 (mod 79164837199872), clock 43, endpoint 23991653459 + 94143178827 z. -/
def route1806 : Chain :=
  ⟨⟨20174540140306, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20174540140306 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 2137929 (mod 8388608): B = 20176031215378 (mod 79164837199872), clock 43, endpoint 71980279955 + 282429536481 z. -/
def route1807 : Chain :=
  ⟨⟨20176031215378, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20176031215378 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 2138178 (mod 8388608): B = 20178381074194 (mod 79164837199872), clock 43, endpoint 7998740372 + 31381059609 z. -/
def route1808 : Chain :=
  ⟨⟨20178381074194, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20178381074194 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 2138354 (mod 8388608): B = 20180042018578 (mod 79164837199872), clock 43, endpoint 647951300552 + 2541865828329 z. -/
def route1809 : Chain :=
  ⟨⟨20180042018578, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20180042018578 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 2138430 (mod 8388608): B = 20180759244562 (mod 79164837199872), clock 43, endpoint 215991443207 + 847288609443 z. -/
def route1810 : Chain :=
  ⟨⟨20180759244562, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20180759244562 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 2138859 (mod 8388608): B = 20184807796498 (mod 79164837199872), clock 43, endpoint 216034774211 + 847288609443 z. -/
def route1811 : Chain :=
  ⟨⟨20184807796498, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20184807796498 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 2139119 (mod 8388608): B = 20187261464338 (mod 79164837199872), clock 43, endpoint 2667420191 + 10460353203 z. -/
def route1812 : Chain :=
  ⟨⟨20187261464338, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20187261464338 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 2139284 (mod 8388608): B = 20188818599698 (mod 79164837199872), clock 43, endpoint 216077701196 + 847288609443 z. -/
def route1813 : Chain :=
  ⟨⟨20188818599698, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20188818599698 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 2140066 (mod 8388608): B = 20196198477586 (mod 79164837199872), clock 43, endpoint 1945410181670 + 7625597484987 z. -/
def route1814 : Chain :=
  ⟨⟨20196198477586, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20196198477586 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 2140312 (mod 8388608): B = 20198520024850 (mod 79164837199872), clock 43, endpoint 24020170445 + 94143178827 z. -/
def route1815 : Chain :=
  ⟨⟨20198520024850, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20198520024850 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 2140349 (mod 8388608): B = 20198869200658 (mod 79164837199872), clock 43, endpoint 24020585687 + 94143178827 z. -/
def route1816 : Chain :=
  ⟨⟨20198869200658, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20198869200658 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 2140829 (mod 8388608): B = 20203399048978 (mod 79164837199872), clock 43, endpoint 8008657535 + 31381059609 z. -/
def route1817 : Chain :=
  ⟨⟨20203399048978, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20203399048978 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 2141374 (mod 8388608): B = 20208542314258 (mod 79164837199872), clock 43, endpoint 72096266990 + 282429536481 z. -/
def route1818 : Chain :=
  ⟨⟨20208542314258, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20208542314258 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 2141426 (mod 8388608): B = 20209033047826 (mod 79164837199872), clock 43, endpoint 24032672579 + 94143178827 z. -/
def route1819 : Chain :=
  ⟨⟨20209033047826, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20209033047826 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 2141530 (mod 8388608): B = 20210014514962 (mod 79164837199872), clock 43, endpoint 24033839744 + 94143178827 z. -/
def route1820 : Chain :=
  ⟨⟨20210014514962, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20210014514962 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 2142007 (mod 8388608): B = 20214516051730 (mod 79164837199872), clock 43, endpoint 8013064331 + 31381059609 z. -/
def route1821 : Chain :=
  ⟨⟨20214516051730, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20214516051730 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 2142068 (mod 8388608): B = 20215091719954 (mod 79164837199872), clock 43, endpoint 72119632736 + 282429536481 z. -/
def route1822 : Chain :=
  ⟨⟨20215091719954, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20215091719954 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 2142590 (mod 8388608): B = 20220017930002 (mod 79164837199872), clock 43, endpoint 72137207549 + 282429536481 z. -/
def route1823 : Chain :=
  ⟨⟨20220017930002, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20220017930002 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 2142681 (mod 8388608): B = 20220876713746 (mod 79164837199872), clock 43, endpoint 8015585708 + 31381059609 z. -/
def route1824 : Chain :=
  ⟨⟨20220876713746, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20220876713746 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 2142994 (mod 8388608): B = 20223830552338 (mod 79164837199872), clock 43, endpoint 24050269838 + 94143178827 z. -/
def route1825 : Chain :=
  ⟨⟨20223830552338, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20223830552338 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 2143236 (mod 8388608): B = 20226114350866 (mod 79164837199872), clock 43, endpoint 24052985741 + 94143178827 z. -/
def route1826 : Chain :=
  ⟨⟨20226114350866, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20226114350866 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 2143322 (mod 8388608): B = 20226925948690 (mod 79164837199872), clock 43, endpoint 72161852690 + 282429536481 z. -/
def route1827 : Chain :=
  ⟨⟨20226925948690, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20226925948690 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 2143408 (mod 8388608): B = 20227737546514 (mod 79164837199872), clock 43, endpoint 216494244470 + 847288609443 z. -/
def route1828 : Chain :=
  ⟨⟨20227737546514, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20227737546514 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 2143482 (mod 8388608): B = 20228435898130 (mod 79164837199872), clock 43, endpoint 2672860727 + 10460353203 z. -/
def route1829 : Chain :=
  ⟨⟨20228435898130, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20228435898130 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 2143739 (mod 8388608): B = 20230861254418 (mod 79164837199872), clock 43, endpoint 72175892339 + 282429536481 z. -/
def route1830 : Chain :=
  ⟨⟨20230861254418, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20230861254418 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 2144018 (mod 8388608): B = 20233494228754 (mod 79164837199872), clock 43, endpoint 72185285774 + 282429536481 z. -/
def route1831 : Chain :=
  ⟨⟨20233494228754, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20233494228754 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 2144168 (mod 8388608): B = 20234909806354 (mod 79164837199872), clock 43, endpoint 72190336007 + 282429536481 z. -/
def route1832 : Chain :=
  ⟨⟨20234909806354, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20234909806354 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 2144176 (mod 8388608): B = 20234985303826 (mod 79164837199872), clock 43, endpoint 24063535118 + 94143178827 z. -/
def route1833 : Chain :=
  ⟨⟨20234985303826, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20234985303826 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 2144350 (mod 8388608): B = 20236627373842 (mod 79164837199872), clock 43, endpoint 24065487875 + 94143178827 z. -/
def route1834 : Chain :=
  ⟨⟨20236627373842, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20236627373842 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 2144382 (mod 8388608): B = 20236929363730 (mod 79164837199872), clock 43, endpoint 1949333607182 + 7625597484987 z. -/
def route1835 : Chain :=
  ⟨⟨20236929363730, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20236929363730 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 2144510 (mod 8388608): B = 20238137323282 (mod 79164837199872), clock 43, endpoint 216605551619 + 847288609443 z. -/
def route1836 : Chain :=
  ⟨⟨20238137323282, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20238137323282 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 2144768 (mod 8388608): B = 20240572116754 (mod 79164837199872), clock 43, endpoint 24070178981 + 94143178827 z. -/
def route1837 : Chain :=
  ⟨⟨20240572116754, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20240572116754 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 2144828 (mod 8388608): B = 20241138347794 (mod 79164837199872), clock 43, endpoint 216637671104 + 847288609443 z. -/
def route1838 : Chain :=
  ⟨⟨20241138347794, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20241138347794 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 2145071 (mod 8388608): B = 20243431583506 (mod 79164837199872), clock 43, endpoint 2674842164 + 10460353203 z. -/
def route1839 : Chain :=
  ⟨⟨20243431583506, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20243431583506 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 2145220 (mod 8388608): B = 20244837723922 (mod 79164837199872), clock 43, endpoint 24075251660 + 94143178827 z. -/
def route1840 : Chain :=
  ⟨⟨20244837723922, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20244837723922 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 2145270 (mod 8388608): B = 20245309583122 (mod 79164837199872), clock 43, endpoint 650046945512 + 2541865828329 z. -/
def route1841 : Chain :=
  ⟨⟨20245309583122, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20245309583122 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 2145325 (mod 8388608): B = 20245828628242 (mod 79164837199872), clock 43, endpoint 24076430048 + 94143178827 z. -/
def route1842 : Chain :=
  ⟨⟨20245828628242, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20245828628242 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 2145394 (mod 8388608): B = 20246479793938 (mod 79164837199872), clock 43, endpoint 216694839755 + 847288609443 z. -/
def route1843 : Chain :=
  ⟨⟨20246479793938, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20246479793938 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 2145438 (mod 8388608): B = 20246895030034 (mod 79164837199872), clock 43, endpoint 216699283955 + 847288609443 z. -/
def route1844 : Chain :=
  ⟨⟨20246895030034, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20246895030034 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 2145632 (mod 8388608): B = 20248725843730 (mod 79164837199872), clock 43, endpoint 8026625144 + 31381059609 z. -/
def route1845 : Chain :=
  ⟨⟨20248725843730, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20248725843730 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 2146013 (mod 8388608): B = 20252321410834 (mod 79164837199872), clock 43, endpoint 2676016811 + 10460353203 z. -/
def route1846 : Chain :=
  ⟨⟨20252321410834, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20252321410834 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 2146132 (mod 8388608): B = 20253444435730 (mod 79164837199872), clock 43, endpoint 650308143593 + 2541865828329 z. -/
def route1847 : Chain :=
  ⟨⟨20253444435730, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20253444435730 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 2146151 (mod 8388608): B = 20253623742226 (mod 79164837199872), clock 43, endpoint 8028566678 + 31381059609 z. -/
def route1848 : Chain :=
  ⟨⟨20253623742226, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20253623742226 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 2146176 (mod 8388608): B = 20253859671826 (mod 79164837199872), clock 43, endpoint 72257941802 + 282429536481 z. -/
def route1849 : Chain :=
  ⟨⟨20253859671826, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20253859671826 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 2146234 (mod 8388608): B = 20254407028498 (mod 79164837199872), clock 43, endpoint 24086631521 + 94143178827 z. -/
def route1850 : Chain :=
  ⟨⟨20254407028498, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20254407028498 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 2146616 (mod 8388608): B = 20258012032786 (mod 79164837199872), clock 43, endpoint 24090918608 + 94143178827 z. -/
def route1851 : Chain :=
  ⟨⟨20258012032786, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20258012032786 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 2146900 (mod 8388608): B = 20260692193042 (mod 79164837199872), clock 43, endpoint 216846952787 + 847288609443 z. -/
def route1852 : Chain :=
  ⟨⟨20260692193042, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20260692193042 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 2147151 (mod 8388608): B = 20263060926226 (mod 79164837199872), clock 43, endpoint 650616914891 + 2541865828329 z. -/
def route1853 : Chain :=
  ⟨⟨20263060926226, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20263060926226 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 2147342 (mod 8388608): B = 20264863428370 (mod 79164837199872), clock 43, endpoint 216891596855 + 847288609443 z. -/
def route1854 : Chain :=
  ⟨⟨20264863428370, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20264863428370 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 2147464 (mod 8388608): B = 20266014764818 (mod 79164837199872), clock 43, endpoint 72301306475 + 282429536481 z. -/
def route1855 : Chain :=
  ⟨⟨20266014764818, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20266014764818 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 2147561 (mod 8388608): B = 20266930171666 (mod 79164837199872), clock 43, endpoint 24101524100 + 94143178827 z. -/
def route1856 : Chain :=
  ⟨⟨20266930171666, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20266930171666 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 2147800 (mod 8388608): B = 20269185658642 (mod 79164837199872), clock 43, endpoint 24104206334 + 94143178827 z. -/
def route1857 : Chain :=
  ⟨⟨20269185658642, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20269185658642 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 2148010 (mod 8388608): B = 20271167467282 (mod 79164837199872), clock 43, endpoint 24106563110 + 94143178827 z. -/
def route1858 : Chain :=
  ⟨⟨20271167467282, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20271167467282 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 2148540 (mod 8388608): B = 20276169174802 (mod 79164837199872), clock 43, endpoint 217012600451 + 847288609443 z. -/
def route1859 : Chain :=
  ⟨⟨20276169174802, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20276169174802 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 2148655 (mod 8388608): B = 20277254450962 (mod 79164837199872), clock 43, endpoint 893103770 + 3486784401 z. -/
def route1860 : Chain :=
  ⟨⟨20277254450962, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20277254450962 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 2148718 (mod 8388608): B = 20277848993554 (mod 79164837199872), clock 43, endpoint 217030579283 + 847288609443 z. -/
def route1861 : Chain :=
  ⟨⟨20277848993554, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20277848993554 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 2148961 (mod 8388608): B = 20280142229266 (mod 79164837199872), clock 43, endpoint 72351707807 + 282429536481 z. -/
def route1862 : Chain :=
  ⟨⟨20280142229266, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20280142229266 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 2149051 (mod 8388608): B = 20280991575826 (mod 79164837199872), clock 43, endpoint 24118245983 + 94143178827 z. -/
def route1863 : Chain :=
  ⟨⟨20280991575826, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20280991575826 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 2149488 (mod 8388608): B = 20285115625234 (mod 79164837199872), clock 43, endpoint 217108352882 + 847288609443 z. -/
def route1864 : Chain :=
  ⟨⟨20285115625234, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20285115625234 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 2149560 (mod 8388608): B = 20285795102482 (mod 79164837199872), clock 43, endpoint 8041319453 + 31381059609 z. -/
def route1865 : Chain :=
  ⟨⟨20285795102482, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20285795102482 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 2149679 (mod 8388608): B = 20286918127378 (mod 79164837199872), clock 43, endpoint 2680588208 + 10460353203 z. -/
def route1866 : Chain :=
  ⟨⟨20286918127378, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20286918127378 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 2149737 (mod 8388608): B = 20287465484050 (mod 79164837199872), clock 43, endpoint 2680660532 + 10460353203 z. -/
def route1867 : Chain :=
  ⟨⟨20287465484050, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20287465484050 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 2150086 (mod 8388608): B = 20290759061266 (mod 79164837199872), clock 43, endpoint 72389584559 + 282429536481 z. -/
def route1868 : Chain :=
  ⟨⟨20290759061266, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20290759061266 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 2150260 (mod 8388608): B = 20292401131282 (mod 79164837199872), clock 43, endpoint 72395442830 + 282429536481 z. -/
def route1869 : Chain :=
  ⟨⟨20292401131282, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20292401131282 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 2150614 (mod 8388608): B = 20295741894418 (mod 79164837199872), clock 43, endpoint 217222084145 + 847288609443 z. -/
def route1870 : Chain :=
  ⟨⟨20295741894418, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20295741894418 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 2151136 (mod 8388608): B = 20300668104466 (mod 79164837199872), clock 43, endpoint 217274808584 + 847288609443 z. -/
def route1871 : Chain :=
  ⟨⟨20300668104466, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20300668104466 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 2151155 (mod 8388608): B = 20300847410962 (mod 79164837199872), clock 43, endpoint 72425575892 + 282429536481 z. -/
def route1872 : Chain :=
  ⟨⟨20300847410962, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20300847410962 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 2151676 (mod 8388608): B = 20305764183826 (mod 79164837199872), clock 43, endpoint 72443117036 + 282429536481 z. -/
def route1873 : Chain :=
  ⟨⟨20305764183826, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20305764183826 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 2151858 (mod 8388608): B = 20307481751314 (mod 79164837199872), clock 43, endpoint 8049916073 + 31381059609 z. -/
def route1874 : Chain :=
  ⟨⟨20307481751314, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20307481751314 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 2152033 (mod 8388608): B = 20309133258514 (mod 79164837199872), clock 43, endpoint 8050570733 + 31381059609 z. -/
def route1875 : Chain :=
  ⟨⟨20309133258514, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20309133258514 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 2152279 (mod 8388608): B = 20311454805778 (mod 79164837199872), clock 43, endpoint 72463418975 + 282429536481 z. -/
def route1876 : Chain :=
  ⟨⟨20311454805778, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20311454805778 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 2152635 (mod 8388608): B = 20314814443282 (mod 79164837199872), clock 43, endpoint 24158468288 + 94143178827 z. -/
def route1877 : Chain :=
  ⟨⟨20314814443282, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20314814443282 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 2152737 (mod 8388608): B = 20315777036050 (mod 79164837199872), clock 43, endpoint 1956928653587 + 7625597484987 z. -/
def route1878 : Chain :=
  ⟨⟨20315777036050, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20315777036050 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 2153088 (mod 8388608): B = 20319089487634 (mod 79164837199872), clock 43, endpoint 24163552190 + 94143178827 z. -/
def route1879 : Chain :=
  ⟨⟨20319089487634, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20319089487634 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 2153290 (mod 8388608): B = 20320995798802 (mod 79164837199872), clock 43, endpoint 8055273062 + 31381059609 z. -/
def route1880 : Chain :=
  ⟨⟨20320995798802, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20320995798802 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 2153383 (mod 8388608): B = 20321873456914 (mod 79164837199872), clock 43, endpoint 72500588696 + 282429536481 z. -/
def route1881 : Chain :=
  ⟨⟨20321873456914, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20321873456914 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 2153519 (mod 8388608): B = 20323156913938 (mod 79164837199872), clock 43, endpoint 24168389195 + 94143178827 z. -/
def route1882 : Chain :=
  ⟨⟨20323156913938, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20323156913938 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 2153529 (mod 8388608): B = 20323251285778 (mod 79164837199872), clock 43, endpoint 8056167140 + 31381059609 z. -/
def route1883 : Chain :=
  ⟨⟨20323251285778, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20323251285778 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 2153599 (mod 8388608): B = 20323911888658 (mod 79164837199872), clock 43, endpoint 8056429004 + 31381059609 z. -/
def route1884 : Chain :=
  ⟨⟨20323911888658, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20323911888658 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 2153763 (mod 8388608): B = 20325459586834 (mod 79164837199872), clock 43, endpoint 217540147859 + 847288609443 z. -/
def route1885 : Chain :=
  ⟨⟨20325459586834, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20325459586834 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 2153777 (mod 8388608): B = 20325591707410 (mod 79164837199872), clock 43, endpoint 8057094887 + 31381059609 z. -/
def route1886 : Chain :=
  ⟨⟨20325591707410, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20325591707410 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 2154167 (mod 8388608): B = 20329272209170 (mod 79164837199872), clock 43, endpoint 24175661528 + 94143178827 z. -/
def route1887 : Chain :=
  ⟨⟨20329272209170, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20329272209170 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 2154191 (mod 8388608): B = 20329498701586 (mod 79164837199872), clock 43, endpoint 8058643625 + 31381059609 z. -/
def route1888 : Chain :=
  ⟨⟨20329498701586, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20329498701586 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 2154379 (mod 8388608): B = 20331272892178 (mod 79164837199872), clock 43, endpoint 24178040750 + 94143178827 z. -/
def route1889 : Chain :=
  ⟨⟨20331272892178, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20331272892178 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 2154496 (mod 8388608): B = 20332377042706 (mod 79164837199872), clock 43, endpoint 72538061429 + 282429536481 z. -/
def route1890 : Chain :=
  ⟨⟨20332377042706, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20332377042706 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 2154529 (mod 8388608): B = 20332688469778 (mod 79164837199872), clock 43, endpoint 217617517439 + 847288609443 z. -/
def route1891 : Chain :=
  ⟨⟨20332688469778, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20332688469778 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 2154689 (mod 8388608): B = 20334198419218 (mod 79164837199872), clock 43, endpoint 24181519799 + 94143178827 z. -/
def route1892 : Chain :=
  ⟨⟨20334198419218, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20334198419218 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 2154984 (mod 8388608): B = 20336982388498 (mod 79164837199872), clock 43, endpoint 217663474565 + 847288609443 z. -/
def route1893 : Chain :=
  ⟨⟨20336982388498, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20336982388498 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 2155348 (mod 8388608): B = 20340417523474 (mod 79164837199872), clock 43, endpoint 653100720797 + 2541865828329 z. -/
def route1894 : Chain :=
  ⟨⟨20340417523474, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20340417523474 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 2155375 (mod 8388608): B = 20340672327442 (mod 79164837199872), clock 43, endpoint 8063072867 + 31381059609 z. -/
def route1895 : Chain :=
  ⟨⟨20340672327442, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20340672327442 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 2155412 (mod 8388608): B = 20341021503250 (mod 79164837199872), clock 43, endpoint 72568901522 + 282429536481 z. -/
def route1896 : Chain :=
  ⟨⟨20341021503250, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20341021503250 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 2155627 (mod 8388608): B = 20343050497810 (mod 79164837199872), clock 43, endpoint 217728420572 + 847288609443 z. -/
def route1897 : Chain :=
  ⟨⟨20343050497810, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20343050497810 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 2155757 (mod 8388608): B = 20344277331730 (mod 79164837199872), clock 43, endpoint 8064501896 + 31381059609 z. -/
def route1898 : Chain :=
  ⟨⟨20344277331730, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20344277331730 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 2155838 (mod 8388608): B = 20345041743634 (mod 79164837199872), clock 43, endpoint 24194414729 + 94143178827 z. -/
def route1899 : Chain :=
  ⟨⟨20345041743634, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20345041743634 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 2156222 (mod 8388608): B = 20348665622290 (mod 79164837199872), clock 43, endpoint 24198724262 + 94143178827 z. -/
def route1900 : Chain :=
  ⟨⟨20348665622290, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20348665622290 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 2156257 (mod 8388608): B = 20348995923730 (mod 79164837199872), clock 43, endpoint 24199117058 + 94143178827 z. -/
def route1901 : Chain :=
  ⟨⟨20348995923730, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20348995923730 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 2156276 (mod 8388608): B = 20349175230226 (mod 79164837199872), clock 43, endpoint 217793972603 + 847288609443 z. -/
def route1902 : Chain :=
  ⟨⟨20349175230226, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20349175230226 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 2156360 (mod 8388608): B = 20349967953682 (mod 79164837199872), clock 43, endpoint 24200273000 + 94143178827 z. -/
def route1903 : Chain :=
  ⟨⟨20349967953682, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20349967953682 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 2156706 (mod 8388608): B = 20353233219346 (mod 79164837199872), clock 43, endpoint 217837404614 + 847288609443 z. -/
def route1904 : Chain :=
  ⟨⟨20353233219346, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20353233219346 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 2157034 (mod 8388608): B = 20356328615698 (mod 79164837199872), clock 43, endpoint 24207837128 + 94143178827 z. -/
def route1905 : Chain :=
  ⟨⟨20356328615698, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20356328615698 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 2157711 (mod 8388608): B = 20362717589266 (mod 79164837199872), clock 43, endpoint 8071811642 + 31381059609 z. -/
def route1906 : Chain :=
  ⟨⟨20362717589266, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20362717589266 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 2158082 (mod 8388608): B = 20366218784530 (mod 79164837199872), clock 43, endpoint 72658795682 + 282429536481 z. -/
def route1907 : Chain :=
  ⟨⟨20366218784530, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20366218784530 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 2158466 (mod 8388608): B = 20369842663186 (mod 79164837199872), clock 43, endpoint 72671724281 + 282429536481 z. -/
def route1908 : Chain :=
  ⟨⟨20369842663186, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20369842663186 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 2158681 (mod 8388608): B = 20371871657746 (mod 79164837199872), clock 43, endpoint 897271148 + 3486784401 z. -/
def route1909 : Chain :=
  ⟨⟨20371871657746, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20371871657746 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 2158692 (mod 8388608): B = 20371975466770 (mod 79164837199872), clock 43, endpoint 24226444433 + 94143178827 z. -/
def route1910 : Chain :=
  ⟨⟨20371975466770, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20371975466770 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 2158736 (mod 8388608): B = 20372390702866 (mod 79164837199872), clock 43, endpoint 218042444099 + 847288609443 z. -/
def route1911 : Chain :=
  ⟨⟨20372390702866, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20372390702866 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 2158857 (mod 8388608): B = 20373532602130 (mod 79164837199872), clock 43, endpoint 8076098729 + 31381059609 z. -/
def route1912 : Chain :=
  ⟨⟨20373532602130, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20373532602130 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 2159058 (mod 8388608): B = 20375429476114 (mod 79164837199872), clock 43, endpoint 72691655870 + 282429536481 z. -/
def route1913 : Chain :=
  ⟨⟨20375429476114, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20375429476114 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 2159110 (mod 8388608): B = 20375920209682 (mod 79164837199872), clock 43, endpoint 24231135539 + 94143178827 z. -/
def route1914 : Chain :=
  ⟨⟨20375920209682, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20375920209682 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 2159133 (mod 8388608): B = 20376137264914 (mod 79164837199872), clock 43, endpoint 2692377074 + 10460353203 z. -/
def route1915 : Chain :=
  ⟨⟨20376137264914, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20376137264914 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 2159145 (mod 8388608): B = 20376250511122 (mod 79164837199872), clock 43, endpoint 24231528335 + 94143178827 z. -/
def route1916 : Chain :=
  ⟨⟨20376250511122, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20376250511122 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 2159151 (mod 8388608): B = 20376307134226 (mod 79164837199872), clock 43, endpoint 2692399520 + 10460353203 z. -/
def route1917 : Chain :=
  ⟨⟨20376307134226, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20376307134226 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 2159182 (mod 8388608): B = 20376599686930 (mod 79164837199872), clock 43, endpoint 24231943577 + 94143178827 z. -/
def route1918 : Chain :=
  ⟨⟨20376599686930, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20376599686930 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 2159235 (mod 8388608): B = 20377099857682 (mod 79164837199872), clock 43, endpoint 218092845431 + 847288609443 z. -/
def route1919 : Chain :=
  ⟨⟨20377099857682, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20377099857682 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 2159265 (mod 8388608): B = 20377382973202 (mod 79164837199872), clock 43, endpoint 72698625191 + 282429536481 z. -/
def route1920 : Chain :=
  ⟨⟨20377382973202, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20377382973202 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 2160086 (mod 8388608): B = 20385130901266 (mod 79164837199872), clock 43, endpoint 24242088935 + 94143178827 z. -/
def route1921 : Chain :=
  ⟨⟨20385130901266, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20385130901266 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 2160665 (mod 8388608): B = 20390595030802 (mod 79164837199872), clock 43, endpoint 8082862301 + 31381059609 z. -/
def route1922 : Chain :=
  ⟨⟨20390595030802, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20390595030802 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 2161063 (mod 8388608): B = 20394351030034 (mod 79164837199872), clock 43, endpoint 24253053554 + 94143178827 z. -/
def route1923 : Chain :=
  ⟨⟨20394351030034, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20394351030034 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 2161263 (mod 8388608): B = 20396238466834 (mod 79164837199872), clock 43, endpoint 8085099368 + 31381059609 z. -/
def route1924 : Chain :=
  ⟨⟨20396238466834, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20396238466834 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 2161375 (mod 8388608): B = 20397295431442 (mod 79164837199872), clock 43, endpoint 24256555049 + 94143178827 z. -/
def route1925 : Chain :=
  ⟨⟨20397295431442, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20397295431442 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 2161693 (mod 8388608): B = 20400296455954 (mod 79164837199872), clock 43, endpoint 24260123882 + 94143178827 z. -/
def route1926 : Chain :=
  ⟨⟨20400296455954, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20400296455954 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 2161737 (mod 8388608): B = 20400711692050 (mod 79164837199872), clock 43, endpoint 72781853042 + 282429536481 z. -/
def route1927 : Chain :=
  ⟨⟨20400711692050, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20400711692050 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 2161744 (mod 8388608): B = 20400777752338 (mod 79164837199872), clock 43, endpoint 8086898747 + 31381059609 z. -/
def route1928 : Chain :=
  ⟨⟨20400777752338, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20400777752338 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 2161932 (mod 8388608): B = 20402551942930 (mod 79164837199872), clock 43, endpoint 218365255034 + 847288609443 z. -/
def route1929 : Chain :=
  ⟨⟨20402551942930, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20402551942930 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 2162441 (mod 8388608): B = 20407355469586 (mod 79164837199872), clock 43, endpoint 8089506164 + 31381059609 z. -/
def route1930 : Chain :=
  ⟨⟨20407355469586, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20407355469586 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 2162685 (mod 8388608): B = 20409658142482 (mod 79164837199872), clock 43, endpoint 2696806316 + 10460353203 z. -/
def route1931 : Chain :=
  ⟨⟨20409658142482, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20409658142482 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 2162966 (mod 8388608): B = 20412309991186 (mod 79164837199872), clock 43, endpoint 72823231289 + 282429536481 z. -/
def route1932 : Chain :=
  ⟨⟨20412309991186, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20412309991186 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 2162973 (mod 8388608): B = 20412376051474 (mod 79164837199872), clock 43, endpoint 218470400903 + 847288609443 z. -/
def route1933 : Chain :=
  ⟨⟨20412376051474, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20412376051474 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 2163039 (mod 8388608): B = 20412998905618 (mod 79164837199872), clock 43, endpoint 8091743231 + 31381059609 z. -/
def route1934 : Chain :=
  ⟨⟨20412998905618, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20412998905618 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 2163459 (mod 8388608): B = 20416962522898 (mod 79164837199872), clock 43, endpoint 218519489171 + 847288609443 z. -/
def route1935 : Chain :=
  ⟨⟨20416962522898, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20416962522898 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 2163554 (mod 8388608): B = 20417859055378 (mod 79164837199872), clock 43, endpoint 2697889934 + 10460353203 z. -/
def route1936 : Chain :=
  ⟨⟨20417859055378, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20417859055378 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 2163869 (mod 8388608): B = 20420831768338 (mod 79164837199872), clock 43, endpoint 2698282730 + 10460353203 z. -/
def route1937 : Chain :=
  ⟨⟨20420831768338, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20420831768338 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 2164190 (mod 8388608): B = 20423861104402 (mod 79164837199872), clock 43, endpoint 218593323587 + 847288609443 z. -/
def route1938 : Chain :=
  ⟨⟨20423861104402, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20423861104402 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 2164539 (mod 8388608): B = 20427154681618 (mod 79164837199872), clock 43, endpoint 218628574220 + 847288609443 z. -/
def route1939 : Chain :=
  ⟨⟨20427154681618, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20427154681618 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 2164766 (mod 8388608): B = 20429296922386 (mod 79164837199872), clock 43, endpoint 218651502278 + 847288609443 z. -/
def route1940 : Chain :=
  ⟨⟨20429296922386, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20429296922386 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 2165202 (mod 8388608): B = 20433411534610 (mod 79164837199872), clock 43, endpoint 24299504480 + 94143178827 z. -/
def route1941 : Chain :=
  ⟨⟨20433411534610, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20433411534610 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 2165261 (mod 8388608): B = 20433968328466 (mod 79164837199872), clock 43, endpoint 8100055541 + 31381059609 z. -/
def route1942 : Chain :=
  ⟨⟨20433968328466, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20433968328466 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 2165585 (mod 8388608): B = 20437025976082 (mod 79164837199872), clock 43, endpoint 24303802790 + 94143178827 z. -/
def route1943 : Chain :=
  ⟨⟨20437025976082, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20437025976082 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 2165794 (mod 8388608): B = 20438998347538 (mod 79164837199872), clock 43, endpoint 24306148343 + 94143178827 z. -/
def route1944 : Chain :=
  ⟨⟨20438998347538, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20438998347538 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 2165915 (mod 8388608): B = 20440140246802 (mod 79164837199872), clock 43, endpoint 218767556648 + 847288609443 z. -/
def route1945 : Chain :=
  ⟨⟨20440140246802, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20440140246802 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 2166194 (mod 8388608): B = 20442773221138 (mod 79164837199872), clock 43, endpoint 72931912319 + 282429536481 z. -/
def route1946 : Chain :=
  ⟨⟨20442773221138, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20442773221138 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 2166228 (mod 8388608): B = 20443094085394 (mod 79164837199872), clock 43, endpoint 218799171110 + 847288609443 z. -/
def route1947 : Chain :=
  ⟨⟨20443094085394, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20443094085394 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 2166283 (mod 8388608): B = 20443613130514 (mod 79164837199872), clock 43, endpoint 24311636264 + 94143178827 z. -/
def route1948 : Chain :=
  ⟨⟨20443613130514, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20443613130514 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 2166347 (mod 8388608): B = 20444217110290 (mod 79164837199872), clock 43, endpoint 72937063556 + 282429536481 z. -/
def route1949 : Chain :=
  ⟨⟨20444217110290, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20444217110290 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 2166862 (mod 8388608): B = 20449077260050 (mod 79164837199872), clock 43, endpoint 8106044744 + 31381059609 z. -/
def route1950 : Chain :=
  ⟨⟨20449077260050, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20449077260050 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 2167168 (mod 8388608): B = 20451965038354 (mod 79164837199872), clock 43, endpoint 72964705169 + 282429536481 z. -/
def route1951 : Chain :=
  ⟨⟨20451965038354, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20451965038354 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 2167202 (mod 8388608): B = 20452285902610 (mod 79164837199872), clock 43, endpoint 72965849888 + 282429536481 z. -/
def route1952 : Chain :=
  ⟨⟨20452285902610, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20452285902610 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 2167219 (mod 8388608): B = 20452446334738 (mod 79164837199872), clock 43, endpoint 218899266743 + 847288609443 z. -/
def route1953 : Chain :=
  ⟨⟨20452446334738, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20452446334738 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 2167241 (mod 8388608): B = 20452653952786 (mod 79164837199872), clock 43, endpoint 72967162952 + 282429536481 z. -/
def route1954 : Chain :=
  ⟨⟨20452653952786, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20452653952786 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 2167457 (mod 8388608): B = 20454692384530 (mod 79164837199872), clock 43, endpoint 72974435285 + 282429536481 z. -/
def route1955 : Chain :=
  ⟨⟨20454692384530, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20454692384530 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 2167467 (mod 8388608): B = 20454786756370 (mod 79164837199872), clock 43, endpoint 24324923990 + 94143178827 z. -/
def route1956 : Chain :=
  ⟨⟨20454786756370, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20454786756370 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 2169197 (mod 8388608): B = 20471113084690 (mod 79164837199872), clock 43, endpoint 2704926593 + 10460353203 z. -/
def route1957 : Chain :=
  ⟨⟨20471113084690, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20471113084690 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 2169294 (mod 8388608): B = 20472028491538 (mod 79164837199872), clock 43, endpoint 73036283816 + 282429536481 z. -/
def route1958 : Chain :=
  ⟨⟨20472028491538, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20472028491538 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 2169430 (mod 8388608): B = 20473311948562 (mod 79164837199872), clock 43, endpoint 73040862692 + 282429536481 z. -/
def route1959 : Chain :=
  ⟨⟨20473311948562, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20473311948562 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 2169623 (mod 8388608): B = 20475133325074 (mod 79164837199872), clock 43, endpoint 24349120220 + 94143178827 z. -/
def route1960 : Chain :=
  ⟨⟨20475133325074, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20475133325074 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 2169748 (mod 8388608): B = 20476312973074 (mod 79164837199872), clock 43, endpoint 219154707560 + 847288609443 z. -/
def route1961 : Chain :=
  ⟨⟨20476312973074, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20476312973074 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 2169767 (mod 8388608): B = 20476492279570 (mod 79164837199872), clock 43, endpoint 73052208884 + 282429536481 z. -/
def route1962 : Chain :=
  ⟨⟨20476492279570, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20476492279570 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 2170497 (mod 8388608): B = 20483381423890 (mod 79164837199872), clock 43, endpoint 24358928897 + 94143178827 z. -/
def route1963 : Chain :=
  ⟨⟨20483381423890, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20483381423890 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 2170839 (mod 8388608): B = 20486608940818 (mod 79164837199872), clock 43, endpoint 219264903659 + 847288609443 z. -/
def route1964 : Chain :=
  ⟨⟨20486608940818, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20486608940818 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 2171204 (mod 8388608): B = 20490053512978 (mod 79164837199872), clock 43, endpoint 5921147799821 + 22876792454961 z. -/
def route1965 : Chain :=
  ⟨⟨20490053512978, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20490053512978 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 2171460 (mod 8388608): B = 20492469432082 (mod 79164837199872), clock 43, endpoint 73109209187 + 282429536481 z. -/
def route1966 : Chain :=
  ⟨⟨20492469432082, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20492469432082 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 2171678 (mod 8388608): B = 20494526738194 (mod 79164837199872), clock 43, endpoint 24372182954 + 94143178827 z. -/
def route1967 : Chain :=
  ⟨⟨20494526738194, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20494526738194 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 2171921 (mod 8388608): B = 20496819973906 (mod 79164837199872), clock 43, endpoint 24374910080 + 94143178827 z. -/
def route1968 : Chain :=
  ⟨⟨20496819973906, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20496819973906 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 2172065 (mod 8388608): B = 20498178928402 (mod 79164837199872), clock 43, endpoint 219388735388 + 847288609443 z. -/
def route1969 : Chain :=
  ⟨⟨20498178928402, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20498178928402 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 2172510 (mod 8388608): B = 20502378475282 (mod 79164837199872), clock 43, endpoint 219433682468 + 847288609443 z. -/
def route1970 : Chain :=
  ⟨⟨20502378475282, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20502378475282 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 2172721 (mod 8388608): B = 20504369721106 (mod 79164837199872), clock 43, endpoint 8127962759 + 31381059609 z. -/
def route1971 : Chain :=
  ⟨⟨20504369721106, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20504369721106 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 2172842 (mod 8388608): B = 20505511620370 (mod 79164837199872), clock 43, endpoint 73155738674 + 282429536481 z. -/
def route1972 : Chain :=
  ⟨⟨20505511620370, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20505511620370 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 2172899 (mod 8388608): B = 20506049539858 (mod 79164837199872), clock 43, endpoint 73157657762 + 282429536481 z. -/
def route1973 : Chain :=
  ⟨⟨20506049539858, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20506049539858 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 2173505 (mod 8388608): B = 20511768473362 (mod 79164837199872), clock 43, endpoint 73178060708 + 282429536481 z. -/
def route1974 : Chain :=
  ⟨⟨20511768473362, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20511768473362 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 2173696 (mod 8388608): B = 20513570975506 (mod 79164837199872), clock 43, endpoint 24394830446 + 94143178827 z. -/
def route1975 : Chain :=
  ⟨⟨20513570975506, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20513570975506 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 2173963 (mod 8388608): B = 20516090703634 (mod 79164837199872), clock 43, endpoint 8132608973 + 31381059609 z. -/
def route1976 : Chain :=
  ⟨⟨20516090703634, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20516090703634 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 2174036 (mod 8388608): B = 20516779618066 (mod 79164837199872), clock 43, endpoint 73195938533 + 282429536481 z. -/
def route1977 : Chain :=
  ⟨⟨20516779618066, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20516779618066 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 2174671 (mod 8388608): B = 20522772229906 (mod 79164837199872), clock 43, endpoint 24405772619 + 94143178827 z. -/
def route1978 : Chain :=
  ⟨⟨20522772229906, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20522772229906 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 2174717 (mod 8388608): B = 20523206340370 (mod 79164837199872), clock 43, endpoint 24406288868 + 94143178827 z. -/
def route1979 : Chain :=
  ⟨⟨20523206340370, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20523206340370 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 2175017 (mod 8388608): B = 20526037495570 (mod 79164837199872), clock 43, endpoint 219686901185 + 847288609443 z. -/
def route1980 : Chain :=
  ⟨⟨20526037495570, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20526037495570 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 2175230 (mod 8388608): B = 20528047615762 (mod 79164837199872), clock 43, endpoint 24412046132 + 94143178827 z. -/
def route1981 : Chain :=
  ⟨⟨20528047615762, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20528047615762 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 2175394 (mod 8388608): B = 20529595313938 (mod 79164837199872), clock 43, endpoint 73241659982 + 282429536481 z. -/
def route1982 : Chain :=
  ⟨⟨20529595313938, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20529595313938 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 2175680 (mod 8388608): B = 20532294348562 (mod 79164837199872), clock 43, endpoint 24417096365 + 94143178827 z. -/
def route1983 : Chain :=
  ⟨⟨20532294348562, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20532294348562 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 2175914 (mod 8388608): B = 20534502649618 (mod 79164837199872), clock 43, endpoint 8139907496 + 31381059609 z. -/
def route1984 : Chain :=
  ⟨⟨20534502649618, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20534502649618 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 2176263 (mod 8388608): B = 20537796226834 (mod 79164837199872), clock 43, endpoint 2713737692 + 10460353203 z. -/
def route1985 : Chain :=
  ⟨⟨20537796226834, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20537796226834 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 2177366 (mod 8388608): B = 20548205440786 (mod 79164837199872), clock 43, endpoint 659772483482 + 2541865828329 z. -/
def route1986 : Chain :=
  ⟨⟨20548205440786, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20548205440786 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 2177552 (mod 8388608): B = 20549960757010 (mod 79164837199872), clock 43, endpoint 73314316010 + 282429536481 z. -/
def route1987 : Chain :=
  ⟨⟨20549960757010, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20549960757010 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 2177639 (mod 8388608): B = 20550781792018 (mod 79164837199872), clock 43, endpoint 24439081718 + 94143178827 z. -/
def route1988 : Chain :=
  ⟨⟨20550781792018, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20550781792018 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 2178002 (mod 8388608): B = 20554207489810 (mod 79164837199872), clock 43, endpoint 8147718524 + 31381059609 z. -/
def route1989 : Chain :=
  ⟨⟨20554207489810, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20554207489810 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 2178177 (mod 8388608): B = 20555858997010 (mod 79164837199872), clock 43, endpoint 8148373184 + 31381059609 z. -/
def route1990 : Chain :=
  ⟨⟨20555858997010, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20555858997010 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 2178307 (mod 8388608): B = 20557085830930 (mod 79164837199872), clock 43, endpoint 73339735520 + 282429536481 z. -/
def route1991 : Chain :=
  ⟨⟨20557085830930, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20557085830930 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 2178377 (mod 8388608): B = 20557746433810 (mod 79164837199872), clock 43, endpoint 73342092296 + 282429536481 z. -/
def route1992 : Chain :=
  ⟨⟨20557746433810, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20557746433810 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 2178760 (mod 8388608): B = 20561360875282 (mod 79164837199872), clock 43, endpoint 73354987226 + 282429536481 z. -/
def route1993 : Chain :=
  ⟨⟨20561360875282, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20561360875282 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 2178795 (mod 8388608): B = 20561691176722 (mod 79164837199872), clock 43, endpoint 73356165614 + 282429536481 z. -/
def route1994 : Chain :=
  ⟨⟨20561691176722, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20561691176722 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 2178864 (mod 8388608): B = 20562342342418 (mod 79164837199872), clock 43, endpoint 73358488721 + 282429536481 z. -/
def route1995 : Chain :=
  ⟨⟨20562342342418, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20562342342418 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 2179182 (mod 8388608): B = 20565343366930 (mod 79164837199872), clock 43, endpoint 220107585647 + 847288609443 z. -/
def route1996 : Chain :=
  ⟨⟨20565343366930, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20565343366930 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 2179716 (mod 8388608): B = 20570382823186 (mod 79164837199872), clock 43, endpoint 220161522143 + 847288609443 z. -/
def route1997 : Chain :=
  ⟨⟨20570382823186, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20570382823186 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 2179754 (mod 8388608): B = 20570741436178 (mod 79164837199872), clock 43, endpoint 24462817814 + 94143178827 z. -/
def route1998 : Chain :=
  ⟨⟨20570741436178, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20570741436178 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 2180093 (mod 8388608): B = 20573940641554 (mod 79164837199872), clock 43, endpoint 8155540775 + 31381059609 z. -/
def route1999 : Chain :=
  ⟨⟨20573940641554, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20573940641554 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 2180125 (mod 8388608): B = 20574242631442 (mod 79164837199872), clock 43, endpoint 8155660484 + 31381059609 z. -/
def route2000 : Chain :=
  ⟨⟨20574242631442, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20574242631442 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 2180555 (mod 8388608): B = 20578300620562 (mod 79164837199872), clock 43, endpoint 24471807230 + 94143178827 z. -/
def route2001 : Chain :=
  ⟨⟨20578300620562, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20578300620562 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 2180798 (mod 8388608): B = 20580593856274 (mod 79164837199872), clock 43, endpoint 24474534356 + 94143178827 z. -/
def route2002 : Chain :=
  ⟨⟨20580593856274, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20580593856274 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 2181057 (mod 8388608): B = 20583038086930 (mod 79164837199872), clock 43, endpoint 73432323137 + 282429536481 z. -/
def route2003 : Chain :=
  ⟨⟨20583038086930, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20583038086930 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 2181602 (mod 8388608): B = 20588181352210 (mod 79164837199872), clock 43, endpoint 24483557441 + 94143178827 z. -/
def route2004 : Chain :=
  ⟨⟨20588181352210, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20588181352210 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 2181831 (mod 8388608): B = 20590342467346 (mod 79164837199872), clock 43, endpoint 8162042483 + 31381059609 z. -/
def route2005 : Chain :=
  ⟨⟨20590342467346, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20590342467346 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 2181927 (mod 8388608): B = 20591248437010 (mod 79164837199872), clock 43, endpoint 661154530430 + 2541865828329 z. -/
def route2006 : Chain :=
  ⟨⟨20591248437010, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20591248437010 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 2182493 (mod 8388608): B = 20596589883154 (mod 79164837199872), clock 43, endpoint 8164518968 + 31381059609 z. -/
def route2007 : Chain :=
  ⟨⟨20596589883154, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20596589883154 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 2182996 (mod 8388608): B = 20601336786706 (mod 79164837199872), clock 43, endpoint 661478452409 + 2541865828329 z. -/
def route2008 : Chain :=
  ⟨⟨20601336786706, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20601336786706 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 2183209 (mod 8388608): B = 20603346906898 (mod 79164837199872), clock 43, endpoint 220514331467 + 847288609443 z. -/
def route2009 : Chain :=
  ⟨⟨20603346906898, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20603346906898 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 2183263 (mod 8388608): B = 20603856514834 (mod 79164837199872), clock 43, endpoint 8167399472 + 31381059609 z. -/
def route2010 : Chain :=
  ⟨⟨20603856514834, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20603856514834 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 2183478 (mod 8388608): B = 20605885509394 (mod 79164837199872), clock 43, endpoint 24504611303 + 94143178827 z. -/
def route2011 : Chain :=
  ⟨⟨20605885509394, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20605885509394 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 2183480 (mod 8388608): B = 20605904383762 (mod 79164837199872), clock 43, endpoint 24504633749 + 94143178827 z. -/
def route2012 : Chain :=
  ⟨⟨20605904383762, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20605904383762 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 2183513 (mod 8388608): B = 20606215810834 (mod 79164837199872), clock 43, endpoint 24505004099 + 94143178827 z. -/
def route2013 : Chain :=
  ⟨⟨20606215810834, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20606215810834 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 2183607 (mod 8388608): B = 20607102906130 (mod 79164837199872), clock 43, endpoint 8168686346 + 31381059609 z. -/
def route2014 : Chain :=
  ⟨⟨20607102906130, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20607102906130 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 2183679 (mod 8388608): B = 20607782383378 (mod 79164837199872), clock 43, endpoint 73520601221 + 282429536481 z. -/
def route2015 : Chain :=
  ⟨⟨20607782383378, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20607782383378 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 2183808 (mod 8388608): B = 20608999780114 (mod 79164837199872), clock 43, endpoint 73524944423 + 282429536481 z. -/
def route2016 : Chain :=
  ⟨⟨20608999780114, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20608999780114 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 2183954 (mod 8388608): B = 20610377608978 (mod 79164837199872), clock 43, endpoint 8169984443 + 31381059609 z. -/
def route2017 : Chain :=
  ⟨⟨20610377608978, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20610377608978 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 2185184 (mod 8388608): B = 20621985345298 (mod 79164837199872), clock 43, endpoint 24523757300 + 94143178827 z. -/
def route2018 : Chain :=
  ⟨⟨20621985345298, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20621985345298 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 2185321 (mod 8388608): B = 20623278239506 (mod 79164837199872), clock 43, endpoint 908344253 + 3486784401 z. -/
def route2019 : Chain :=
  ⟨⟨20623278239506, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20623278239506 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 2185339 (mod 8388608): B = 20623448108818 (mod 79164837199872), clock 43, endpoint 73576490474 + 282429536481 z. -/
def route2020 : Chain :=
  ⟨⟨20623448108818, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20623448108818 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 2185444 (mod 8388608): B = 20624439013138 (mod 79164837199872), clock 43, endpoint 73580025638 + 282429536481 z. -/
def route2021 : Chain :=
  ⟨⟨20624439013138, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20624439013138 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 2185796 (mod 8388608): B = 20627760901906 (mod 79164837199872), clock 43, endpoint 220775630555 + 847288609443 z. -/
def route2022 : Chain :=
  ⟨⟨20627760901906, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20627760901906 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 2186046 (mod 8388608): B = 20630120197906 (mod 79164837199872), clock 43, endpoint 73600293908 + 282429536481 z. -/
def route2023 : Chain :=
  ⟨⟨20630120197906, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20630120197906 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 2186081 (mod 8388608): B = 20630450499346 (mod 79164837199872), clock 43, endpoint 73601472296 + 282429536481 z. -/
def route2024 : Chain :=
  ⟨⟨20630450499346, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20630450499346 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 2186206 (mod 8388608): B = 20631630147346 (mod 79164837199872), clock 43, endpoint 220817042471 + 847288609443 z. -/
def route2025 : Chain :=
  ⟨⟨20631630147346, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20631630147346 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 2186319 (mod 8388608): B = 20632696549138 (mod 79164837199872), clock 43, endpoint 220828456001 + 847288609443 z. -/
def route2026 : Chain :=
  ⟨⟨20632696549138, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20632696549138 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 2186685 (mod 8388608): B = 20636150558482 (mod 79164837199872), clock 43, endpoint 73621807904 + 282429536481 z. -/
def route2027 : Chain :=
  ⟨⟨20636150558482, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20636150558482 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 2186914 (mod 8388608): B = 20638311673618 (mod 79164837199872), clock 43, endpoint 8181057548 + 31381059609 z. -/
def route2028 : Chain :=
  ⟨⟨20638311673618, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20638311673618 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 2187219 (mod 8388608): B = 20641190014738 (mod 79164837199872), clock 43, endpoint 73639786736 + 282429536481 z. -/
def route2029 : Chain :=
  ⟨⟨20641190014738, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20641190014738 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 2187309 (mod 8388608): B = 20642039361298 (mod 79164837199872), clock 43, endpoint 24547605626 + 94143178827 z. -/
def route2030 : Chain :=
  ⟨⟨20642039361298, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20642039361298 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 2187707 (mod 8388608): B = 20645795360530 (mod 79164837199872), clock 43, endpoint 73656216830 + 282429536481 z. -/
def route2031 : Chain :=
  ⟨⟨20645795360530, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20645795360530 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 2187789 (mod 8388608): B = 20646569209618 (mod 79164837199872), clock 43, endpoint 8184330848 + 31381059609 z. -/
def route2032 : Chain :=
  ⟨⟨20646569209618, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20646569209618 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 2188305 (mod 8388608): B = 20651438796562 (mod 79164837199872), clock 43, endpoint 8186261159 + 31381059609 z. -/
def route2033 : Chain :=
  ⟨⟨20651438796562, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20651438796562 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 2188372 (mod 8388608): B = 20652071087890 (mod 79164837199872), clock 43, endpoint 221035818593 + 847288609443 z. -/
def route2034 : Chain :=
  ⟨⟨20652071087890, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20652071087890 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 2188391 (mod 8388608): B = 20652250394386 (mod 79164837199872), clock 43, endpoint 24559748633 + 94143178827 z. -/
def route2035 : Chain :=
  ⟨⟨20652250394386, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20652250394386 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 2188658 (mod 8388608): B = 20654770122514 (mod 79164837199872), clock 43, endpoint 8187581702 + 31381059609 z. -/
def route2036 : Chain :=
  ⟨⟨20654770122514, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20654770122514 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 2188840 (mod 8388608): B = 20656487690002 (mod 79164837199872), clock 43, endpoint 24564787643 + 94143178827 z. -/
def route2037 : Chain :=
  ⟨⟨20656487690002, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20656487690002 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 2188867 (mod 8388608): B = 20656742493970 (mod 79164837199872), clock 43, endpoint 221085815906 + 847288609443 z. -/
def route2038 : Chain :=
  ⟨⟨20656742493970, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20656742493970 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 2188967 (mod 8388608): B = 20657686212370 (mod 79164837199872), clock 43, endpoint 8188737644 + 31381059609 z. -/
def route2039 : Chain :=
  ⟨⟨20657686212370, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20657686212370 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 2189383 (mod 8388608): B = 20661612080914 (mod 79164837199872), clock 43, endpoint 221137934318 + 847288609443 z. -/
def route2040 : Chain :=
  ⟨⟨20661612080914, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20661612080914 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 2189442 (mod 8388608): B = 20662168874770 (mod 79164837199872), clock 43, endpoint 24571543733 + 94143178827 z. -/
def route2041 : Chain :=
  ⟨⟨20662168874770, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20662168874770 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 2189499 (mod 8388608): B = 20662706794258 (mod 79164837199872), clock 43, endpoint 221149650863 + 847288609443 z. -/
def route2042 : Chain :=
  ⟨⟨20662706794258, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20662706794258 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 2189504 (mod 8388608): B = 20662753980178 (mod 79164837199872), clock 43, endpoint 73716718628 + 282429536481 z. -/
def route2043 : Chain :=
  ⟨⟨20662753980178, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20662753980178 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 2189537 (mod 8388608): B = 20663065407250 (mod 79164837199872), clock 43, endpoint 24572609894 + 94143178827 z. -/
def route2044 : Chain :=
  ⟨⟨20663065407250, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20663065407250 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 2189550 (mod 8388608): B = 20663188090642 (mod 79164837199872), clock 43, endpoint 663464406296 + 2541865828329 z. -/
def route2045 : Chain :=
  ⟨⟨20663188090642, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20663188090642 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 2189572 (mod 8388608): B = 20663395708690 (mod 79164837199872), clock 43, endpoint 24573002690 + 94143178827 z. -/
def route2046 : Chain :=
  ⟨⟨20663395708690, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20663395708690 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 2189744 (mod 8388608): B = 20665018904338 (mod 79164837199872), clock 43, endpoint 24574933001 + 94143178827 z. -/
def route2047 : Chain :=
  ⟨⟨20665018904338, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20665018904338 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 2189950 (mod 8388608): B = 20666962964242 (mod 79164837199872), clock 43, endpoint 1990756835705 + 7625597484987 z. -/
def route2048 : Chain :=
  ⟨⟨20666962964242, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20666962964242 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 2189954 (mod 8388608): B = 20667000712978 (mod 79164837199872), clock 43, endpoint 24577289777 + 94143178827 z. -/
def route2049 : Chain :=
  ⟨⟨20667000712978, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20667000712978 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 2190232 (mod 8388608): B = 20669624250130 (mod 79164837199872), clock 43, endpoint 24580409699 + 94143178827 z. -/
def route2050 : Chain :=
  ⟨⟨20669624250130, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20669624250130 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 2190958 (mod 8388608): B = 20676475645714 (mod 79164837199872), clock 43, endpoint 663891050033 + 2541865828329 z. -/
def route2051 : Chain :=
  ⟨⟨20676475645714, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20676475645714 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 2191083 (mod 8388608): B = 20677655293714 (mod 79164837199872), clock 43, endpoint 73769880755 + 282429536481 z. -/
def route2052 : Chain :=
  ⟨⟨20677655293714, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20677655293714 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 2191241 (mod 8388608): B = 20679146368786 (mod 79164837199872), clock 43, endpoint 24591733445 + 94143178827 z. -/
def route2053 : Chain :=
  ⟨⟨20679146368786, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20679146368786 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 2191360 (mod 8388608): B = 20680269393682 (mod 79164837199872), clock 43, endpoint 664012861670 + 2541865828329 z. -/
def route2054 : Chain :=
  ⟨⟨20680269393682, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20680269393682 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 2191378 (mod 8388608): B = 20680439262994 (mod 79164837199872), clock 43, endpoint 221339438642 + 847288609443 z. -/
def route2055 : Chain :=
  ⟨⟨20680439262994, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20680439262994 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 2192494 (mod 8388608): B = 20690971160338 (mod 79164837199872), clock 43, endpoint 24605795540 + 94143178827 z. -/
def route2056 : Chain :=
  ⟨⟨20690971160338, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20690971160338 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 2192914 (mod 8388608): B = 20694934777618 (mod 79164837199872), clock 43, endpoint 24610509092 + 94143178827 z. -/
def route2057 : Chain :=
  ⟨⟨20694934777618, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20694934777618 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 2193321 (mod 8388608): B = 20698775711506 (mod 79164837199872), clock 43, endpoint 8205025583 + 31381059609 z. -/
def route2058 : Chain :=
  ⟨⟨20698775711506, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20698775711506 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 2193741 (mod 8388608): B = 20702739328786 (mod 79164837199872), clock 43, endpoint 8206596767 + 31381059609 z. -/
def route2059 : Chain :=
  ⟨⟨20702739328786, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20702739328786 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 2194390 (mod 8388608): B = 20708864061202 (mod 79164837199872), clock 43, endpoint 73881221573 + 282429536481 z. -/
def route2060 : Chain :=
  ⟨⟨20708864061202, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20708864061202 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 2195209 (mod 8388608): B = 20716593114898 (mod 79164837199872), clock 43, endpoint 221726387549 + 847288609443 z. -/
def route2061 : Chain :=
  ⟨⟨20716593114898, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20716593114898 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 2195516 (mod 8388608): B = 20719490330386 (mod 79164837199872), clock 43, endpoint 221757395978 + 847288609443 z. -/
def route2062 : Chain :=
  ⟨⟨20719490330386, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20719490330386 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 2195596 (mod 8388608): B = 20720245305106 (mod 79164837199872), clock 43, endpoint 73921825451 + 282429536481 z. -/
def route2063 : Chain :=
  ⟨⟨20720245305106, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20720245305106 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 2195626 (mod 8388608): B = 20720528420626 (mod 79164837199872), clock 43, endpoint 221768506496 + 847288609443 z. -/
def route2064 : Chain :=
  ⟨⟨20720528420626, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20720528420626 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 2196356 (mod 8388608): B = 20727417564946 (mod 79164837199872), clock 43, endpoint 221842239905 + 847288609443 z. -/
def route2065 : Chain :=
  ⟨⟨20727417564946, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20727417564946 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 2196675 (mod 8388608): B = 20730428026642 (mod 79164837199872), clock 43, endpoint 73958153465 + 282429536481 z. -/
def route2066 : Chain :=
  ⟨⟨20730428026642, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20730428026642 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 2196730 (mod 8388608): B = 20730947071762 (mod 79164837199872), clock 43, endpoint 8217778358 + 31381059609 z. -/
def route2067 : Chain :=
  ⟨⟨20730947071762, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20730947071762 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 2197322 (mod 8388608): B = 20736533884690 (mod 79164837199872), clock 43, endpoint 8219992979 + 31381059609 z. -/
def route2068 : Chain :=
  ⟨⟨20736533884690, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20736533884690 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 2197435 (mod 8388608): B = 20737600286482 (mod 79164837199872), clock 43, endpoint 221951223947 + 847288609443 z. -/
def route2069 : Chain :=
  ⟨⟨20737600286482, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20737600286482 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 2197627 (mod 8388608): B = 20739412225810 (mod 79164837199872), clock 43, endpoint 73990205615 + 282429536481 z. -/
def route2070 : Chain :=
  ⟨⟨20739412225810, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20739412225810 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 2198230 (mod 8388608): B = 20745102847762 (mod 79164837199872), clock 43, endpoint 74010507554 + 282429536481 z. -/
def route2071 : Chain :=
  ⟨⟨20745102847762, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20745102847762 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 2198857 (mod 8388608): B = 20751019962130 (mod 79164837199872), clock 43, endpoint 74031617531 + 282429536481 z. -/
def route2072 : Chain :=
  ⟨⟨20751019962130, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20751019962130 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 2199009 (mod 8388608): B = 20752454414098 (mod 79164837199872), clock 43, endpoint 24678911702 + 94143178827 z. -/
def route2073 : Chain :=
  ⟨⟨20752454414098, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20752454414098 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 2199275 (mod 8388608): B = 20754964705042 (mod 79164837199872), clock 43, endpoint 74045690849 + 282429536481 z. -/
def route2074 : Chain :=
  ⟨⟨20754964705042, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20754964705042 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 2199403 (mod 8388608): B = 20756172664594 (mod 79164837199872), clock 43, endpoint 74050000382 + 282429536481 z. -/
def route2075 : Chain :=
  ⟨⟨20756172664594, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20756172664594 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 2199458 (mod 8388608): B = 20756691709714 (mod 79164837199872), clock 43, endpoint 24683950712 + 94143178827 z. -/
def route2076 : Chain :=
  ⟨⟨20756691709714, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20756691709714 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 2199518 (mod 8388608): B = 20757257940754 (mod 79164837199872), clock 43, endpoint 74053872227 + 282429536481 z. -/
def route2077 : Chain :=
  ⟨⟨20757257940754, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20757257940754 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 2199630 (mod 8388608): B = 20758314905362 (mod 79164837199872), clock 43, endpoint 222172929209 + 847288609443 z. -/
def route2078 : Chain :=
  ⟨⟨20758314905362, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20758314905362 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 2200106 (mod 8388608): B = 20762807004946 (mod 79164837199872), clock 43, endpoint 2743469228 + 10460353203 z. -/
def route2079 : Chain :=
  ⟨⟨20762807004946, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20762807004946 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 2200208 (mod 8388608): B = 20763769597714 (mod 79164837199872), clock 43, endpoint 222231309905 + 847288609443 z. -/
def route2080 : Chain :=
  ⟨⟨20763769597714, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20763769597714 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 2200223 (mod 8388608): B = 20763911155474 (mod 79164837199872), clock 43, endpoint 24692536109 + 94143178827 z. -/
def route2081 : Chain :=
  ⟨⟨20763911155474, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20763911155474 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 2200431 (mod 8388608): B = 20765874089746 (mod 79164837199872), clock 43, endpoint 8231623481 + 31381059609 z. -/
def route2082 : Chain :=
  ⟨⟨20765874089746, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20765874089746 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 2200815 (mod 8388608): B = 20769497968402 (mod 79164837199872), clock 43, endpoint 24699179972 + 94143178827 z. -/
def route2083 : Chain :=
  ⟨⟨20769497968402, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20769497968402 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 2201145 (mod 8388608): B = 20772612239122 (mod 79164837199872), clock 43, endpoint 74108650430 + 282429536481 z. -/
def route2084 : Chain :=
  ⟨⟨20772612239122, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20772612239122 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 2201441 (mod 8388608): B = 20775405645586 (mod 79164837199872), clock 43, endpoint 24706205408 + 94143178827 z. -/
def route2085 : Chain :=
  ⟨⟨20775405645586, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20775405645586 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 2201568 (mod 8388608): B = 20776604167954 (mod 79164837199872), clock 43, endpoint 8235876899 + 31381059609 z. -/
def route2086 : Chain :=
  ⟨⟨20776604167954, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20776604167954 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 2201599 (mod 8388608): B = 20776896720658 (mod 79164837199872), clock 43, endpoint 74123935802 + 282429536481 z. -/
def route2087 : Chain :=
  ⟨⟨20776896720658, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20776896720658 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 2201682 (mod 8388608): B = 20777680006930 (mod 79164837199872), clock 43, endpoint 222380190794 + 847288609443 z. -/
def route2088 : Chain :=
  ⟨⟨20777680006930, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20777680006930 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 2201807 (mod 8388608): B = 20778859654930 (mod 79164837199872), clock 43, endpoint 74130938795 + 282429536481 z. -/
def route2089 : Chain :=
  ⟨⟨20778859654930, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20778859654930 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 2202137 (mod 8388608): B = 20781973925650 (mod 79164837199872), clock 43, endpoint 24714016436 + 94143178827 z. -/
def route2090 : Chain :=
  ⟨⟨20781973925650, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20781973925650 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 2202218 (mod 8388608): B = 20782738337554 (mod 79164837199872), clock 43, endpoint 24714925478 + 94143178827 z. -/
def route2091 : Chain :=
  ⟨⟨20782738337554, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20782738337554 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 2202529 (mod 8388608): B = 20785673301778 (mod 79164837199872), clock 43, endpoint 222465741752 + 847288609443 z. -/
def route2092 : Chain :=
  ⟨⟨20785673301778, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20785673301778 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 2202640 (mod 8388608): B = 20786720829202 (mod 79164837199872), clock 43, endpoint 74158984424 + 282429536481 z. -/
def route2093 : Chain :=
  ⟨⟨20786720829202, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20786720829202 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 2202646 (mod 8388608): B = 20786777452306 (mod 79164837199872), clock 43, endpoint 222477559298 + 847288609443 z. -/
def route2094 : Chain :=
  ⟨⟨20786777452306, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20786777452306 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 2202800 (mod 8388608): B = 20788230778642 (mod 79164837199872), clock 43, endpoint 24721457114 + 94143178827 z. -/
def route2095 : Chain :=
  ⟨⟨20788230778642, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20788230778642 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 2202900 (mod 8388608): B = 20789174497042 (mod 79164837199872), clock 43, endpoint 222503214485 + 847288609443 z. -/
def route2096 : Chain :=
  ⟨⟨20789174497042, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20789174497042 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 2203042 (mod 8388608): B = 20790514577170 (mod 79164837199872), clock 43, endpoint 24724173017 + 94143178827 z. -/
def route2097 : Chain :=
  ⟨⟨20790514577170, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20790514577170 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 2203771 (mod 8388608): B = 20797394284306 (mod 79164837199872), clock 43, endpoint 222591189557 + 847288609443 z. -/
def route2098 : Chain :=
  ⟨⟨20797394284306, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20797394284306 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 2203879 (mod 8388608): B = 20798413500178 (mod 79164837199872), clock 43, endpoint 24733566452 + 94143178827 z. -/
def route2099 : Chain :=
  ⟨⟨20798413500178, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20798413500178 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 2204543 (mod 8388608): B = 20804679790354 (mod 79164837199872), clock 43, endpoint 74223055055 + 282429536481 z. -/
def route2100 : Chain :=
  ⟨⟨20804679790354, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20804679790354 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 2204713 (mod 8388608): B = 20806284111634 (mod 79164837199872), clock 43, endpoint 24742926218 + 94143178827 z. -/
def route2101 : Chain :=
  ⟨⟨20806284111634, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20806284111634 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 2204798 (mod 8388608): B = 20807086272274 (mod 79164837199872), clock 43, endpoint 74231640452 + 282429536481 z. -/
def route2102 : Chain :=
  ⟨⟨20807086272274, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20807086272274 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 2204892 (mod 8388608): B = 20807973367570 (mod 79164837199872), clock 43, endpoint 222704415794 + 847288609443 z. -/
def route2103 : Chain :=
  ⟨⟨20807973367570, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20807973367570 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 2205217 (mod 8388608): B = 20811040452370 (mod 79164837199872), clock 43, endpoint 222737242313 + 847288609443 z. -/
def route2104 : Chain :=
  ⟨⟨20811040452370, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20811040452370 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 2205436 (mod 8388608): B = 20813107195666 (mod 79164837199872), clock 43, endpoint 74253120779 + 282429536481 z. -/
def route2105 : Chain :=
  ⟨⟨20813107195666, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20813107195666 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 2205633 (mod 8388608): B = 20814966320914 (mod 79164837199872), clock 43, endpoint 668337780773 + 2541865828329 z. -/
def route2106 : Chain :=
  ⟨⟨20814966320914, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20814966320914 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 2205764 (mod 8388608): B = 20816202592018 (mod 79164837199872), clock 43, endpoint 668377475606 + 2541865828329 z. -/
def route2107 : Chain :=
  ⟨⟨20816202592018, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20816202592018 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 2206103 (mod 8388608): B = 20819401797394 (mod 79164837199872), clock 43, endpoint 222826732454 + 847288609443 z. -/
def route2108 : Chain :=
  ⟨⟨20819401797394, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20819401797394 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 2206123 (mod 8388608): B = 20819590541074 (mod 79164837199872), clock 43, endpoint 74276250851 + 282429536481 z. -/
def route2109 : Chain :=
  ⟨⟨20819590541074, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20819590541074 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 2206140 (mod 8388608): B = 20819750973202 (mod 79164837199872), clock 43, endpoint 24758941070 + 94143178827 z. -/
def route2110 : Chain :=
  ⟨⟨20819750973202, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20819750973202 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 2206550 (mod 8388608): B = 20823620218642 (mod 79164837199872), clock 43, endpoint 74290627181 + 282429536481 z. -/
def route2111 : Chain :=
  ⟨⟨20823620218642, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20823620218642 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 2207026 (mod 8388608): B = 20828112318226 (mod 79164837199872), clock 43, endpoint 74306653256 + 282429536481 z. -/
def route2112 : Chain :=
  ⟨⟨20828112318226, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20828112318226 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 2207361 (mod 8388608): B = 20831273774866 (mod 79164837199872), clock 43, endpoint 24772644038 + 94143178827 z. -/
def route2113 : Chain :=
  ⟨⟨20831273774866, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20831273774866 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 2208052 (mod 8388608): B = 20837794869010 (mod 79164837199872), clock 43, endpoint 2007212315051 + 7625597484987 z. -/
def route2114 : Chain :=
  ⟨⟨20837794869010, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20837794869010 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 2208079 (mod 8388608): B = 20838049672978 (mod 79164837199872), clock 43, endpoint 2753411330 + 10460353203 z. -/
def route2115 : Chain :=
  ⟨⟨20838049672978, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20838049672978 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 2208128 (mod 8388608): B = 20838512094994 (mod 79164837199872), clock 43, endpoint 24781251881 + 94143178827 z. -/
def route2116 : Chain :=
  ⟨⟨20838512094994, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20838512094994 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 2208720 (mod 8388608): B = 20844098907922 (mod 79164837199872), clock 43, endpoint 24787895744 + 94143178827 z. -/
def route2117 : Chain :=
  ⟨⟨20844098907922, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20844098907922 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 2208734 (mod 8388608): B = 20844231028498 (mod 79164837199872), clock 43, endpoint 223092475748 + 847288609443 z. -/
def route2118 : Chain :=
  ⟨⟨20844231028498, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20844231028498 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 2209065 (mod 8388608): B = 20847354736402 (mod 79164837199872), clock 43, endpoint 24791767589 + 94143178827 z. -/
def route2119 : Chain :=
  ⟨⟨20847354736402, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20847354736402 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 2209220 (mod 8388608): B = 20848817499922 (mod 79164837199872), clock 43, endpoint 74380521341 + 282429536481 z. -/
def route2120 : Chain :=
  ⟨⟨20848817499922, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20848817499922 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 2209309 (mod 8388608): B = 20849657409298 (mod 79164837199872), clock 43, endpoint 24794505938 + 94143178827 z. -/
def route2121 : Chain :=
  ⟨⟨20849657409298, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20849657409298 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 2210006 (mod 8388608): B = 20856235126546 (mod 79164837199872), clock 43, endpoint 24802328189 + 94143178827 z. -/
def route2122 : Chain :=
  ⟨⟨20856235126546, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20856235126546 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 2210240 (mod 8388608): B = 20858443427602 (mod 79164837199872), clock 43, endpoint 74414862929 + 282429536481 z. -/
def route2123 : Chain :=
  ⟨⟨20858443427602, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20858443427602 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 2210404 (mod 8388608): B = 20859991125778 (mod 79164837199872), clock 43, endpoint 74420384519 + 282429536481 z. -/
def route2124 : Chain :=
  ⟨⟨20859991125778, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20859991125778 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 2210524 (mod 8388608): B = 20861123587858 (mod 79164837199872), clock 43, endpoint 223273274114 + 847288609443 z. -/
def route2125 : Chain :=
  ⟨⟨20861123587858, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20861123587858 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 2210576 (mod 8388608): B = 20861614321426 (mod 79164837199872), clock 43, endpoint 669835579070 + 2541865828329 z. -/
def route2126 : Chain :=
  ⟨⟨20861614321426, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20861614321426 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 2210585 (mod 8388608): B = 20861699256082 (mod 79164837199872), clock 43, endpoint 8269608719 + 31381059609 z. -/
def route2127 : Chain :=
  ⟨⟨20861699256082, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20861699256082 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 2210768 (mod 8388608): B = 20863426260754 (mod 79164837199872), clock 43, endpoint 223297919255 + 847288609443 z. -/
def route2128 : Chain :=
  ⟨⟨20863426260754, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20863426260754 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 2210785 (mod 8388608): B = 20863586692882 (mod 79164837199872), clock 43, endpoint 669898909001 + 2541865828329 z. -/
def route2129 : Chain :=
  ⟨⟨20863586692882, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20863586692882 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 2210829 (mod 8388608): B = 20864001928978 (mod 79164837199872), clock 43, endpoint 2756840501 + 10460353203 z. -/
def route2130 : Chain :=
  ⟨⟨20864001928978, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20864001928978 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 2210926 (mod 8388608): B = 20864917335826 (mod 79164837199872), clock 43, endpoint 74437959332 + 282429536481 z. -/
def route2131 : Chain :=
  ⟨⟨20864917335826, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20864917335826 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 2210971 (mod 8388608): B = 20865342009106 (mod 79164837199872), clock 43, endpoint 74439474401 + 282429536481 z. -/
def route2132 : Chain :=
  ⟨⟨20865342009106, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20865342009106 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 2211049 (mod 8388608): B = 20866078109458 (mod 79164837199872), clock 43, endpoint 8271344504 + 31381059609 z. -/
def route2133 : Chain :=
  ⟨⟨20866078109458, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20866078109458 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 2211293 (mod 8388608): B = 20868380782354 (mod 79164837199872), clock 43, endpoint 24816771857 + 94143178827 z. -/
def route2134 : Chain :=
  ⟨⟨20868380782354, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20868380782354 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 2212406 (mod 8388608): B = 20878884368146 (mod 79164837199872), clock 43, endpoint 24829262768 + 94143178827 z. -/
def route2135 : Chain :=
  ⟨⟨20878884368146, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20878884368146 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 2212701 (mod 8388608): B = 20881668337426 (mod 79164837199872), clock 43, endpoint 74497720430 + 282429536481 z. -/
def route2136 : Chain :=
  ⟨⟨20881668337426, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20881668337426 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 2212893 (mod 8388608): B = 20883480276754 (mod 79164837199872), clock 43, endpoint 223512554189 + 847288609443 z. -/
def route2137 : Chain :=
  ⟨⟨20883480276754, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20883480276754 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 2213227 (mod 8388608): B = 20886632296210 (mod 79164837199872), clock 43, endpoint 74515429919 + 282429536481 z. -/
def route2138 : Chain :=
  ⟨⟨20886632296210, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20886632296210 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 2213243 (mod 8388608): B = 20886783291154 (mod 79164837199872), clock 43, endpoint 24838656203 + 94143178827 z. -/
def route2139 : Chain :=
  ⟨⟨20886783291154, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20886783291154 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 2213886 (mod 8388608): B = 20892851400466 (mod 79164837199872), clock 43, endpoint 74537617277 + 282429536481 z. -/
def route2140 : Chain :=
  ⟨⟨20892851400466, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20892851400466 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 2213991 (mod 8388608): B = 20893842304786 (mod 79164837199872), clock 43, endpoint 74541152441 + 282429536481 z. -/
def route2141 : Chain :=
  ⟨⟨20893842304786, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20893842304786 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 2214824 (mod 8388608): B = 20901703479058 (mod 79164837199872), clock 43, endpoint 74569198070 + 282429536481 z. -/
def route2142 : Chain :=
  ⟨⟨20901703479058, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20901703479058 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 2214946 (mod 8388608): B = 20902854815506 (mod 79164837199872), clock 43, endpoint 223719916781 + 847288609443 z. -/
def route2143 : Chain :=
  ⟨⟨20902854815506, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20902854815506 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 2215019 (mod 8388608): B = 20903543729938 (mod 79164837199872), clock 43, endpoint 24858587792 + 94143178827 z. -/
def route2144 : Chain :=
  ⟨⟨20903543729938, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20903543729938 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 2215193 (mod 8388608): B = 20905185799954 (mod 79164837199872), clock 43, endpoint 8286846851 + 31381059609 z. -/
def route2145 : Chain :=
  ⟨⟨20905185799954, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20905185799954 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 2215229 (mod 8388608): B = 20905525538578 (mod 79164837199872), clock 43, endpoint 24860944568 + 94143178827 z. -/
def route2146 : Chain :=
  ⟨⟨20905525538578, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20905525538578 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 2215971 (mod 8388608): B = 20912527929106 (mod 79164837199872), clock 43, endpoint 223823446568 + 847288609443 z. -/
def route2147 : Chain :=
  ⟨⟨20912527929106, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20912527929106 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 2216007 (mod 8388608): B = 20912867667730 (mod 79164837199872), clock 43, endpoint 74609027579 + 282429536481 z. -/
def route2148 : Chain :=
  ⟨⟨20912867667730, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20912867667730 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 2216098 (mod 8388608): B = 20913726451474 (mod 79164837199872), clock 43, endpoint 24870697130 + 94143178827 z. -/
def route2149 : Chain :=
  ⟨⟨20913726451474, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20913726451474 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 2216607 (mod 8388608): B = 20918529978130 (mod 79164837199872), clock 43, endpoint 8292136502 + 31381059609 z. -/
def route2150 : Chain :=
  ⟨⟨20918529978130, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20918529978130 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 2216655 (mod 8388608): B = 20918982962962 (mod 79164837199872), clock 43, endpoint 24876948197 + 94143178827 z. -/
def route2151 : Chain :=
  ⟨⟨20918982962962, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20918982962962 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 2217199 (mod 8388608): B = 20924116791058 (mod 79164837199872), clock 43, endpoint 8294351123 + 31381059609 z. -/
def route2152 : Chain :=
  ⟨⟨20924116791058, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20924116791058 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 2217454 (mod 8388608): B = 20926523272978 (mod 79164837199872), clock 43, endpoint 24885915167 + 94143178827 z. -/
def route2153 : Chain :=
  ⟨⟨20926523272978, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20926523272978 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 2217664 (mod 8388608): B = 20928505081618 (mod 79164837199872), clock 43, endpoint 24888271943 + 94143178827 z. -/
def route2154 : Chain :=
  ⟨⟨20928505081618, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20928505081618 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 2217939 (mod 8388608): B = 20931100307218 (mod 79164837199872), clock 43, endpoint 224022223766 + 847288609443 z. -/
def route2155 : Chain :=
  ⟨⟨20931100307218, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20931100307218 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 2218003 (mod 8388608): B = 20931704286994 (mod 79164837199872), clock 43, endpoint 74676229355 + 282429536481 z. -/
def route2156 : Chain :=
  ⟨⟨20931704286994, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20931704286994 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 2218096 (mod 8388608): B = 20932581945106 (mod 79164837199872), clock 43, endpoint 74679360500 + 282429536481 z. -/
def route2157 : Chain :=
  ⟨⟨20932581945106, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20932581945106 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 2218359 (mod 8388608): B = 20935063924498 (mod 79164837199872), clock 43, endpoint 24896071748 + 94143178827 z. -/
def route2158 : Chain :=
  ⟨⟨20935063924498, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20935063924498 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 2218688 (mod 8388608): B = 20938168758034 (mod 79164837199872), clock 43, endpoint 74699292089 + 282429536481 z. -/
def route2159 : Chain :=
  ⟨⟨20938168758034, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20938168758034 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 2218747 (mod 8388608): B = 20938725551890 (mod 79164837199872), clock 43, endpoint 224103835541 + 847288609443 z. -/
def route2160 : Chain :=
  ⟨⟨20938725551890, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20938725551890 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 2218769 (mod 8388608): B = 20938933169938 (mod 79164837199872), clock 43, endpoint 74702019215 + 282429536481 z. -/
def route2161 : Chain :=
  ⟨⟨20938933169938, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20938933169938 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 2218846 (mod 8388608): B = 20939659833106 (mod 79164837199872), clock 43, endpoint 24901537223 + 94143178827 z. -/
def route2162 : Chain :=
  ⟨⟨20939659833106, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20939659833106 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 2219246 (mod 8388608): B = 20943434706706 (mod 79164837199872), clock 43, endpoint 74718078959 + 282429536481 z. -/
def route2163 : Chain :=
  ⟨⟨20943434706706, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20943434706706 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 2219297 (mod 8388608): B = 20943916003090 (mod 79164837199872), clock 43, endpoint 224159388113 + 847288609443 z. -/
def route2164 : Chain :=
  ⟨⟨20943916003090, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20943916003090 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 2220030 (mod 8388608): B = 20950833458962 (mod 79164837199872), clock 43, endpoint 24914824949 + 94143178827 z. -/
def route2165 : Chain :=
  ⟨⟨20950833458962, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20950833458962 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 2220169 (mod 8388608): B = 20952145227538 (mod 79164837199872), clock 43, endpoint 24916384910 + 94143178827 z. -/
def route2166 : Chain :=
  ⟨⟨20952145227538, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20952145227538 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 2220579 (mod 8388608): B = 20956014472978 (mod 79164837199872), clock 43, endpoint 74762958701 + 282429536481 z. -/
def route2167 : Chain :=
  ⟨⟨20956014472978, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20956014472978 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 2220751 (mod 8388608): B = 20957637668626 (mod 79164837199872), clock 43, endpoint 8307638849 + 31381059609 z. -/
def route2168 : Chain :=
  ⟨⟨20957637668626, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20957637668626 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 2220766 (mod 8388608): B = 20957779226386 (mod 79164837199872), clock 43, endpoint 224307763976 + 847288609443 z. -/
def route2169 : Chain :=
  ⟨⟨20957779226386, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20957779226386 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 2220986 (mod 8388608): B = 20959855406866 (mod 79164837199872), clock 43, endpoint 74776661669 + 282429536481 z. -/
def route2170 : Chain :=
  ⟨⟨20959855406866, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20959855406866 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 2222351 (mod 8388608): B = 20972737163026 (mod 79164837199872), clock 43, endpoint 923736035 + 3486784401 z. -/
def route2171 : Chain :=
  ⟨⟨20972737163026, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20972737163026 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 2222424 (mod 8388608): B = 20973426077458 (mod 79164837199872), clock 43, endpoint 74825076575 + 282429536481 z. -/
def route2172 : Chain :=
  ⟨⟨20973426077458, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20973426077458 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 2222815 (mod 8388608): B = 20977116016402 (mod 79164837199872), clock 43, endpoint 24946080284 + 94143178827 z. -/
def route2173 : Chain :=
  ⟨⟨20977116016402, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20977116016402 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 2223364 (mod 8388608): B = 20982297030418 (mod 79164837199872), clock 43, endpoint 74856724706 + 282429536481 z. -/
def route2174 : Chain :=
  ⟨⟨20982297030418, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20982297030418 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 2224093 (mod 8388608): B = 20989176737554 (mod 79164837199872), clock 43, endpoint 224643806525 + 847288609443 z. -/
def route2175 : Chain :=
  ⟨⟨20989176737554, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20989176737554 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 2225407 (mod 8388608): B = 21001577197330 (mod 79164837199872), clock 43, endpoint 74925508889 + 282429536481 z. -/
def route2176 : Chain :=
  ⟨⟨21001577197330, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21001577197330 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 2225449 (mod 8388608): B = 21001973559058 (mod 79164837199872), clock 43, endpoint 8325213662 + 31381059609 z. -/
def route2177 : Chain :=
  ⟨⟨21001973559058, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21001973559058 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 2225834 (mod 8388608): B = 21005606874898 (mod 79164837199872), clock 43, endpoint 8326653914 + 31381059609 z. -/
def route2178 : Chain :=
  ⟨⟨21005606874898, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21005606874898 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 2226032 (mod 8388608): B = 21007475437330 (mod 79164837199872), clock 43, endpoint 6070670673788 + 22876792454961 z. -/
def route2179 : Chain :=
  ⟨⟨21007475437330, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21007475437330 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 2226679 (mod 8388608): B = 21013581295378 (mod 79164837199872), clock 43, endpoint 24989444957 + 94143178827 z. -/
def route2180 : Chain :=
  ⟨⟨21013581295378, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21013581295378 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 2226798 (mod 8388608): B = 21014704320274 (mod 79164837199872), clock 43, endpoint 674751072494 + 2541865828329 z. -/
def route2181 : Chain :=
  ⟨⟨21014704320274, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21014704320274 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 2227028 (mod 8388608): B = 21016874872594 (mod 79164837199872), clock 43, endpoint 224940255239 + 847288609443 z. -/
def route2182 : Chain :=
  ⟨⟨21016874872594, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21016874872594 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 2227165 (mod 8388608): B = 21018167766802 (mod 79164837199872), clock 43, endpoint 224954092883 + 847288609443 z. -/
def route2183 : Chain :=
  ⟨⟨21018167766802, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21018167766802 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 2227329 (mod 8388608): B = 21019715464978 (mod 79164837199872), clock 43, endpoint 2777415527 + 10460353203 z. -/
def route2184 : Chain :=
  ⟨⟨21019715464978, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21019715464978 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 2227611 (mod 8388608): B = 21022376750866 (mod 79164837199872), clock 43, endpoint 74999713655 + 282429536481 z. -/
def route2185 : Chain :=
  ⟨⟨21022376750866, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21022376750866 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 2228280 (mod 8388608): B = 21028690226962 (mod 79164837199872), clock 43, endpoint 25007412566 + 94143178827 z. -/
def route2186 : Chain :=
  ⟨⟨21028690226962, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21028690226962 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 2228301 (mod 8388608): B = 21028888407826 (mod 79164837199872), clock 43, endpoint 2778627584 + 10460353203 z. -/
def route2187 : Chain :=
  ⟨⟨21028888407826, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21028888407826 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 2228350 (mod 8388608): B = 21029350829842 (mod 79164837199872), clock 43, endpoint 25008198158 + 94143178827 z. -/
def route2188 : Chain :=
  ⟨⟨21029350829842, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21029350829842 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 2228385 (mod 8388608): B = 21029681131282 (mod 79164837199872), clock 43, endpoint 25008590954 + 94143178827 z. -/
def route2189 : Chain :=
  ⟨⟨21029681131282, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21029681131282 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 2228455 (mod 8388608): B = 21030341734162 (mod 79164837199872), clock 43, endpoint 25009376546 + 94143178827 z. -/
def route2190 : Chain :=
  ⟨⟨21030341734162, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21030341734162 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 2228679 (mod 8388608): B = 21032455663378 (mod 79164837199872), clock 43, endpoint 75035671319 + 282429536481 z. -/
def route2191 : Chain :=
  ⟨⟨21032455663378, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21032455663378 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 2228847 (mod 8388608): B = 21034041110290 (mod 79164837199872), clock 43, endpoint 8337925289 + 31381059609 z. -/
def route2192 : Chain :=
  ⟨⟨21034041110290, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21034041110290 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 2229071 (mod 8388608): B = 21036155039506 (mod 79164837199872), clock 43, endpoint 8338763252 + 31381059609 z. -/
def route2193 : Chain :=
  ⟨⟨21036155039506, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21036155039506 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 2229456 (mod 8388608): B = 21039788355346 (mod 79164837199872), clock 43, endpoint 75061831529 + 282429536481 z. -/
def route2194 : Chain :=
  ⟨⟨21039788355346, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21039788355346 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 2229464 (mod 8388608): B = 21039863852818 (mod 79164837199872), clock 43, endpoint 25020700292 + 94143178827 z. -/
def route2195 : Chain :=
  ⟨⟨21039863852818, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21039863852818 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 2229986 (mod 8388608): B = 21044790062866 (mod 79164837199872), clock 43, endpoint 25026558563 + 94143178827 z. -/
def route2196 : Chain :=
  ⟨⟨21044790062866, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21044790062866 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 2230872 (mod 8388608): B = 21053151407890 (mod 79164837199872), clock 43, endpoint 75109505735 + 282429536481 z. -/
def route2197 : Chain :=
  ⟨⟨21053151407890, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21053151407890 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 2230926 (mod 8388608): B = 21053661015826 (mod 79164837199872), clock 43, endpoint 25037107940 + 94143178827 z. -/
def route2198 : Chain :=
  ⟨⟨21053661015826, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21053661015826 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 2230931 (mod 8388608): B = 21053708201746 (mod 79164837199872), clock 43, endpoint 225334476479 + 847288609443 z. -/
def route2199 : Chain :=
  ⟨⟨21053708201746, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21053708201746 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 2231239 (mod 8388608): B = 21056614854418 (mod 79164837199872), clock 43, endpoint 25040620658 + 94143178827 z. -/
def route2200 : Chain :=
  ⟨⟨21056614854418, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21056614854418 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 2231622 (mod 8388608): B = 21060229295890 (mod 79164837199872), clock 43, endpoint 25044918968 + 94143178827 z. -/
def route2201 : Chain :=
  ⟨⟨21060229295890, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21060229295890 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 2231721 (mod 8388608): B = 21061163577106 (mod 79164837199872), clock 43, endpoint 2782892225 + 10460353203 z. -/
def route2202 : Chain :=
  ⟨⟨21061163577106, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21061163577106 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 2231794 (mod 8388608): B = 21061852491538 (mod 79164837199872), clock 43, endpoint 225421643513 + 847288609443 z. -/
def route2203 : Chain :=
  ⟨⟨21061852491538, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21061852491538 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 2231937 (mod 8388608): B = 21063202008850 (mod 79164837199872), clock 43, endpoint 25048454132 + 94143178827 z. -/
def route2204 : Chain :=
  ⟨⟨21063202008850, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21063202008850 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 2232009 (mod 8388608): B = 21063881486098 (mod 79164837199872), clock 43, endpoint 25049262170 + 94143178827 z. -/
def route2205 : Chain :=
  ⟨⟨21063881486098, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21063881486098 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 2232068 (mod 8388608): B = 21064438279954 (mod 79164837199872), clock 43, endpoint 225449318792 + 847288609443 z. -/
def route2206 : Chain :=
  ⟨⟨21064438279954, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21064438279954 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 2232162 (mod 8388608): B = 21065325375250 (mod 79164837199872), clock 43, endpoint 75152937746 + 282429536481 z. -/
def route2207 : Chain :=
  ⟨⟨21065325375250, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21065325375250 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 2232214 (mod 8388608): B = 21065816108818 (mod 79164837199872), clock 43, endpoint 25051562831 + 94143178827 z. -/
def route2208 : Chain :=
  ⟨⟨21065816108818, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21065816108818 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 2232339 (mod 8388608): B = 21066995756818 (mod 79164837199872), clock 43, endpoint 225476691059 + 847288609443 z. -/
def route2209 : Chain :=
  ⟨⟨21066995756818, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21066995756818 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 2232388 (mod 8388608): B = 21067458178834 (mod 79164837199872), clock 43, endpoint 25053515588 + 94143178827 z. -/
def route2210 : Chain :=
  ⟨⟨21067458178834, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21067458178834 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 2232612 (mod 8388608): B = 21069572108050 (mod 79164837199872), clock 43, endpoint 75168088445 + 282429536481 z. -/
def route2211 : Chain :=
  ⟨⟨21069572108050, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21069572108050 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 2233542 (mod 8388608): B = 21078348689170 (mod 79164837199872), clock 43, endpoint 225598199681 + 847288609443 z. -/
def route2212 : Chain :=
  ⟨⟨21078348689170, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21078348689170 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 2233693 (mod 8388608): B = 21079773703954 (mod 79164837199872), clock 43, endpoint 75204483797 + 282429536481 z. -/
def route2213 : Chain :=
  ⟨⟨21079773703954, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21079773703954 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 2233747 (mod 8388608): B = 21080283311890 (mod 79164837199872), clock 43, endpoint 25068767294 + 94143178827 z. -/
def route2214 : Chain :=
  ⟨⟨21080283311890, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21080283311890 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 2233885 (mod 8388608): B = 21081585643282 (mod 79164837199872), clock 43, endpoint 25070316032 + 94143178827 z. -/
def route2215 : Chain :=
  ⟨⟨21081585643282, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21081585643282 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 2233980 (mod 8388608): B = 21082482175762 (mod 79164837199872), clock 43, endpoint 225642439727 + 847288609443 z. -/
def route2216 : Chain :=
  ⟨⟨21082482175762, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21082482175762 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 2234167 (mod 8388608): B = 21084246929170 (mod 79164837199872), clock 43, endpoint 25073480846 + 94143178827 z. -/
def route2217 : Chain :=
  ⟨⟨21084246929170, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21084246929170 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 2234295 (mod 8388608): B = 21085454888722 (mod 79164837199872), clock 43, endpoint 75224752067 + 282429536481 z. -/
def route2218 : Chain :=
  ⟨⟨21085454888722, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21085454888722 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 2234539 (mod 8388608): B = 21087757561618 (mod 79164837199872), clock 43, endpoint 8359218569 + 31381059609 z. -/
def route2219 : Chain :=
  ⟨⟨21087757561618, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21087757561618 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 2234544 (mod 8388608): B = 21087804747538 (mod 79164837199872), clock 43, endpoint 225699406364 + 847288609443 z. -/
def route2220 : Chain :=
  ⟨⟨21087804747538, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21087804747538 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 2234848 (mod 8388608): B = 21090673651474 (mod 79164837199872), clock 43, endpoint 8360374511 + 31381059609 z. -/
def route2221 : Chain :=
  ⟨⟨21090673651474, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21090673651474 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 2236382 (mod 8388608): B = 21105150291730 (mod 79164837199872), clock 43, endpoint 225885052952 + 847288609443 z. -/
def route2222 : Chain :=
  ⟨⟨21105150291730, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21105150291730 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 2236937 (mod 8388608): B = 21110387928850 (mod 79164837199872), clock 43, endpoint 8368189280 + 31381059609 z. -/
def route2223 : Chain :=
  ⟨⟨21110387928850, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21110387928850 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 2237019 (mod 8388608): B = 21111161777938 (mod 79164837199872), clock 43, endpoint 25105488104 + 94143178827 z. -/
def route2224 : Chain :=
  ⟨⟨21111161777938, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21111161777938 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 2237035 (mod 8388608): B = 21111312772882 (mod 79164837199872), clock 43, endpoint 75317003003 + 282429536481 z. -/
def route2225 : Chain :=
  ⟨⟨21111312772882, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21111312772882 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 2237556 (mod 8388608): B = 21116229545746 (mod 79164837199872), clock 43, endpoint 75334544147 + 282429536481 z. -/
def route2226 : Chain :=
  ⟨⟨21116229545746, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21116229545746 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 2237576 (mod 8388608): B = 21116418289426 (mod 79164837199872), clock 43, endpoint 25111739171 + 94143178827 z. -/
def route2227 : Chain :=
  ⟨⟨21116418289426, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21116418289426 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 2237710 (mod 8388608): B = 21117682872082 (mod 79164837199872), clock 43, endpoint 75339729053 + 282429536481 z. -/
def route2228 : Chain :=
  ⟨⟨21117682872082, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21117682872082 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 2237928 (mod 8388608): B = 21119740178194 (mod 79164837199872), clock 43, endpoint 226041206177 + 847288609443 z. -/
def route2229 : Chain :=
  ⟨⟨21119740178194, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21119740178194 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 2238425 (mod 8388608): B = 21124430458642 (mod 79164837199872), clock 43, endpoint 25121267282 + 94143178827 z. -/
def route2230 : Chain :=
  ⟨⟨21124430458642, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21124430458642 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 2238473 (mod 8388608): B = 21124883443474 (mod 79164837199872), clock 43, endpoint 8373935324 + 31381059609 z. -/
def route2231 : Chain :=
  ⟨⟨21124883443474, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21124883443474 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 2238567 (mod 8388608): B = 21125770538770 (mod 79164837199872), clock 43, endpoint 75368582723 + 282429536481 z. -/
def route2232 : Chain :=
  ⟨⟨21125770538770, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21125770538770 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 2238601 (mod 8388608): B = 21126091403026 (mod 79164837199872), clock 43, endpoint 75369727442 + 282429536481 z. -/
def route2233 : Chain :=
  ⟨⟨21126091403026, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21126091403026 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 2238687 (mod 8388608): B = 21126903000850 (mod 79164837199872), clock 43, endpoint 226117868726 + 847288609443 z. -/
def route2234 : Chain :=
  ⟨⟨21126903000850, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21126903000850 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 2239282 (mod 8388608): B = 21132518125330 (mod 79164837199872), clock 43, endpoint 226177966505 + 847288609443 z. -/
def route2235 : Chain :=
  ⟨⟨21132518125330, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21132518125330 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 2239314 (mod 8388608): B = 21132820115218 (mod 79164837199872), clock 43, endpoint 226181198657 + 847288609443 z. -/
def route2236 : Chain :=
  ⟨⟨21132820115218, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21132820115218 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 2239350 (mod 8388608): B = 21133159853842 (mod 79164837199872), clock 43, endpoint 25131648314 + 94143178827 z. -/
def route2237 : Chain :=
  ⟨⟨21133159853842, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21133159853842 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 2239552 (mod 8388608): B = 21135066165010 (mod 79164837199872), clock 43, endpoint 8377971770 + 31381059609 z. -/
def route2238 : Chain :=
  ⟨⟨21135066165010, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21135066165010 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 2239753 (mod 8388608): B = 21136963038994 (mod 79164837199872), clock 43, endpoint 75408513239 + 282429536481 z. -/
def route2239 : Chain :=
  ⟨⟨21136963038994, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21136963038994 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 2239785 (mod 8388608): B = 21137265028882 (mod 79164837199872), clock 43, endpoint 75409590620 + 282429536481 z. -/
def route2240 : Chain :=
  ⟨⟨21137265028882, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21137265028882 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 2239906 (mod 8388608): B = 21138406928146 (mod 79164837199872), clock 43, endpoint 226240993424 + 847288609443 z. -/
def route2241 : Chain :=
  ⟨⟨21138406928146, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21138406928146 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 2240402 (mod 8388608): B = 21143087771410 (mod 79164837199872), clock 43, endpoint 25143454640 + 94143178827 z. -/
def route2242 : Chain :=
  ⟨⟨21143087771410, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21143087771410 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 2240673 (mod 8388608): B = 21145645248274 (mod 79164837199872), clock 43, endpoint 25146496001 + 94143178827 z. -/
def route2243 : Chain :=
  ⟨⟨21145645248274, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21145645248274 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 2240870 (mod 8388608): B = 21147504373522 (mod 79164837199872), clock 43, endpoint 8382902294 + 31381059609 z. -/
def route2244 : Chain :=
  ⟨⟨21147504373522, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21147504373522 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 2241231 (mod 8388608): B = 21150911196946 (mod 79164837199872), clock 43, endpoint 25152758291 + 94143178827 z. -/
def route2245 : Chain :=
  ⟨⟨21150911196946, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21150911196946 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 2242025 (mod 8388608): B = 21158404321042 (mod 79164837199872), clock 43, endpoint 8387223050 + 31381059609 z. -/
def route2246 : Chain :=
  ⟨⟨21158404321042, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21158404321042 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 2242047 (mod 8388608): B = 21158611939090 (mod 79164837199872), clock 43, endpoint 75485748143 + 282429536481 z. -/
def route2247 : Chain :=
  ⟨⟨21158611939090, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21158611939090 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 2242812 (mod 8388608): B = 21165831384850 (mod 79164837199872), clock 43, endpoint 75511504334 + 282429536481 z. -/
def route2248 : Chain :=
  ⟨⟨21165831384850, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21165831384850 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 2242852 (mod 8388608): B = 21166208872210 (mod 79164837199872), clock 43, endpoint 226538553188 + 847288609443 z. -/
def route2249 : Chain :=
  ⟨⟨21166208872210, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21166208872210 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 2242928 (mod 8388608): B = 21166926098194 (mod 79164837199872), clock 43, endpoint 75515409848 + 282429536481 z. -/
def route2250 : Chain :=
  ⟨⟨21166926098194, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21166926098194 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 2243414 (mod 8388608): B = 21171512569618 (mod 79164837199872), clock 43, endpoint 226595317814 + 847288609443 z. -/
def route2251 : Chain :=
  ⟨⟨21171512569618, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21171512569618 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 2243457 (mod 8388608): B = 21171918368530 (mod 79164837199872), clock 43, endpoint 8392580039 + 31381059609 z. -/
def route2252 : Chain :=
  ⟨⟨21171918368530, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21171918368530 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 2243563 (mod 8388608): B = 21172918710034 (mod 79164837199872), clock 43, endpoint 226610367518 + 847288609443 z. -/
def route2253 : Chain :=
  ⟨⟨21172918710034, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21172918710034 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 2243966 (mod 8388608): B = 21176721895186 (mod 79164837199872), clock 43, endpoint 226651072394 + 847288609443 z. -/
def route2254 : Chain :=
  ⟨⟨21176721895186, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21176721895186 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 2244174 (mod 8388608): B = 21178684829458 (mod 79164837199872), clock 43, endpoint 75557360459 + 282429536481 z. -/
def route2255 : Chain :=
  ⟨⟨21178684829458, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21178684829458 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 2244573 (mod 8388608): B = 21182450265874 (mod 79164837199872), clock 43, endpoint 25190264693 + 94143178827 z. -/
def route2256 : Chain :=
  ⟨⟨21182450265874, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21182450265874 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 2244796 (mod 8388608): B = 21184554757906 (mod 79164837199872), clock 43, endpoint 75578302091 + 282429536481 z. -/
def route2257 : Chain :=
  ⟨⟨21184554757906, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21184554757906 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 2244892 (mod 8388608): B = 21185460727570 (mod 79164837199872), clock 43, endpoint 680233808162 + 2541865828329 z. -/
def route2258 : Chain :=
  ⟨⟨21185460727570, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21185460727570 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 2244938 (mod 8388608): B = 21185894838034 (mod 79164837199872), clock 43, endpoint 75583082981 + 282429536481 z. -/
def route2259 : Chain :=
  ⟨⟨21185894838034, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21185894838034 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 2245330 (mod 8388608): B = 21189594214162 (mod 79164837199872), clock 43, endpoint 75596280923 + 282429536481 z. -/
def route2260 : Chain :=
  ⟨⟨21189594214162, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21189594214162 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 2246096 (mod 8388608): B = 21196823097106 (mod 79164837199872), clock 43, endpoint 75622070783 + 282429536481 z. -/
def route2261 : Chain :=
  ⟨⟨21196823097106, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21196823097106 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 2246275 (mod 8388608): B = 21198512353042 (mod 79164837199872), clock 43, endpoint 2041958629658 + 7625597484987 z. -/
def route2262 : Chain :=
  ⟨⟨21198512353042, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21198512353042 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 2246504 (mod 8388608): B = 21200673468178 (mod 79164837199872), clock 43, endpoint 75635807420 + 282429536481 z. -/
def route2263 : Chain :=
  ⟨⟨21200673468178, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21200673468178 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 2246879 (mod 8388608): B = 21204212412178 (mod 79164837199872), clock 43, endpoint 226945299008 + 847288609443 z. -/
def route2264 : Chain :=
  ⟨⟨21204212412178, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21204212412178 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 2247278 (mod 8388608): B = 21207977848594 (mod 79164837199872), clock 43, endpoint 226985599871 + 847288609443 z. -/
def route2265 : Chain :=
  ⟨⟨21207977848594, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21207977848594 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 2247659 (mod 8388608): B = 21211573415698 (mod 79164837199872), clock 43, endpoint 8408299358 + 31381059609 z. -/
def route2266 : Chain :=
  ⟨⟨21211573415698, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21211573415698 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 2247842 (mod 8388608): B = 21213300420370 (mod 79164837199872), clock 43, endpoint 227042566508 + 847288609443 z. -/
def route2267 : Chain :=
  ⟨⟨21213300420370, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21213300420370 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 2247869 (mod 8388608): B = 21213555224338 (mod 79164837199872), clock 43, endpoint 8409084950 + 31381059609 z. -/
def route2268 : Chain :=
  ⟨⟨21213555224338, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21213555224338 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 2247965 (mod 8388608): B = 21214461194002 (mod 79164837199872), clock 43, endpoint 681164970257 + 2541865828329 z. -/
def route2269 : Chain :=
  ⟨⟨21214461194002, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21214461194002 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 2248041 (mod 8388608): B = 21215178419986 (mod 79164837199872), clock 43, endpoint 75687555485 + 282429536481 z. -/
def route2270 : Chain :=
  ⟨⟨21215178419986, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21215178419986 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 2248414 (mod 8388608): B = 21218698489618 (mod 79164837199872), clock 43, endpoint 227100341180 + 847288609443 z. -/
def route2271 : Chain :=
  ⟨⟨21218698489618, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21218698489618 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 2248761 (mod 8388608): B = 21221973192466 (mod 79164837199872), clock 43, endpoint 25237265534 + 94143178827 z. -/
def route2272 : Chain :=
  ⟨⟨21221973192466, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21221973192466 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 2248780 (mod 8388608): B = 21222152498962 (mod 79164837199872), clock 43, endpoint 75712436297 + 282429536481 z. -/
def route2273 : Chain :=
  ⟨⟨21222152498962, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21222152498962 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 2249590 (mod 8388608): B = 21229796618002 (mod 79164837199872), clock 43, endpoint 227219122676 + 847288609443 z. -/
def route2274 : Chain :=
  ⟨⟨21229796618002, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21229796618002 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 2249751 (mod 8388608): B = 21231316004626 (mod 79164837199872), clock 43, endpoint 75745128143 + 282429536481 z. -/
def route2275 : Chain :=
  ⟨⟨21231316004626, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21231316004626 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 2249782 (mod 8388608): B = 21231608557330 (mod 79164837199872), clock 43, endpoint 8416241318 + 31381059609 z. -/
def route2276 : Chain :=
  ⟨⟨21231608557330, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21231608557330 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 2249812 (mod 8388608): B = 21231891672850 (mod 79164837199872), clock 43, endpoint 681724637138 + 2541865828329 z. -/
def route2277 : Chain :=
  ⟨⟨21231891672850, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21231891672850 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23D
