import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 J: 2278 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23J
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 5050609 (mod 8388608): B = 47663528308498 (mod 79164837199872), clock 43, endpoint 18893893754 + 31381059609 z. -/
def route0 : Chain :=
  ⟨⟨47663528308498, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47663528308498 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 5050638 (mod 8388608): B = 47663801986834 (mod 79164837199872), clock 43, endpoint 18894002240 + 31381059609 z. -/
def route1 : Chain :=
  ⟨⟨47663801986834, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47663801986834 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 5050968 (mod 8388608): B = 47666916257554 (mod 79164837199872), clock 43, endpoint 510171392009 + 847288609443 z. -/
def route2 : Chain :=
  ⟨⟨47666916257554, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47666916257554 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 5051660 (mod 8388608): B = 47673446788882 (mod 79164837199872), clock 43, endpoint 510241287242 + 847288609443 z. -/
def route3 : Chain :=
  ⟨⟨47673446788882, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47673446788882 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 5051721 (mod 8388608): B = 47674022457106 (mod 79164837199872), clock 43, endpoint 170082482843 + 282429536481 z. -/
def route4 : Chain :=
  ⟨⟨47674022457106, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47674022457106 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 5051800 (mod 8388608): B = 47674767994642 (mod 79164837199872), clock 43, endpoint 56695047545 + 94143178827 z. -/
def route5 : Chain :=
  ⟨⟨47674767994642, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47674767994642 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 5052355 (mod 8388608): B = 47680005631762 (mod 79164837199872), clock 43, endpoint 56701276166 + 94143178827 z. -/
def route6 : Chain :=
  ⟨⟨47680005631762, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47680005631762 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 5052777 (mod 8388608): B = 47683988123410 (mod 79164837199872), clock 43, endpoint 56706012164 + 94143178827 z. -/
def route7 : Chain :=
  ⟨⟨47683988123410, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47683988123410 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 5053005 (mod 8388608): B = 47686139801362 (mod 79164837199872), clock 43, endpoint 6300952328 + 10460353203 z. -/
def route8 : Chain :=
  ⟨⟨47686139801362, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47686139801362 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 5053072 (mod 8388608): B = 47686772092690 (mod 79164837199872), clock 43, endpoint 510383905841 + 847288609443 z. -/
def route9 : Chain :=
  ⟨⟨47686772092690, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47686772092690 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5053692 (mod 8388608): B = 47692623146770 (mod 79164837199872), clock 43, endpoint 510446528738 + 847288609443 z. -/
def route10 : Chain :=
  ⟨⟨47692623146770, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47692623146770 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5054653 (mod 8388608): B = 47701692280594 (mod 79164837199872), clock 43, endpoint 56727066026 + 94143178827 z. -/
def route11 : Chain :=
  ⟨⟨47701692280594, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47701692280594 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 5055024 (mod 8388608): B = 47705193475858 (mod 79164837199872), clock 43, endpoint 18910409888 + 31381059609 z. -/
def route12 : Chain :=
  ⟨⟨47705193475858, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47705193475858 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5055136 (mod 8388608): B = 47706250440466 (mod 79164837199872), clock 43, endpoint 170197459829 + 282429536481 z. -/
def route13 : Chain :=
  ⟨⟨47706250440466, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47706250440466 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5055234 (mod 8388608): B = 47707175284498 (mod 79164837199872), clock 43, endpoint 18911195480 + 31381059609 z. -/
def route14 : Chain :=
  ⟨⟨47707175284498, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47707175284498 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 5055747 (mod 8388608): B = 47712016559890 (mod 79164837199872), clock 43, endpoint 1531962280028 + 2541865828329 z. -/
def route15 : Chain :=
  ⟨⟨47712016559890, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47712016559890 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5056491 (mod 8388608): B = 47719037824786 (mod 79164837199872), clock 43, endpoint 18915897809 + 31381059609 z. -/
def route16 : Chain :=
  ⟨⟨47719037824786, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47719037824786 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5056523 (mod 8388608): B = 47719339814674 (mod 79164837199872), clock 43, endpoint 18916017518 + 31381059609 z. -/
def route17 : Chain :=
  ⟨⟨47719339814674, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47719339814674 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5056852 (mod 8388608): B = 47722444648210 (mod 79164837199872), clock 43, endpoint 510765703505 + 847288609443 z. -/
def route18 : Chain :=
  ⟨⟨47722444648210, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47722444648210 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5057287 (mod 8388608): B = 47726549823250 (mod 79164837199872), clock 43, endpoint 18918875576 + 31381059609 z. -/
def route19 : Chain :=
  ⟨⟨47726549823250, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47726549823250 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5057662 (mod 8388608): B = 47730088767250 (mod 79164837199872), clock 43, endpoint 170282505764 + 282429536481 z. -/
def route20 : Chain :=
  ⟨⟨47730088767250, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47730088767250 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5058062 (mod 8388608): B = 47733863640850 (mod 79164837199872), clock 43, endpoint 510887919161 + 847288609443 z. -/
def route21 : Chain :=
  ⟨⟨47733863640850, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47733863640850 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5058672 (mod 8388608): B = 47739620323090 (mod 79164837199872), clock 43, endpoint 170316510671 + 282429536481 z. -/
def route22 : Chain :=
  ⟨⟨47739620323090, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47739620323090 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5058761 (mod 8388608): B = 47740460232466 (mod 79164837199872), clock 43, endpoint 56773169048 + 94143178827 z. -/
def route23 : Chain :=
  ⟨⟨47740460232466, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47740460232466 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5059179 (mod 8388608): B = 47744404975378 (mod 79164837199872), clock 43, endpoint 56777860154 + 94143178827 z. -/
def route24 : Chain :=
  ⟨⟨47744404975378, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47744404975378 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5060329 (mod 8388608): B = 47755257736978 (mod 79164837199872), clock 43, endpoint 18930255437 + 31381059609 z. -/
def route25 : Chain :=
  ⟨⟨47755257736978, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47755257736978 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5060642 (mod 8388608): B = 47758211575570 (mod 79164837199872), clock 43, endpoint 56794279025 + 94143178827 z. -/
def route26 : Chain :=
  ⟨⟨47758211575570, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47758211575570 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5060911 (mod 8388608): B = 47760750178066 (mod 79164837199872), clock 43, endpoint 6310810883 + 10460353203 z. -/
def route27 : Chain :=
  ⟨⟨47760750178066, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47760750178066 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5061065 (mod 8388608): B = 47762203504402 (mod 79164837199872), clock 43, endpoint 56799026246 + 94143178827 z. -/
def route28 : Chain :=
  ⟨⟨47762203504402, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47762203504402 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5061234 (mod 8388608): B = 47763798388498 (mod 79164837199872), clock 43, endpoint 56800922888 + 94143178827 z. -/
def route29 : Chain :=
  ⟨⟨47763798388498, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47763798388498 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5061392 (mod 8388608): B = 47765289463570 (mod 79164837199872), clock 43, endpoint 511224264722 + 847288609443 z. -/
def route30 : Chain :=
  ⟨⟨47765289463570, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47765289463570 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5061422 (mod 8388608): B = 47765572579090 (mod 79164837199872), clock 43, endpoint 170409098288 + 282429536481 z. -/
def route31 : Chain :=
  ⟨⟨47765572579090, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47765572579090 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5061431 (mod 8388608): B = 47765657513746 (mod 79164837199872), clock 43, endpoint 18934377923 + 31381059609 z. -/
def route32 : Chain :=
  ⟨⟨47765657513746, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47765657513746 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5061666 (mod 8388608): B = 47767875251986 (mod 79164837199872), clock 43, endpoint 170417313335 + 282429536481 z. -/
def route33 : Chain :=
  ⟨⟨47767875251986, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47767875251986 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5061886 (mod 8388608): B = 47769951432466 (mod 79164837199872), clock 43, endpoint 170424720344 + 282429536481 z. -/
def route34 : Chain :=
  ⟨⟨47769951432466, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47769951432466 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5061918 (mod 8388608): B = 47770253422354 (mod 79164837199872), clock 43, endpoint 511277393180 + 847288609443 z. -/
def route35 : Chain :=
  ⟨⟨47770253422354, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47770253422354 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5061928 (mod 8388608): B = 47770347794194 (mod 79164837199872), clock 43, endpoint 56808711470 + 94143178827 z. -/
def route36 : Chain :=
  ⟨⟨47770347794194, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47770347794194 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5061972 (mod 8388608): B = 47770763030290 (mod 79164837199872), clock 43, endpoint 511282847432 + 847288609443 z. -/
def route37 : Chain :=
  ⟨⟨47770763030290, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47770763030290 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5062302 (mod 8388608): B = 47773877301010 (mod 79164837199872), clock 43, endpoint 511316178974 + 847288609443 z. -/
def route38 : Chain :=
  ⟨⟨47773877301010, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47773877301010 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5062756 (mod 8388608): B = 47778161782546 (mod 79164837199872), clock 43, endpoint 170454011699 + 282429536481 z. -/
def route39 : Chain :=
  ⟨⟨47778161782546, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47778161782546 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5062899 (mod 8388608): B = 47779511299858 (mod 79164837199872), clock 43, endpoint 170458826255 + 282429536481 z. -/
def route40 : Chain :=
  ⟨⟨47779511299858, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47779511299858 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5063279 (mod 8388608): B = 47783097429778 (mod 79164837199872), clock 43, endpoint 6313763711 + 10460353203 z. -/
def route41 : Chain :=
  ⟨⟨47783097429778, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47783097429778 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5063612 (mod 8388608): B = 47786240012050 (mod 79164837199872), clock 43, endpoint 511448495096 + 847288609443 z. -/
def route42 : Chain :=
  ⟨⟨47786240012050, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47786240012050 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5063905 (mod 8388608): B = 47789005106962 (mod 79164837199872), clock 43, endpoint 170492696489 + 282429536481 z. -/
def route43 : Chain :=
  ⟨⟨47789005106962, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47789005106962 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5064382 (mod 8388608): B = 47793506643730 (mod 79164837199872), clock 43, endpoint 170508756233 + 282429536481 z. -/
def route44 : Chain :=
  ⟨⟨47793506643730, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47793506643730 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5064425 (mod 8388608): B = 47793912442642 (mod 79164837199872), clock 43, endpoint 6315192740 + 10460353203 z. -/
def route45 : Chain :=
  ⟨⟨47793912442642, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47793912442642 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5064704 (mod 8388608): B = 47796545416978 (mod 79164837199872), clock 43, endpoint 511558792199 + 847288609443 z. -/
def route46 : Chain :=
  ⟨⟨47796545416978, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47796545416978 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5065295 (mod 8388608): B = 47802122792722 (mod 79164837199872), clock 43, endpoint 18948832814 + 31381059609 z. -/
def route47 : Chain :=
  ⟨⟨47802122792722, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47802122792722 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5065677 (mod 8388608): B = 47805727797010 (mod 79164837199872), clock 43, endpoint 18950261843 + 31381059609 z. -/
def route48 : Chain :=
  ⟨⟨47805727797010, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47805727797010 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5065889 (mod 8388608): B = 47807728480018 (mod 79164837199872), clock 43, endpoint 170559494246 + 282429536481 z. -/
def route49 : Chain :=
  ⟨⟨47807728480018, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47807728480018 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5065991 (mod 8388608): B = 47808691072786 (mod 79164837199872), clock 43, endpoint 6317145497 + 10460353203 z. -/
def route50 : Chain :=
  ⟨⟨47808691072786, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47808691072786 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5066107 (mod 8388608): B = 47809785786130 (mod 79164837199872), clock 43, endpoint 56855611307 + 94143178827 z. -/
def route51 : Chain :=
  ⟨⟨47809785786130, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47809785786130 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5066670 (mod 8388608): B = 47815098920722 (mod 79164837199872), clock 43, endpoint 56861929712 + 94143178827 z. -/
def route52 : Chain :=
  ⟨⟨47815098920722, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47815098920722 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5066735 (mod 8388608): B = 47815712337682 (mod 79164837199872), clock 43, endpoint 6318073244 + 10460353203 z. -/
def route53 : Chain :=
  ⟨⟨47815712337682, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47815712337682 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 5066898 (mod 8388608): B = 47817250598674 (mod 79164837199872), clock 43, endpoint 6318276500 + 10460353203 z. -/
def route54 : Chain :=
  ⟨⟨47817250598674, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47817250598674 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 5066962 (mod 8388608): B = 47817854578450 (mod 79164837199872), clock 43, endpoint 511786860752 + 847288609443 z. -/
def route55 : Chain :=
  ⟨⟨47817854578450, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47817854578450 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 5067016 (mod 8388608): B = 47818364186386 (mod 79164837199872), clock 43, endpoint 511792315004 + 847288609443 z. -/
def route56 : Chain :=
  ⟨⟨47818364186386, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47818364186386 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 5067453 (mod 8388608): B = 47822488235794 (mod 79164837199872), clock 43, endpoint 18956905706 + 31381059609 z. -/
def route57 : Chain :=
  ⟨⟨47822488235794, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47822488235794 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 5067931 (mod 8388608): B = 47826999209746 (mod 79164837199872), clock 43, endpoint 1535654202842 + 2541865828329 z. -/
def route58 : Chain :=
  ⟨⟨47826999209746, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47826999209746 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 5067978 (mod 8388608): B = 47827442757394 (mod 79164837199872), clock 43, endpoint 18958869686 + 31381059609 z. -/
def route59 : Chain :=
  ⟨⟨47827442757394, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47827442757394 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 5068125 (mod 8388608): B = 47828830023442 (mod 79164837199872), clock 43, endpoint 56878258799 + 94143178827 z. -/
def route60 : Chain :=
  ⟨⟨47828830023442, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47828830023442 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 5068367 (mod 8388608): B = 47831113821970 (mod 79164837199872), clock 43, endpoint 511928772320 + 847288609443 z. -/
def route61 : Chain :=
  ⟨⟨47831113821970, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47831113821970 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 5068732 (mod 8388608): B = 47834558394130 (mod 79164837199872), clock 43, endpoint 170655213008 + 282429536481 z. -/
def route62 : Chain :=
  ⟨⟨47834558394130, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47834558394130 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 5068819 (mod 8388608): B = 47835379429138 (mod 79164837199872), clock 43, endpoint 511974426431 + 847288609443 z. -/
def route63 : Chain :=
  ⟨⟨47835379429138, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47835379429138 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 5068895 (mod 8388608): B = 47836096655122 (mod 79164837199872), clock 43, endpoint 56886900311 + 94143178827 z. -/
def route64 : Chain :=
  ⟨⟨47836096655122, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47836096655122 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 5068907 (mod 8388608): B = 47836209901330 (mod 79164837199872), clock 43, endpoint 170661104948 + 282429536481 z. -/
def route65 : Chain :=
  ⟨⟨47836209901330, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47836209901330 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 5069135 (mod 8388608): B = 47838361579282 (mod 79164837199872), clock 43, endpoint 56889593768 + 94143178827 z. -/
def route66 : Chain :=
  ⟨⟨47838361579282, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47838361579282 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 5069214 (mod 8388608): B = 47839107116818 (mod 79164837199872), clock 43, endpoint 512014323275 + 847288609443 z. -/
def route67 : Chain :=
  ⟨⟨47839107116818, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47839107116818 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 5069376 (mod 8388608): B = 47840635940626 (mod 79164837199872), clock 43, endpoint 512030686034 + 847288609443 z. -/
def route68 : Chain :=
  ⟨⟨47840635940626, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47840635940626 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 5069535 (mod 8388608): B = 47842136452882 (mod 79164837199872), clock 43, endpoint 170682248594 + 282429536481 z. -/
def route69 : Chain :=
  ⟨⟨47842136452882, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47842136452882 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 5069587 (mod 8388608): B = 47842627186450 (mod 79164837199872), clock 43, endpoint 56894666447 + 94143178827 z. -/
def route70 : Chain :=
  ⟨⟨47842627186450, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47842627186450 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 5069614 (mod 8388608): B = 47842881990418 (mod 79164837199872), clock 43, endpoint 170684908382 + 282429536481 z. -/
def route71 : Chain :=
  ⟨⟨47842881990418, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47842881990418 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 5069691 (mod 8388608): B = 47843608653586 (mod 79164837199872), clock 43, endpoint 56895833612 + 94143178827 z. -/
def route72 : Chain :=
  ⟨⟨47843608653586, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47843608653586 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 5069831 (mod 8388608): B = 47844929859346 (mod 79164837199872), clock 43, endpoint 512076643166 + 847288609443 z. -/
def route73 : Chain :=
  ⟨⟨47844929859346, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47844929859346 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 5069858 (mod 8388608): B = 47845184663314 (mod 79164837199872), clock 43, endpoint 170693123429 + 282429536481 z. -/
def route74 : Chain :=
  ⟨⟨47845184663314, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47845184663314 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 5070098 (mod 8388608): B = 47847449587474 (mod 79164837199872), clock 43, endpoint 18966800423 + 31381059609 z. -/
def route75 : Chain :=
  ⟨⟨47847449587474, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47847449587474 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 5070318 (mod 8388608): B = 47849525767954 (mod 79164837199872), clock 43, endpoint 56902870271 + 94143178827 z. -/
def route76 : Chain :=
  ⟨⟨47849525767954, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47849525767954 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 5070350 (mod 8388608): B = 47849827757842 (mod 79164837199872), clock 43, endpoint 4609161581258 + 7625597484987 z. -/
def route77 : Chain :=
  ⟨⟨47849827757842, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47849827757842 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 5070627 (mod 8388608): B = 47852441857810 (mod 79164837199872), clock 43, endpoint 170719014293 + 282429536481 z. -/
def route78 : Chain :=
  ⟨⟨47852441857810, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47852441857810 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 5070995 (mod 8388608): B = 47855914741522 (mod 79164837199872), clock 43, endpoint 170731404200 + 282429536481 z. -/
def route79 : Chain :=
  ⟨⟨47855914741522, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47855914741522 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 5071012 (mod 8388608): B = 47856075173650 (mod 79164837199872), clock 43, endpoint 512195929679 + 847288609443 z. -/
def route80 : Chain :=
  ⟨⟨47856075173650, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47856075173650 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 5071023 (mod 8388608): B = 47856178982674 (mod 79164837199872), clock 43, endpoint 18970260770 + 31381059609 z. -/
def route81 : Chain :=
  ⟨⟨47856178982674, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47856178982674 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 5071247 (mod 8388608): B = 47858292911890 (mod 79164837199872), clock 43, endpoint 18971098733 + 31381059609 z. -/
def route82 : Chain :=
  ⟨⟨47858292911890, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47858292911890 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 5071463 (mod 8388608): B = 47860331343634 (mod 79164837199872), clock 43, endpoint 18971906771 + 31381059609 z. -/
def route83 : Chain :=
  ⟨⟨47860331343634, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47860331343634 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 5071645 (mod 8388608): B = 47862048911122 (mod 79164837199872), clock 43, endpoint 56917762850 + 94143178827 z. -/
def route84 : Chain :=
  ⟨⟨47862048911122, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47862048911122 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 5071815 (mod 8388608): B = 47863653232402 (mod 79164837199872), clock 43, endpoint 56919670715 + 94143178827 z. -/
def route85 : Chain :=
  ⟨⟨47863653232402, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47863653232402 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 5072378 (mod 8388608): B = 47868966366994 (mod 79164837199872), clock 43, endpoint 6325109903 + 10460353203 z. -/
def route86 : Chain :=
  ⟨⟨47868966366994, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47868966366994 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 5072495 (mod 8388608): B = 47870070517522 (mod 79164837199872), clock 43, endpoint 1537037158853 + 2541865828329 z. -/
def route87 : Chain :=
  ⟨⟨47870070517522, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47870070517522 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 5072841 (mod 8388608): B = 47873335783186 (mod 79164837199872), clock 43, endpoint 170793555743 + 282429536481 z. -/
def route88 : Chain :=
  ⟨⟨47873335783186, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47873335783186 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 5073223 (mod 8388608): B = 47876940787474 (mod 79164837199872), clock 43, endpoint 170806417004 + 282429536481 z. -/
def route89 : Chain :=
  ⟨⟨47876940787474, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47876940787474 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 5073300 (mod 8388608): B = 47877667450642 (mod 79164837199872), clock 43, endpoint 18978778829 + 31381059609 z. -/
def route90 : Chain :=
  ⟨⟨47877667450642, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47877667450642 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 5073816 (mod 8388608): B = 47882537037586 (mod 79164837199872), clock 43, endpoint 170826382262 + 282429536481 z. -/
def route91 : Chain :=
  ⟨⟨47882537037586, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47882537037586 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 5073897 (mod 8388608): B = 47883301449490 (mod 79164837199872), clock 43, endpoint 6327004052 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨47883301449490, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47883301449490 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 5073927 (mod 8388608): B = 47883584565010 (mod 79164837199872), clock 43, endpoint 18981124382 + 31381059609 z. -/
def route93 : Chain :=
  ⟨⟨47883584565010, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47883584565010 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 5074145 (mod 8388608): B = 47885641871122 (mod 79164837199872), clock 43, endpoint 512512377320 + 847288609443 z. -/
def route94 : Chain :=
  ⟨⟨47885641871122, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47885641871122 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 5074175 (mod 8388608): B = 47885924986642 (mod 79164837199872), clock 43, endpoint 18982052129 + 31381059609 z. -/
def route95 : Chain :=
  ⟨⟨47885924986642, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47885924986642 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 5074271 (mod 8388608): B = 47886830956306 (mod 79164837199872), clock 43, endpoint 170841701306 + 282429536481 z. -/
def route96 : Chain :=
  ⟨⟨47886830956306, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47886830956306 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 5074497 (mod 8388608): B = 47888963759890 (mod 79164837199872), clock 43, endpoint 56949770108 + 94143178827 z. -/
def route97 : Chain :=
  ⟨⟨47888963759890, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47888963759890 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 5074653 (mod 8388608): B = 47890435960594 (mod 79164837199872), clock 43, endpoint 170854562567 + 282429536481 z. -/
def route98 : Chain :=
  ⟨⟨47890435960594, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47890435960594 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 5074740 (mod 8388608): B = 47891256995602 (mod 79164837199872), clock 43, endpoint 512572475099 + 847288609443 z. -/
def route99 : Chain :=
  ⟨⟨47891256995602, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47891256995602 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 5074774 (mod 8388608): B = 47891577859858 (mod 79164837199872), clock 43, endpoint 56952878807 + 94143178827 z. -/
def route100 : Chain :=
  ⟨⟨47891577859858, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47891577859858 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 5075521 (mod 8388608): B = 47898627436306 (mod 79164837199872), clock 43, endpoint 170883786584 + 282429536481 z. -/
def route101 : Chain :=
  ⟨⟨47898627436306, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47898627436306 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 5075671 (mod 8388608): B = 47900043013906 (mod 79164837199872), clock 43, endpoint 170888836817 + 282429536481 z. -/
def route102 : Chain :=
  ⟨⟨47900043013906, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47900043013906 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 5075732 (mod 8388608): B = 47900618682130 (mod 79164837199872), clock 43, endpoint 1538018015204 + 2541865828329 z. -/
def route103 : Chain :=
  ⟨⟨47900618682130, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47900618682130 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 5075798 (mod 8388608): B = 47901241536274 (mod 79164837199872), clock 43, endpoint 1538038014131 + 2541865828329 z. -/
def route104 : Chain :=
  ⟨⟨47901241536274, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47901241536274 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 5076047 (mod 8388608): B = 47903591395090 (mod 79164837199872), clock 43, endpoint 170901496073 + 282429536481 z. -/
def route105 : Chain :=
  ⟨⟨47903591395090, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47903591395090 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 5076155 (mod 8388608): B = 47904610610962 (mod 79164837199872), clock 43, endpoint 18989459138 + 31381059609 z. -/
def route106 : Chain :=
  ⟨⟨47904610610962, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47904610610962 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 5076228 (mod 8388608): B = 47905299525394 (mod 79164837199872), clock 43, endpoint 170907590018 + 282429536481 z. -/
def route107 : Chain :=
  ⟨⟨47905299525394, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47905299525394 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 5076572 (mod 8388608): B = 47908545916690 (mod 79164837199872), clock 43, endpoint 18991019099 + 31381059609 z. -/
def route108 : Chain :=
  ⟨⟨47908545916690, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47908545916690 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 5076654 (mod 8388608): B = 47909319765778 (mod 79164837199872), clock 43, endpoint 56973977561 + 94143178827 z. -/
def route109 : Chain :=
  ⟨⟨47909319765778, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47909319765778 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 5076706 (mod 8388608): B = 47909810499346 (mod 79164837199872), clock 43, endpoint 170923683431 + 282429536481 z. -/
def route110 : Chain :=
  ⟨⟨47909810499346, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47909810499346 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 5076781 (mod 8388608): B = 47910518288146 (mod 79164837199872), clock 43, endpoint 6330600317 + 10460353203 z. -/
def route111 : Chain :=
  ⟨⟨47910518288146, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47910518288146 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 5076957 (mod 8388608): B = 47912179232530 (mod 79164837199872), clock 43, endpoint 512796402461 + 847288609443 z. -/
def route112 : Chain :=
  ⟨⟨47912179232530, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47912179232530 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 5077185 (mod 8388608): B = 47914330910482 (mod 79164837199872), clock 43, endpoint 512819431526 + 847288609443 z. -/
def route113 : Chain :=
  ⟨⟨47914330910482, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47914330910482 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 5077332 (mod 8388608): B = 47915718176530 (mod 79164837199872), clock 43, endpoint 1538502837635 + 2541865828329 z. -/
def route114 : Chain :=
  ⟨⟨47915718176530, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47915718176530 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 5077568 (mod 8388608): B = 47917945351954 (mod 79164837199872), clock 43, endpoint 512858116316 + 847288609443 z. -/
def route115 : Chain :=
  ⟨⟨47917945351954, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47917945351954 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 5077696 (mod 8388608): B = 47919153311506 (mod 79164837199872), clock 43, endpoint 512871044915 + 847288609443 z. -/
def route116 : Chain :=
  ⟨⟨47919153311506, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47919153311506 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 5077826 (mod 8388608): B = 47920380145426 (mod 79164837199872), clock 43, endpoint 18995710205 + 31381059609 z. -/
def route117 : Chain :=
  ⟨⟨47920380145426, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47920380145426 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 5077931 (mod 8388608): B = 47921371049746 (mod 79164837199872), clock 43, endpoint 18996103001 + 31381059609 z. -/
def route118 : Chain :=
  ⟨⟨47921371049746, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47921371049746 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 5078216 (mod 8388608): B = 47924060647186 (mod 79164837199872), clock 43, endpoint 170974522448 + 282429536481 z. -/
def route119 : Chain :=
  ⟨⟨47924060647186, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47924060647186 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 5078326 (mod 8388608): B = 47925098737426 (mod 79164837199872), clock 43, endpoint 56992741985 + 94143178827 z. -/
def route120 : Chain :=
  ⟨⟨47925098737426, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47925098737426 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 5078390 (mod 8388608): B = 47925702717202 (mod 79164837199872), clock 43, endpoint 170980380719 + 282429536481 z. -/
def route121 : Chain :=
  ⟨⟨47925702717202, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47925702717202 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 5078418 (mod 8388608): B = 47925966958354 (mod 79164837199872), clock 43, endpoint 18997924826 + 31381059609 z. -/
def route122 : Chain :=
  ⟨⟨47925966958354, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47925966958354 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 5078601 (mod 8388608): B = 47927693963026 (mod 79164837199872), clock 43, endpoint 512962454144 + 847288609443 z. -/
def route123 : Chain :=
  ⟨⟨47927693963026, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47927693963026 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 5078781 (mod 8388608): B = 47929392656146 (mod 79164837199872), clock 43, endpoint 56997848333 + 94143178827 z. -/
def route124 : Chain :=
  ⟨⟨47929392656146, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47929392656146 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 5079200 (mod 8388608): B = 47933346836242 (mod 79164837199872), clock 43, endpoint 513022955942 + 847288609443 z. -/
def route125 : Chain :=
  ⟨⟨47933346836242, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47933346836242 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 5079994 (mod 8388608): B = 47940839960338 (mod 79164837199872), clock 43, endpoint 513103153655 + 847288609443 z. -/
def route126 : Chain :=
  ⟨⟨47940839960338, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47940839960338 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 5080123 (mod 8388608): B = 47942057357074 (mod 79164837199872), clock 43, endpoint 6334767695 + 10460353203 z. -/
def route127 : Chain :=
  ⟨⟨47942057357074, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47942057357074 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 5080161 (mod 8388608): B = 47942415970066 (mod 79164837199872), clock 43, endpoint 6334815080 + 10460353203 z. -/
def route128 : Chain :=
  ⟨⟨47942415970066, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47942415970066 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 5080475 (mod 8388608): B = 47945379245842 (mod 79164837199872), clock 43, endpoint 171050578967 + 282429536481 z. -/
def route129 : Chain :=
  ⟨⟨47945379245842, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47945379245842 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 5080786 (mod 8388608): B = 47948314210066 (mod 79164837199872), clock 43, endpoint 513183149354 + 847288609443 z. -/
def route130 : Chain :=
  ⟨⟨47948314210066, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47948314210066 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 5081300 (mod 8388608): B = 47953164922642 (mod 79164837199872), clock 43, endpoint 513235065755 + 847288609443 z. -/
def route131 : Chain :=
  ⟨⟨47953164922642, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47953164922642 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 5081319 (mod 8388608): B = 47953344229138 (mod 79164837199872), clock 43, endpoint 57026331650 + 94143178827 z. -/
def route132 : Chain :=
  ⟨⟨47953344229138, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47953344229138 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 5081723 (mod 8388608): B = 47957156851474 (mod 79164837199872), clock 43, endpoint 513277790732 + 847288609443 z. -/
def route133 : Chain :=
  ⟨⟨47957156851474, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47957156851474 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 5081760 (mod 8388608): B = 47957506027282 (mod 79164837199872), clock 43, endpoint 19010426960 + 31381059609 z. -/
def route134 : Chain :=
  ⟨⟨47957506027282, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47957506027282 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 5081899 (mod 8388608): B = 47958817795858 (mod 79164837199872), clock 43, endpoint 6336982316 + 10460353203 z. -/
def route135 : Chain :=
  ⟨⟨47958817795858, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47958817795858 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 5082077 (mod 8388608): B = 47960497614610 (mod 79164837199872), clock 43, endpoint 171104515463 + 282429536481 z. -/
def route136 : Chain :=
  ⟨⟨47960497614610, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47960497614610 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 5082301 (mod 8388608): B = 47962611543826 (mod 79164837199872), clock 43, endpoint 57037352384 + 94143178827 z. -/
def route137 : Chain :=
  ⟨⟨47962611543826, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47962611543826 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 5082320 (mod 8388608): B = 47962790850322 (mod 79164837199872), clock 43, endpoint 171112696841 + 282429536481 z. -/
def route138 : Chain :=
  ⟨⟨47962790850322, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47962790850322 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 5082494 (mod 8388608): B = 47964432920338 (mod 79164837199872), clock 43, endpoint 171118555112 + 282429536481 z. -/
def route139 : Chain :=
  ⟨⟨47964432920338, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47964432920338 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 5083024 (mod 8388608): B = 47969434627858 (mod 79164837199872), clock 43, endpoint 57045466424 + 94143178827 z. -/
def route140 : Chain :=
  ⟨⟨47969434627858, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47969434627858 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 5083721 (mod 8388608): B = 47976012345106 (mod 79164837199872), clock 43, endpoint 57053288675 + 94143178827 z. -/
def route141 : Chain :=
  ⟨⟨47976012345106, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47976012345106 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 5083771 (mod 8388608): B = 47976484204306 (mod 79164837199872), clock 43, endpoint 171161549435 + 282429536481 z. -/
def route142 : Chain :=
  ⟨⟨47976484204306, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47976484204306 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 5084658 (mod 8388608): B = 47984854986514 (mod 79164837199872), clock 43, endpoint 513574239449 + 847288609443 z. -/
def route143 : Chain :=
  ⟨⟨47984854986514, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47984854986514 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 5085102 (mod 8388608): B = 47989045096210 (mod 79164837199872), clock 43, endpoint 19022929094 + 31381059609 z. -/
def route144 : Chain :=
  ⟨⟨47989045096210, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47989045096210 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 5085820 (mod 8388608): B = 47995820994322 (mod 79164837199872), clock 43, endpoint 1541074820633 + 2541865828329 z. -/
def route145 : Chain :=
  ⟨⟨47995820994322, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47995820994322 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 5086104 (mod 8388608): B = 47998501154578 (mod 79164837199872), clock 43, endpoint 171240097403 + 282429536481 z. -/
def route146 : Chain :=
  ⟨⟨47998501154578, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47998501154578 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 5086184 (mod 8388608): B = 47999256129298 (mod 79164837199872), clock 43, endpoint 171242790860 + 282429536481 z. -/
def route147 : Chain :=
  ⟨⟨47999256129298, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47999256129298 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 5086569 (mod 8388608): B = 48002889445138 (mod 79164837199872), clock 43, endpoint 19028417015 + 31381059609 z. -/
def route148 : Chain :=
  ⟨⟨48002889445138, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48002889445138 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 5087863 (mod 8388608): B = 48015101161234 (mod 79164837199872), clock 43, endpoint 57099773270 + 94143178827 z. -/
def route149 : Chain :=
  ⟨⟨48015101161234, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48015101161234 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 5088096 (mod 8388608): B = 48017300025106 (mod 79164837199872), clock 43, endpoint 6344709797 + 10460353203 z. -/
def route150 : Chain :=
  ⟨⟨48017300025106, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48017300025106 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 5088702 (mod 8388608): B = 48023018958610 (mod 79164837199872), clock 43, endpoint 171327567449 + 282429536481 z. -/
def route151 : Chain :=
  ⟨⟨48023018958610, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48023018958610 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 5088737 (mod 8388608): B = 48023349260050 (mod 79164837199872), clock 43, endpoint 57109581947 + 94143178827 z. -/
def route152 : Chain :=
  ⟨⟨48023349260050, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48023349260050 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 5088782 (mod 8388608): B = 48023773933330 (mod 79164837199872), clock 43, endpoint 513990782720 + 847288609443 z. -/
def route153 : Chain :=
  ⟨⟨48023773933330, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48023773933330 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 5089117 (mod 8388608): B = 48026935389970 (mod 79164837199872), clock 43, endpoint 57113846588 + 94143178827 z. -/
def route154 : Chain :=
  ⟨⟨48026935389970, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48026935389970 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 5089160 (mod 8388608): B = 48027341188882 (mod 79164837199872), clock 43, endpoint 514028962487 + 847288609443 z. -/
def route155 : Chain :=
  ⟨⟨48027341188882, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48027341188882 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 5089534 (mod 8388608): B = 48030870695698 (mod 79164837199872), clock 43, endpoint 57118526471 + 94143178827 z. -/
def route156 : Chain :=
  ⟨⟨48030870695698, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48030870695698 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 5089641 (mod 8388608): B = 48031880474386 (mod 79164837199872), clock 43, endpoint 57119727305 + 94143178827 z. -/
def route157 : Chain :=
  ⟨⟨48031880474386, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48031880474386 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 5089880 (mod 8388608): B = 48034135961362 (mod 79164837199872), clock 43, endpoint 514101685853 + 847288609443 z. -/
def route158 : Chain :=
  ⟨⟨48034135961362, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48034135961362 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 5090023 (mod 8388608): B = 48035485478674 (mod 79164837199872), clock 43, endpoint 57124014392 + 94143178827 z. -/
def route159 : Chain :=
  ⟨⟨48035485478674, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48035485478674 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 5090195 (mod 8388608): B = 48037108674322 (mod 79164837199872), clock 43, endpoint 57125944703 + 94143178827 z. -/
def route160 : Chain :=
  ⟨⟨48037108674322, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48037108674322 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 5090350 (mod 8388608): B = 48038571437842 (mod 79164837199872), clock 43, endpoint 171383052683 + 282429536481 z. -/
def route161 : Chain :=
  ⟨⟨48038571437842, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48038571437842 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 5090420 (mod 8388608): B = 48039232040722 (mod 79164837199872), clock 43, endpoint 171385409459 + 282429536481 z. -/
def route162 : Chain :=
  ⟨⟨48039232040722, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48039232040722 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 5090564 (mod 8388608): B = 48040590995218 (mod 79164837199872), clock 43, endpoint 514170773048 + 847288609443 z. -/
def route163 : Chain :=
  ⟨⟨48040590995218, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48040590995218 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 5090768 (mod 8388608): B = 48042516180754 (mod 79164837199872), clock 43, endpoint 171397126001 + 282429536481 z. -/
def route164 : Chain :=
  ⟨⟨48042516180754, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48042516180754 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 5091000 (mod 8388608): B = 48044705607442 (mod 79164837199872), clock 43, endpoint 57134979011 + 94143178827 z. -/
def route165 : Chain :=
  ⟨⟨48044705607442, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48044705607442 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 5091156 (mod 8388608): B = 48046177808146 (mod 79164837199872), clock 43, endpoint 1542691703441 + 2541865828329 z. -/
def route166 : Chain :=
  ⟨⟨48046177808146, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48046177808146 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 5092183 (mod 8388608): B = 48055869796114 (mod 79164837199872), clock 43, endpoint 171444766538 + 282429536481 z. -/
def route167 : Chain :=
  ⟨⟨48055869796114, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48055869796114 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 5092227 (mod 8388608): B = 48056285032210 (mod 79164837199872), clock 43, endpoint 514338743819 + 847288609443 z. -/
def route168 : Chain :=
  ⟨⟨48056285032210, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48056285032210 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 5092438 (mod 8388608): B = 48058276278034 (mod 79164837199872), clock 43, endpoint 1543080167417 + 2541865828329 z. -/
def route169 : Chain :=
  ⟨⟨48058276278034, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48058276278034 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 5092630 (mod 8388608): B = 48060088217362 (mod 79164837199872), clock 43, endpoint 514379448704 + 847288609443 z. -/
def route170 : Chain :=
  ⟨⟨48060088217362, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48060088217362 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 5092996 (mod 8388608): B = 48063542226706 (mod 79164837199872), clock 43, endpoint 171472138805 + 282429536481 z. -/
def route171 : Chain :=
  ⟨⟨48063542226706, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48063542226706 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 5093247 (mod 8388608): B = 48065910959890 (mod 79164837199872), clock 43, endpoint 19053398837 + 31381059609 z. -/
def route172 : Chain :=
  ⟨⟨48065910959890, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48065910959890 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 5093282 (mod 8388608): B = 48066241261330 (mod 79164837199872), clock 43, endpoint 19053529769 + 31381059609 z. -/
def route173 : Chain :=
  ⟨⟨48066241261330, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48066241261330 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 5093337 (mod 8388608): B = 48066760306450 (mod 79164837199872), clock 43, endpoint 6351245174 + 10460353203 z. -/
def route174 : Chain :=
  ⟨⟨48066760306450, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48066760306450 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 5093537 (mod 8388608): B = 48068647743250 (mod 79164837199872), clock 43, endpoint 57163451105 + 94143178827 z. -/
def route175 : Chain :=
  ⟨⟨48068647743250, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48068647743250 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 5093796 (mod 8388608): B = 48071091973906 (mod 79164837199872), clock 43, endpoint 171499073384 + 282429536481 z. -/
def route176 : Chain :=
  ⟨⟨48071091973906, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48071091973906 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 5094503 (mod 8388608): B = 48077764062994 (mod 79164837199872), clock 43, endpoint 6352699142 + 10460353203 z. -/
def route177 : Chain :=
  ⟨⟨48077764062994, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48077764062994 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 5095058 (mod 8388608): B = 48083001700114 (mod 79164837199872), clock 43, endpoint 19060173632 + 31381059609 z. -/
def route178 : Chain :=
  ⟨⟨48083001700114, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48083001700114 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 5095163 (mod 8388608): B = 48083992604434 (mod 79164837199872), clock 43, endpoint 514635293540 + 847288609443 z. -/
def route179 : Chain :=
  ⟨⟨48083992604434, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48083992604434 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 5095421 (mod 8388608): B = 48086427397906 (mod 79164837199872), clock 43, endpoint 57184594751 + 94143178827 z. -/
def route180 : Chain :=
  ⟨⟨48086427397906, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48086427397906 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 5096207 (mod 8388608): B = 48093845024530 (mod 79164837199872), clock 43, endpoint 19064471942 + 31381059609 z. -/
def route181 : Chain :=
  ⟨⟨48093845024530, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48093845024530 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 5096297 (mod 8388608): B = 48094694371090 (mod 79164837199872), clock 43, endpoint 6354936209 + 10460353203 z. -/
def route182 : Chain :=
  ⟨⟨48094694371090, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48094694371090 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 5096884 (mod 8388608): B = 48100233998098 (mod 79164837199872), clock 43, endpoint 514809122582 + 847288609443 z. -/
def route183 : Chain :=
  ⟨⟨48100233998098, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48100233998098 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 5097121 (mod 8388608): B = 48102470610706 (mod 79164837199872), clock 43, endpoint 514833060692 + 847288609443 z. -/
def route184 : Chain :=
  ⟨⟨48102470610706, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48102470610706 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 5097703 (mod 8388608): B = 48107963051794 (mod 79164837199872), clock 43, endpoint 19070068349 + 31381059609 z. -/
def route185 : Chain :=
  ⟨⟨48107963051794, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48107963051794 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 5097764 (mod 8388608): B = 48108538720018 (mod 79164837199872), clock 43, endpoint 1544694020084 + 2541865828329 z. -/
def route186 : Chain :=
  ⟨⟨48108538720018, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48108538720018 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 5097789 (mod 8388608): B = 48108774649618 (mod 79164837199872), clock 43, endpoint 57211170203 + 94143178827 z. -/
def route187 : Chain :=
  ⟨⟨48108774649618, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48108774649618 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 5098056 (mod 8388608): B = 48111294377746 (mod 79164837199872), clock 43, endpoint 19071388892 + 31381059609 z. -/
def route188 : Chain :=
  ⟨⟨48111294377746, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48111294377746 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 5098168 (mod 8388608): B = 48112351342354 (mod 79164837199872), clock 43, endpoint 57215423621 + 94143178827 z. -/
def route189 : Chain :=
  ⟨⟨48112351342354, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48112351342354 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 5098310 (mod 8388608): B = 48113691422482 (mod 79164837199872), clock 43, endpoint 171651051749 + 282429536481 z. -/
def route190 : Chain :=
  ⟨⟨48113691422482, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48113691422482 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 5098461 (mod 8388608): B = 48115116437266 (mod 79164837199872), clock 43, endpoint 1544905220861 + 2541865828329 z. -/
def route191 : Chain :=
  ⟨⟨48115116437266, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48115116437266 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 5098573 (mod 8388608): B = 48116173401874 (mod 79164837199872), clock 43, endpoint 19073322944 + 31381059609 z. -/
def route192 : Chain :=
  ⟨⟨48116173401874, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48116173401874 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 5099072 (mod 8388608): B = 48120882556690 (mod 79164837199872), clock 43, endpoint 57225568979 + 94143178827 z. -/
def route193 : Chain :=
  ⟨⟨48120882556690, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48120882556690 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 5099118 (mod 8388608): B = 48121316667154 (mod 79164837199872), clock 43, endpoint 1545104301065 + 2541865828329 z. -/
def route194 : Chain :=
  ⟨⟨48121316667154, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48121316667154 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 5099134 (mod 8388608): B = 48121467662098 (mod 79164837199872), clock 43, endpoint 171678794366 + 282429536481 z. -/
def route195 : Chain :=
  ⟨⟨48121467662098, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48121467662098 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 5099169 (mod 8388608): B = 48121797963538 (mod 79164837199872), clock 43, endpoint 171679972754 + 282429536481 z. -/
def route196 : Chain :=
  ⟨⟨48121797963538, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48121797963538 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 5099549 (mod 8388608): B = 48125384093458 (mod 79164837199872), clock 43, endpoint 19076974076 + 31381059609 z. -/
def route197 : Chain :=
  ⟨⟨48125384093458, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48125384093458 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 5099580 (mod 8388608): B = 48125676646162 (mod 79164837199872), clock 43, endpoint 515081431181 + 847288609443 z. -/
def route198 : Chain :=
  ⟨⟨48125676646162, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48125676646162 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 5099627 (mod 8388608): B = 48126120193810 (mod 79164837199872), clock 43, endpoint 515086178402 + 847288609443 z. -/
def route199 : Chain :=
  ⟨⟨48126120193810, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48126120193810 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 5099842 (mod 8388608): B = 48128149188370 (mod 79164837199872), clock 43, endpoint 57234210491 + 94143178827 z. -/
def route200 : Chain :=
  ⟨⟨48128149188370, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48128149188370 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 5099843 (mod 8388608): B = 48128158625554 (mod 79164837199872), clock 43, endpoint 515107995410 + 847288609443 z. -/
def route201 : Chain :=
  ⟨⟨48128158625554, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48128158625554 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 5099979 (mod 8388608): B = 48129442082578 (mod 79164837199872), clock 43, endpoint 57235748006 + 94143178827 z. -/
def route202 : Chain :=
  ⟨⟨48129442082578, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48129442082578 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 5100036 (mod 8388608): B = 48129980002066 (mod 79164837199872), clock 43, endpoint 19078795901 + 31381059609 z. -/
def route203 : Chain :=
  ⟨⟨48129980002066, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48129980002066 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 5100062 (mod 8388608): B = 48130225368850 (mod 79164837199872), clock 43, endpoint 171710038478 + 282429536481 z. -/
def route204 : Chain :=
  ⟨⟨48130225368850, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48130225368850 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 5100109 (mod 8388608): B = 48130668916498 (mod 79164837199872), clock 43, endpoint 19079068988 + 31381059609 z. -/
def route205 : Chain :=
  ⟨⟨48130668916498, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48130668916498 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 5100164 (mod 8388608): B = 48131187961618 (mod 79164837199872), clock 43, endpoint 515140417910 + 847288609443 z. -/
def route206 : Chain :=
  ⟨⟨48131187961618, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48131187961618 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 5100376 (mod 8388608): B = 48133188644626 (mod 79164837199872), clock 43, endpoint 171720610301 + 282429536481 z. -/
def route207 : Chain :=
  ⟨⟨48133188644626, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48133188644626 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 5100706 (mod 8388608): B = 48136302915346 (mod 79164837199872), clock 43, endpoint 515195162444 + 847288609443 z. -/
def route208 : Chain :=
  ⟨⟨48136302915346, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48136302915346 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 5100733 (mod 8388608): B = 48136557719314 (mod 79164837199872), clock 43, endpoint 19081403318 + 31381059609 z. -/
def route209 : Chain :=
  ⟨⟨48136557719314, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48136557719314 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 5100868 (mod 8388608): B = 48137831739154 (mod 79164837199872), clock 43, endpoint 515211525200 + 847288609443 z. -/
def route210 : Chain :=
  ⟨⟨48137831739154, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48137831739154 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 5100943 (mod 8388608): B = 48138539527954 (mod 79164837199872), clock 43, endpoint 19082188910 + 31381059609 z. -/
def route211 : Chain :=
  ⟨⟨48138539527954, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48138539527954 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 5100988 (mod 8388608): B = 48138964201234 (mod 79164837199872), clock 43, endpoint 57247071752 + 94143178827 z. -/
def route212 : Chain :=
  ⟨⟨48138964201234, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48138964201234 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 5101016 (mod 8388608): B = 48139228442386 (mod 79164837199872), clock 43, endpoint 19082461997 + 31381059609 z. -/
def route213 : Chain :=
  ⟨⟨48139228442386, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48139228442386 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 5101023 (mod 8388608): B = 48139294502674 (mod 79164837199872), clock 43, endpoint 57247464548 + 94143178827 z. -/
def route214 : Chain :=
  ⟨⟨48139294502674, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48139294502674 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 5101054 (mod 8388608): B = 48139587055378 (mod 79164837199872), clock 43, endpoint 515230312070 + 847288609443 z. -/
def route215 : Chain :=
  ⟨⟨48139587055378, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48139587055378 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 5101074 (mod 8388608): B = 48139775799058 (mod 79164837199872), clock 43, endpoint 171744110723 + 282429536481 z. -/
def route216 : Chain :=
  ⟨⟨48139775799058, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48139775799058 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 5101265 (mod 8388608): B = 48141578301202 (mod 79164837199872), clock 43, endpoint 57250180451 + 94143178827 z. -/
def route217 : Chain :=
  ⟨⟨48141578301202, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48141578301202 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 5101278 (mod 8388608): B = 48141700984594 (mod 79164837199872), clock 43, endpoint 515252937116 + 847288609443 z. -/
def route218 : Chain :=
  ⟨⟨48141700984594, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48141700984594 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 5101408 (mod 8388608): B = 48142927818514 (mod 79164837199872), clock 43, endpoint 57251785304 + 94143178827 z. -/
def route219 : Chain :=
  ⟨⟨48142927818514, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48142927818514 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 5101602 (mod 8388608): B = 48144758632210 (mod 79164837199872), clock 43, endpoint 19084654172 + 31381059609 z. -/
def route220 : Chain :=
  ⟨⟨48144758632210, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48144758632210 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 5101860 (mod 8388608): B = 48147193425682 (mod 79164837199872), clock 43, endpoint 1545935165507 + 2541865828329 z. -/
def route221 : Chain :=
  ⟨⟨48147193425682, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48147193425682 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 5101885 (mod 8388608): B = 48147429355282 (mod 79164837199872), clock 43, endpoint 19085712851 + 31381059609 z. -/
def route222 : Chain :=
  ⟨⟨48147429355282, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48147429355282 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 5102170 (mod 8388608): B = 48150118952722 (mod 79164837199872), clock 43, endpoint 57260337032 + 94143178827 z. -/
def route223 : Chain :=
  ⟨⟨48150118952722, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48150118952722 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 5102207 (mod 8388608): B = 48150468128530 (mod 79164837199872), clock 43, endpoint 57260752274 + 94143178827 z. -/
def route224 : Chain :=
  ⟨⟨48150468128530, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48150468128530 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 5102786 (mod 8388608): B = 48155932258066 (mod 79164837199872), clock 43, endpoint 19089083414 + 31381059609 z. -/
def route225 : Chain :=
  ⟨⟨48155932258066, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48155932258066 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 5103273 (mod 8388608): B = 48160528166674 (mod 79164837199872), clock 43, endpoint 19090905239 + 31381059609 z. -/
def route226 : Chain :=
  ⟨⟨48160528166674, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48160528166674 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 5103876 (mod 8388608): B = 48166218788626 (mod 79164837199872), clock 43, endpoint 57279483029 + 94143178827 z. -/
def route227 : Chain :=
  ⟨⟨48166218788626, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48166218788626 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 5103911 (mod 8388608): B = 48166549090066 (mod 79164837199872), clock 43, endpoint 57279875825 + 94143178827 z. -/
def route228 : Chain :=
  ⟨⟨48166549090066, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48166549090066 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 5104042 (mod 8388608): B = 48167785361170 (mod 79164837199872), clock 43, endpoint 6364594001 + 10460353203 z. -/
def route229 : Chain :=
  ⟨⟨48167785361170, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48167785361170 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 5104285 (mod 8388608): B = 48170078596882 (mod 79164837199872), clock 43, endpoint 19094691044 + 31381059609 z. -/
def route230 : Chain :=
  ⟨⟨48170078596882, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48170078596882 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 5104436 (mod 8388608): B = 48171503611666 (mod 79164837199872), clock 43, endpoint 1546715729621 + 2541865828329 z. -/
def route231 : Chain :=
  ⟨⟨48171503611666, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48171503611666 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 5104802 (mod 8388608): B = 48174957621010 (mod 79164837199872), clock 43, endpoint 515608877585 + 847288609443 z. -/
def route232 : Chain :=
  ⟨⟨48174957621010, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48174957621010 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 5105284 (mod 8388608): B = 48179506343698 (mod 79164837199872), clock 43, endpoint 171885853946 + 282429536481 z. -/
def route233 : Chain :=
  ⟨⟨48179506343698, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48179506343698 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 5105406 (mod 8388608): B = 48180657680146 (mod 79164837199872), clock 43, endpoint 515669884409 + 847288609443 z. -/
def route234 : Chain :=
  ⟨⟨48180657680146, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48180657680146 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 5106029 (mod 8388608): B = 48186537045778 (mod 79164837199872), clock 43, endpoint 19101215198 + 31381059609 z. -/
def route235 : Chain :=
  ⟨⟨48186537045778, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48186537045778 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 5106131 (mod 8388608): B = 48187499638546 (mod 79164837199872), clock 43, endpoint 171914370932 + 282429536481 z. -/
def route236 : Chain :=
  ⟨⟨48187499638546, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48187499638546 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 5106209 (mod 8388608): B = 48188235738898 (mod 79164837199872), clock 43, endpoint 57305665685 + 94143178827 z. -/
def route237 : Chain :=
  ⟨⟨48188235738898, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48188235738898 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 5106432 (mod 8388608): B = 48190340230930 (mod 79164837199872), clock 43, endpoint 1547320545605 + 2541865828329 z. -/
def route238 : Chain :=
  ⟨⟨48190340230930, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48190340230930 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 5106798 (mod 8388608): B = 48193794240274 (mod 79164837199872), clock 43, endpoint 515810482913 + 847288609443 z. -/
def route239 : Chain :=
  ⟨⟨48193794240274, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48193794240274 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 5106816 (mod 8388608): B = 48193964109586 (mod 79164837199872), clock 43, endpoint 171937433666 + 282429536481 z. -/
def route240 : Chain :=
  ⟨⟨48193964109586, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48193964109586 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 5107489 (mod 8388608): B = 48200315334418 (mod 79164837199872), clock 43, endpoint 171960092381 + 282429536481 z. -/
def route241 : Chain :=
  ⟨⟨48200315334418, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48200315334418 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 5107634 (mod 8388608): B = 48201683726098 (mod 79164837199872), clock 43, endpoint 515894922821 + 847288609443 z. -/
def route242 : Chain :=
  ⟨⟨48201683726098, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48201683726098 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 5107672 (mod 8388608): B = 48202042339090 (mod 79164837199872), clock 43, endpoint 57322084556 + 94143178827 z. -/
def route243 : Chain :=
  ⟨⟨48202042339090, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48202042339090 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 5107833 (mod 8388608): B = 48203561725714 (mod 79164837199872), clock 43, endpoint 6369321269 + 10460353203 z. -/
def route244 : Chain :=
  ⟨⟨48203561725714, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48203561725714 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 5108391 (mod 8388608): B = 48208827674386 (mod 79164837199872), clock 43, endpoint 19110051236 + 31381059609 z. -/
def route245 : Chain :=
  ⟨⟨48208827674386, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48208827674386 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 5108792 (mod 8388608): B = 48212611985170 (mod 79164837199872), clock 43, endpoint 172003962077 + 282429536481 z. -/
def route246 : Chain :=
  ⟨⟨48212611985170, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48212611985170 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 5108959 (mod 8388608): B = 48214187994898 (mod 79164837199872), clock 43, endpoint 57336528224 + 94143178827 z. -/
def route247 : Chain :=
  ⟨⟨48214187994898, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48214187994898 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 5109161 (mod 8388608): B = 48216094306066 (mod 79164837199872), clock 43, endpoint 19112931740 + 31381059609 z. -/
def route248 : Chain :=
  ⟨⟨48216094306066, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48216094306066 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 5109193 (mod 8388608): B = 48216396295954 (mod 79164837199872), clock 43, endpoint 19113051449 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨48216396295954, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48216396295954 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 5109955 (mod 8388608): B = 48223587430162 (mod 79164837199872), clock 43, endpoint 516129354665 + 847288609443 z. -/
def route250 : Chain :=
  ⟨⟨48223587430162, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48223587430162 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 5110062 (mod 8388608): B = 48224597208850 (mod 79164837199872), clock 43, endpoint 19116302303 + 31381059609 z. -/
def route251 : Chain :=
  ⟨⟨48224597208850, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48224597208850 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 5110263 (mod 8388608): B = 48226494082834 (mod 79164837199872), clock 43, endpoint 172053488036 + 282429536481 z. -/
def route252 : Chain :=
  ⟨⟨48226494082834, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48226494082834 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 5110384 (mod 8388608): B = 48227635982098 (mod 79164837199872), clock 43, endpoint 516172685672 + 847288609443 z. -/
def route253 : Chain :=
  ⟨⟨48227635982098, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48227635982098 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 5110450 (mod 8388608): B = 48228258836242 (mod 79164837199872), clock 43, endpoint 19117753778 + 31381059609 z. -/
def route254 : Chain :=
  ⟨⟨48228258836242, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48228258836242 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 5110664 (mod 8388608): B = 48230278393618 (mod 79164837199872), clock 43, endpoint 57355662998 + 94143178827 z. -/
def route255 : Chain :=
  ⟨⟨48230278393618, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48230278393618 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 5110894 (mod 8388608): B = 48232448945938 (mod 79164837199872), clock 43, endpoint 516224198054 + 847288609443 z. -/
def route256 : Chain :=
  ⟨⟨48232448945938, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48232448945938 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 5110935 (mod 8388608): B = 48232835870482 (mod 79164837199872), clock 43, endpoint 172076113082 + 282429536481 z. -/
def route257 : Chain :=
  ⟨⟨48232835870482, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48232835870482 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 5111049 (mod 8388608): B = 48233911709458 (mod 79164837199872), clock 43, endpoint 57359983754 + 94143178827 z. -/
def route258 : Chain :=
  ⟨⟨48233911709458, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48233911709458 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 5111154 (mod 8388608): B = 48234902613778 (mod 79164837199872), clock 43, endpoint 57361162142 + 94143178827 z. -/
def route259 : Chain :=
  ⟨⟨48234902613778, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48234902613778 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 5111934 (mod 8388608): B = 48242263617298 (mod 79164837199872), clock 43, endpoint 172109747639 + 282429536481 z. -/
def route260 : Chain :=
  ⟨⟨48242263617298, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48242263617298 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 5111977 (mod 8388608): B = 48242669416210 (mod 79164837199872), clock 43, endpoint 6374488718 + 10460353203 z. -/
def route261 : Chain :=
  ⟨⟨48242669416210, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48242669416210 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 5112039 (mod 8388608): B = 48243254521618 (mod 79164837199872), clock 43, endpoint 172113282803 + 282429536481 z. -/
def route262 : Chain :=
  ⟨⟨48243254521618, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48243254521618 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 5112058 (mod 8388608): B = 48243433828114 (mod 79164837199872), clock 43, endpoint 57371307500 + 94143178827 z. -/
def route263 : Chain :=
  ⟨⟨48243433828114, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48243433828114 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 5112259 (mod 8388608): B = 48245330702098 (mod 79164837199872), clock 43, endpoint 516362069432 + 847288609443 z. -/
def route264 : Chain :=
  ⟨⟨48245330702098, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48245330702098 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 5112303 (mod 8388608): B = 48245745938194 (mod 79164837199872), clock 43, endpoint 516366513650 + 847288609443 z. -/
def route265 : Chain :=
  ⟨⟨48245745938194, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48245745938194 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 5112541 (mod 8388608): B = 48247991987986 (mod 79164837199872), clock 43, endpoint 19125576029 + 31381059609 z. -/
def route266 : Chain :=
  ⟨⟨48247991987986, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48247991987986 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 5112542 (mod 8388608): B = 48248001425170 (mod 79164837199872), clock 43, endpoint 516390653756 + 847288609443 z. -/
def route267 : Chain :=
  ⟨⟨48248001425170, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48248001425170 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 5113048 (mod 8388608): B = 48252776640274 (mod 79164837199872), clock 43, endpoint 172147254041 + 282429536481 z. -/
def route268 : Chain :=
  ⟨⟨48252776640274, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48252776640274 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 5113095 (mod 8388608): B = 48253220187922 (mod 79164837199872), clock 43, endpoint 19127648495 + 31381059609 z. -/
def route269 : Chain :=
  ⟨⟨48253220187922, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48253220187922 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 5113681 (mod 8388608): B = 48258750377746 (mod 79164837199872), clock 43, endpoint 19129840670 + 31381059609 z. -/
def route270 : Chain :=
  ⟨⟨48258750377746, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48258750377746 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 5114231 (mod 8388608): B = 48263940828946 (mod 79164837199872), clock 43, endpoint 172187083550 + 282429536481 z. -/
def route271 : Chain :=
  ⟨⟨48263940828946, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48263940828946 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 5114878 (mod 8388608): B = 48270046686994 (mod 79164837199872), clock 43, endpoint 57402955631 + 94143178827 z. -/
def route272 : Chain :=
  ⟨⟨48270046686994, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48270046686994 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 5114942 (mod 8388608): B = 48270650666770 (mod 79164837199872), clock 43, endpoint 172211021657 + 282429536481 z. -/
def route273 : Chain :=
  ⟨⟨48270650666770, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48270650666770 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 5115008 (mod 8388608): B = 48271273520914 (mod 79164837199872), clock 43, endpoint 172213243760 + 282429536481 z. -/
def route274 : Chain :=
  ⟨⟨48271273520914, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48271273520914 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 5115102 (mod 8388608): B = 48272160616210 (mod 79164837199872), clock 43, endpoint 516649225718 + 847288609443 z. -/
def route275 : Chain :=
  ⟨⟨48272160616210, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48272160616210 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 5115362 (mod 8388608): B = 48274614284050 (mod 79164837199872), clock 43, endpoint 516675486935 + 847288609443 z. -/
def route276 : Chain :=
  ⟨⟨48274614284050, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48274614284050 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 5115391 (mod 8388608): B = 48274887962386 (mod 79164837199872), clock 43, endpoint 172226138690 + 282429536481 z. -/
def route277 : Chain :=
  ⟨⟨48274887962386, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48274887962386 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 5115470 (mod 8388608): B = 48275633499922 (mod 79164837199872), clock 43, endpoint 57409599494 + 94143178827 z. -/
def route278 : Chain :=
  ⟨⟨48275633499922, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48275633499922 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 5115635 (mod 8388608): B = 48277190635282 (mod 79164837199872), clock 43, endpoint 19137150416 + 31381059609 z. -/
def route279 : Chain :=
  ⟨⟨48277190635282, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48277190635282 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 5116027 (mod 8388608): B = 48280890011410 (mod 79164837199872), clock 43, endpoint 57415850561 + 94143178827 z. -/
def route280 : Chain :=
  ⟨⟨48280890011410, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48280890011410 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 5116267 (mod 8388608): B = 48283154935570 (mod 79164837199872), clock 43, endpoint 516766896164 + 847288609443 z. -/
def route281 : Chain :=
  ⟨⟨48283154935570, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48283154935570 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 5116641 (mod 8388608): B = 48286684442386 (mod 79164837199872), clock 43, endpoint 19140913775 + 31381059609 z. -/
def route282 : Chain :=
  ⟨⟨48286684442386, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48286684442386 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 5116654 (mod 8388608): B = 48286807125778 (mod 79164837199872), clock 43, endpoint 57422887220 + 94143178827 z. -/
def route283 : Chain :=
  ⟨⟨48286807125778, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48286807125778 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 5117696 (mod 8388608): B = 48296640671506 (mod 79164837199872), clock 43, endpoint 57434581316 + 94143178827 z. -/
def route284 : Chain :=
  ⟨⟨48296640671506, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48296640671506 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 5117825 (mod 8388608): B = 48297858068242 (mod 79164837199872), clock 43, endpoint 19145343017 + 31381059609 z. -/
def route285 : Chain :=
  ⟨⟨48297858068242, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48297858068242 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 5117870 (mod 8388608): B = 48298282741522 (mod 79164837199872), clock 43, endpoint 516928806659 + 847288609443 z. -/
def route286 : Chain :=
  ⟨⟨48298282741522, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48298282741522 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 5118739 (mod 8388608): B = 48306483654418 (mod 79164837199872), clock 43, endpoint 517016579717 + 847288609443 z. -/
def route287 : Chain :=
  ⟨⟨48306483654418, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48306483654418 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 5118947 (mod 8388608): B = 48308446588690 (mod 79164837199872), clock 43, endpoint 517037588687 + 847288609443 z. -/
def route288 : Chain :=
  ⟨⟨48308446588690, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48308446588690 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 5119391 (mod 8388608): B = 48312636698386 (mod 79164837199872), clock 43, endpoint 19151201288 + 31381059609 z. -/
def route289 : Chain :=
  ⟨⟨48312636698386, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48312636698386 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 5119504 (mod 8388608): B = 48313703100178 (mod 79164837199872), clock 43, endpoint 517093848290 + 847288609443 z. -/
def route290 : Chain :=
  ⟨⟨48313703100178, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48313703100178 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 5119531 (mod 8388608): B = 48313957904146 (mod 79164837199872), clock 43, endpoint 19151725016 + 31381059609 z. -/
def route291 : Chain :=
  ⟨⟨48313957904146, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48313957904146 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 5119783 (mod 8388608): B = 48316336074514 (mod 79164837199872), clock 43, endpoint 517122028595 + 847288609443 z. -/
def route292 : Chain :=
  ⟨⟨48316336074514, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48316336074514 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 5120343 (mod 8388608): B = 48321620897554 (mod 79164837199872), clock 43, endpoint 57464287913 + 94143178827 z. -/
def route293 : Chain :=
  ⟨⟨48321620897554, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48321620897554 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 5120446 (mod 8388608): B = 48322592927506 (mod 79164837199872), clock 43, endpoint 57465443855 + 94143178827 z. -/
def route294 : Chain :=
  ⟨⟨48322592927506, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48322592927506 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 5121735 (mod 8388608): B = 48334757457682 (mod 79164837199872), clock 43, endpoint 57479909969 + 94143178827 z. -/
def route295 : Chain :=
  ⟨⟨48334757457682, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48334757457682 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 5122744 (mod 8388608): B = 48344279576338 (mod 79164837199872), clock 43, endpoint 57491233715 + 94143178827 z. -/
def route296 : Chain :=
  ⟨⟨48344279576338, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48344279576338 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 5122768 (mod 8388608): B = 48344506068754 (mod 79164837199872), clock 43, endpoint 19163834354 + 31381059609 z. -/
def route297 : Chain :=
  ⟨⟨48344506068754, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48344506068754 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 5122921 (mod 8388608): B = 48345949957906 (mod 79164837199872), clock 43, endpoint 517438981271 + 847288609443 z. -/
def route298 : Chain :=
  ⟨⟨48345949957906, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48345949957906 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 5123316 (mod 8388608): B = 48349677645586 (mod 79164837199872), clock 43, endpoint 172492959368 + 282429536481 z. -/
def route299 : Chain :=
  ⟨⟨48349677645586, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48349677645586 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 5123554 (mod 8388608): B = 48351923695378 (mod 79164837199872), clock 43, endpoint 517502917217 + 847288609443 z. -/
def route300 : Chain :=
  ⟨⟨48351923695378, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48351923695378 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 5124312 (mod 8388608): B = 48359077080850 (mod 79164837199872), clock 43, endpoint 57508830974 + 94143178827 z. -/
def route301 : Chain :=
  ⟨⟨48359077080850, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48359077080850 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 5124430 (mod 8388608): B = 48360190668562 (mod 79164837199872), clock 43, endpoint 1552774191932 + 2541865828329 z. -/
def route302 : Chain :=
  ⟨⟨48360190668562, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48360190668562 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 5124591 (mod 8388608): B = 48361710055186 (mod 79164837199872), clock 43, endpoint 19170654041 + 31381059609 z. -/
def route303 : Chain :=
  ⟨⟨48361710055186, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48361710055186 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 5124735 (mod 8388608): B = 48363069009682 (mod 79164837199872), clock 43, endpoint 57513578195 + 94143178827 z. -/
def route304 : Chain :=
  ⟨⟨48363069009682, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48363069009682 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 5124815 (mod 8388608): B = 48363823984402 (mod 79164837199872), clock 43, endpoint 172543428038 + 282429536481 z. -/
def route305 : Chain :=
  ⟨⟨48363823984402, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48363823984402 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 5125289 (mod 8388608): B = 48368297209618 (mod 79164837199872), clock 43, endpoint 57519795593 + 94143178827 z. -/
def route306 : Chain :=
  ⟨⟨48368297209618, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48368297209618 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 5125334 (mod 8388608): B = 48368721882898 (mod 79164837199872), clock 43, endpoint 517682705534 + 847288609443 z. -/
def route307 : Chain :=
  ⟨⟨48368721882898, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48368721882898 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 5125336 (mod 8388608): B = 48368740757266 (mod 79164837199872), clock 43, endpoint 172560969182 + 282429536481 z. -/
def route308 : Chain :=
  ⟨⟨48368740757266, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48368740757266 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 5125440 (mod 8388608): B = 48369722224402 (mod 79164837199872), clock 43, endpoint 172564470677 + 282429536481 z. -/
def route309 : Chain :=
  ⟨⟨48369722224402, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48369722224402 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 5125564 (mod 8388608): B = 48370892435218 (mod 79164837199872), clock 43, endpoint 57522881846 + 94143178827 z. -/
def route310 : Chain :=
  ⟨⟨48370892435218, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48370892435218 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 5125601 (mod 8388608): B = 48371241611026 (mod 79164837199872), clock 43, endpoint 57523297088 + 94143178827 z. -/
def route311 : Chain :=
  ⟨⟨48371241611026, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48371241611026 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 5126562 (mod 8388608): B = 48380310744850 (mod 79164837199872), clock 43, endpoint 19178027381 + 31381059609 z. -/
def route312 : Chain :=
  ⟨⟨48380310744850, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48380310744850 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 5126667 (mod 8388608): B = 48381301649170 (mod 79164837199872), clock 43, endpoint 19178420177 + 31381059609 z. -/
def route313 : Chain :=
  ⟨⟨48381301649170, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48381301649170 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 5126678 (mod 8388608): B = 48381405458194 (mod 79164837199872), clock 43, endpoint 57535383980 + 94143178827 z. -/
def route314 : Chain :=
  ⟨⟨48381405458194, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48381405458194 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 5126817 (mod 8388608): B = 48382717226770 (mod 79164837199872), clock 43, endpoint 57536943941 + 94143178827 z. -/
def route315 : Chain :=
  ⟨⟨48382717226770, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48382717226770 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 5126948 (mod 8388608): B = 48383953497874 (mod 79164837199872), clock 43, endpoint 172615242359 + 282429536481 z. -/
def route316 : Chain :=
  ⟨⟨48383953497874, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48383953497874 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 5127000 (mod 8388608): B = 48384444231442 (mod 79164837199872), clock 43, endpoint 517850979320 + 847288609443 z. -/
def route317 : Chain :=
  ⟨⟨48384444231442, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48384444231442 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 5127227 (mod 8388608): B = 48386586472210 (mod 79164837199872), clock 43, endpoint 19180515089 + 31381059609 z. -/
def route318 : Chain :=
  ⟨⟨48386586472210, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48386586472210 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 5127284 (mod 8388608): B = 48387124391698 (mod 79164837199872), clock 43, endpoint 1553638993940 + 2541865828329 z. -/
def route319 : Chain :=
  ⟨⟨48387124391698, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48387124391698 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 5127339 (mod 8388608): B = 48387643436818 (mod 79164837199872), clock 43, endpoint 57542802212 + 94143178827 z. -/
def route320 : Chain :=
  ⟨⟨48387643436818, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48387643436818 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 5127705 (mod 8388608): B = 48391097446162 (mod 79164837199872), clock 43, endpoint 172640729207 + 282429536481 z. -/
def route321 : Chain :=
  ⟨⟨48391097446162, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48391097446162 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 5127824 (mod 8388608): B = 48392220471058 (mod 79164837199872), clock 43, endpoint 517934207171 + 847288609443 z. -/
def route322 : Chain :=
  ⟨⟨48392220471058, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48392220471058 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 5127975 (mod 8388608): B = 48393645485842 (mod 79164837199872), clock 43, endpoint 517949458877 + 847288609443 z. -/
def route323 : Chain :=
  ⟨⟨48393645485842, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48393645485842 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 5128095 (mod 8388608): B = 48394777947922 (mod 79164837199872), clock 43, endpoint 6394587401 + 10460353203 z. -/
def route324 : Chain :=
  ⟨⟨48394777947922, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48394777947922 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 5128105 (mod 8388608): B = 48394872319762 (mod 79164837199872), clock 43, endpoint 19183799612 + 31381059609 z. -/
def route325 : Chain :=
  ⟨⟨48394872319762, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48394872319762 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 5128157 (mod 8388608): B = 48395363053330 (mod 79164837199872), clock 43, endpoint 172655947244 + 282429536481 z. -/
def route326 : Chain :=
  ⟨⟨48395363053330, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48395363053330 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 5128467 (mod 8388608): B = 48398288580370 (mod 79164837199872), clock 43, endpoint 517999153175 + 847288609443 z. -/
def route327 : Chain :=
  ⟨⟨48398288580370, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48398288580370 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 5128980 (mod 8388608): B = 48403129855762 (mod 79164837199872), clock 43, endpoint 518050968572 + 847288609443 z. -/
def route328 : Chain :=
  ⟨⟨48403129855762, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48403129855762 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 5129010 (mod 8388608): B = 48403412971282 (mod 79164837199872), clock 43, endpoint 57561555413 + 94143178827 z. -/
def route329 : Chain :=
  ⟨⟨48403412971282, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48403412971282 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 5129774 (mod 8388608): B = 48410622979858 (mod 79164837199872), clock 43, endpoint 518131166285 + 847288609443 z. -/
def route330 : Chain :=
  ⟨⟨48410622979858, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48410622979858 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 5129880 (mod 8388608): B = 48411623321362 (mod 79164837199872), clock 43, endpoint 57571319198 + 94143178827 z. -/
def route331 : Chain :=
  ⟨⟨48411623321362, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48411623321362 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 5130036 (mod 8388608): B = 48413095522066 (mod 79164837199872), clock 43, endpoint 518157629507 + 847288609443 z. -/
def route332 : Chain :=
  ⟨⟨48413095522066, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48413095522066 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 5130071 (mod 8388608): B = 48413425823506 (mod 79164837199872), clock 43, endpoint 518161164671 + 847288609443 z. -/
def route333 : Chain :=
  ⟨⟨48413425823506, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48413425823506 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 5130087 (mod 8388608): B = 48413576818450 (mod 79164837199872), clock 43, endpoint 2132357123 + 3486784401 z. -/
def route334 : Chain :=
  ⟨⟨48413576818450, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48413576818450 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 5130194 (mod 8388608): B = 48414586597138 (mod 79164837199872), clock 43, endpoint 57574843139 + 94143178827 z. -/
def route335 : Chain :=
  ⟨⟨48414586597138, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48414586597138 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 5131101 (mod 8388608): B = 48423146123026 (mod 79164837199872), clock 43, endpoint 57585022166 + 94143178827 z. -/
def route336 : Chain :=
  ⟨⟨48423146123026, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48423146123026 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 5131609 (mod 8388608): B = 48427940212498 (mod 79164837199872), clock 43, endpoint 6398969258 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨48427940212498, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48427940212498 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 5131726 (mod 8388608): B = 48429044363026 (mod 79164837199872), clock 43, endpoint 57592036379 + 94143178827 z. -/
def route338 : Chain :=
  ⟨⟨48429044363026, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48429044363026 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 5131776 (mod 8388608): B = 48429516222226 (mod 79164837199872), clock 43, endpoint 172777792547 + 282429536481 z. -/
def route339 : Chain :=
  ⟨⟨48429516222226, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48429516222226 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 5132202 (mod 8388608): B = 48433536462610 (mod 79164837199872), clock 43, endpoint 19199126135 + 31381059609 z. -/
def route340 : Chain :=
  ⟨⟨48433536462610, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48433536462610 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 5132577 (mod 8388608): B = 48437075406610 (mod 79164837199872), clock 43, endpoint 172804760795 + 282429536481 z. -/
def route341 : Chain :=
  ⟨⟨48437075406610, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48437075406610 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 5132632 (mod 8388608): B = 48437594451730 (mod 79164837199872), clock 43, endpoint 57602204183 + 94143178827 z. -/
def route342 : Chain :=
  ⟨⟨48437594451730, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48437594451730 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 5132747 (mod 8388608): B = 48438679727890 (mod 79164837199872), clock 43, endpoint 57603494798 + 94143178827 z. -/
def route343 : Chain :=
  ⟨⟨48438679727890, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48438679727890 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 5133110 (mod 8388608): B = 48442105425682 (mod 79164837199872), clock 43, endpoint 172822705958 + 282429536481 z. -/
def route344 : Chain :=
  ⟨⟨48442105425682, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48442105425682 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 5133362 (mod 8388608): B = 48444483596050 (mod 79164837199872), clock 43, endpoint 57610396784 + 94143178827 z. -/
def route345 : Chain :=
  ⟨⟨48444483596050, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48444483596050 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 5133423 (mod 8388608): B = 48445059264274 (mod 79164837199872), clock 43, endpoint 6401231264 + 10460353203 z. -/
def route346 : Chain :=
  ⟨⟨48445059264274, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48445059264274 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 5133528 (mod 8388608): B = 48446050168594 (mod 79164837199872), clock 43, endpoint 172836779276 + 282429536481 z. -/
def route347 : Chain :=
  ⟨⟨48446050168594, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48446050168594 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 5133587 (mod 8388608): B = 48446606962450 (mod 79164837199872), clock 43, endpoint 172838765702 + 282429536481 z. -/
def route348 : Chain :=
  ⟨⟨48446606962450, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48446606962450 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 5133746 (mod 8388608): B = 48448107474706 (mod 79164837199872), clock 43, endpoint 57614706317 + 94143178827 z. -/
def route349 : Chain :=
  ⟨⟨48448107474706, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48448107474706 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 5134761 (mod 8388608): B = 48457686216466 (mod 79164837199872), clock 43, endpoint 57626097401 + 94143178827 z. -/
def route350 : Chain :=
  ⟨⟨48457686216466, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48457686216466 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 5135209 (mod 8388608): B = 48461914074898 (mod 79164837199872), clock 43, endpoint 19210375064 + 31381059609 z. -/
def route351 : Chain :=
  ⟨⟨48461914074898, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48461914074898 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 5135293 (mod 8388608): B = 48462706798354 (mod 79164837199872), clock 43, endpoint 172896203693 + 282429536481 z. -/
def route352 : Chain :=
  ⟨⟨48462706798354, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48462706798354 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 5135417 (mod 8388608): B = 48463877009170 (mod 79164837199872), clock 43, endpoint 57633459518 + 94143178827 z. -/
def route353 : Chain :=
  ⟨⟨48463877009170, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48463877009170 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 5135694 (mod 8388608): B = 48466491109138 (mod 79164837199872), clock 43, endpoint 57636568217 + 94143178827 z. -/
def route354 : Chain :=
  ⟨⟨48466491109138, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48466491109138 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 5136132 (mod 8388608): B = 48470624595730 (mod 79164837199872), clock 43, endpoint 518773353995 + 847288609443 z. -/
def route355 : Chain :=
  ⟨⟨48470624595730, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48470624595730 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 5136626 (mod 8388608): B = 48475286564626 (mod 79164837199872), clock 43, endpoint 172941083435 + 282429536481 z. -/
def route356 : Chain :=
  ⟨⟨48475286564626, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48475286564626 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 5136669 (mod 8388608): B = 48475692363538 (mod 79164837199872), clock 43, endpoint 57647510390 + 94143178827 z. -/
def route357 : Chain :=
  ⟨⟨48475692363538, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48475692363538 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 5137015 (mod 8388608): B = 48478957629202 (mod 79164837199872), clock 43, endpoint 518862541124 + 847288609443 z. -/
def route358 : Chain :=
  ⟨⟨48478957629202, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48478957629202 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 5137486 (mod 8388608): B = 48483402542866 (mod 79164837199872), clock 43, endpoint 172970038109 + 282429536481 z. -/
def route359 : Chain :=
  ⟨⟨48483402542866, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48483402542866 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 5137520 (mod 8388608): B = 48483723407122 (mod 79164837199872), clock 43, endpoint 172971182828 + 282429536481 z. -/
def route360 : Chain :=
  ⟨⟨48483723407122, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48483723407122 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 5137578 (mod 8388608): B = 48484270763794 (mod 79164837199872), clock 43, endpoint 57657711863 + 94143178827 z. -/
def route361 : Chain :=
  ⟨⟨48484270763794, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48484270763794 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 5137606 (mod 8388608): B = 48484535004946 (mod 79164837199872), clock 43, endpoint 518922234884 + 847288609443 z. -/
def route362 : Chain :=
  ⟨⟨48484535004946, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48484535004946 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 5137783 (mod 8388608): B = 48486205386514 (mod 79164837199872), clock 43, endpoint 57660012524 + 94143178827 z. -/
def route363 : Chain :=
  ⟨⟨48486205386514, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48486205386514 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 5137852 (mod 8388608): B = 48486856552210 (mod 79164837199872), clock 43, endpoint 57660786893 + 94143178827 z. -/
def route364 : Chain :=
  ⟨⟨48486856552210, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48486856552210 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 5137998 (mod 8388608): B = 48488234381074 (mod 79164837199872), clock 43, endpoint 57662425415 + 94143178827 z. -/
def route365 : Chain :=
  ⟨⟨48488234381074, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48488234381074 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 5138262 (mod 8388608): B = 48490725797650 (mod 79164837199872), clock 43, endpoint 172996164650 + 282429536481 z. -/
def route366 : Chain :=
  ⟨⟨48490725797650, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48490725797650 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 5138564 (mod 8388608): B = 48493575827218 (mod 79164837199872), clock 43, endpoint 173006332454 + 282429536481 z. -/
def route367 : Chain :=
  ⟨⟨48493575827218, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48493575827218 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 5138823 (mod 8388608): B = 48496020057874 (mod 79164837199872), clock 43, endpoint 173015052524 + 282429536481 z. -/
def route368 : Chain :=
  ⟨⟨48496020057874, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48496020057874 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 5138958 (mod 8388608): B = 48497294077714 (mod 79164837199872), clock 43, endpoint 173019597734 + 282429536481 z. -/
def route369 : Chain :=
  ⟨⟨48497294077714, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48497294077714 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 5139052 (mod 8388608): B = 48498181173010 (mod 79164837199872), clock 43, endpoint 173022762548 + 282429536481 z. -/
def route370 : Chain :=
  ⟨⟨48498181173010, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48498181173010 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 5139713 (mod 8388608): B = 48504419151634 (mod 79164837199872), clock 43, endpoint 173045017244 + 282429536481 z. -/
def route371 : Chain :=
  ⟨⟨48504419151634, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48504419151634 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 5140166 (mod 8388608): B = 48508694195986 (mod 79164837199872), clock 43, endpoint 173060268950 + 282429536481 z. -/
def route372 : Chain :=
  ⟨⟨48508694195986, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48508694195986 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 5140376 (mod 8388608): B = 48510676004626 (mod 79164837199872), clock 43, endpoint 173067339278 + 282429536481 z. -/
def route373 : Chain :=
  ⟨⟨48510676004626, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48510676004626 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 5140467 (mod 8388608): B = 48511534788370 (mod 79164837199872), clock 43, endpoint 173070403085 + 282429536481 z. -/
def route374 : Chain :=
  ⟨⟨48511534788370, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48511534788370 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 5140723 (mod 8388608): B = 48513950707474 (mod 79164837199872), clock 43, endpoint 173079022151 + 282429536481 z. -/
def route375 : Chain :=
  ⟨⟨48513950707474, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48513950707474 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 5140764 (mod 8388608): B = 48514337632018 (mod 79164837199872), clock 43, endpoint 1557723622922 + 2541865828329 z. -/
def route376 : Chain :=
  ⟨⟨48514337632018, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48514337632018 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 5140803 (mod 8388608): B = 48514705682194 (mod 79164837199872), clock 43, endpoint 173081715608 + 282429536481 z. -/
def route377 : Chain :=
  ⟨⟨48514705682194, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48514705682194 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 5140855 (mod 8388608): B = 48515196415762 (mod 79164837199872), clock 43, endpoint 519250399067 + 847288609443 z. -/
def route378 : Chain :=
  ⟨⟨48515196415762, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48515196415762 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 5141644 (mod 8388608): B = 48522642353938 (mod 79164837199872), clock 43, endpoint 519330091754 + 847288609443 z. -/
def route379 : Chain :=
  ⟨⟨48522642353938, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48522642353938 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 5141907 (mod 8388608): B = 48525124333330 (mod 79164837199872), clock 43, endpoint 173118885329 + 282429536481 z. -/
def route380 : Chain :=
  ⟨⟨48525124333330, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48525124333330 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 5142271 (mod 8388608): B = 48528559468306 (mod 79164837199872), clock 43, endpoint 519393421685 + 847288609443 z. -/
def route381 : Chain :=
  ⟨⟨48528559468306, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48528559468306 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 5142973 (mod 8388608): B = 48535184371474 (mod 79164837199872), clock 43, endpoint 57718258553 + 94143178827 z. -/
def route382 : Chain :=
  ⟨⟨48535184371474, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48535184371474 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 5143275 (mod 8388608): B = 48538034401042 (mod 79164837199872), clock 43, endpoint 173164943459 + 282429536481 z. -/
def route383 : Chain :=
  ⟨⟨48538034401042, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48538034401042 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 5143377 (mod 8388608): B = 48538996993810 (mod 79164837199872), clock 43, endpoint 19240930847 + 31381059609 z. -/
def route384 : Chain :=
  ⟨⟨48538996993810, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48538996993810 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 5143421 (mod 8388608): B = 48539412229906 (mod 79164837199872), clock 43, endpoint 19241095448 + 31381059609 z. -/
def route385 : Chain :=
  ⟨⟨48539412229906, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48539412229906 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 5143542 (mod 8388608): B = 48540554129170 (mod 79164837199872), clock 43, endpoint 173173932875 + 282429536481 z. -/
def route386 : Chain :=
  ⟨⟨48540554129170, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48540554129170 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 5143623 (mod 8388608): B = 48541318541074 (mod 79164837199872), clock 43, endpoint 173176660001 + 282429536481 z. -/
def route387 : Chain :=
  ⟨⟨48541318541074, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48541318541074 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 5143689 (mod 8388608): B = 48541941395218 (mod 79164837199872), clock 43, endpoint 19242098012 + 31381059609 z. -/
def route388 : Chain :=
  ⟨⟨48541941395218, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48541941395218 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 5144134 (mod 8388608): B = 48546140942098 (mod 79164837199872), clock 43, endpoint 173193864464 + 282429536481 z. -/
def route389 : Chain :=
  ⟨⟨48546140942098, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48546140942098 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 5144452 (mod 8388608): B = 48549141966610 (mod 79164837199872), clock 43, endpoint 519613712876 + 847288609443 z. -/
def route390 : Chain :=
  ⟨⟨48549141966610, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48549141966610 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 5144989 (mod 8388608): B = 48554209734418 (mod 79164837199872), clock 43, endpoint 57740883599 + 94143178827 z. -/
def route391 : Chain :=
  ⟨⟨48554209734418, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48554209734418 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 5145058 (mod 8388608): B = 48554860900114 (mod 79164837199872), clock 43, endpoint 57741657968 + 94143178827 z. -/
def route392 : Chain :=
  ⟨⟨48554860900114, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48554860900114 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 5145441 (mod 8388608): B = 48558475341586 (mod 79164837199872), clock 43, endpoint 57745956278 + 94143178827 z. -/
def route393 : Chain :=
  ⟨⟨48558475341586, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48558475341586 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 5145650 (mod 8388608): B = 48560447713042 (mod 79164837199872), clock 43, endpoint 57748301831 + 94143178827 z. -/
def route394 : Chain :=
  ⟨⟨48560447713042, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48560447713042 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 5145736 (mod 8388608): B = 48561259310866 (mod 79164837199872), clock 43, endpoint 173247800960 + 282429536481 z. -/
def route395 : Chain :=
  ⟨⟨48561259310866, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48561259310866 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 5145787 (mod 8388608): B = 48561740607250 (mod 79164837199872), clock 43, endpoint 519748554116 + 847288609443 z. -/
def route396 : Chain :=
  ⟨⟨48561740607250, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48561740607250 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 5146397 (mod 8388608): B = 48567497289490 (mod 79164837199872), clock 43, endpoint 173270055656 + 282429536481 z. -/
def route397 : Chain :=
  ⟨⟨48567497289490, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48567497289490 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 5147260 (mod 8388608): B = 48575641579282 (mod 79164837199872), clock 43, endpoint 519897333998 + 847288609443 z. -/
def route398 : Chain :=
  ⟨⟨48575641579282, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48575641579282 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 5147375 (mod 8388608): B = 48576726855442 (mod 79164837199872), clock 43, endpoint 173302983182 + 282429536481 z. -/
def route399 : Chain :=
  ⟨⟨48576726855442, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48576726855442 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 5147391 (mod 8388608): B = 48576877850386 (mod 79164837199872), clock 43, endpoint 57767840624 + 94143178827 z. -/
def route400 : Chain :=
  ⟨⟨48576877850386, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48576877850386 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 5148075 (mod 8388608): B = 48583332884242 (mod 79164837199872), clock 43, endpoint 19258505660 + 31381059609 z. -/
def route401 : Chain :=
  ⟨⟨48583332884242, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48583332884242 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 5148110 (mod 8388608): B = 48583663185682 (mod 79164837199872), clock 43, endpoint 19258636592 + 31381059609 z. -/
def route402 : Chain :=
  ⟨⟨48583663185682, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48583663185682 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 5148257 (mod 8388608): B = 48585050451730 (mod 79164837199872), clock 43, endpoint 173332678553 + 282429536481 z. -/
def route403 : Chain :=
  ⟨⟨48585050451730, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48585050451730 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 5148748 (mod 8388608): B = 48589684109074 (mod 79164837199872), clock 43, endpoint 57783069884 + 94143178827 z. -/
def route404 : Chain :=
  ⟨⟨48589684109074, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48589684109074 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 5148784 (mod 8388608): B = 48590023847698 (mod 79164837199872), clock 43, endpoint 520051265120 + 847288609443 z. -/
def route405 : Chain :=
  ⟨⟨48590023847698, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48590023847698 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 5149273 (mod 8388608): B = 48594638630674 (mod 79164837199872), clock 43, endpoint 6420995759 + 10460353203 z. -/
def route406 : Chain :=
  ⟨⟨48594638630674, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48594638630674 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 5149479 (mod 8388608): B = 48596582690578 (mod 79164837199872), clock 43, endpoint 57791273708 + 94143178827 z. -/
def route407 : Chain :=
  ⟨⟨48596582690578, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48596582690578 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 5150061 (mod 8388608): B = 48602075131666 (mod 79164837199872), clock 43, endpoint 19265935115 + 31381059609 z. -/
def route408 : Chain :=
  ⟨⟨48602075131666, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48602075131666 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 5150249 (mod 8388608): B = 48603849322258 (mod 79164837199872), clock 43, endpoint 57799915220 + 94143178827 z. -/
def route409 : Chain :=
  ⟨⟨48603849322258, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48603849322258 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 5150422 (mod 8388608): B = 48605481955090 (mod 79164837199872), clock 43, endpoint 1560650132324 + 2541865828329 z. -/
def route410 : Chain :=
  ⟨⟨48605481955090, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48605481955090 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 5150446 (mod 8388608): B = 48605708447506 (mod 79164837199872), clock 43, endpoint 173406378296 + 282429536481 z. -/
def route411 : Chain :=
  ⟨⟨48605708447506, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48605708447506 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 5150679 (mod 8388608): B = 48607907311378 (mod 79164837199872), clock 43, endpoint 173414222993 + 282429536481 z. -/
def route412 : Chain :=
  ⟨⟨48607907311378, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48607907311378 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 5151164 (mod 8388608): B = 48612484345618 (mod 79164837199872), clock 43, endpoint 520291656242 + 847288609443 z. -/
def route413 : Chain :=
  ⟨⟨48612484345618, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48612484345618 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 5151201 (mod 8388608): B = 48612833521426 (mod 79164837199872), clock 43, endpoint 173431797806 + 282429536481 z. -/
def route414 : Chain :=
  ⟨⟨48612833521426, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48612833521426 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 5151627 (mod 8388608): B = 48616853761810 (mod 79164837199872), clock 43, endpoint 19271793386 + 31381059609 z. -/
def route415 : Chain :=
  ⟨⟨48616853761810, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48616853761810 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 5151677 (mod 8388608): B = 48617325621010 (mod 79164837199872), clock 43, endpoint 173447823881 + 282429536481 z. -/
def route416 : Chain :=
  ⟨⟨48617325621010, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48617325621010 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 5151792 (mod 8388608): B = 48618410897170 (mod 79164837199872), clock 43, endpoint 173451695726 + 282429536481 z. -/
def route417 : Chain :=
  ⟨⟨48618410897170, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48618410897170 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 5152253 (mod 8388608): B = 48622761438994 (mod 79164837199872), clock 43, endpoint 6424711733 + 10460353203 z. -/
def route418 : Chain :=
  ⟨⟨48622761438994, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48622761438994 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 5152786 (mod 8388608): B = 48627791458066 (mod 79164837199872), clock 43, endpoint 57828387314 + 94143178827 z. -/
def route419 : Chain :=
  ⟨⟨48627791458066, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48627791458066 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 5152845 (mod 8388608): B = 48628348251922 (mod 79164837199872), clock 43, endpoint 6425449940 + 10460353203 z. -/
def route420 : Chain :=
  ⟨⟨48628348251922, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48628348251922 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 5153513 (mod 8388608): B = 48634652290834 (mod 79164837199872), clock 43, endpoint 6426282917 + 10460353203 z. -/
def route421 : Chain :=
  ⟨⟨48634652290834, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48634652290834 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 5153693 (mod 8388608): B = 48636350983954 (mod 79164837199872), clock 43, endpoint 57838566341 + 94143178827 z. -/
def route422 : Chain :=
  ⟨⟨48636350983954, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48636350983954 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 5154283 (mod 8388608): B = 48641918922514 (mod 79164837199872), clock 43, endpoint 57845187758 + 94143178827 z. -/
def route423 : Chain :=
  ⟨⟨48641918922514, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48641918922514 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 5154415 (mod 8388608): B = 48643164630802 (mod 79164837199872), clock 43, endpoint 19282223054 + 31381059609 z. -/
def route424 : Chain :=
  ⟨⟨48643164630802, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48643164630802 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 5154942 (mod 8388608): B = 48648138026770 (mod 79164837199872), clock 43, endpoint 520673251898 + 847288609443 z. -/
def route425 : Chain :=
  ⟨⟨48648138026770, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48648138026770 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 5154992 (mod 8388608): B = 48648609885970 (mod 79164837199872), clock 43, endpoint 520678302131 + 847288609443 z. -/
def route426 : Chain :=
  ⟨⟨48648609885970, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48648609885970 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 5155401 (mod 8388608): B = 48652469694226 (mod 79164837199872), clock 43, endpoint 173573204348 + 282429536481 z. -/
def route427 : Chain :=
  ⟨⟨48652469694226, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48652469694226 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 5155490 (mod 8388608): B = 48653309603602 (mod 79164837199872), clock 43, endpoint 6428748179 + 10460353203 z. -/
def route428 : Chain :=
  ⟨⟨48653309603602, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48653309603602 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 5155838 (mod 8388608): B = 48656593743634 (mod 79164837199872), clock 43, endpoint 19287546374 + 31381059609 z. -/
def route429 : Chain :=
  ⟨⟨48656593743634, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48656593743634 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 5155851 (mod 8388608): B = 48656716427026 (mod 79164837199872), clock 43, endpoint 57862785017 + 94143178827 z. -/
def route430 : Chain :=
  ⟨⟨48656716427026, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48656716427026 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 5155997 (mod 8388608): B = 48658094255890 (mod 79164837199872), clock 43, endpoint 57864423539 + 94143178827 z. -/
def route431 : Chain :=
  ⟨⟨48658094255890, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48658094255890 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 5156249 (mod 8388608): B = 48660472426258 (mod 79164837199872), clock 43, endpoint 173601755003 + 282429536481 z. -/
def route432 : Chain :=
  ⟨⟨48660472426258, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48660472426258 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 5156284 (mod 8388608): B = 48660802727698 (mod 79164837199872), clock 43, endpoint 173602933391 + 282429536481 z. -/
def route433 : Chain :=
  ⟨⟨48660802727698, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48660802727698 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 5156331 (mod 8388608): B = 48661246275346 (mod 79164837199872), clock 43, endpoint 19289390645 + 31381059609 z. -/
def route434 : Chain :=
  ⟨⟨48661246275346, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48661246275346 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 5156667 (mod 8388608): B = 48664417169170 (mod 79164837199872), clock 43, endpoint 520847484959 + 847288609443 z. -/
def route435 : Chain :=
  ⟨⟨48664417169170, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48664417169170 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 5156752 (mod 8388608): B = 48665219329810 (mod 79164837199872), clock 43, endpoint 4687704633206 + 7625597484987 z. -/
def route436 : Chain :=
  ⟨⟨48665219329810, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48665219329810 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 5157035 (mod 8388608): B = 48667890052882 (mod 79164837199872), clock 43, endpoint 57876072743 + 94143178827 z. -/
def route437 : Chain :=
  ⟨⟨48667890052882, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48667890052882 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 5157099 (mod 8388608): B = 48668494032658 (mod 79164837199872), clock 43, endpoint 173630372993 + 282429536481 z. -/
def route438 : Chain :=
  ⟨⟨48668494032658, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48668494032658 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 5157744 (mod 8388608): B = 48674581016338 (mod 79164837199872), clock 43, endpoint 1562868800975 + 2541865828329 z. -/
def route439 : Chain :=
  ⟨⟨48674581016338, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48674581016338 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 5158217 (mod 8388608): B = 48679044804370 (mod 79164837199872), clock 43, endpoint 57889338023 + 94143178827 z. -/
def route440 : Chain :=
  ⟨⟨48679044804370, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48679044804370 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 5158632 (mod 8388608): B = 48682961235730 (mod 79164837199872), clock 43, endpoint 521045959142 + 847288609443 z. -/
def route441 : Chain :=
  ⟨⟨48682961235730, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48682961235730 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 5158684 (mod 8388608): B = 48683451969298 (mod 79164837199872), clock 43, endpoint 1563153634154 + 2541865828329 z. -/
def route442 : Chain :=
  ⟨⟨48683451969298, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48683451969298 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 5158728 (mod 8388608): B = 48683867205394 (mod 79164837199872), clock 43, endpoint 19298357615 + 31381059609 z. -/
def route443 : Chain :=
  ⟨⟨48683867205394, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48683867205394 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 5159081 (mod 8388608): B = 48687198531346 (mod 79164837199872), clock 43, endpoint 19299678158 + 31381059609 z. -/
def route444 : Chain :=
  ⟨⟨48687198531346, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48687198531346 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 5159230 (mod 8388608): B = 48688604671762 (mod 79164837199872), clock 43, endpoint 173702119979 + 282429536481 z. -/
def route445 : Chain :=
  ⟨⟨48688604671762, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48688604671762 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 5159234 (mod 8388608): B = 48688642420498 (mod 79164837199872), clock 43, endpoint 57900751553 + 94143178827 z. -/
def route446 : Chain :=
  ⟨⟨48688642420498, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48688642420498 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 5159296 (mod 8388608): B = 48689227525906 (mod 79164837199872), clock 43, endpoint 57901447361 + 94143178827 z. -/
def route447 : Chain :=
  ⟨⟨48689227525906, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48689227525906 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 5159868 (mod 8388608): B = 48694625595154 (mod 79164837199872), clock 43, endpoint 173723600306 + 282429536481 z. -/
def route448 : Chain :=
  ⟨⟨48694625595154, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48694625595154 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 5159949 (mod 8388608): B = 48695390007058 (mod 79164837199872), clock 43, endpoint 6434308424 + 10460353203 z. -/
def route449 : Chain :=
  ⟨⟨48695390007058, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48695390007058 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 5160375 (mod 8388608): B = 48699410247442 (mod 79164837199872), clock 43, endpoint 57913556699 + 94143178827 z. -/
def route450 : Chain :=
  ⟨⟨48699410247442, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48699410247442 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 5160704 (mod 8388608): B = 48702515080978 (mod 79164837199872), clock 43, endpoint 173751746942 + 282429536481 z. -/
def route451 : Chain :=
  ⟨⟨48702515080978, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48702515080978 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 5160915 (mod 8388608): B = 48704506326802 (mod 79164837199872), clock 43, endpoint 173758850939 + 282429536481 z. -/
def route452 : Chain :=
  ⟨⟨48704506326802, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48704506326802 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 5160932 (mod 8388608): B = 48704666758930 (mod 79164837199872), clock 43, endpoint 57919807766 + 94143178827 z. -/
def route453 : Chain :=
  ⟨⟨48704666758930, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48704666758930 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 5161296 (mod 8388608): B = 48708101893906 (mod 79164837199872), clock 43, endpoint 173771678531 + 282429536481 z. -/
def route454 : Chain :=
  ⟨⟨48708101893906, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48708101893906 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 5161373 (mod 8388608): B = 48708828557074 (mod 79164837199872), clock 43, endpoint 19308252332 + 31381059609 z. -/
def route455 : Chain :=
  ⟨⟨48708828557074, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48708828557074 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 5161402 (mod 8388608): B = 48709102235410 (mod 79164837199872), clock 43, endpoint 173775247364 + 282429536481 z. -/
def route456 : Chain :=
  ⟨⟨48709102235410, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48709102235410 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 5161788 (mod 8388608): B = 48712744988434 (mod 79164837199872), clock 43, endpoint 521364729890 + 847288609443 z. -/
def route457 : Chain :=
  ⟨⟨48712744988434, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48712744988434 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 5161818 (mod 8388608): B = 48713028103954 (mod 79164837199872), clock 43, endpoint 173789253344 + 282429536481 z. -/
def route458 : Chain :=
  ⟨⟨48713028103954, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48713028103954 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 5162007 (mod 8388608): B = 48714811731730 (mod 79164837199872), clock 43, endpoint 173795616638 + 282429536481 z. -/
def route459 : Chain :=
  ⟨⟨48714811731730, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48714811731730 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 5162781 (mod 8388608): B = 48722116112146 (mod 79164837199872), clock 43, endpoint 173821675844 + 282429536481 z. -/
def route460 : Chain :=
  ⟨⟨48722116112146, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48722116112146 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 5162788 (mod 8388608): B = 48722182172434 (mod 79164837199872), clock 43, endpoint 1564397203688 + 2541865828329 z. -/
def route461 : Chain :=
  ⟨⟨48722182172434, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48722182172434 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 5162845 (mod 8388608): B = 48722720091922 (mod 79164837199872), clock 43, endpoint 521471491832 + 847288609443 z. -/
def route462 : Chain :=
  ⟨⟨48722720091922, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48722720091922 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 5162967 (mod 8388608): B = 48723871428370 (mod 79164837199872), clock 43, endpoint 173827938134 + 282429536481 z. -/
def route463 : Chain :=
  ⟨⟨48723871428370, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48723871428370 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 5163022 (mod 8388608): B = 48724390473490 (mod 79164837199872), clock 43, endpoint 57943263296 + 94143178827 z. -/
def route464 : Chain :=
  ⟨⟨48724390473490, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48724390473490 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 5163197 (mod 8388608): B = 48726041980690 (mod 79164837199872), clock 43, endpoint 57945227276 + 94143178827 z. -/
def route465 : Chain :=
  ⟨⟨48726041980690, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48726041980690 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 5163297 (mod 8388608): B = 48726985699090 (mod 79164837199872), clock 43, endpoint 521517145943 + 847288609443 z. -/
def route466 : Chain :=
  ⟨⟨48726985699090, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48726985699090 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 5163459 (mod 8388608): B = 48728514522898 (mod 79164837199872), clock 43, endpoint 521533508699 + 847288609443 z. -/
def route467 : Chain :=
  ⟨⟨48728514522898, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48728514522898 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 5163843 (mod 8388608): B = 48732138401554 (mod 79164837199872), clock 43, endpoint 521572294493 + 847288609443 z. -/
def route468 : Chain :=
  ⟨⟨48732138401554, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48732138401554 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 5163892 (mod 8388608): B = 48732600823570 (mod 79164837199872), clock 43, endpoint 521577243722 + 847288609443 z. -/
def route469 : Chain :=
  ⟨⟨48732600823570, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48732600823570 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 5164376 (mod 8388608): B = 48737168420626 (mod 79164837199872), clock 43, endpoint 521626129985 + 847288609443 z. -/
def route470 : Chain :=
  ⟨⟨48737168420626, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48737168420626 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 5164603 (mod 8388608): B = 48739310661394 (mod 79164837199872), clock 43, endpoint 173883019349 + 282429536481 z. -/
def route471 : Chain :=
  ⟨⟨48739310661394, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48739310661394 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 5164829 (mod 8388608): B = 48741443464978 (mod 79164837199872), clock 43, endpoint 521671885103 + 847288609443 z. -/
def route472 : Chain :=
  ⟨⟨48741443464978, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48741443464978 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 5164884 (mod 8388608): B = 48741962510098 (mod 79164837199872), clock 43, endpoint 1565032321073 + 2541865828329 z. -/
def route473 : Chain :=
  ⟨⟨48741962510098, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48741962510098 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 5165142 (mod 8388608): B = 48744397303570 (mod 79164837199872), clock 43, endpoint 521703499565 + 847288609443 z. -/
def route474 : Chain :=
  ⟨⟨48744397303570, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48744397303570 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 5165272 (mod 8388608): B = 48745624137490 (mod 79164837199872), clock 43, endpoint 19322838155 + 31381059609 z. -/
def route475 : Chain :=
  ⟨⟨48745624137490, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48745624137490 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 5165331 (mod 8388608): B = 48746180931346 (mod 79164837199872), clock 43, endpoint 521722589447 + 847288609443 z. -/
def route476 : Chain :=
  ⟨⟨48746180931346, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48746180931346 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 5165752 (mod 8388608): B = 48750153985810 (mod 79164837199872), clock 43, endpoint 173921704139 + 282429536481 z. -/
def route477 : Chain :=
  ⟨⟨48750153985810, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48750153985810 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 5165769 (mod 8388608): B = 48750314417938 (mod 79164837199872), clock 43, endpoint 521766829496 + 847288609443 z. -/
def route478 : Chain :=
  ⟨⟨48750314417938, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48750314417938 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 5165869 (mod 8388608): B = 48751258136338 (mod 79164837199872), clock 43, endpoint 6441690494 + 10460353203 z. -/
def route479 : Chain :=
  ⟨⟨48751258136338, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48751258136338 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 5166012 (mod 8388608): B = 48752607653650 (mod 79164837199872), clock 43, endpoint 521791373630 + 847288609443 z. -/
def route480 : Chain :=
  ⟨⟨48752607653650, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48752607653650 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 5166050 (mod 8388608): B = 48752966266642 (mod 79164837199872), clock 43, endpoint 57977245757 + 94143178827 z. -/
def route481 : Chain :=
  ⟨⟨48752966266642, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48752966266642 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 5166666 (mod 8388608): B = 48758779571986 (mod 79164837199872), clock 43, endpoint 19328052989 + 31381059609 z. -/
def route482 : Chain :=
  ⟨⟨48758779571986, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48758779571986 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 5166811 (mod 8388608): B = 48760147963666 (mod 79164837199872), clock 43, endpoint 173957358788 + 282429536481 z. -/
def route483 : Chain :=
  ⟨⟨48760147963666, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48760147963666 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 5166943 (mod 8388608): B = 48761393671954 (mod 79164837199872), clock 43, endpoint 19329089222 + 31381059609 z. -/
def route484 : Chain :=
  ⟨⟨48761393671954, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48761393671954 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 5167026 (mod 8388608): B = 48762176958226 (mod 79164837199872), clock 43, endpoint 57988199153 + 94143178827 z. -/
def route485 : Chain :=
  ⟨⟨48762176958226, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48762176958226 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 5167841 (mod 8388608): B = 48769868263186 (mod 79164837199872), clock 43, endpoint 173992037060 + 282429536481 z. -/
def route486 : Chain :=
  ⟨⟨48769868263186, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48769868263186 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 5167991 (mod 8388608): B = 48771283840786 (mod 79164837199872), clock 43, endpoint 173997087293 + 282429536481 z. -/
def route487 : Chain :=
  ⟨⟨48771283840786, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48771283840786 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 5168858 (mod 8388608): B = 48779465879314 (mod 79164837199872), clock 43, endpoint 6445417691 + 10460353203 z. -/
def route488 : Chain :=
  ⟨⟨48779465879314, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48779465879314 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 5169024 (mod 8388608): B = 48781032451858 (mod 79164837199872), clock 43, endpoint 174031866569 + 282429536481 z. -/
def route489 : Chain :=
  ⟨⟨48781032451858, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48781032451858 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 5169311 (mod 8388608): B = 48783740923666 (mod 79164837199872), clock 43, endpoint 19337947706 + 31381059609 z. -/
def route490 : Chain :=
  ⟨⟨48783740923666, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48783740923666 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 5169603 (mod 8388608): B = 48786496581394 (mod 79164837199872), clock 43, endpoint 1566462244232 + 2541865828329 z. -/
def route491 : Chain :=
  ⟨⟨48786496581394, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48786496581394 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 5169809 (mod 8388608): B = 48788440641298 (mod 79164837199872), clock 43, endpoint 58019432042 + 94143178827 z. -/
def route492 : Chain :=
  ⟨⟨48788440641298, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48788440641298 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 5169938 (mod 8388608): B = 48789658038034 (mod 79164837199872), clock 43, endpoint 19340293259 + 31381059609 z. -/
def route493 : Chain :=
  ⟨⟨48789658038034, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48789658038034 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 5170215 (mod 8388608): B = 48792272138002 (mod 79164837199872), clock 43, endpoint 19341329492 + 31381059609 z. -/
def route494 : Chain :=
  ⟨⟨48792272138002, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48792272138002 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 5170347 (mod 8388608): B = 48793517846290 (mod 79164837199872), clock 43, endpoint 174076409630 + 282429536481 z. -/
def route495 : Chain :=
  ⟨⟨48793517846290, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48793517846290 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 5170401 (mod 8388608): B = 48794027454226 (mod 79164837199872), clock 43, endpoint 58026075905 + 94143178827 z. -/
def route496 : Chain :=
  ⟨⟨48794027454226, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48794027454226 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 5171137 (mod 8388608): B = 48800973221650 (mod 79164837199872), clock 43, endpoint 522309022580 + 847288609443 z. -/
def route497 : Chain :=
  ⟨⟨48800973221650, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48800973221650 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 5171414 (mod 8388608): B = 48803587321618 (mod 79164837199872), clock 43, endpoint 174112333625 + 282429536481 z. -/
def route498 : Chain :=
  ⟨⟨48803587321618, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48803587321618 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 5172510 (mod 8388608): B = 48813930475282 (mod 79164837199872), clock 43, endpoint 522447701996 + 847288609443 z. -/
def route499 : Chain :=
  ⟨⟨48813930475282, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48813930475282 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 5172594 (mod 8388608): B = 48814723198738 (mod 79164837199872), clock 43, endpoint 58050687377 + 94143178827 z. -/
def route500 : Chain :=
  ⟨⟨48814723198738, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48814723198738 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 5172633 (mod 8388608): B = 48815091248914 (mod 79164837199872), clock 43, endpoint 174153375191 + 282429536481 z. -/
def route501 : Chain :=
  ⟨⟨48815091248914, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48815091248914 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 5172831 (mod 8388608): B = 48816959811346 (mod 79164837199872), clock 43, endpoint 19351115723 + 31381059609 z. -/
def route502 : Chain :=
  ⟨⟨48816959811346, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48816959811346 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 5173048 (mod 8388608): B = 48819007680274 (mod 79164837199872), clock 43, endpoint 58055782502 + 94143178827 z. -/
def route503 : Chain :=
  ⟨⟨48819007680274, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48819007680274 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 5173175 (mod 8388608): B = 48820206202642 (mod 79164837199872), clock 43, endpoint 19352402597 + 31381059609 z. -/
def route504 : Chain :=
  ⟨⟨48820206202642, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48820206202642 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 5173446 (mod 8388608): B = 48822763679506 (mod 79164837199872), clock 43, endpoint 174180747458 + 282429536481 z. -/
def route505 : Chain :=
  ⟨⟨48822763679506, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48822763679506 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 5173613 (mod 8388608): B = 48824339689234 (mod 79164837199872), clock 43, endpoint 19354041119 + 31381059609 z. -/
def route506 : Chain :=
  ⟨⟨48824339689234, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48824339689234 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 5173748 (mod 8388608): B = 48825613709074 (mod 79164837199872), clock 43, endpoint 1567718237342 + 2541865828329 z. -/
def route507 : Chain :=
  ⟨⟨48825613709074, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48825613709074 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 5173961 (mod 8388608): B = 48827623829266 (mod 79164837199872), clock 43, endpoint 522594259778 + 847288609443 z. -/
def route508 : Chain :=
  ⟨⟨48827623829266, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48827623829266 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 5174230 (mod 8388608): B = 48830162431762 (mod 79164837199872), clock 43, endpoint 58069047782 + 94143178827 z. -/
def route509 : Chain :=
  ⟨⟨48830162431762, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48830162431762 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 5174384 (mod 8388608): B = 48831615758098 (mod 79164837199872), clock 43, endpoint 1567910954261 + 2541865828329 z. -/
def route510 : Chain :=
  ⟨⟨48831615758098, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48831615758098 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 5174490 (mod 8388608): B = 48832616099602 (mod 79164837199872), clock 43, endpoint 174215897084 + 282429536481 z. -/
def route511 : Chain :=
  ⟨⟨48832616099602, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48832616099602 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 5174719 (mod 8388608): B = 48834777214738 (mod 79164837199872), clock 43, endpoint 58074535703 + 94143178827 z. -/
def route512 : Chain :=
  ⟨⟨48834777214738, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48834777214738 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 5174752 (mod 8388608): B = 48835088641810 (mod 79164837199872), clock 43, endpoint 58074906053 + 94143178827 z. -/
def route513 : Chain :=
  ⟨⟨48835088641810, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48835088641810 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 5174972 (mod 8388608): B = 48837164822290 (mod 79164837199872), clock 43, endpoint 1568089126502 + 2541865828329 z. -/
def route514 : Chain :=
  ⟨⟨48837164822290, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48837164822290 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 5175312 (mod 8388608): B = 48840373464850 (mod 79164837199872), clock 43, endpoint 1568192151269 + 2541865828329 z. -/
def route515 : Chain :=
  ⟨⟨48840373464850, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48840373464850 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 5175483 (mod 8388608): B = 48841987223314 (mod 79164837199872), clock 43, endpoint 58083109877 + 94143178827 z. -/
def route516 : Chain :=
  ⟨⟨48841987223314, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48841987223314 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 5175604 (mod 8388608): B = 48843129122578 (mod 79164837199872), clock 43, endpoint 174253403486 + 282429536481 z. -/
def route517 : Chain :=
  ⟨⟨48843129122578, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48843129122578 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 5175638 (mod 8388608): B = 48843449986834 (mod 79164837199872), clock 43, endpoint 174254548205 + 282429536481 z. -/
def route518 : Chain :=
  ⟨⟨48843449986834, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48843449986834 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 5175647 (mod 8388608): B = 48843534921490 (mod 79164837199872), clock 43, endpoint 6453883379 + 10460353203 z. -/
def route519 : Chain :=
  ⟨⟨48843534921490, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48843534921490 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 5176427 (mod 8388608): B = 48850895925010 (mod 79164837199872), clock 43, endpoint 174281112434 + 282429536481 z. -/
def route520 : Chain :=
  ⟨⟨48850895925010, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48850895925010 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 5176958 (mod 8388608): B = 48855907069714 (mod 79164837199872), clock 43, endpoint 522896970782 + 847288609443 z. -/
def route521 : Chain :=
  ⟨⟨48855907069714, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48855907069714 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 5177015 (mod 8388608): B = 48856444989202 (mod 79164837199872), clock 43, endpoint 58100303117 + 94143178827 z. -/
def route522 : Chain :=
  ⟨⟨48856444989202, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48856444989202 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 5177423 (mod 8388608): B = 48860295360274 (mod 79164837199872), clock 43, endpoint 6456098000 + 10460353203 z. -/
def route523 : Chain :=
  ⟨⟨48860295360274, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48860295360274 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 5178224 (mod 8388608): B = 48867854544658 (mod 79164837199872), clock 43, endpoint 523024842698 + 847288609443 z. -/
def route524 : Chain :=
  ⟨⟨48867854544658, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48867854544658 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 5178772 (mod 8388608): B = 48873026121490 (mod 79164837199872), clock 43, endpoint 523080193259 + 847288609443 z. -/
def route525 : Chain :=
  ⟨⟨48873026121490, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48873026121490 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 5178811 (mod 8388608): B = 48873394171666 (mod 79164837199872), clock 43, endpoint 523084132442 + 847288609443 z. -/
def route526 : Chain :=
  ⟨⟨48873394171666, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48873394171666 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 5179051 (mod 8388608): B = 48875659095826 (mod 79164837199872), clock 43, endpoint 174369457856 + 282429536481 z. -/
def route527 : Chain :=
  ⟨⟨48875659095826, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48875659095826 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 5179699 (mod 8388608): B = 48881774391058 (mod 79164837199872), clock 43, endpoint 174391274864 + 282429536481 z. -/
def route528 : Chain :=
  ⟨⟨48881774391058, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48881774391058 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 5179725 (mod 8388608): B = 48882019757842 (mod 79164837199872), clock 43, endpoint 19376905583 + 31381059609 z. -/
def route529 : Chain :=
  ⟨⟨48882019757842, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48882019757842 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 5179937 (mod 8388608): B = 48884020440850 (mod 79164837199872), clock 43, endpoint 523197863705 + 847288609443 z. -/
def route530 : Chain :=
  ⟨⟨48884020440850, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48884020440850 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 5180283 (mod 8388608): B = 48887285706514 (mod 79164837199872), clock 43, endpoint 174410937107 + 282429536481 z. -/
def route531 : Chain :=
  ⟨⟨48887285706514, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48887285706514 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 5180702 (mod 8388608): B = 48891239886610 (mod 79164837199872), clock 43, endpoint 4709476190504 + 7625597484987 z. -/
def route532 : Chain :=
  ⟨⟨48891239886610, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48891239886610 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 5181021 (mod 8388608): B = 48894250348306 (mod 79164837199872), clock 43, endpoint 58145261420 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨48894250348306, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48894250348306 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 5181172 (mod 8388608): B = 48895675363090 (mod 79164837199872), clock 43, endpoint 1569967813424 + 2541865828329 z. -/
def route534 : Chain :=
  ⟨⟨48895675363090, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48895675363090 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 5181254 (mod 8388608): B = 48896449212178 (mod 79164837199872), clock 43, endpoint 174443628953 + 282429536481 z. -/
def route535 : Chain :=
  ⟨⟨48896449212178, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48896449212178 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 5181993 (mod 8388608): B = 48903423291154 (mod 79164837199872), clock 43, endpoint 58156169924 + 94143178827 z. -/
def route536 : Chain :=
  ⟨⟨48903423291154, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48903423291154 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 5182017 (mod 8388608): B = 48903649783570 (mod 79164837199872), clock 43, endpoint 19385479757 + 31381059609 z. -/
def route537 : Chain :=
  ⟨⟨48903649783570, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48903649783570 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 5182716 (mod 8388608): B = 48910246375186 (mod 79164837199872), clock 43, endpoint 174492851897 + 282429536481 z. -/
def route538 : Chain :=
  ⟨⟨48910246375186, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48910246375186 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 5183108 (mod 8388608): B = 48913945751314 (mod 79164837199872), clock 43, endpoint 523518149522 + 847288609443 z. -/
def route539 : Chain :=
  ⟨⟨48913945751314, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48913945751314 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 5183111 (mod 8388608): B = 48913974062866 (mod 79164837199872), clock 43, endpoint 174506150846 + 282429536481 z. -/
def route540 : Chain :=
  ⟨⟨48913974062866, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48913974062866 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 5183239 (mod 8388608): B = 48915182022418 (mod 79164837199872), clock 43, endpoint 19390051154 + 31381059609 z. -/
def route541 : Chain :=
  ⟨⟨48915182022418, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48915182022418 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 5183561 (mod 8388608): B = 48918220795666 (mod 79164837199872), clock 43, endpoint 58173767183 + 94143178827 z. -/
def route542 : Chain :=
  ⟨⟨48918220795666, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48918220795666 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 5183666 (mod 8388608): B = 48919211699986 (mod 79164837199872), clock 43, endpoint 58174945571 + 94143178827 z. -/
def route543 : Chain :=
  ⟨⟨48919211699986, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48919211699986 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 5183830 (mod 8388608): B = 48920759398162 (mod 79164837199872), clock 43, endpoint 174530358299 + 282429536481 z. -/
def route544 : Chain :=
  ⟨⟨48920759398162, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48920759398162 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 5184048 (mod 8388608): B = 48922816704274 (mod 79164837199872), clock 43, endpoint 523613093915 + 847288609443 z. -/
def route545 : Chain :=
  ⟨⟨48922816704274, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48922816704274 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 5184519 (mod 8388608): B = 48927261617938 (mod 79164837199872), clock 43, endpoint 174553555709 + 282429536481 z. -/
def route546 : Chain :=
  ⟨⟨48927261617938, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48927261617938 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 5184641 (mod 8388608): B = 48928412954386 (mod 79164837199872), clock 43, endpoint 6465098639 + 10460353203 z. -/
def route547 : Chain :=
  ⟨⟨48928412954386, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48928412954386 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 5185281 (mod 8388608): B = 48934452752146 (mod 79164837199872), clock 43, endpoint 174579210893 + 282429536481 z. -/
def route548 : Chain :=
  ⟨⟨48934452752146, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48934452752146 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 5185329 (mod 8388608): B = 48934905736978 (mod 79164837199872), clock 43, endpoint 6465956555 + 10460353203 z. -/
def route549 : Chain :=
  ⟨⟨48934905736978, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48934905736978 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 5185536 (mod 8388608): B = 48936859234066 (mod 79164837199872), clock 43, endpoint 174587796290 + 282429536481 z. -/
def route550 : Chain :=
  ⟨⟨48936859234066, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48936859234066 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 5185787 (mod 8388608): B = 48939227967250 (mod 79164837199872), clock 43, endpoint 58198749005 + 94143178827 z. -/
def route551 : Chain :=
  ⟨⟨48939227967250, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48939227967250 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 5185857 (mod 8388608): B = 48939888570130 (mod 79164837199872), clock 43, endpoint 58199534597 + 94143178827 z. -/
def route552 : Chain :=
  ⟨⟨48939888570130, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48939888570130 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 5185888 (mod 8388608): B = 48940181122834 (mod 79164837199872), clock 43, endpoint 174599647505 + 282429536481 z. -/
def route553 : Chain :=
  ⟨⟨48940181122834, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48940181122834 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 5186126 (mod 8388608): B = 48942427172626 (mod 79164837199872), clock 43, endpoint 19400851172 + 31381059609 z. -/
def route554 : Chain :=
  ⟨⟨48942427172626, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48942427172626 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 5186267 (mod 8388608): B = 48943757815570 (mod 79164837199872), clock 43, endpoint 174612407762 + 282429536481 z. -/
def route555 : Chain :=
  ⟨⟨48943757815570, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48943757815570 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 5186311 (mod 8388608): B = 48944173051666 (mod 79164837199872), clock 43, endpoint 58204629722 + 94143178827 z. -/
def route556 : Chain :=
  ⟨⟨48944173051666, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48944173051666 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 5186620 (mod 8388608): B = 48947089141522 (mod 79164837199872), clock 43, endpoint 4714855901408 + 7625597484987 z. -/
def route557 : Chain :=
  ⟨⟨48947089141522, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48947089141522 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 5187224 (mod 8388608): B = 48952789200658 (mod 79164837199872), clock 43, endpoint 523933884758 + 847288609443 z. -/
def route558 : Chain :=
  ⟨⟨48952789200658, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48952789200658 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 5187489 (mod 8388608): B = 48955290054418 (mod 79164837199872), clock 43, endpoint 174653550332 + 282429536481 z. -/
def route559 : Chain :=
  ⟨⟨48955290054418, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48955290054418 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 5188074 (mod 8388608): B = 48960810807058 (mod 79164837199872), clock 43, endpoint 19408138472 + 31381059609 z. -/
def route560 : Chain :=
  ⟨⟨48960810807058, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48960810807058 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 5188816 (mod 8388608): B = 48967813197586 (mod 79164837199872), clock 43, endpoint 58232742689 + 94143178827 z. -/
def route561 : Chain :=
  ⟨⟨48967813197586, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48967813197586 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 5188959 (mod 8388608): B = 48969162714898 (mod 79164837199872), clock 43, endpoint 58234347542 + 94143178827 z. -/
def route562 : Chain :=
  ⟨⟨48969162714898, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48969162714898 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 5188995 (mod 8388608): B = 48969502453522 (mod 79164837199872), clock 43, endpoint 524112764033 + 847288609443 z. -/
def route563 : Chain :=
  ⟨⟨48969502453522, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48969502453522 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 5189009 (mod 8388608): B = 48969634574098 (mod 79164837199872), clock 43, endpoint 174704726033 + 282429536481 z. -/
def route564 : Chain :=
  ⟨⟨48969634574098, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48969634574098 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 5189363 (mod 8388608): B = 48972975337234 (mod 79164837199872), clock 43, endpoint 19412960510 + 31381059609 z. -/
def route565 : Chain :=
  ⟨⟨48972975337234, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48972975337234 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 5190270 (mod 8388608): B = 48981534863122 (mod 79164837199872), clock 43, endpoint 174747181664 + 282429536481 z. -/
def route566 : Chain :=
  ⟨⟨48981534863122, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48981534863122 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 5190363 (mod 8388608): B = 48982412521234 (mod 79164837199872), clock 43, endpoint 1572752815283 + 2541865828329 z. -/
def route567 : Chain :=
  ⟨⟨48982412521234, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48982412521234 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 5190906 (mod 8388608): B = 48987536912146 (mod 79164837199872), clock 43, endpoint 19418732741 + 31381059609 z. -/
def route568 : Chain :=
  ⟨⟨48987536912146, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48987536912146 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 5191044 (mod 8388608): B = 48988839243538 (mod 79164837199872), clock 43, endpoint 58257746957 + 94143178827 z. -/
def route569 : Chain :=
  ⟨⟨48988839243538, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48988839243538 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 5191375 (mod 8388608): B = 48991962951442 (mod 79164837199872), clock 43, endpoint 174784385054 + 282429536481 z. -/
def route570 : Chain :=
  ⟨⟨48991962951442, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48991962951442 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 5191419 (mod 8388608): B = 48992378187538 (mod 79164837199872), clock 43, endpoint 174785866454 + 282429536481 z. -/
def route571 : Chain :=
  ⟨⟨48992378187538, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48992378187538 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 5191593 (mod 8388608): B = 48994020257554 (mod 79164837199872), clock 43, endpoint 6473767583 + 10460353203 z. -/
def route572 : Chain :=
  ⟨⟨48994020257554, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48994020257554 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 5191775 (mod 8388608): B = 48995737825042 (mod 79164837199872), clock 43, endpoint 19421983595 + 31381059609 z. -/
def route573 : Chain :=
  ⟨⟨48995737825042, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48995737825042 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 5192043 (mod 8388608): B = 48998266990354 (mod 79164837199872), clock 43, endpoint 19422986159 + 31381059609 z. -/
def route574 : Chain :=
  ⟨⟨48998266990354, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48998266990354 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 5192115 (mod 8388608): B = 48998946467602 (mod 79164837199872), clock 43, endpoint 174809299538 + 282429536481 z. -/
def route575 : Chain :=
  ⟨⟨48998946467602, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48998946467602 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 5192680 (mod 8388608): B = 49004278476562 (mod 79164837199872), clock 43, endpoint 58276107362 + 94143178827 z. -/
def route576 : Chain :=
  ⟨⟨49004278476562, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49004278476562 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 5192807 (mod 8388608): B = 49005476998930 (mod 79164837199872), clock 43, endpoint 174832597955 + 282429536481 z. -/
def route577 : Chain :=
  ⟨⟨49005476998930, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49005476998930 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 5193392 (mod 8388608): B = 49010997751570 (mod 79164837199872), clock 43, endpoint 174852293861 + 282429536481 z. -/
def route578 : Chain :=
  ⟨⟨49010997751570, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49010997751570 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 5193552 (mod 8388608): B = 49012507701010 (mod 79164837199872), clock 43, endpoint 58285893593 + 94143178827 z. -/
def route579 : Chain :=
  ⟨⟨49012507701010, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49012507701010 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 5193740 (mod 8388608): B = 49014281891602 (mod 79164837199872), clock 43, endpoint 174864010403 + 282429536481 z. -/
def route580 : Chain :=
  ⟨⟨49014281891602, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49014281891602 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 5193856 (mod 8388608): B = 49015376604946 (mod 79164837199872), clock 43, endpoint 174867915917 + 282429536481 z. -/
def route581 : Chain :=
  ⟨⟨49015376604946, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49015376604946 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 5193880 (mod 8388608): B = 49015603097362 (mod 79164837199872), clock 43, endpoint 174868723955 + 282429536481 z. -/
def route582 : Chain :=
  ⟨⟨49015603097362, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49015603097362 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 5194758 (mod 8388608): B = 49023888944914 (mod 79164837199872), clock 43, endpoint 19433142740 + 31381059609 z. -/
def route583 : Chain :=
  ⟨⟨49023888944914, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49023888944914 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 5195279 (mod 8388608): B = 49028805717778 (mod 79164837199872), clock 43, endpoint 6478363919 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨49028805717778, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49028805717778 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 5195358 (mod 8388608): B = 49029551255314 (mod 79164837199872), clock 43, endpoint 524755456769 + 847288609443 z. -/
def route585 : Chain :=
  ⟨⟨49029551255314, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49029551255314 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 5195411 (mod 8388608): B = 49030051426066 (mod 79164837199872), clock 43, endpoint 174920270006 + 282429536481 z. -/
def route586 : Chain :=
  ⟨⟨49030051426066, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49030051426066 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 5195465 (mod 8388608): B = 49030561034002 (mod 79164837199872), clock 43, endpoint 58307362697 + 94143178827 z. -/
def route587 : Chain :=
  ⟨⟨49030561034002, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49030561034002 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 5196194 (mod 8388608): B = 49037440741138 (mod 79164837199872), clock 43, endpoint 524839896677 + 847288609443 z. -/
def route588 : Chain :=
  ⟨⟨49037440741138, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49037440741138 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 5196235 (mod 8388608): B = 49037827665682 (mod 79164837199872), clock 43, endpoint 58316004209 + 94143178827 z. -/
def route589 : Chain :=
  ⟨⟨49037827665682, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49037827665682 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 5197103 (mod 8388608): B = 49046019141394 (mod 79164837199872), clock 43, endpoint 19441915184 + 31381059609 z. -/
def route590 : Chain :=
  ⟨⟨49046019141394, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49046019141394 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 5197519 (mod 8388608): B = 49049945009938 (mod 79164837199872), clock 43, endpoint 58330414208 + 94143178827 z. -/
def route591 : Chain :=
  ⟨⟨49049945009938, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49049945009938 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 5197995 (mod 8388608): B = 49054437109522 (mod 79164837199872), clock 43, endpoint 19445252078 + 31381059609 z. -/
def route592 : Chain :=
  ⟨⟨49054437109522, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49054437109522 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 5198166 (mod 8388608): B = 49056050867986 (mod 79164837199872), clock 43, endpoint 525039077891 + 847288609443 z. -/
def route593 : Chain :=
  ⟨⟨49056050867986, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49056050867986 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 5198431 (mod 8388608): B = 49058551721746 (mod 79164837199872), clock 43, endpoint 58340649350 + 94143178827 z. -/
def route594 : Chain :=
  ⟨⟨49058551721746, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49058551721746 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 5198495 (mod 8388608): B = 49059155701522 (mod 79164837199872), clock 43, endpoint 58341367604 + 94143178827 z. -/
def route595 : Chain :=
  ⟨⟨49059155701522, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49059155701522 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 5198723 (mod 8388608): B = 49061307379474 (mod 79164837199872), clock 43, endpoint 525095337494 + 847288609443 z. -/
def route596 : Chain :=
  ⟨⟨49061307379474, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49061307379474 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 5198797 (mod 8388608): B = 49062005731090 (mod 79164837199872), clock 43, endpoint 19448252291 + 31381059609 z. -/
def route597 : Chain :=
  ⟨⟨49062005731090, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49062005731090 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 5198985 (mod 8388608): B = 49063779921682 (mod 79164837199872), clock 43, endpoint 58346866748 + 94143178827 z. -/
def route598 : Chain :=
  ⟨⟨49063779921682, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49063779921682 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 5198996 (mod 8388608): B = 49063883730706 (mod 79164837199872), clock 43, endpoint 175040970590 + 282429536481 z. -/
def route599 : Chain :=
  ⟨⟨49063883730706, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49063883730706 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 5199182 (mod 8388608): B = 49065639046930 (mod 79164837199872), clock 43, endpoint 175047232880 + 282429536481 z. -/
def route600 : Chain :=
  ⟨⟨49065639046930, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49065639046930 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 5199472 (mod 8388608): B = 49068375830290 (mod 79164837199872), clock 43, endpoint 58352332223 + 94143178827 z. -/
def route601 : Chain :=
  ⟨⟨49068375830290, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49068375830290 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 5199486 (mod 8388608): B = 49068507950866 (mod 79164837199872), clock 43, endpoint 525172404059 + 847288609443 z. -/
def route602 : Chain :=
  ⟨⟨49068507950866, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49068507950866 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 5199972 (mod 8388608): B = 49073094422290 (mod 79164837199872), clock 43, endpoint 175073830778 + 282429536481 z. -/
def route603 : Chain :=
  ⟨⟨49073094422290, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49073094422290 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 5200217 (mod 8388608): B = 49075406532370 (mod 79164837199872), clock 43, endpoint 175082079494 + 282429536481 z. -/
def route604 : Chain :=
  ⟨⟨49075406532370, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49075406532370 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 5200796 (mod 8388608): B = 49080870661906 (mod 79164837199872), clock 43, endpoint 525304720181 + 847288609443 z. -/
def route605 : Chain :=
  ⟨⟨49080870661906, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49080870661906 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 5201120 (mod 8388608): B = 49083928309522 (mod 79164837199872), clock 43, endpoint 175112481899 + 282429536481 z. -/
def route606 : Chain :=
  ⟨⟨49083928309522, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49083928309522 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 5201155 (mod 8388608): B = 49084258610962 (mod 79164837199872), clock 43, endpoint 175113660287 + 282429536481 z. -/
def route607 : Chain :=
  ⟨⟨49084258610962, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49084258610962 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 5201226 (mod 8388608): B = 49084928651026 (mod 79164837199872), clock 43, endpoint 175116050732 + 282429536481 z. -/
def route608 : Chain :=
  ⟨⟨49084928651026, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49084928651026 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 5201296 (mod 8388608): B = 49085589253906 (mod 79164837199872), clock 43, endpoint 175118407508 + 282429536481 z. -/
def route609 : Chain :=
  ⟨⟨49085589253906, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49085589253906 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 5201328 (mod 8388608): B = 49085891243794 (mod 79164837199872), clock 43, endpoint 1576075364003 + 2541865828329 z. -/
def route610 : Chain :=
  ⟨⟨49085891243794, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49085891243794 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 5201508 (mod 8388608): B = 49087589936914 (mod 79164837199872), clock 43, endpoint 525376635509 + 847288609443 z. -/
def route611 : Chain :=
  ⟨⟨49087589936914, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49087589936914 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 5201723 (mod 8388608): B = 49089618931474 (mod 79164837199872), clock 43, endpoint 175132783838 + 282429536481 z. -/
def route612 : Chain :=
  ⟨⟨49089618931474, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49089618931474 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 5201729 (mod 8388608): B = 49089675554578 (mod 79164837199872), clock 43, endpoint 525398957543 + 847288609443 z. -/
def route613 : Chain :=
  ⟨⟨49089675554578, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49089675554578 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 5201932 (mod 8388608): B = 49091591302930 (mod 79164837199872), clock 43, endpoint 175139820497 + 282429536481 z. -/
def route614 : Chain :=
  ⟨⟨49091591302930, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49091591302930 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 5202393 (mod 8388608): B = 49095941844754 (mod 79164837199872), clock 43, endpoint 19461704618 + 31381059609 z. -/
def route615 : Chain :=
  ⟨⟨49095941844754, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49095941844754 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 5202564 (mod 8388608): B = 49097555603218 (mod 79164837199872), clock 43, endpoint 525483296444 + 847288609443 z. -/
def route616 : Chain :=
  ⟨⟨49097555603218, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49097555603218 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 5202738 (mod 8388608): B = 49099197673234 (mod 79164837199872), clock 43, endpoint 4729507841315 + 7625597484987 z. -/
def route617 : Chain :=
  ⟨⟨49099197673234, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49099197673234 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 5203008 (mod 8388608): B = 49101745712914 (mod 79164837199872), clock 43, endpoint 19464005279 + 31381059609 z. -/
def route618 : Chain :=
  ⟨⟨49101745712914, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49101745712914 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 5203229 (mod 8388608): B = 49103831330578 (mod 79164837199872), clock 43, endpoint 58394496062 + 94143178827 z. -/
def route619 : Chain :=
  ⟨⟨49103831330578, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49103831330578 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 5203383 (mod 8388608): B = 49105284656914 (mod 79164837199872), clock 43, endpoint 175188673091 + 282429536481 z. -/
def route620 : Chain :=
  ⟨⟨49105284656914, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49105284656914 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 5203603 (mod 8388608): B = 49107360837394 (mod 79164837199872), clock 43, endpoint 175196080100 + 282429536481 z. -/
def route621 : Chain :=
  ⟨⟨49107360837394, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49107360837394 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 5203645 (mod 8388608): B = 49107757199122 (mod 79164837199872), clock 43, endpoint 525592482500 + 847288609443 z. -/
def route622 : Chain :=
  ⟨⟨49107757199122, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49107757199122 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 5203678 (mod 8388608): B = 49108068626194 (mod 79164837199872), clock 43, endpoint 525595815650 + 847288609443 z. -/
def route623 : Chain :=
  ⟨⟨49108068626194, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49108068626194 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 5203986 (mod 8388608): B = 49110975278866 (mod 79164837199872), clock 43, endpoint 175208975030 + 282429536481 z. -/
def route624 : Chain :=
  ⟨⟨49110975278866, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49110975278866 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 5204308 (mod 8388608): B = 49114014052114 (mod 79164837199872), clock 43, endpoint 525659448593 + 847288609443 z. -/
def route625 : Chain :=
  ⟨⟨49114014052114, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49114014052114 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 5204690 (mod 8388608): B = 49117619056402 (mod 79164837199872), clock 43, endpoint 58410892487 + 94143178827 z. -/
def route626 : Chain :=
  ⟨⟨49117619056402, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49117619056402 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 5205688 (mod 8388608): B = 49127037366034 (mod 79164837199872), clock 43, endpoint 19474030928 + 31381059609 z. -/
def route627 : Chain :=
  ⟨⟨49127037366034, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49127037366034 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 5205924 (mod 8388608): B = 49129264541458 (mod 79164837199872), clock 43, endpoint 175274224049 + 282429536481 z. -/
def route628 : Chain :=
  ⟨⟨49129264541458, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49129264541458 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 5206455 (mod 8388608): B = 49134275686162 (mod 79164837199872), clock 43, endpoint 19476900209 + 31381059609 z. -/
def route629 : Chain :=
  ⟨⟨49134275686162, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49134275686162 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 5206771 (mod 8388608): B = 49137257836306 (mod 79164837199872), clock 43, endpoint 175302741035 + 282429536481 z. -/
def route630 : Chain :=
  ⟨⟨49137257836306, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49137257836306 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 5206945 (mod 8388608): B = 49138899906322 (mod 79164837199872), clock 43, endpoint 175308599306 + 282429536481 z. -/
def route631 : Chain :=
  ⟨⟨49138899906322, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49138899906322 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 5207060 (mod 8388608): B = 49139985182482 (mod 79164837199872), clock 43, endpoint 1577812240361 + 2541865828329 z. -/
def route632 : Chain :=
  ⟨⟨49139985182482, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49139985182482 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 5207074 (mod 8388608): B = 49140117303058 (mod 79164837199872), clock 43, endpoint 525938827520 + 847288609443 z. -/
def route633 : Chain :=
  ⟨⟨49140117303058, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49140117303058 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 5207200 (mod 8388608): B = 49141306388242 (mod 79164837199872), clock 43, endpoint 175317184703 + 282429536481 z. -/
def route634 : Chain :=
  ⟨⟨49141306388242, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49141306388242 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 5207280 (mod 8388608): B = 49142061362962 (mod 79164837199872), clock 43, endpoint 525959634482 + 847288609443 z. -/
def route635 : Chain :=
  ⟨⟨49142061362962, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49142061362962 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 5207369 (mod 8388608): B = 49142901272338 (mod 79164837199872), clock 43, endpoint 525968623901 + 847288609443 z. -/
def route636 : Chain :=
  ⟨⟨49142901272338, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49142901272338 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 5207510 (mod 8388608): B = 49144231915282 (mod 79164837199872), clock 43, endpoint 58442540618 + 94143178827 z. -/
def route637 : Chain :=
  ⟨⟨49144231915282, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49144231915282 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 5207579 (mod 8388608): B = 49144883080978 (mod 79164837199872), clock 43, endpoint 58443314987 + 94143178827 z. -/
def route638 : Chain :=
  ⟨⟨49144883080978, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49144883080978 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 5207757 (mod 8388608): B = 49146562899730 (mod 79164837199872), clock 43, endpoint 58445312636 + 94143178827 z. -/
def route639 : Chain :=
  ⟨⟨49146562899730, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49146562899730 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 5208034 (mod 8388608): B = 49149176999698 (mod 79164837199872), clock 43, endpoint 58448421335 + 94143178827 z. -/
def route640 : Chain :=
  ⟨⟨49149176999698, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49149176999698 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 5208199 (mod 8388608): B = 49150734135058 (mod 79164837199872), clock 43, endpoint 19483424363 + 31381059609 z. -/
def route641 : Chain :=
  ⟨⟨49150734135058, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49150734135058 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 5208416 (mod 8388608): B = 49152782003986 (mod 79164837199872), clock 43, endpoint 58452708422 + 94143178827 z. -/
def route642 : Chain :=
  ⟨⟨49152782003986, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49152782003986 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 5208848 (mod 8388608): B = 49156858867474 (mod 79164837199872), clock 43, endpoint 175372669937 + 282429536481 z. -/
def route643 : Chain :=
  ⟨⟨49156858867474, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49156858867474 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 5208906 (mod 8388608): B = 49157406224146 (mod 79164837199872), clock 43, endpoint 58458207566 + 94143178827 z. -/
def route644 : Chain :=
  ⟨⟨49157406224146, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49157406224146 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 5209049 (mod 8388608): B = 49158755741458 (mod 79164837199872), clock 43, endpoint 58459812419 + 94143178827 z. -/
def route645 : Chain :=
  ⟨⟨49158755741458, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49158755741458 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 5209417 (mod 8388608): B = 49162228625170 (mod 79164837199872), clock 43, endpoint 175391827157 + 282429536481 z. -/
def route646 : Chain :=
  ⟨⟨49162228625170, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49162228625170 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 5209449 (mod 8388608): B = 49162530615058 (mod 79164837199872), clock 43, endpoint 6496033502 + 10460353203 z. -/
def route647 : Chain :=
  ⟨⟨49162530615058, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49162530615058 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 5209581 (mod 8388608): B = 49163776323346 (mod 79164837199872), clock 43, endpoint 175397348747 + 282429536481 z. -/
def route648 : Chain :=
  ⟨⟨49163776323346, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49163776323346 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 5209641 (mod 8388608): B = 49164342554386 (mod 79164837199872), clock 43, endpoint 58466456282 + 94143178827 z. -/
def route649 : Chain :=
  ⟨⟨49164342554386, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49164342554386 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 5209921 (mod 8388608): B = 49166984965906 (mod 79164837199872), clock 43, endpoint 526226387825 + 847288609443 z. -/
def route650 : Chain :=
  ⟨⟨49166984965906, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49166984965906 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 5210043 (mod 8388608): B = 49168136302354 (mod 79164837199872), clock 43, endpoint 175412903465 + 282429536481 z. -/
def route651 : Chain :=
  ⟨⟨49168136302354, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49168136302354 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 5210609 (mod 8388608): B = 49173477748498 (mod 79164837199872), clock 43, endpoint 58477319894 + 94143178827 z. -/
def route652 : Chain :=
  ⟨⟨49173477748498, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49173477748498 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 5211478 (mod 8388608): B = 49181678661394 (mod 79164837199872), clock 43, endpoint 58487072456 + 94143178827 z. -/
def route653 : Chain :=
  ⟨⟨49181678661394, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49181678661394 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 5211518 (mod 8388608): B = 49182056148754 (mod 79164837199872), clock 43, endpoint 526387692287 + 847288609443 z. -/
def route654 : Chain :=
  ⟨⟨49182056148754, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49182056148754 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 5211580 (mod 8388608): B = 49182641254162 (mod 79164837199872), clock 43, endpoint 4737545591195 + 7625597484987 z. -/
def route655 : Chain :=
  ⟨⟨49182641254162, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49182641254162 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 5212442 (mod 8388608): B = 49190776106770 (mod 79164837199872), clock 43, endpoint 19499297060 + 31381059609 z. -/
def route656 : Chain :=
  ⟨⟨49190776106770, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49190776106770 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 5212627 (mod 8388608): B = 49192521985810 (mod 79164837199872), clock 43, endpoint 58499967386 + 94143178827 z. -/
def route657 : Chain :=
  ⟨⟨49192521985810, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49192521985810 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 5213231 (mod 8388608): B = 49198222044946 (mod 79164837199872), clock 43, endpoint 58506745925 + 94143178827 z. -/
def route658 : Chain :=
  ⟨⟨49198222044946, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49198222044946 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 5213919 (mod 8388608): B = 49204714827538 (mod 79164837199872), clock 43, endpoint 58514467169 + 94143178827 z. -/
def route659 : Chain :=
  ⟨⟨49204714827538, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49204714827538 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 5214000 (mod 8388608): B = 49205479239442 (mod 79164837199872), clock 43, endpoint 175546128629 + 282429536481 z. -/
def route660 : Chain :=
  ⟨⟨49205479239442, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49205479239442 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 5214092 (mod 8388608): B = 49206347460370 (mod 79164837199872), clock 43, endpoint 1579943034947 + 2541865828329 z. -/
def route661 : Chain :=
  ⟨⟨49206347460370, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49206347460370 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 5214113 (mod 8388608): B = 49206545641234 (mod 79164837199872), clock 43, endpoint 19505548127 + 31381059609 z. -/
def route662 : Chain :=
  ⟨⟨49206545641234, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49206545641234 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 5214116 (mod 8388608): B = 49206573952786 (mod 79164837199872), clock 43, endpoint 175550034143 + 282429536481 z. -/
def route663 : Chain :=
  ⟨⟨49206573952786, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49206573952786 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 5214464 (mod 8388608): B = 49209858092818 (mod 79164837199872), clock 43, endpoint 175561750685 + 282429536481 z. -/
def route664 : Chain :=
  ⟨⟨49209858092818, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49209858092818 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 5214646 (mod 8388608): B = 49211575660306 (mod 79164837199872), clock 43, endpoint 58522626101 + 94143178827 z. -/
def route665 : Chain :=
  ⟨⟨49211575660306, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49211575660306 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 5214890 (mod 8388608): B = 49213878333202 (mod 79164837199872), clock 43, endpoint 58525364450 + 94143178827 z. -/
def route666 : Chain :=
  ⟨⟨49213878333202, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49213878333202 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 5215010 (mod 8388608): B = 49215010795282 (mod 79164837199872), clock 43, endpoint 175580133536 + 282429536481 z. -/
def route667 : Chain :=
  ⟨⟨49215010795282, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49215010795282 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 5215122 (mod 8388608): B = 49216067759890 (mod 79164837199872), clock 43, endpoint 19509322709 + 31381059609 z. -/
def route668 : Chain :=
  ⟨⟨49216067759890, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49216067759890 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 5215131 (mod 8388608): B = 49216152694546 (mod 79164837199872), clock 43, endpoint 526752622172 + 847288609443 z. -/
def route669 : Chain :=
  ⟨⟨49216152694546, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49216152694546 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 5215273 (mod 8388608): B = 49217492774674 (mod 79164837199872), clock 43, endpoint 58529662760 + 94143178827 z. -/
def route670 : Chain :=
  ⟨⟨49217492774674, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49217492774674 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 5215566 (mod 8388608): B = 49220257869586 (mod 79164837199872), clock 43, endpoint 1580389677614 + 2541865828329 z. -/
def route671 : Chain :=
  ⟨⟨49220257869586, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49220257869586 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 5215574 (mod 8388608): B = 49220333367058 (mod 79164837199872), clock 43, endpoint 19511013602 + 31381059609 z. -/
def route672 : Chain :=
  ⟨⟨49220333367058, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49220333367058 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 5215966 (mod 8388608): B = 49224032743186 (mod 79164837199872), clock 43, endpoint 4741532649659 + 7625597484987 z. -/
def route673 : Chain :=
  ⟨⟨49224032743186, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49224032743186 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 5216456 (mod 8388608): B = 49228656963346 (mod 79164837199872), clock 43, endpoint 58542939263 + 94143178827 z. -/
def route674 : Chain :=
  ⟨⟨49228656963346, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49228656963346 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 5216457 (mod 8388608): B = 49228666400530 (mod 79164837199872), clock 43, endpoint 58542950486 + 94143178827 z. -/
def route675 : Chain :=
  ⟨⟨49228666400530, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49228666400530 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 5216736 (mod 8388608): B = 49231299374866 (mod 79164837199872), clock 43, endpoint 58546081631 + 94143178827 z. -/
def route676 : Chain :=
  ⟨⟨49231299374866, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49231299374866 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 5216841 (mod 8388608): B = 49232290279186 (mod 79164837199872), clock 43, endpoint 58547260019 + 94143178827 z. -/
def route677 : Chain :=
  ⟨⟨49232290279186, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49232290279186 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 5216854 (mod 8388608): B = 49232412962578 (mod 79164837199872), clock 43, endpoint 1580779959671 + 2541865828329 z. -/
def route678 : Chain :=
  ⟨⟨49232412962578, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49232412962578 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 5217040 (mod 8388608): B = 49234168278802 (mod 79164837199872), clock 43, endpoint 175648480031 + 282429536481 z. -/
def route679 : Chain :=
  ⟨⟨49234168278802, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49234168278802 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 5217073 (mod 8388608): B = 49234479705874 (mod 79164837199872), clock 43, endpoint 19516621232 + 31381059609 z. -/
def route680 : Chain :=
  ⟨⟨49234479705874, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49234479705874 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 5217610 (mod 8388608): B = 49239547473682 (mod 79164837199872), clock 43, endpoint 175667670920 + 282429536481 z. -/
def route681 : Chain :=
  ⟨⟨49239547473682, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49239547473682 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 5217691 (mod 8388608): B = 49240311885586 (mod 79164837199872), clock 43, endpoint 175670398046 + 282429536481 z. -/
def route682 : Chain :=
  ⟨⟨49240311885586, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49240311885586 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 5217865 (mod 8388608): B = 49241953955602 (mod 79164837199872), clock 43, endpoint 175676256317 + 282429536481 z. -/
def route683 : Chain :=
  ⟨⟨49241953955602, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49241953955602 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 5217953 (mod 8388608): B = 49242784427794 (mod 79164837199872), clock 43, endpoint 58559739707 + 94143178827 z. -/
def route684 : Chain :=
  ⟨⟨49242784427794, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49242784427794 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 5217976 (mod 8388608): B = 49243001483026 (mod 79164837199872), clock 43, endpoint 6506666426 + 10460353203 z. -/
def route685 : Chain :=
  ⟨⟨49243001483026, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49243001483026 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 5217992 (mod 8388608): B = 49243152477970 (mod 79164837199872), clock 43, endpoint 175680532181 + 282429536481 z. -/
def route686 : Chain :=
  ⟨⟨49243152477970, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49243152477970 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 5218301 (mod 8388608): B = 49246068567826 (mod 79164837199872), clock 43, endpoint 19521215075 + 31381059609 z. -/
def route687 : Chain :=
  ⟨⟨49246068567826, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49246068567826 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 5218612 (mod 8388608): B = 49249003532050 (mod 79164837199872), clock 43, endpoint 527104219439 + 847288609443 z. -/
def route688 : Chain :=
  ⟨⟨49249003532050, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49249003532050 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 5218639 (mod 8388608): B = 49249258336018 (mod 79164837199872), clock 43, endpoint 19522479503 + 31381059609 z. -/
def route689 : Chain :=
  ⟨⟨49249258336018, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49249258336018 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 5218951 (mod 8388608): B = 49252202737426 (mod 79164837199872), clock 43, endpoint 19523646668 + 31381059609 z. -/
def route690 : Chain :=
  ⟨⟨49252202737426, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49252202737426 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 5219034 (mod 8388608): B = 49252986023698 (mod 79164837199872), clock 43, endpoint 58571871491 + 94143178827 z. -/
def route691 : Chain :=
  ⟨⟨49252986023698, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49252986023698 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 5219071 (mod 8388608): B = 49253335199506 (mod 79164837199872), clock 43, endpoint 175716860195 + 282429536481 z. -/
def route692 : Chain :=
  ⟨⟨49253335199506, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49253335199506 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 5219188 (mod 8388608): B = 49254439350034 (mod 79164837199872), clock 43, endpoint 527162398130 + 847288609443 z. -/
def route693 : Chain :=
  ⟨⟨49254439350034, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49254439350034 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 5219485 (mod 8388608): B = 49257242193682 (mod 79164837199872), clock 43, endpoint 19525644317 + 31381059609 z. -/
def route694 : Chain :=
  ⟨⟨49257242193682, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49257242193682 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 5219553 (mod 8388608): B = 49257883922194 (mod 79164837199872), clock 43, endpoint 527199264839 + 847288609443 z. -/
def route695 : Chain :=
  ⟨⟨49257883922194, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49257883922194 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 5219570 (mod 8388608): B = 49258044354322 (mod 79164837199872), clock 43, endpoint 175733660639 + 282429536481 z. -/
def route696 : Chain :=
  ⟨⟨49258044354322, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49258044354322 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 5219626 (mod 8388608): B = 49258572836626 (mod 79164837199872), clock 43, endpoint 58578515354 + 94143178827 z. -/
def route697 : Chain :=
  ⟨⟨49258572836626, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49258572836626 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 5219677 (mod 8388608): B = 49259054133010 (mod 79164837199872), clock 43, endpoint 175737263141 + 282429536481 z. -/
def route698 : Chain :=
  ⟨⟨49259054133010, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49259054133010 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 5219790 (mod 8388608): B = 49260120534802 (mod 79164837199872), clock 43, endpoint 6508928432 + 10460353203 z. -/
def route699 : Chain :=
  ⟨⟨49260120534802, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49260120534802 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 5219791 (mod 8388608): B = 49260129971986 (mod 79164837199872), clock 43, endpoint 19526789036 + 31381059609 z. -/
def route700 : Chain :=
  ⟨⟨49260129971986, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49260129971986 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 5219995 (mod 8388608): B = 49262055157522 (mod 79164837199872), clock 43, endpoint 19527552182 + 31381059609 z. -/
def route701 : Chain :=
  ⟨⟨49262055157522, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49262055157522 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 5220207 (mod 8388608): B = 49264055840530 (mod 79164837199872), clock 43, endpoint 2169816140 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨49264055840530, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49264055840530 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 5220494 (mod 8388608): B = 49266764312338 (mod 79164837199872), clock 43, endpoint 58588256693 + 94143178827 z. -/
def route703 : Chain :=
  ⟨⟨49266764312338, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49266764312338 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 5220545 (mod 8388608): B = 49267245608722 (mod 79164837199872), clock 43, endpoint 175766487158 + 282429536481 z. -/
def route704 : Chain :=
  ⟨⟨49267245608722, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49267245608722 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 5220670 (mod 8388608): B = 49268425256722 (mod 79164837199872), clock 43, endpoint 58590231896 + 94143178827 z. -/
def route705 : Chain :=
  ⟨⟨49268425256722, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49268425256722 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 5220705 (mod 8388608): B = 49268755558162 (mod 79164837199872), clock 43, endpoint 58590624692 + 94143178827 z. -/
def route706 : Chain :=
  ⟨⟨49268755558162, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49268755558162 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 5221102 (mod 8388608): B = 49272502120210 (mod 79164837199872), clock 43, endpoint 175785240359 + 282429536481 z. -/
def route707 : Chain :=
  ⟨⟨49272502120210, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49272502120210 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 5221256 (mod 8388608): B = 49273955446546 (mod 79164837199872), clock 43, endpoint 175790425265 + 282429536481 z. -/
def route708 : Chain :=
  ⟨⟨49273955446546, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49273955446546 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 5221389 (mod 8388608): B = 49275210592018 (mod 79164837199872), clock 43, endpoint 19532767016 + 31381059609 z. -/
def route709 : Chain :=
  ⟨⟨49275210592018, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49275210592018 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 5221887 (mod 8388608): B = 49279910309650 (mod 79164837199872), clock 43, endpoint 58603889972 + 94143178827 z. -/
def route710 : Chain :=
  ⟨⟨49279910309650, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49279910309650 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 5221998 (mod 8388608): B = 49280957837074 (mod 79164837199872), clock 43, endpoint 1582338663785 + 2541865828329 z. -/
def route711 : Chain :=
  ⟨⟨49280957837074, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49280957837074 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 5222228 (mod 8388608): B = 49283128389394 (mod 79164837199872), clock 43, endpoint 4747225071026 + 7625597484987 z. -/
def route712 : Chain :=
  ⟨⟨49283128389394, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49283128389394 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 5222271 (mod 8388608): B = 49283534188306 (mod 79164837199872), clock 43, endpoint 58608199505 + 94143178827 z. -/
def route713 : Chain :=
  ⟨⟨49283534188306, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49283534188306 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 5222751 (mod 8388608): B = 49288064036626 (mod 79164837199872), clock 43, endpoint 19537862141 + 31381059609 z. -/
def route714 : Chain :=
  ⟨⟨49288064036626, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49288064036626 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 5222761 (mod 8388608): B = 49288158408466 (mod 79164837199872), clock 43, endpoint 58613698649 + 94143178827 z. -/
def route715 : Chain :=
  ⟨⟨49288158408466, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49288158408466 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 5223172 (mod 8388608): B = 49292037091090 (mod 79164837199872), clock 43, endpoint 4748083206734 + 7625597484987 z. -/
def route716 : Chain :=
  ⟨⟨49292037091090, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49292037091090 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 5223261 (mod 8388608): B = 49292877000466 (mod 79164837199872), clock 43, endpoint 175857930056 + 282429536481 z. -/
def route717 : Chain :=
  ⟨⟨49292877000466, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49292877000466 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 5224375 (mod 8388608): B = 49303390023442 (mod 79164837199872), clock 43, endpoint 175895436458 + 282429536481 z. -/
def route718 : Chain :=
  ⟨⟨49303390023442, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49303390023442 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 5224732 (mod 8388608): B = 49306759098130 (mod 79164837199872), clock 43, endpoint 527722368038 + 847288609443 z. -/
def route719 : Chain :=
  ⟨⟨49306759098130, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49306759098130 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 5225113 (mod 8388608): B = 49310354665234 (mod 79164837199872), clock 43, endpoint 19546698179 + 31381059609 z. -/
def route720 : Chain :=
  ⟨⟨49310354665234, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49310354665234 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 5225159 (mod 8388608): B = 49310788775698 (mod 79164837199872), clock 43, endpoint 58640610782 + 94143178827 z. -/
def route721 : Chain :=
  ⟨⟨49310788775698, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49310788775698 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 5225406 (mod 8388608): B = 49313119760146 (mod 79164837199872), clock 43, endpoint 58643382800 + 94143178827 z. -/
def route722 : Chain :=
  ⟨⟨49313119760146, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49313119760146 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 5225430 (mod 8388608): B = 49313346252562 (mod 79164837199872), clock 43, endpoint 175930956434 + 282429536481 z. -/
def route723 : Chain :=
  ⟨⟨49313346252562, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49313346252562 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 5225489 (mod 8388608): B = 49313903046418 (mod 79164837199872), clock 43, endpoint 175932942860 + 282429536481 z. -/
def route724 : Chain :=
  ⟨⟨49313903046418, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49313903046418 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 5225711 (mod 8388608): B = 49315998101266 (mod 79164837199872), clock 43, endpoint 19548935246 + 31381059609 z. -/
def route725 : Chain :=
  ⟨⟨49315998101266, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49315998101266 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 5225855 (mod 8388608): B = 49317357055762 (mod 79164837199872), clock 43, endpoint 58648421810 + 94143178827 z. -/
def route726 : Chain :=
  ⟨⟨49317357055762, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49317357055762 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 5225890 (mod 8388608): B = 49317687357202 (mod 79164837199872), clock 43, endpoint 58648814606 + 94143178827 z. -/
def route727 : Chain :=
  ⟨⟨49317687357202, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49317687357202 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 5226011 (mod 8388608): B = 49318829256466 (mod 79164837199872), clock 43, endpoint 175950517673 + 282429536481 z. -/
def route728 : Chain :=
  ⟨⟨49318829256466, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49318829256466 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 5226115 (mod 8388608): B = 49319810723602 (mod 79164837199872), clock 43, endpoint 175954019168 + 282429536481 z. -/
def route729 : Chain :=
  ⟨⟨49319810723602, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49319810723602 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 5226227 (mod 8388608): B = 49320867688210 (mod 79164837199872), clock 43, endpoint 19550865557 + 31381059609 z. -/
def route730 : Chain :=
  ⟨⟨49320867688210, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49320867688210 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 5226288 (mod 8388608): B = 49321443356434 (mod 79164837199872), clock 43, endpoint 1583638593932 + 2541865828329 z. -/
def route731 : Chain :=
  ⟨⟨49321443356434, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49321443356434 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 5226399 (mod 8388608): B = 49322490883858 (mod 79164837199872), clock 43, endpoint 175963580948 + 282429536481 z. -/
def route732 : Chain :=
  ⟨⟨49322490883858, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49322490883858 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 5226603 (mod 8388608): B = 49324416069394 (mod 79164837199872), clock 43, endpoint 175970449262 + 282429536481 z. -/
def route733 : Chain :=
  ⟨⟨49324416069394, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49324416069394 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 5226683 (mod 8388608): B = 49325171044114 (mod 79164837199872), clock 43, endpoint 175973142719 + 282429536481 z. -/
def route734 : Chain :=
  ⟨⟨49325171044114, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49325171044114 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 5226889 (mod 8388608): B = 49327115104018 (mod 79164837199872), clock 43, endpoint 19553342042 + 31381059609 z. -/
def route735 : Chain :=
  ⟨⟨49327115104018, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49327115104018 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 5227134 (mod 8388608): B = 49329427214098 (mod 79164837199872), clock 43, endpoint 527964981263 + 847288609443 z. -/
def route736 : Chain :=
  ⟨⟨49329427214098, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49329427214098 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 5227182 (mod 8388608): B = 49329880198930 (mod 79164837199872), clock 43, endpoint 58663314389 + 94143178827 z. -/
def route737 : Chain :=
  ⟨⟨49329880198930, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49329880198930 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 5227387 (mod 8388608): B = 49331814821650 (mod 79164837199872), clock 43, endpoint 58665615050 + 94143178827 z. -/
def route738 : Chain :=
  ⟨⟨49331814821650, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49331814821650 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 5227481 (mod 8388608): B = 49332701916946 (mod 79164837199872), clock 43, endpoint 19555556663 + 31381059609 z. -/
def route739 : Chain :=
  ⟨⟨49332701916946, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49332701916946 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 5227539 (mod 8388608): B = 49333249273618 (mod 79164837199872), clock 43, endpoint 528005888156 + 847288609443 z. -/
def route740 : Chain :=
  ⟨⟨49333249273618, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49333249273618 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 5227588 (mod 8388608): B = 49333711695634 (mod 79164837199872), clock 43, endpoint 176003612462 + 282429536481 z. -/
def route741 : Chain :=
  ⟨⟨49333711695634, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49333711695634 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 5228073 (mod 8388608): B = 49338288729874 (mod 79164837199872), clock 43, endpoint 19557771284 + 31381059609 z. -/
def route742 : Chain :=
  ⟨⟨49338288729874, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49338288729874 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 5228656 (mod 8388608): B = 49343790608146 (mod 79164837199872), clock 43, endpoint 176039570126 + 282429536481 z. -/
def route743 : Chain :=
  ⟨⟨49343790608146, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49343790608146 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 5228866 (mod 8388608): B = 49345772416786 (mod 79164837199872), clock 43, endpoint 176046640454 + 282429536481 z. -/
def route744 : Chain :=
  ⟨⟨49345772416786, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49345772416786 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 5229163 (mod 8388608): B = 49348575260434 (mod 79164837199872), clock 43, endpoint 58685546639 + 94143178827 z. -/
def route745 : Chain :=
  ⟨⟨49348575260434, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49348575260434 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 5229179 (mod 8388608): B = 49348726255378 (mod 79164837199872), clock 43, endpoint 528171535820 + 847288609443 z. -/
def route746 : Chain :=
  ⟨⟨49348726255378, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49348726255378 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 5229225 (mod 8388608): B = 49349160365842 (mod 79164837199872), clock 43, endpoint 19562080817 + 31381059609 z. -/
def route747 : Chain :=
  ⟨⟨49349160365842, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49349160365842 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 5229547 (mod 8388608): B = 49352199139090 (mod 79164837199872), clock 43, endpoint 58689856172 + 94143178827 z. -/
def route748 : Chain :=
  ⟨⟨49352199139090, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49352199139090 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 5229673 (mod 8388608): B = 49353388224274 (mod 79164837199872), clock 43, endpoint 6521252249 + 10460353203 z. -/
def route749 : Chain :=
  ⟨⟨49353388224274, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49353388224274 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 5229955 (mod 8388608): B = 49356049510162 (mod 79164837199872), clock 43, endpoint 176083305149 + 282429536481 z. -/
def route750 : Chain :=
  ⟨⟨49356049510162, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49356049510162 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 5229970 (mod 8388608): B = 49356191067922 (mod 79164837199872), clock 43, endpoint 58694603393 + 94143178827 z. -/
def route751 : Chain :=
  ⟨⟨49356191067922, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49356191067922 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 5230242 (mod 8388608): B = 49358757981970 (mod 79164837199872), clock 43, endpoint 58697655977 + 94143178827 z. -/
def route752 : Chain :=
  ⟨⟨49358757981970, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49358757981970 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 5230285 (mod 8388608): B = 49359163780882 (mod 79164837199872), clock 43, endpoint 58698138557 + 94143178827 z. -/
def route753 : Chain :=
  ⟨⟨49359163780882, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49359163780882 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 5230608 (mod 8388608): B = 49362211991314 (mod 79164837199872), clock 43, endpoint 1584947614493 + 2541865828329 z. -/
def route754 : Chain :=
  ⟨⟨49362211991314, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49362211991314 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 5230763 (mod 8388608): B = 49363674754834 (mod 79164837199872), clock 43, endpoint 528331527227 + 847288609443 z. -/
def route755 : Chain :=
  ⟨⟨49363674754834, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49363674754834 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 5231135 (mod 8388608): B = 49367185387282 (mod 79164837199872), clock 43, endpoint 19569225962 + 31381059609 z. -/
def route756 : Chain :=
  ⟨⟨49367185387282, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49367185387282 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 5231870 (mod 8388608): B = 49374121717522 (mod 79164837199872), clock 43, endpoint 176147779799 + 282429536481 z. -/
def route757 : Chain :=
  ⟨⟨49374121717522, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49374121717522 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 5231996 (mod 8388608): B = 49375310802706 (mod 79164837199872), clock 43, endpoint 528456065984 + 847288609443 z. -/
def route758 : Chain :=
  ⟨⟨49375310802706, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49375310802706 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 5232379 (mod 8388608): B = 49378925244178 (mod 79164837199872), clock 43, endpoint 528494750774 + 847288609443 z. -/
def route759 : Chain :=
  ⟨⟨49378925244178, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49378925244178 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 5232461 (mod 8388608): B = 49379699093266 (mod 79164837199872), clock 43, endpoint 6524728805 + 10460353203 z. -/
def route760 : Chain :=
  ⟨⟨49379699093266, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49379699093266 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 5232609 (mod 8388608): B = 49381095796498 (mod 79164837199872), clock 43, endpoint 58724220206 + 94143178827 z. -/
def route761 : Chain :=
  ⟨⟨49381095796498, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49381095796498 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 5232736 (mod 8388608): B = 49382294318866 (mod 79164837199872), clock 43, endpoint 19575215165 + 31381059609 z. -/
def route762 : Chain :=
  ⟨⟨49382294318866, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49382294318866 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 5233088 (mod 8388608): B = 49385616207634 (mod 79164837199872), clock 43, endpoint 176188787696 + 282429536481 z. -/
def route763 : Chain :=
  ⟨⟨49385616207634, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49385616207634 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 5233169 (mod 8388608): B = 49386380619538 (mod 79164837199872), clock 43, endpoint 58730504942 + 94143178827 z. -/
def route764 : Chain :=
  ⟨⟨49386380619538, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49386380619538 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 5233369 (mod 8388608): B = 49388268056338 (mod 79164837199872), clock 43, endpoint 19577583164 + 31381059609 z. -/
def route765 : Chain :=
  ⟨⟨49388268056338, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49388268056338 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 5233440 (mod 8388608): B = 49388938096402 (mod 79164837199872), clock 43, endpoint 176200638911 + 282429536481 z. -/
def route766 : Chain :=
  ⟨⟨49388938096402, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49388938096402 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 5233479 (mod 8388608): B = 49389306146578 (mod 79164837199872), clock 43, endpoint 58733983991 + 94143178827 z. -/
def route767 : Chain :=
  ⟨⟨49389306146578, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49389306146578 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 5233739 (mod 8388608): B = 49391759814418 (mod 79164837199872), clock 43, endpoint 176210705711 + 282429536481 z. -/
def route768 : Chain :=
  ⟨⟨49391759814418, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49391759814418 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 5233825 (mod 8388608): B = 49392571412242 (mod 79164837199872), clock 43, endpoint 528640803533 + 847288609443 z. -/
def route769 : Chain :=
  ⟨⟨49392571412242, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49392571412242 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 5234543 (mod 8388608): B = 49399347310354 (mod 79164837199872), clock 43, endpoint 58745924993 + 94143178827 z. -/
def route770 : Chain :=
  ⟨⟨49399347310354, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49399347310354 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 5234791 (mod 8388608): B = 49401687731986 (mod 79164837199872), clock 43, endpoint 6527634248 + 10460353203 z. -/
def route771 : Chain :=
  ⟨⟨49401687731986, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49401687731986 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 5234807 (mod 8388608): B = 49401838726930 (mod 79164837199872), clock 43, endpoint 528739990121 + 847288609443 z. -/
def route772 : Chain :=
  ⟨⟨49401838726930, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49401838726930 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 5235152 (mod 8388608): B = 49405094555410 (mod 79164837199872), clock 43, endpoint 58752759638 + 94143178827 z. -/
def route773 : Chain :=
  ⟨⟨49405094555410, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49405094555410 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 5235156 (mod 8388608): B = 49405132304146 (mod 79164837199872), clock 43, endpoint 528775240751 + 847288609443 z. -/
def route774 : Chain :=
  ⟨⟨49405132304146, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49405132304146 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 5235316 (mod 8388608): B = 49406642253586 (mod 79164837199872), clock 43, endpoint 176263800500 + 282429536481 z. -/
def route775 : Chain :=
  ⟨⟨49406642253586, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49406642253586 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 5235549 (mod 8388608): B = 49408841117458 (mod 79164837199872), clock 43, endpoint 176271645197 + 282429536481 z. -/
def route776 : Chain :=
  ⟨⟨49408841117458, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49408841117458 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 5235975 (mod 8388608): B = 49412861357842 (mod 79164837199872), clock 43, endpoint 6529110662 + 10460353203 z. -/
def route777 : Chain :=
  ⟨⟨49412861357842, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49412861357842 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 5236663 (mod 8388608): B = 49419354140434 (mod 79164837199872), clock 43, endpoint 176309151599 + 282429536481 z. -/
def route778 : Chain :=
  ⟨⟨49419354140434, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49419354140434 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 5236848 (mod 8388608): B = 49421100019474 (mod 79164837199872), clock 43, endpoint 176315380220 + 282429536481 z. -/
def route779 : Chain :=
  ⟨⟨49421100019474, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49421100019474 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 5236946 (mod 8388608): B = 49422024863506 (mod 79164837199872), clock 43, endpoint 528956039117 + 847288609443 z. -/
def route780 : Chain :=
  ⟨⟨49422024863506, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49422024863506 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 5237437 (mod 8388608): B = 49426658520850 (mod 79164837199872), clock 43, endpoint 19592801201 + 31381059609 z. -/
def route781 : Chain :=
  ⟨⟨49426658520850, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49426658520850 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 5238493 (mod 8388608): B = 49436624187154 (mod 79164837199872), clock 43, endpoint 58790254817 + 94143178827 z. -/
def route782 : Chain :=
  ⟨⟨49436624187154, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49436624187154 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 5238507 (mod 8388608): B = 49436756307730 (mod 79164837199872), clock 43, endpoint 1587341122238 + 2541865828329 z. -/
def route783 : Chain :=
  ⟨⟨49436756307730, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49436756307730 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 5238814 (mod 8388608): B = 49439653523218 (mod 79164837199872), clock 43, endpoint 529144715846 + 847288609443 z. -/
def route784 : Chain :=
  ⟨⟨49439653523218, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49439653523218 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 5238944 (mod 8388608): B = 49440880357138 (mod 79164837199872), clock 43, endpoint 58795316273 + 94143178827 z. -/
def route785 : Chain :=
  ⟨⟨49440880357138, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49440880357138 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 5238946 (mod 8388608): B = 49440899231506 (mod 79164837199872), clock 43, endpoint 58795338719 + 94143178827 z. -/
def route786 : Chain :=
  ⟨⟨49440899231506, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49440899231506 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 5238948 (mod 8388608): B = 49440918105874 (mod 79164837199872), clock 43, endpoint 176386083491 + 282429536481 z. -/
def route787 : Chain :=
  ⟨⟨49440918105874, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49440918105874 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 5239108 (mod 8388608): B = 49442428055314 (mod 79164837199872), clock 43, endpoint 529174411220 + 847288609443 z. -/
def route788 : Chain :=
  ⟨⟨49442428055314, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49442428055314 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 5239166 (mod 8388608): B = 49442975411986 (mod 79164837199872), clock 43, endpoint 529180269491 + 847288609443 z. -/
def route789 : Chain :=
  ⟨⟨49442975411986, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49442975411986 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 5239398 (mod 8388608): B = 49445164838674 (mod 79164837199872), clock 43, endpoint 58800411398 + 94143178827 z. -/
def route790 : Chain :=
  ⟨⟨49445164838674, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49445164838674 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 5239455 (mod 8388608): B = 49445702758162 (mod 79164837199872), clock 43, endpoint 19600350365 + 31381059609 z. -/
def route791 : Chain :=
  ⟨⟨49445702758162, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49445702758162 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 5239492 (mod 8388608): B = 49446051933970 (mod 79164837199872), clock 43, endpoint 529213197014 + 847288609443 z. -/
def route792 : Chain :=
  ⟨⟨49446051933970, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49446051933970 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 5239538 (mod 8388608): B = 49446486044434 (mod 79164837199872), clock 43, endpoint 58801982582 + 94143178827 z. -/
def route793 : Chain :=
  ⟨⟨49446486044434, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49446486044434 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 5239711 (mod 8388608): B = 49448118677266 (mod 79164837199872), clock 43, endpoint 58803924116 + 94143178827 z. -/
def route794 : Chain :=
  ⟨⟨49448118677266, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49448118677266 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 5239778 (mod 8388608): B = 49448750968594 (mod 79164837199872), clock 43, endpoint 529242084353 + 847288609443 z. -/
def route795 : Chain :=
  ⟨⟨49448750968594, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49448750968594 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 5240097 (mod 8388608): B = 49451761430290 (mod 79164837199872), clock 43, endpoint 176424768281 + 282429536481 z. -/
def route796 : Chain :=
  ⟨⟨49451761430290, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49451761430290 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 5240342 (mod 8388608): B = 49454073540370 (mod 79164837199872), clock 43, endpoint 529299050987 + 847288609443 z. -/
def route797 : Chain :=
  ⟨⟨49454073540370, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49454073540370 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 5240646 (mod 8388608): B = 49456942444306 (mod 79164837199872), clock 43, endpoint 176443252136 + 282429536481 z. -/
def route798 : Chain :=
  ⟨⟨49456942444306, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49456942444306 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 5240787 (mod 8388608): B = 49458273087250 (mod 79164837199872), clock 43, endpoint 529343998067 + 847288609443 z. -/
def route799 : Chain :=
  ⟨⟨49458273087250, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49458273087250 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 5241060 (mod 8388608): B = 49460849438482 (mod 79164837199872), clock 43, endpoint 176457190781 + 282429536481 z. -/
def route800 : Chain :=
  ⟨⟨49460849438482, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49460849438482 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 5241176 (mod 8388608): B = 49461944151826 (mod 79164837199872), clock 43, endpoint 176461096295 + 282429536481 z. -/
def route801 : Chain :=
  ⟨⟨49461944151826, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49461944151826 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 5241648 (mod 8388608): B = 49466398502674 (mod 79164837199872), clock 43, endpoint 19608554189 + 31381059609 z. -/
def route802 : Chain :=
  ⟨⟨49466398502674, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49466398502674 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 5241799 (mod 8388608): B = 49467823517458 (mod 79164837199872), clock 43, endpoint 58827357200 + 94143178827 z. -/
def route803 : Chain :=
  ⟨⟨49467823517458, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49467823517458 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 5241873 (mod 8388608): B = 49468521869074 (mod 79164837199872), clock 43, endpoint 176484563048 + 282429536481 z. -/
def route804 : Chain :=
  ⟨⟨49468521869074, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49468521869074 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 5242129 (mod 8388608): B = 49470937788178 (mod 79164837199872), clock 43, endpoint 176493182114 + 282429536481 z. -/
def route805 : Chain :=
  ⟨⟨49470937788178, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49470937788178 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 5242702 (mod 8388608): B = 49476345294610 (mod 79164837199872), clock 43, endpoint 529537422017 + 847288609443 z. -/
def route806 : Chain :=
  ⟨⟨49476345294610, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49476345294610 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 5242721 (mod 8388608): B = 49476524601106 (mod 79164837199872), clock 43, endpoint 176513113703 + 282429536481 z. -/
def route807 : Chain :=
  ⟨⟨49476524601106, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49476524601106 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 5242810 (mod 8388608): B = 49477364510482 (mod 79164837199872), clock 43, endpoint 58838703392 + 94143178827 z. -/
def route808 : Chain :=
  ⟨⟨49477364510482, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49477364510482 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 5243146 (mod 8388608): B = 49480535404306 (mod 79164837199872), clock 43, endpoint 6538052693 + 10460353203 z. -/
def route809 : Chain :=
  ⟨⟨49480535404306, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49480535404306 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 5243243 (mod 8388608): B = 49481450811154 (mod 79164837199872), clock 43, endpoint 176530688516 + 282429536481 z. -/
def route810 : Chain :=
  ⟨⟨49481450811154, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49481450811154 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 5243380 (mod 8388608): B = 49482743705362 (mod 79164837199872), clock 43, endpoint 1588817709551 + 2541865828329 z. -/
def route811 : Chain :=
  ⟨⟨49482743705362, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49482743705362 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 5243451 (mod 8388608): B = 49483413745426 (mod 79164837199872), clock 43, endpoint 176537691506 + 282429536481 z. -/
def route812 : Chain :=
  ⟨⟨49483413745426, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49483413745426 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 5243599 (mod 8388608): B = 49484810448658 (mod 79164837199872), clock 43, endpoint 19615852712 + 31381059609 z. -/
def route813 : Chain :=
  ⟨⟨49484810448658, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49484810448658 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 5243997 (mod 8388608): B = 49488566447890 (mod 79164837199872), clock 43, endpoint 58852024787 + 94143178827 z. -/
def route814 : Chain :=
  ⟨⟨49488566447890, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49488566447890 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 5244619 (mod 8388608): B = 49494436376338 (mod 79164837199872), clock 43, endpoint 58859005331 + 94143178827 z. -/
def route815 : Chain :=
  ⟨⟨49494436376338, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49494436376338 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 5244758 (mod 8388608): B = 49495748144914 (mod 79164837199872), clock 43, endpoint 58860565292 + 94143178827 z. -/
def route816 : Chain :=
  ⟨⟨49495748144914, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49495748144914 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 5244855 (mod 8388608): B = 49496663551762 (mod 79164837199872), clock 43, endpoint 176584961693 + 282429536481 z. -/
def route817 : Chain :=
  ⟨⟨49496663551762, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49496663551762 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 5245121 (mod 8388608): B = 49499173842706 (mod 79164837199872), clock 43, endpoint 1589345256962 + 2541865828329 z. -/
def route818 : Chain :=
  ⟨⟨49499173842706, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49499173842706 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 5245165 (mod 8388608): B = 49499589078802 (mod 79164837199872), clock 43, endpoint 19621710983 + 31381059609 z. -/
def route819 : Chain :=
  ⟨⟨49499589078802, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49499589078802 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 5245294 (mod 8388608): B = 49500806475538 (mod 79164837199872), clock 43, endpoint 529799226128 + 847288609443 z. -/
def route820 : Chain :=
  ⟨⟨49500806475538, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49500806475538 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 5245663 (mod 8388608): B = 49504288796434 (mod 79164837199872), clock 43, endpoint 58870721873 + 94143178827 z. -/
def route821 : Chain :=
  ⟨⟨49504288796434, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49504288796434 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 5245757 (mod 8388608): B = 49505175891730 (mod 79164837199872), clock 43, endpoint 19623925604 + 31381059609 z. -/
def route822 : Chain :=
  ⟨⟨49505175891730, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49505175891730 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 5246034 (mod 8388608): B = 49507789991698 (mod 79164837199872), clock 43, endpoint 19624961837 + 31381059609 z. -/
def route823 : Chain :=
  ⟨⟨49507789991698, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49507789991698 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 5246257 (mod 8388608): B = 49509894483730 (mod 79164837199872), clock 43, endpoint 58877388182 + 94143178827 z. -/
def route824 : Chain :=
  ⟨⟨49509894483730, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49509894483730 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 5246642 (mod 8388608): B = 49513527799570 (mod 79164837199872), clock 43, endpoint 58881708938 + 94143178827 z. -/
def route825 : Chain :=
  ⟨⟨49513527799570, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49513527799570 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 5246731 (mod 8388608): B = 49514367708946 (mod 79164837199872), clock 43, endpoint 19627569254 + 31381059609 z. -/
def route826 : Chain :=
  ⟨⟨49514367708946, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49514367708946 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 5246742 (mod 8388608): B = 49514471517970 (mod 79164837199872), clock 43, endpoint 58882831211 + 94143178827 z. -/
def route827 : Chain :=
  ⟨⟨49514471517970, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49514471517970 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 5246896 (mod 8388608): B = 49515924844306 (mod 79164837199872), clock 43, endpoint 1589883106844 + 2541865828329 z. -/
def route828 : Chain :=
  ⟨⟨49515924844306, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49515924844306 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 5247231 (mod 8388608): B = 49519086300946 (mod 79164837199872), clock 43, endpoint 58888319132 + 94143178827 z. -/
def route829 : Chain :=
  ⟨⟨49519086300946, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49519086300946 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 5247518 (mod 8388608): B = 49521794772754 (mod 79164837199872), clock 43, endpoint 530023860521 + 847288609443 z. -/
def route830 : Chain :=
  ⟨⟨49521794772754, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49521794772754 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 5247680 (mod 8388608): B = 49523323596562 (mod 79164837199872), clock 43, endpoint 530040223280 + 847288609443 z. -/
def route831 : Chain :=
  ⟨⟨49523323596562, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49523323596562 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 5247750 (mod 8388608): B = 49523984199442 (mod 79164837199872), clock 43, endpoint 530047293608 + 847288609443 z. -/
def route832 : Chain :=
  ⟨⟨49523984199442, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49523984199442 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 5247891 (mod 8388608): B = 49525314842386 (mod 79164837199872), clock 43, endpoint 58895726141 + 94143178827 z. -/
def route833 : Chain :=
  ⟨⟨49525314842386, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49525314842386 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 5248189 (mod 8388608): B = 49528127123218 (mod 79164837199872), clock 43, endpoint 176697211556 + 282429536481 z. -/
def route834 : Chain :=
  ⟨⟨49528127123218, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49528127123218 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 5249586 (mod 8388608): B = 49541310869266 (mod 79164837199872), clock 43, endpoint 19638249563 + 31381059609 z. -/
def route835 : Chain :=
  ⟨⟨49541310869266, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49541310869266 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 5249771 (mod 8388608): B = 49543056748306 (mod 79164837199872), clock 43, endpoint 58916824895 + 94143178827 z. -/
def route836 : Chain :=
  ⟨⟨49543056748306, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49543056748306 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 5250064 (mod 8388608): B = 49545821843218 (mod 79164837199872), clock 43, endpoint 1590843055259 + 2541865828329 z. -/
def route837 : Chain :=
  ⟨⟨49545821843218, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49545821843218 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 5250430 (mod 8388608): B = 49549275852562 (mod 79164837199872), clock 43, endpoint 530317986131 + 847288609443 z. -/
def route838 : Chain :=
  ⟨⟨49549275852562, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49549275852562 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 5250455 (mod 8388608): B = 49549511782162 (mod 79164837199872), clock 43, endpoint 19641500417 + 31381059609 z. -/
def route839 : Chain :=
  ⟨⟨49549511782162, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49549511782162 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 5250472 (mod 8388608): B = 49549672214290 (mod 79164837199872), clock 43, endpoint 530322228326 + 847288609443 z. -/
def route840 : Chain :=
  ⟨⟨49549672214290, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49549672214290 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 5250494 (mod 8388608): B = 49549879832338 (mod 79164837199872), clock 43, endpoint 176774816810 + 282429536481 z. -/
def route841 : Chain :=
  ⟨⟨49549879832338, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49549879832338 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 5250624 (mod 8388608): B = 49551106666258 (mod 79164837199872), clock 43, endpoint 176779193681 + 282429536481 z. -/
def route842 : Chain :=
  ⟨⟨49551106666258, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49551106666258 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 5250894 (mod 8388608): B = 49553654705938 (mod 79164837199872), clock 43, endpoint 530364852299 + 847288609443 z. -/
def route843 : Chain :=
  ⟨⟨49553654705938, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49553654705938 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 5251303 (mod 8388608): B = 49557514514194 (mod 79164837199872), clock 43, endpoint 58934018135 + 94143178827 z. -/
def route844 : Chain :=
  ⟨⟨49557514514194, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49557514514194 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 5251527 (mod 8388608): B = 49559628443410 (mod 79164837199872), clock 43, endpoint 176809596086 + 282429536481 z. -/
def route845 : Chain :=
  ⟨⟨49559628443410, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49559628443410 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 5251563 (mod 8388608): B = 49559968182034 (mod 79164837199872), clock 43, endpoint 176810808143 + 282429536481 z. -/
def route846 : Chain :=
  ⟨⟨49559968182034, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49559968182034 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 5251840 (mod 8388608): B = 49562582282002 (mod 79164837199872), clock 43, endpoint 176820134240 + 282429536481 z. -/
def route847 : Chain :=
  ⟨⟨49562582282002, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49562582282002 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 5251875 (mod 8388608): B = 49562912583442 (mod 79164837199872), clock 43, endpoint 176821312628 + 282429536481 z. -/
def route848 : Chain :=
  ⟨⟨49562912583442, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49562912583442 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 5251922 (mod 8388608): B = 49563356131090 (mod 79164837199872), clock 43, endpoint 19646988338 + 31381059609 z. -/
def route849 : Chain :=
  ⟨⟨49563356131090, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49563356131090 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 5251954 (mod 8388608): B = 49563658120978 (mod 79164837199872), clock 43, endpoint 19647108047 + 31381059609 z. -/
def route850 : Chain :=
  ⟨⟨49563658120978, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49563658120978 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 5252075 (mod 8388608): B = 49564800020242 (mod 79164837199872), clock 43, endpoint 58942682093 + 94143178827 z. -/
def route851 : Chain :=
  ⟨⟨49564800020242, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49564800020242 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 5252130 (mod 8388608): B = 49565319065362 (mod 79164837199872), clock 43, endpoint 176829898025 + 282429536481 z. -/
def route852 : Chain :=
  ⟨⟨49565319065362, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49565319065362 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 5252164 (mod 8388608): B = 49565639929618 (mod 79164837199872), clock 43, endpoint 1591479384698 + 2541865828329 z. -/
def route853 : Chain :=
  ⟨⟨49565639929618, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49565639929618 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 5252478 (mod 8388608): B = 49568603205394 (mod 79164837199872), clock 43, endpoint 176841614567 + 282429536481 z. -/
def route854 : Chain :=
  ⟨⟨49568603205394, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49568603205394 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 5252696 (mod 8388608): B = 49570660511506 (mod 79164837199872), clock 43, endpoint 58949651414 + 94143178827 z. -/
def route855 : Chain :=
  ⟨⟨49570660511506, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49570660511506 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 5252753 (mod 8388608): B = 49571198430994 (mod 79164837199872), clock 43, endpoint 19650097037 + 31381059609 z. -/
def route856 : Chain :=
  ⟨⟨49571198430994, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49571198430994 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 5252829 (mod 8388608): B = 49571915656978 (mod 79164837199872), clock 43, endpoint 19650381347 + 31381059609 z. -/
def route857 : Chain :=
  ⟨⟨49571915656978, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49571915656978 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 5253616 (mod 8388608): B = 49579342720786 (mod 79164837199872), clock 43, endpoint 176879929007 + 282429536481 z. -/
def route858 : Chain :=
  ⟨⟨49579342720786, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49579342720786 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 5253632 (mod 8388608): B = 49579493715730 (mod 79164837199872), clock 43, endpoint 4775772627839 + 7625597484987 z. -/
def route859 : Chain :=
  ⟨⟨49579493715730, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49579493715730 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 5253760 (mod 8388608): B = 49580701675282 (mod 79164837199872), clock 43, endpoint 530654331692 + 847288609443 z. -/
def route860 : Chain :=
  ⟨⟨49580701675282, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49580701675282 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 5253940 (mod 8388608): B = 49582400368402 (mod 79164837199872), clock 43, endpoint 176890837511 + 282429536481 z. -/
def route861 : Chain :=
  ⟨⟨49582400368402, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49582400368402 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 5254610 (mod 8388608): B = 49588723281682 (mod 79164837199872), clock 43, endpoint 58971131741 + 94143178827 z. -/
def route862 : Chain :=
  ⟨⟨49588723281682, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49588723281682 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 5254642 (mod 8388608): B = 49589025271570 (mod 79164837199872), clock 43, endpoint 530743417814 + 847288609443 z. -/
def route863 : Chain :=
  ⟨⟨49589025271570, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49589025271570 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 5254660 (mod 8388608): B = 49589195140882 (mod 79164837199872), clock 43, endpoint 176915078633 + 282429536481 z. -/
def route864 : Chain :=
  ⟨⟨49589195140882, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49589195140882 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 5255263 (mod 8388608): B = 49594885762834 (mod 79164837199872), clock 43, endpoint 6553162244 + 10460353203 z. -/
def route865 : Chain :=
  ⟨⟨49594885762834, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49594885762834 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 5255531 (mod 8388608): B = 49597414928146 (mod 79164837199872), clock 43, endpoint 176944403657 + 282429536481 z. -/
def route866 : Chain :=
  ⟨⟨49597414928146, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49597414928146 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 5255636 (mod 8388608): B = 49598405832466 (mod 79164837199872), clock 43, endpoint 1592531449373 + 2541865828329 z. -/
def route867 : Chain :=
  ⟨⟨49598405832466, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49598405832466 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 5255984 (mod 8388608): B = 49601689972498 (mod 79164837199872), clock 43, endpoint 176959655363 + 282429536481 z. -/
def route868 : Chain :=
  ⟨⟨49601689972498, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49601689972498 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 5256095 (mod 8388608): B = 49602737499922 (mod 79164837199872), clock 43, endpoint 19662599171 + 31381059609 z. -/
def route869 : Chain :=
  ⟨⟨49602737499922, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49602737499922 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 5256178 (mod 8388608): B = 49603520786194 (mod 79164837199872), clock 43, endpoint 58988729000 + 94143178827 z. -/
def route870 : Chain :=
  ⟨⟨49603520786194, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49603520786194 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 5256278 (mod 8388608): B = 49604464504594 (mod 79164837199872), clock 43, endpoint 530908661459 + 847288609443 z. -/
def route871 : Chain :=
  ⟨⟨49604464504594, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49604464504594 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 5256446 (mod 8388608): B = 49606049951506 (mod 79164837199872), clock 43, endpoint 1592776890731 + 2541865828329 z. -/
def route872 : Chain :=
  ⟨⟨49606049951506, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49606049951506 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 5256687 (mod 8388608): B = 49608324312850 (mod 79164837199872), clock 43, endpoint 19664813792 + 31381059609 z. -/
def route873 : Chain :=
  ⟨⟨49608324312850, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49608324312850 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 5256835 (mod 8388608): B = 49609721016082 (mod 79164837199872), clock 43, endpoint 530964921062 + 847288609443 z. -/
def route874 : Chain :=
  ⟨⟨49609721016082, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49609721016082 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 5256942 (mod 8388608): B = 49610730794770 (mod 79164837199872), clock 43, endpoint 58997303174 + 94143178827 z. -/
def route875 : Chain :=
  ⟨⟨49610730794770, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49610730794770 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 5257220 (mod 8388608): B = 49613354331922 (mod 79164837199872), clock 43, endpoint 59000423096 + 94143178827 z. -/
def route876 : Chain :=
  ⟨⟨49613354331922, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49613354331922 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 5257392 (mod 8388608): B = 49614977527570 (mod 79164837199872), clock 43, endpoint 531021180665 + 847288609443 z. -/
def route877 : Chain :=
  ⟨⟨49614977527570, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49614977527570 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 5257411 (mod 8388608): B = 49615156834066 (mod 79164837199872), clock 43, endpoint 531023099753 + 847288609443 z. -/
def route878 : Chain :=
  ⟨⟨49615156834066, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49615156834066 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 5257870 (mod 8388608): B = 49619488501522 (mod 79164837199872), clock 43, endpoint 6556413098 + 10460353203 z. -/
def route879 : Chain :=
  ⟨⟨49619488501522, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49619488501522 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 5257881 (mod 8388608): B = 49619592310546 (mod 79164837199872), clock 43, endpoint 531070571954 + 847288609443 z. -/
def route880 : Chain :=
  ⟨⟨49619592310546, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49619592310546 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 5257898 (mod 8388608): B = 49619752742674 (mod 79164837199872), clock 43, endpoint 177024096344 + 282429536481 z. -/
def route881 : Chain :=
  ⟨⟨49619752742674, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49619752742674 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 5258281 (mod 8388608): B = 49623367184146 (mod 79164837199872), clock 43, endpoint 177036991274 + 282429536481 z. -/
def route882 : Chain :=
  ⟨⟨49623367184146, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49623367184146 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 5258434 (mod 8388608): B = 49624811073298 (mod 79164837199872), clock 43, endpoint 19671349169 + 31381059609 z. -/
def route883 : Chain :=
  ⟨⟨49624811073298, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49624811073298 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 5258441 (mod 8388608): B = 49624877133586 (mod 79164837199872), clock 43, endpoint 59014126064 + 94143178827 z. -/
def route884 : Chain :=
  ⟨⟨49624877133586, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49624877133586 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 5258810 (mod 8388608): B = 49628359454482 (mod 79164837199872), clock 43, endpoint 19672755752 + 31381059609 z. -/
def route885 : Chain :=
  ⟨⟨49628359454482, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49628359454482 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 5259518 (mod 8388608): B = 49635040980754 (mod 79164837199872), clock 43, endpoint 59026212956 + 94143178827 z. -/
def route886 : Chain :=
  ⟨⟨49635040980754, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49635040980754 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 5259905 (mod 8388608): B = 49638693170962 (mod 79164837199872), clock 43, endpoint 59030556158 + 94143178827 z. -/
def route887 : Chain :=
  ⟨⟨49638693170962, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49638693170962 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 5260067 (mod 8388608): B = 49640221994770 (mod 79164837199872), clock 43, endpoint 177097122722 + 282429536481 z. -/
def route888 : Chain :=
  ⟨⟨49640221994770, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49640221994770 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 5260404 (mod 8388608): B = 49643402325778 (mod 79164837199872), clock 43, endpoint 177108468914 + 282429536481 z. -/
def route889 : Chain :=
  ⟨⟨49643402325778, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49643402325778 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 5260667 (mod 8388608): B = 49645884305170 (mod 79164837199872), clock 43, endpoint 59039107886 + 94143178827 z. -/
def route890 : Chain :=
  ⟨⟨49645884305170, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49645884305170 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 5261003 (mod 8388608): B = 49649055198994 (mod 79164837199872), clock 43, endpoint 19680959576 + 31381059609 z. -/
def route891 : Chain :=
  ⟨⟨49649055198994, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49649055198994 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 5261300 (mod 8388608): B = 49651858042642 (mod 79164837199872), clock 43, endpoint 1594247720780 + 2541865828329 z. -/
def route892 : Chain :=
  ⟨⟨49651858042642, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49651858042642 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 5261665 (mod 8388608): B = 49655302614802 (mod 79164837199872), clock 43, endpoint 19683436061 + 31381059609 z. -/
def route893 : Chain :=
  ⟨⟨49655302614802, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49655302614802 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 5262633 (mod 8388608): B = 49664437808914 (mod 79164837199872), clock 43, endpoint 177183515387 + 282429536481 z. -/
def route894 : Chain :=
  ⟨⟨49664437808914, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49664437808914 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 5262804 (mod 8388608): B = 49666051567378 (mod 79164837199872), clock 43, endpoint 531567817955 + 847288609443 z. -/
def route895 : Chain :=
  ⟨⟨49666051567378, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49666051567378 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 5262849 (mod 8388608): B = 49666476240658 (mod 79164837199872), clock 43, endpoint 19687865303 + 31381059609 z. -/
def route896 : Chain :=
  ⟨⟨49666476240658, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49666476240658 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 5262852 (mod 8388608): B = 49666504552210 (mod 79164837199872), clock 43, endpoint 177190888727 + 282429536481 z. -/
def route897 : Chain :=
  ⟨⟨49666504552210, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49666504552210 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 5263156 (mod 8388608): B = 49669373456146 (mod 79164837199872), clock 43, endpoint 531603371600 + 847288609443 z. -/
def route898 : Chain :=
  ⟨⟨49669373456146, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49669373456146 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 5263371 (mod 8388608): B = 49671402450706 (mod 79164837199872), clock 43, endpoint 19689818060 + 31381059609 z. -/
def route899 : Chain :=
  ⟨⟨49671402450706, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49671402450706 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 5263521 (mod 8388608): B = 49672818028306 (mod 79164837199872), clock 43, endpoint 59071137590 + 94143178827 z. -/
def route900 : Chain :=
  ⟨⟨49672818028306, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49672818028306 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 5263522 (mod 8388608): B = 49672827465490 (mod 79164837199872), clock 43, endpoint 59071148813 + 94143178827 z. -/
def route901 : Chain :=
  ⟨⟨49672827465490, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49672827465490 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 5264059 (mod 8388608): B = 49677895233298 (mod 79164837199872), clock 43, endpoint 1595083736468 + 2541865828329 z. -/
def route902 : Chain :=
  ⟨⟨49677895233298, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49677895233298 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 5264350 (mod 8388608): B = 49680641453842 (mod 79164837199872), clock 43, endpoint 531723971180 + 847288609443 z. -/
def route903 : Chain :=
  ⟨⟨49680641453842, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49680641453842 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 5264670 (mod 8388608): B = 49683661352722 (mod 79164837199872), clock 43, endpoint 59084032520 + 94143178827 z. -/
def route904 : Chain :=
  ⟨⟨49683661352722, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49683661352722 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 5265088 (mod 8388608): B = 49687606095634 (mod 79164837199872), clock 43, endpoint 59088723626 + 94143178827 z. -/
def route905 : Chain :=
  ⟨⟨49687606095634, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49687606095634 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 5265281 (mod 8388608): B = 49689427472146 (mod 79164837199872), clock 43, endpoint 177272668847 + 282429536481 z. -/
def route906 : Chain :=
  ⟨⟨49689427472146, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49689427472146 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 5265399 (mod 8388608): B = 49690541059858 (mod 79164837199872), clock 43, endpoint 531829925084 + 847288609443 z. -/
def route907 : Chain :=
  ⟨⟨49690541059858, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49690541059858 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 5265472 (mod 8388608): B = 49691229974290 (mod 79164837199872), clock 43, endpoint 59093033159 + 94143178827 z. -/
def route908 : Chain :=
  ⟨⟨49691229974290, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49691229974290 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 5265520 (mod 8388608): B = 49691682959122 (mod 79164837199872), clock 43, endpoint 14359737959489 + 22876792454961 z. -/
def route909 : Chain :=
  ⟨⟨49691682959122, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49691682959122 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 5265700 (mod 8388608): B = 49693381652242 (mod 79164837199872), clock 43, endpoint 531860327489 + 847288609443 z. -/
def route910 : Chain :=
  ⟨⟨49693381652242, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49693381652242 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 5265981 (mod 8388608): B = 49696033500946 (mod 79164837199872), clock 43, endpoint 19699581845 + 31381059609 z. -/
def route911 : Chain :=
  ⟨⟨49696033500946, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49696033500946 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 5266163 (mod 8388608): B = 49697751068434 (mod 79164837199872), clock 43, endpoint 177302364218 + 282429536481 z. -/
def route912 : Chain :=
  ⟨⟨49697751068434, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49697751068434 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 5266237 (mod 8388608): B = 49698449420050 (mod 79164837199872), clock 43, endpoint 59101618556 + 94143178827 z. -/
def route913 : Chain :=
  ⟨⟨49698449420050, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49698449420050 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 5266654 (mod 8388608): B = 49702384725778 (mod 79164837199872), clock 43, endpoint 59106298439 + 94143178827 z. -/
def route914 : Chain :=
  ⟨⟨49702384725778, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49702384725778 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 5266922 (mod 8388608): B = 49704913891090 (mod 79164837199872), clock 43, endpoint 6567700682 + 10460353203 z. -/
def route915 : Chain :=
  ⟨⟨49704913891090, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49704913891090 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 5266971 (mod 8388608): B = 49705376313106 (mod 79164837199872), clock 43, endpoint 59109856049 + 94143178827 z. -/
def route916 : Chain :=
  ⟨⟨49705376313106, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49705376313106 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 5267143 (mod 8388608): B = 49706999508754 (mod 79164837199872), clock 43, endpoint 59111786360 + 94143178827 z. -/
def route917 : Chain :=
  ⟨⟨49706999508754, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49706999508754 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 5267629 (mod 8388608): B = 49711585980178 (mod 79164837199872), clock 43, endpoint 59117240612 + 94143178827 z. -/
def route918 : Chain :=
  ⟨⟨49711585980178, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49711585980178 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 5268152 (mod 8388608): B = 49716521627410 (mod 79164837199872), clock 43, endpoint 59123110106 + 94143178827 z. -/
def route919 : Chain :=
  ⟨⟨49716521627410, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49716521627410 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 5268276 (mod 8388608): B = 49717691838226 (mod 79164837199872), clock 43, endpoint 532120515527 + 847288609443 z. -/
def route920 : Chain :=
  ⟨⟨49717691838226, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49717691838226 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 5268360 (mod 8388608): B = 49718484561682 (mod 79164837199872), clock 43, endpoint 59125444436 + 94143178827 z. -/
def route921 : Chain :=
  ⟨⟨49718484561682, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49718484561682 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 5268383 (mod 8388608): B = 49718701616914 (mod 79164837199872), clock 43, endpoint 6569522507 + 10460353203 z. -/
def route922 : Chain :=
  ⟨⟨49718701616914, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49718701616914 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 5268944 (mod 8388608): B = 49723995877138 (mod 79164837199872), clock 43, endpoint 177395995550 + 282429536481 z. -/
def route923 : Chain :=
  ⟨⟨49723995877138, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49723995877138 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 5269290 (mod 8388608): B = 49727261142802 (mod 79164837199872), clock 43, endpoint 6570653510 + 10460353203 z. -/
def route924 : Chain :=
  ⟨⟨49727261142802, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49727261142802 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 5269336 (mod 8388608): B = 49727695253266 (mod 79164837199872), clock 43, endpoint 59136397832 + 94143178827 z. -/
def route925 : Chain :=
  ⟨⟨49727695253266, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49727695253266 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 5269611 (mod 8388608): B = 49730290478866 (mod 79164837199872), clock 43, endpoint 532255356767 + 847288609443 z. -/
def route926 : Chain :=
  ⟨⟨49730290478866, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49730290478866 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 5269791 (mod 8388608): B = 49731989171986 (mod 79164837199872), clock 43, endpoint 59141504180 + 94143178827 z. -/
def route927 : Chain :=
  ⟨⟨49731989171986, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49731989171986 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 5269982 (mod 8388608): B = 49733791674130 (mod 79164837199872), clock 43, endpoint 532292829500 + 847288609443 z. -/
def route928 : Chain :=
  ⟨⟨49733791674130, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49733791674130 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 5270588 (mod 8388608): B = 49739510607634 (mod 79164837199872), clock 43, endpoint 59150448704 + 94143178827 z. -/
def route929 : Chain :=
  ⟨⟨49739510607634, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49739510607634 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 5270744 (mod 8388608): B = 49740982808338 (mod 79164837199872), clock 43, endpoint 532369795061 + 847288609443 z. -/
def route930 : Chain :=
  ⟨⟨49740982808338, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49740982808338 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 5270943 (mod 8388608): B = 49742860807954 (mod 79164837199872), clock 43, endpoint 59154432779 + 94143178827 z. -/
def route931 : Chain :=
  ⟨⟨49742860807954, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49742860807954 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 5271039 (mod 8388608): B = 49743766777618 (mod 79164837199872), clock 43, endpoint 532399591442 + 847288609443 z. -/
def route932 : Chain :=
  ⟨⟨49743766777618, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49743766777618 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 5271282 (mod 8388608): B = 49746060013330 (mod 79164837199872), clock 43, endpoint 532424135576 + 847288609443 z. -/
def route933 : Chain :=
  ⟨⟨49746060013330, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49746060013330 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 5271827 (mod 8388608): B = 49751203278610 (mod 79164837199872), clock 43, endpoint 532479183122 + 847288609443 z. -/
def route934 : Chain :=
  ⟨⟨49751203278610, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49751203278610 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 5272118 (mod 8388608): B = 49753949499154 (mod 79164837199872), clock 43, endpoint 532508575484 + 847288609443 z. -/
def route935 : Chain :=
  ⟨⟨49753949499154, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49753949499154 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 5272329 (mod 8388608): B = 49755940744978 (mod 79164837199872), clock 43, endpoint 59169987497 + 94143178827 z. -/
def route936 : Chain :=
  ⟨⟨49755940744978, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49755940744978 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 5272398 (mod 8388608): B = 49756591910674 (mod 79164837199872), clock 43, endpoint 59170761866 + 94143178827 z. -/
def route937 : Chain :=
  ⟨⟨49756591910674, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49756591910674 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 5272519 (mod 8388608): B = 49757733809938 (mod 79164837199872), clock 43, endpoint 177516359453 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨49757733809938, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49757733809938 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 5272537 (mod 8388608): B = 49757903679250 (mod 79164837199872), clock 43, endpoint 19724107277 + 31381059609 z. -/
def route939 : Chain :=
  ⟨⟨49757903679250, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49757903679250 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 5273087 (mod 8388608): B = 49763094130450 (mod 79164837199872), clock 43, endpoint 177535483004 + 282429536481 z. -/
def route940 : Chain :=
  ⟨⟨49763094130450, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49763094130450 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 5273311 (mod 8388608): B = 49765208059666 (mod 79164837199872), clock 43, endpoint 59181008231 + 94143178827 z. -/
def route941 : Chain :=
  ⟨⟨49765208059666, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49765208059666 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 5273591 (mod 8388608): B = 49767850471186 (mod 79164837199872), clock 43, endpoint 532657355366 + 847288609443 z. -/
def route942 : Chain :=
  ⟨⟨49767850471186, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49767850471186 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 5273737 (mod 8388608): B = 49769228300050 (mod 79164837199872), clock 43, endpoint 177557367350 + 282429536481 z. -/
def route943 : Chain :=
  ⟨⟨49769228300050, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49769228300050 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 5273954 (mod 8388608): B = 49771276168978 (mod 79164837199872), clock 43, endpoint 19729408151 + 31381059609 z. -/
def route944 : Chain :=
  ⟨⟨49771276168978, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49771276168978 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 5274020 (mod 8388608): B = 49771899023122 (mod 79164837199872), clock 43, endpoint 532700686370 + 847288609443 z. -/
def route945 : Chain :=
  ⟨⟨49771899023122, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49771899023122 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 5274026 (mod 8388608): B = 49771955646226 (mod 79164837199872), clock 43, endpoint 6576559166 + 10460353203 z. -/
def route946 : Chain :=
  ⟨⟨49771955646226, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49771955646226 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 5274404 (mod 8388608): B = 49775522901778 (mod 79164837199872), clock 43, endpoint 532739472164 + 847288609443 z. -/
def route947 : Chain :=
  ⟨⟨49775522901778, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49775522901778 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 5274618 (mod 8388608): B = 49777542459154 (mod 79164837199872), clock 43, endpoint 6577297373 + 10460353203 z. -/
def route948 : Chain :=
  ⟨⟨49777542459154, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49777542459154 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 5274823 (mod 8388608): B = 49779477081874 (mod 79164837199872), clock 43, endpoint 19732659005 + 31381059609 z. -/
def route949 : Chain :=
  ⟨⟨49779477081874, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49779477081874 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 5275169 (mod 8388608): B = 49782742347538 (mod 79164837199872), clock 43, endpoint 532816740740 + 847288609443 z. -/
def route950 : Chain :=
  ⟨⟨49782742347538, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49782742347538 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 5275246 (mod 8388608): B = 49783469010706 (mod 79164837199872), clock 43, endpoint 532824518099 + 847288609443 z. -/
def route951 : Chain :=
  ⟨⟨49783469010706, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49783469010706 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 5275378 (mod 8388608): B = 49784714718994 (mod 79164837199872), clock 43, endpoint 532837850717 + 847288609443 z. -/
def route952 : Chain :=
  ⟨⟨49784714718994, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49784714718994 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 5276125 (mod 8388608): B = 49791764295442 (mod 79164837199872), clock 43, endpoint 59212589024 + 94143178827 z. -/
def route953 : Chain :=
  ⟨⟨49791764295442, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49791764295442 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 5276782 (mod 8388608): B = 49797964525330 (mod 79164837199872), clock 43, endpoint 532979661278 + 847288609443 z. -/
def route954 : Chain :=
  ⟨⟨49797964525330, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49797964525330 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 5277090 (mod 8388608): B = 49800871178002 (mod 79164837199872), clock 43, endpoint 177670256906 + 282429536481 z. -/
def route955 : Chain :=
  ⟨⟨49800871178002, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49800871178002 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 5277098 (mod 8388608): B = 49800946675474 (mod 79164837199872), clock 43, endpoint 59223508751 + 94143178827 z. -/
def route956 : Chain :=
  ⟨⟨49800946675474, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49800946675474 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 5277099 (mod 8388608): B = 49800956112658 (mod 79164837199872), clock 43, endpoint 59223519974 + 94143178827 z. -/
def route957 : Chain :=
  ⟨⟨49800956112658, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49800956112658 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 5277202 (mod 8388608): B = 49801928142610 (mod 79164837199872), clock 43, endpoint 59224675916 + 94143178827 z. -/
def route958 : Chain :=
  ⟨⟨49801928142610, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49801928142610 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 5277473 (mod 8388608): B = 49804485619474 (mod 79164837199872), clock 43, endpoint 177683151836 + 282429536481 z. -/
def route959 : Chain :=
  ⟨⟨49804485619474, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49804485619474 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 5277482 (mod 8388608): B = 49804570554130 (mod 79164837199872), clock 43, endpoint 59227818284 + 94143178827 z. -/
def route960 : Chain :=
  ⟨⟨49804570554130, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49804570554130 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 5277865 (mod 8388608): B = 49808184995602 (mod 79164837199872), clock 43, endpoint 19744038866 + 31381059609 z. -/
def route961 : Chain :=
  ⟨⟨49808184995602, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49808184995602 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 5277884 (mod 8388608): B = 49808364302098 (mod 79164837199872), clock 43, endpoint 533090968427 + 847288609443 z. -/
def route962 : Chain :=
  ⟨⟨49808364302098, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49808364302098 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 5278140 (mod 8388608): B = 49810780221202 (mod 79164837199872), clock 43, endpoint 533116825625 + 847288609443 z. -/
def route963 : Chain :=
  ⟨⟨49810780221202, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49810780221202 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 5278611 (mod 8388608): B = 49815225134866 (mod 79164837199872), clock 43, endpoint 177721466276 + 282429536481 z. -/
def route964 : Chain :=
  ⟨⟨49815225134866, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49815225134866 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 5278662 (mod 8388608): B = 49815706431250 (mod 79164837199872), clock 43, endpoint 533169550064 + 847288609443 z. -/
def route965 : Chain :=
  ⟨⟨49815706431250, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49815706431250 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 5278680 (mod 8388608): B = 49815876300562 (mod 79164837199872), clock 43, endpoint 177723789383 + 282429536481 z. -/
def route966 : Chain :=
  ⟨⟨49815876300562, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49815876300562 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 5278691 (mod 8388608): B = 49815980109586 (mod 79164837199872), clock 43, endpoint 177724159733 + 282429536481 z. -/
def route967 : Chain :=
  ⟨⟨49815980109586, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49815980109586 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 5278943 (mod 8388608): B = 49818358279954 (mod 79164837199872), clock 43, endpoint 59244214709 + 94143178827 z. -/
def route968 : Chain :=
  ⟨⟨49818358279954, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49818358279954 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 5279017 (mod 8388608): B = 49819056631570 (mod 79164837199872), clock 43, endpoint 177735135575 + 282429536481 z. -/
def route969 : Chain :=
  ⟨⟨49819056631570, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49819056631570 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 5279050 (mod 8388608): B = 49819368058642 (mod 79164837199872), clock 43, endpoint 59245415543 + 94143178827 z. -/
def route970 : Chain :=
  ⟨⟨49819368058642, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49819368058642 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 5279248 (mod 8388608): B = 49821236621074 (mod 79164837199872), clock 43, endpoint 177742912934 + 282429536481 z. -/
def route971 : Chain :=
  ⟨⟨49821236621074, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49821236621074 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 5280511 (mod 8388608): B = 49833155784466 (mod 79164837199872), clock 43, endpoint 59261811968 + 94143178827 z. -/
def route972 : Chain :=
  ⟨⟨49833155784466, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49833155784466 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 5280743 (mod 8388608): B = 49835345211154 (mod 79164837199872), clock 43, endpoint 19754805215 + 31381059609 z. -/
def route973 : Chain :=
  ⟨⟨49835345211154, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49835345211154 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 5281033 (mod 8388608): B = 49838081994514 (mod 79164837199872), clock 43, endpoint 59267670239 + 94143178827 z. -/
def route974 : Chain :=
  ⟨⟨49838081994514, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49838081994514 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 5281070 (mod 8388608): B = 49838431170322 (mod 79164837199872), clock 43, endpoint 177804256439 + 282429536481 z. -/
def route975 : Chain :=
  ⟨⟨49838431170322, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49838431170322 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 5281082 (mod 8388608): B = 49838544416530 (mod 79164837199872), clock 43, endpoint 177804660458 + 282429536481 z. -/
def route976 : Chain :=
  ⟨⟨49838544416530, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49838544416530 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 5281520 (mod 8388608): B = 49842677903122 (mod 79164837199872), clock 43, endpoint 59273135714 + 94143178827 z. -/
def route977 : Chain :=
  ⟨⟨49842677903122, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49842677903122 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 5281535 (mod 8388608): B = 49842819460882 (mod 79164837199872), clock 43, endpoint 177819912164 + 282429536481 z. -/
def route978 : Chain :=
  ⟨⟨49842819460882, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49842819460882 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 5281623 (mod 8388608): B = 49843649933074 (mod 79164837199872), clock 43, endpoint 59274291656 + 94143178827 z. -/
def route979 : Chain :=
  ⟨⟨49843649933074, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49843649933074 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 5281789 (mod 8388608): B = 49845216505618 (mod 79164837199872), clock 43, endpoint 6586239404 + 10460353203 z. -/
def route980 : Chain :=
  ⟨⟨49845216505618, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49845216505618 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 5281961 (mod 8388608): B = 49846839701266 (mod 79164837199872), clock 43, endpoint 6586453883 + 10460353203 z. -/
def route981 : Chain :=
  ⟨⟨49846839701266, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49846839701266 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 5282195 (mod 8388608): B = 49849048002322 (mod 79164837199872), clock 43, endpoint 1600579198721 + 2541865828329 z. -/
def route982 : Chain :=
  ⟨⟨49849048002322, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49849048002322 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 5282354 (mod 8388608): B = 49850548514578 (mod 79164837199872), clock 43, endpoint 533542459322 + 847288609443 z. -/
def route983 : Chain :=
  ⟨⟨49850548514578, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49850548514578 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 5283191 (mod 8388608): B = 49858447437586 (mod 79164837199872), clock 43, endpoint 59291888915 + 94143178827 z. -/
def route984 : Chain :=
  ⟨⟨49858447437586, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49858447437586 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 5283294 (mod 8388608): B = 49859419467538 (mod 79164837199872), clock 43, endpoint 59293044857 + 94143178827 z. -/
def route985 : Chain :=
  ⟨⟨49859419467538, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49859419467538 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 5283886 (mod 8388608): B = 49865006280466 (mod 79164837199872), clock 43, endpoint 59299688720 + 94143178827 z. -/
def route986 : Chain :=
  ⟨⟨49865006280466, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49865006280466 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 5284480 (mod 8388608): B = 49870611967762 (mod 79164837199872), clock 43, endpoint 59306355029 + 94143178827 z. -/
def route987 : Chain :=
  ⟨⟨49870611967762, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49870611967762 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 5284807 (mod 8388608): B = 49873697926930 (mod 79164837199872), clock 43, endpoint 177930074594 + 282429536481 z. -/
def route988 : Chain :=
  ⟨⟨49873697926930, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49873697926930 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 5284926 (mod 8388608): B = 49874820951826 (mod 79164837199872), clock 43, endpoint 177934081112 + 282429536481 z. -/
def route989 : Chain :=
  ⟨⟨49874820951826, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49874820951826 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 5284980 (mod 8388608): B = 49875330559762 (mod 79164837199872), clock 43, endpoint 1601423092766 + 2541865828329 z. -/
def route990 : Chain :=
  ⟨⟨49875330559762, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49875330559762 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 5286138 (mod 8388608): B = 49886258818834 (mod 79164837199872), clock 43, endpoint 19774987445 + 31381059609 z. -/
def route991 : Chain :=
  ⟨⟨49886258818834, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49886258818834 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 5286584 (mod 8388608): B = 49890467802898 (mod 79164837199872), clock 43, endpoint 177989903030 + 282429536481 z. -/
def route992 : Chain :=
  ⟨⟨49890467802898, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49890467802898 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 5286625 (mod 8388608): B = 49890854727442 (mod 79164837199872), clock 43, endpoint 19776809270 + 31381059609 z. -/
def route993 : Chain :=
  ⟨⟨49890854727442, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49890854727442 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 5286730 (mod 8388608): B = 49891845631762 (mod 79164837199872), clock 43, endpoint 19777202066 + 31381059609 z. -/
def route994 : Chain :=
  ⟨⟨49891845631762, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49891845631762 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 5286889 (mod 8388608): B = 49893346144018 (mod 79164837199872), clock 43, endpoint 59333390615 + 94143178827 z. -/
def route995 : Chain :=
  ⟨⟨49893346144018, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49893346144018 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 5287023 (mod 8388608): B = 49894610726674 (mod 79164837199872), clock 43, endpoint 59334894461 + 94143178827 z. -/
def route996 : Chain :=
  ⟨⟨49894610726674, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49894610726674 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 5287728 (mod 8388608): B = 49901263941394 (mod 79164837199872), clock 43, endpoint 534085258430 + 847288609443 z. -/
def route997 : Chain :=
  ⟨⟨49901263941394, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49901263941394 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 5287882 (mod 8388608): B = 49902717267730 (mod 79164837199872), clock 43, endpoint 19781511599 + 31381059609 z. -/
def route998 : Chain :=
  ⟨⟨49902717267730, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49902717267730 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 5287919 (mod 8388608): B = 49903066443538 (mod 79164837199872), clock 43, endpoint 6593883338 + 10460353203 z. -/
def route999 : Chain :=
  ⟨⟨49903066443538, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49903066443538 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 5287986 (mod 8388608): B = 49903698734866 (mod 79164837199872), clock 43, endpoint 178037105879 + 282429536481 z. -/
def route1000 : Chain :=
  ⟨⟨49903698734866, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49903698734866 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 5288228 (mod 8388608): B = 49905982533394 (mod 79164837199872), clock 43, endpoint 534135760766 + 847288609443 z. -/
def route1001 : Chain :=
  ⟨⟨49905982533394, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49905982533394 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 5288259 (mod 8388608): B = 49906275086098 (mod 79164837199872), clock 43, endpoint 534138891911 + 847288609443 z. -/
def route1002 : Chain :=
  ⟨⟨49906275086098, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49906275086098 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 5288481 (mod 8388608): B = 49908370140946 (mod 79164837199872), clock 43, endpoint 59351257217 + 94143178827 z. -/
def route1003 : Chain :=
  ⟨⟨49908370140946, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49908370140946 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 5288713 (mod 8388608): B = 49910559567634 (mod 79164837199872), clock 43, endpoint 19784620298 + 31381059609 z. -/
def route1004 : Chain :=
  ⟨⟨49910559567634, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49910559567634 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 5288783 (mod 8388608): B = 49911220170514 (mod 79164837199872), clock 43, endpoint 19784882162 + 31381059609 z. -/
def route1005 : Chain :=
  ⟨⟨49911220170514, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49911220170514 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 5288796 (mod 8388608): B = 49911342853906 (mod 79164837199872), clock 43, endpoint 59354792381 + 94143178827 z. -/
def route1006 : Chain :=
  ⟨⟨49911342853906, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49911342853906 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 5289037 (mod 8388608): B = 49913617215250 (mod 79164837199872), clock 43, endpoint 19785832355 + 31381059609 z. -/
def route1007 : Chain :=
  ⟨⟨49913617215250, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49913617215250 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 5289065 (mod 8388608): B = 49913881456402 (mod 79164837199872), clock 43, endpoint 6595312367 + 10460353203 z. -/
def route1008 : Chain :=
  ⟨⟨49913881456402, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49913881456402 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 5289270 (mod 8388608): B = 49915816079122 (mod 79164837199872), clock 43, endpoint 19786703987 + 31381059609 z. -/
def route1009 : Chain :=
  ⟨⟨49915816079122, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49915816079122 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 5289770 (mod 8388608): B = 49920534671122 (mod 79164837199872), clock 43, endpoint 59365723331 + 94143178827 z. -/
def route1010 : Chain :=
  ⟨⟨49920534671122, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49920534671122 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 5289821 (mod 8388608): B = 49921015967506 (mod 79164837199872), clock 43, endpoint 178098887072 + 282429536481 z. -/
def route1011 : Chain :=
  ⟨⟨49921015967506, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49921015967506 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 5289923 (mod 8388608): B = 49921978560274 (mod 79164837199872), clock 43, endpoint 1602920891063 + 2541865828329 z. -/
def route1012 : Chain :=
  ⟨⟨49921978560274, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49921978560274 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 5290048 (mod 8388608): B = 49923158208274 (mod 79164837199872), clock 43, endpoint 59368843253 + 94143178827 z. -/
def route1013 : Chain :=
  ⟨⟨49923158208274, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49923158208274 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 5290121 (mod 8388608): B = 49923847122706 (mod 79164837199872), clock 43, endpoint 178108987538 + 282429536481 z. -/
def route1014 : Chain :=
  ⟨⟨49923847122706, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49923847122706 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 5290185 (mod 8388608): B = 49924451102482 (mod 79164837199872), clock 43, endpoint 534333426914 + 847288609443 z. -/
def route1015 : Chain :=
  ⟨⟨49924451102482, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49924451102482 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 5290273 (mod 8388608): B = 49925281574674 (mod 79164837199872), clock 43, endpoint 178114105109 + 282429536481 z. -/
def route1016 : Chain :=
  ⟨⟨49925281574674, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49925281574674 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 5290537 (mod 8388608): B = 49927772991250 (mod 79164837199872), clock 43, endpoint 59374331174 + 94143178827 z. -/
def route1017 : Chain :=
  ⟨⟨49927772991250, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49927772991250 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 5290864 (mod 8388608): B = 49930858950418 (mod 79164837199872), clock 43, endpoint 178134003029 + 282429536481 z. -/
def route1018 : Chain :=
  ⟨⟨49930858950418, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49930858950418 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 5290899 (mod 8388608): B = 49931189251858 (mod 79164837199872), clock 43, endpoint 178135181417 + 282429536481 z. -/
def route1019 : Chain :=
  ⟨⟨49931189251858, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49931189251858 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 5291151 (mod 8388608): B = 49933567422226 (mod 79164837199872), clock 43, endpoint 19793740646 + 31381059609 z. -/
def route1020 : Chain :=
  ⟨⟨49933567422226, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49933567422226 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 5291433 (mod 8388608): B = 49936228708114 (mod 79164837199872), clock 43, endpoint 6598265195 + 10460353203 z. -/
def route1021 : Chain :=
  ⟨⟨49936228708114, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49936228708114 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 5291743 (mod 8388608): B = 49939154235154 (mod 79164837199872), clock 43, endpoint 19795955267 + 31381059609 z. -/
def route1022 : Chain :=
  ⟨⟨49939154235154, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49939154235154 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 5292169 (mod 8388608): B = 49943174475538 (mod 79164837199872), clock 43, endpoint 534533820185 + 847288609443 z. -/
def route1023 : Chain :=
  ⟨⟨49943174475538, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49943174475538 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 5292418 (mod 8388608): B = 49945524334354 (mod 79164837199872), clock 43, endpoint 59395441151 + 94143178827 z. -/
def route1024 : Chain :=
  ⟨⟨49945524334354, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49945524334354 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 5292719 (mod 8388608): B = 49948364926738 (mod 79164837199872), clock 43, endpoint 2199956267 + 3486784401 z. -/
def route1025 : Chain :=
  ⟨⟨49948364926738, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49948364926738 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 5292728 (mod 8388608): B = 49948449861394 (mod 79164837199872), clock 43, endpoint 59398920200 + 94143178827 z. -/
def route1026 : Chain :=
  ⟨⟨49948449861394, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49948449861394 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 5292895 (mod 8388608): B = 49950025871122 (mod 79164837199872), clock 43, endpoint 19800264800 + 31381059609 z. -/
def route1027 : Chain :=
  ⟨⟨49950025871122, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49950025871122 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 5293010 (mod 8388608): B = 49951111147282 (mod 79164837199872), clock 43, endpoint 59402085014 + 94143178827 z. -/
def route1028 : Chain :=
  ⟨⟨49951111147282, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49951111147282 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 5293343 (mod 8388608): B = 49954253729554 (mod 79164837199872), clock 43, endpoint 6600646910 + 10460353203 z. -/
def route1029 : Chain :=
  ⟨⟨49954253729554, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49954253729554 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 5293373 (mod 8388608): B = 49954536845074 (mod 79164837199872), clock 43, endpoint 178218476606 + 282429536481 z. -/
def route1030 : Chain :=
  ⟨⟨49954536845074, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49954536845074 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 5293510 (mod 8388608): B = 49955829739282 (mod 79164837199872), clock 43, endpoint 178223089151 + 282429536481 z. -/
def route1031 : Chain :=
  ⟨⟨49955829739282, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49955829739282 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 5293812 (mod 8388608): B = 49958679768850 (mod 79164837199872), clock 43, endpoint 534699770861 + 847288609443 z. -/
def route1032 : Chain :=
  ⟨⟨49958679768850, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49958679768850 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 5293858 (mod 8388608): B = 49959113879314 (mod 79164837199872), clock 43, endpoint 178234805693 + 282429536481 z. -/
def route1033 : Chain :=
  ⟨⟨49959113879314, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49959113879314 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 5293936 (mod 8388608): B = 49959849979666 (mod 79164837199872), clock 43, endpoint 534712295441 + 847288609443 z. -/
def route1034 : Chain :=
  ⟨⟨49959849979666, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49959849979666 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 5294019 (mod 8388608): B = 49960633265938 (mod 79164837199872), clock 43, endpoint 1604162036486 + 2541865828329 z. -/
def route1035 : Chain :=
  ⟨⟨49960633265938, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49960633265938 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 5294206 (mod 8388608): B = 49962398019346 (mod 79164837199872), clock 43, endpoint 178246522235 + 282429536481 z. -/
def route1036 : Chain :=
  ⟨⟨49962398019346, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49962398019346 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 5294433 (mod 8388608): B = 49964540260114 (mod 79164837199872), clock 43, endpoint 534762494768 + 847288609443 z. -/
def route1037 : Chain :=
  ⟨⟨49964540260114, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49964540260114 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 5295087 (mod 8388608): B = 49970712178450 (mod 79164837199872), clock 43, endpoint 2200940543 + 3486784401 z. -/
def route1038 : Chain :=
  ⟨⟨49970712178450, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49970712178450 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 5295296 (mod 8388608): B = 49972684549906 (mod 79164837199872), clock 43, endpoint 178283220599 + 282429536481 z. -/
def route1039 : Chain :=
  ⟨⟨49972684549906, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49972684549906 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 5295443 (mod 8388608): B = 49974071815954 (mod 79164837199872), clock 43, endpoint 59429389943 + 94143178827 z. -/
def route1040 : Chain :=
  ⟨⟨49974071815954, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49974071815954 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 5295467 (mod 8388608): B = 49974298308370 (mod 79164837199872), clock 43, endpoint 19809886430 + 31381059609 z. -/
def route1041 : Chain :=
  ⟨⟨49974298308370, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49974298308370 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 5295513 (mod 8388608): B = 49974732418834 (mod 79164837199872), clock 43, endpoint 59430175535 + 94143178827 z. -/
def route1042 : Chain :=
  ⟨⟨49974732418834, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49974732418834 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 5295795 (mod 8388608): B = 49977393704722 (mod 79164837199872), clock 43, endpoint 178300021043 + 282429536481 z. -/
def route1043 : Chain :=
  ⟨⟨49977393704722, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49977393704722 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 5296212 (mod 8388608): B = 49981329010450 (mod 79164837199872), clock 43, endpoint 1604826546230 + 2541865828329 z. -/
def route1044 : Chain :=
  ⟨⟨49981329010450, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49981329010450 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 5296610 (mod 8388608): B = 49985085009682 (mod 79164837199872), clock 43, endpoint 178327460648 + 282429536481 z. -/
def route1045 : Chain :=
  ⟨⟨49985085009682, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49985085009682 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 5296662 (mod 8388608): B = 49985575743250 (mod 79164837199872), clock 43, endpoint 59443070465 + 94143178827 z. -/
def route1046 : Chain :=
  ⟨⟨49985575743250, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49985575743250 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 5297039 (mod 8388608): B = 49989133561618 (mod 79164837199872), clock 43, endpoint 19815767147 + 31381059609 z. -/
def route1047 : Chain :=
  ⟨⟨49989133561618, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49989133561618 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 5297350 (mod 8388608): B = 49992068525842 (mod 79164837199872), clock 43, endpoint 178352375132 + 282429536481 z. -/
def route1048 : Chain :=
  ⟨⟨49992068525842, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49992068525842 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 5297555 (mod 8388608): B = 49994003148562 (mod 79164837199872), clock 43, endpoint 19817697458 + 31381059609 z. -/
def route1049 : Chain :=
  ⟨⟨49994003148562, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49994003148562 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 5297852 (mod 8388608): B = 49996805992210 (mod 79164837199872), clock 43, endpoint 1605323489222 + 2541865828329 z. -/
def route1050 : Chain :=
  ⟨⟨49996805992210, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49996805992210 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 5297980 (mod 8388608): B = 49998013951762 (mod 79164837199872), clock 43, endpoint 1605362275016 + 2541865828329 z. -/
def route1051 : Chain :=
  ⟨⟨49998013951762, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49998013951762 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 5298075 (mod 8388608): B = 49998910484242 (mod 79164837199872), clock 43, endpoint 535130353784 + 847288609443 z. -/
def route1052 : Chain :=
  ⟨⟨49998910484242, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49998910484242 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 5299091 (mod 8388608): B = 50008498663186 (mod 79164837199872), clock 43, endpoint 178410991511 + 282429536481 z. -/
def route1053 : Chain :=
  ⟨⟨50008498663186, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50008498663186 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 5299200 (mod 8388608): B = 50009527316242 (mod 79164837199872), clock 43, endpoint 4817195856362 + 7625597484987 z. -/
def route1054 : Chain :=
  ⟨⟨50009527316242, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50009527316242 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 5299204 (mod 8388608): B = 50009565064978 (mod 79164837199872), clock 43, endpoint 59471598674 + 94143178827 z. -/
def route1055 : Chain :=
  ⟨⟨50009565064978, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50009565064978 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 5299219 (mod 8388608): B = 50009706622738 (mod 79164837199872), clock 43, endpoint 178415301044 + 282429536481 z. -/
def route1056 : Chain :=
  ⟨⟨50009706622738, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50009706622738 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 5299417 (mod 8388608): B = 50011575185170 (mod 79164837199872), clock 43, endpoint 59473989119 + 94143178827 z. -/
def route1057 : Chain :=
  ⟨⟨50011575185170, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50011575185170 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 5299926 (mod 8388608): B = 50016378711826 (mod 79164837199872), clock 43, endpoint 178439104478 + 282429536481 z. -/
def route1058 : Chain :=
  ⟨⟨50016378711826, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50016378711826 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 5299993 (mod 8388608): B = 50017011003154 (mod 79164837199872), clock 43, endpoint 19826817806 + 31381059609 z. -/
def route1059 : Chain :=
  ⟨⟨50017011003154, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50017011003154 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 5300194 (mod 8388608): B = 50018907877138 (mod 79164837199872), clock 43, endpoint 178448127563 + 282429536481 z. -/
def route1060 : Chain :=
  ⟨⟨50018907877138, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50018907877138 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 5300203 (mod 8388608): B = 50018992811794 (mod 79164837199872), clock 43, endpoint 19827603398 + 31381059609 z. -/
def route1061 : Chain :=
  ⟨⟨50018992811794, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50018992811794 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 5301031 (mod 8388608): B = 50026806800146 (mod 79164837199872), clock 43, endpoint 178476307868 + 282429536481 z. -/
def route1062 : Chain :=
  ⟨⟨50026806800146, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50026806800146 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 5301388 (mod 8388608): B = 50030175874834 (mod 79164837199872), clock 43, endpoint 178488327422 + 282429536481 z. -/
def route1063 : Chain :=
  ⟨⟨50030175874834, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50030175874834 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 5301620 (mod 8388608): B = 50032365301522 (mod 79164837199872), clock 43, endpoint 178496138450 + 282429536481 z. -/
def route1064 : Chain :=
  ⟨⟨50032365301522, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50032365301522 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 5301744 (mod 8388608): B = 50033535512338 (mod 79164837199872), clock 43, endpoint 59500104437 + 94143178827 z. -/
def route1065 : Chain :=
  ⟨⟨50033535512338, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50033535512338 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 5302186 (mod 8388608): B = 50037706747666 (mod 79164837199872), clock 43, endpoint 19835021630 + 31381059609 z. -/
def route1066 : Chain :=
  ⟨⟨50037706747666, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50037706747666 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 5302894 (mod 8388608): B = 50044388273938 (mod 79164837199872), clock 43, endpoint 535617095303 + 847288609443 z. -/
def route1067 : Chain :=
  ⟨⟨50044388273938, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50044388273938 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 5303540 (mod 8388608): B = 50050484694802 (mod 79164837199872), clock 43, endpoint 535682344322 + 847288609443 z. -/
def route1068 : Chain :=
  ⟨⟨50050484694802, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50050484694802 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 5303571 (mod 8388608): B = 50050777247506 (mod 79164837199872), clock 43, endpoint 178561825157 + 282429536481 z. -/
def route1069 : Chain :=
  ⟨⟨50050777247506, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50050777247506 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 5304974 (mod 8388608): B = 50064017616658 (mod 79164837199872), clock 43, endpoint 19845451298 + 31381059609 z. -/
def route1070 : Chain :=
  ⟨⟨50064017616658, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50064017616658 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 5305006 (mod 8388608): B = 50064319606546 (mod 79164837199872), clock 43, endpoint 19845571007 + 31381059609 z. -/
def route1071 : Chain :=
  ⟨⟨50064319606546, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50064319606546 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 5305798 (mod 8388608): B = 50071793856274 (mod 79164837199872), clock 43, endpoint 178636804292 + 282429536481 z. -/
def route1072 : Chain :=
  ⟨⟨50071793856274, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50071793856274 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 5305916 (mod 8388608): B = 50072907443986 (mod 79164837199872), clock 43, endpoint 535922331425 + 847288609443 z. -/
def route1073 : Chain :=
  ⟨⟨50072907443986, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50072907443986 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 5306653 (mod 8388608): B = 50079862648594 (mod 79164837199872), clock 43, endpoint 59555196875 + 94143178827 z. -/
def route1074 : Chain :=
  ⟨⟨50079862648594, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50079862648594 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 5306913 (mod 8388608): B = 50082316316434 (mod 79164837199872), clock 43, endpoint 178674344363 + 282429536481 z. -/
def route1075 : Chain :=
  ⟨⟨50082316316434, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50082316316434 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 5307047 (mod 8388608): B = 50083580899090 (mod 79164837199872), clock 43, endpoint 59559618635 + 94143178827 z. -/
def route1076 : Chain :=
  ⟨⟨50083580899090, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50083580899090 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 5307056 (mod 8388608): B = 50083665833746 (mod 79164837199872), clock 43, endpoint 536037476753 + 847288609443 z. -/
def route1077 : Chain :=
  ⟨⟨50083665833746, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50083665833746 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 5307140 (mod 8388608): B = 50084458557202 (mod 79164837199872), clock 43, endpoint 59560662350 + 94143178827 z. -/
def route1078 : Chain :=
  ⟨⟨50084458557202, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50084458557202 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 5307341 (mod 8388608): B = 50086355431186 (mod 79164837199872), clock 43, endpoint 6618102014 + 10460353203 z. -/
def route1079 : Chain :=
  ⟨⟨50086355431186, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50086355431186 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 5308361 (mod 8388608): B = 50095981358866 (mod 79164837199872), clock 43, endpoint 59574365318 + 94143178827 z. -/
def route1080 : Chain :=
  ⟨⟨50095981358866, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50095981358866 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 5308375 (mod 8388608): B = 50096113479442 (mod 79164837199872), clock 43, endpoint 536170701917 + 847288609443 z. -/
def route1081 : Chain :=
  ⟨⟨50096113479442, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50096113479442 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 5308807 (mod 8388608): B = 50100190342930 (mod 79164837199872), clock 43, endpoint 178738111979 + 282429536481 z. -/
def route1082 : Chain :=
  ⟨⟨50100190342930, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50100190342930 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 5309117 (mod 8388608): B = 50103115869970 (mod 79164837199872), clock 43, endpoint 6620316635 + 10460353203 z. -/
def route1083 : Chain :=
  ⟨⟨50103115869970, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50103115869970 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 5309314 (mod 8388608): B = 50104974995218 (mod 79164837199872), clock 43, endpoint 178755181769 + 282429536481 z. -/
def route1084 : Chain :=
  ⟨⟨50104974995218, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50104974995218 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 5309462 (mod 8388608): B = 50106371698450 (mod 79164837199872), clock 43, endpoint 536280493997 + 847288609443 z. -/
def route1085 : Chain :=
  ⟨⟨50106371698450, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50106371698450 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 5310254 (mod 8388608): B = 50113845948178 (mod 79164837199872), clock 43, endpoint 178786829900 + 282429536481 z. -/
def route1086 : Chain :=
  ⟨⟨50113845948178, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50113845948178 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 5310311 (mod 8388608): B = 50114383867666 (mod 79164837199872), clock 43, endpoint 19865416556 + 31381059609 z. -/
def route1087 : Chain :=
  ⟨⟨50114383867666, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50114383867666 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 5310791 (mod 8388608): B = 50118913715986 (mod 79164837199872), clock 43, endpoint 178804909736 + 282429536481 z. -/
def route1088 : Chain :=
  ⟨⟨50118913715986, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50118913715986 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 5311209 (mod 8388608): B = 50122858458898 (mod 79164837199872), clock 43, endpoint 19868775896 + 31381059609 z. -/
def route1089 : Chain :=
  ⟨⟨50122858458898, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50122858458898 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 5311343 (mod 8388608): B = 50124123041554 (mod 79164837199872), clock 43, endpoint 178823494604 + 282429536481 z. -/
def route1090 : Chain :=
  ⟨⟨50124123041554, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50124123041554 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 5311666 (mod 8388608): B = 50127171251986 (mod 79164837199872), clock 43, endpoint 59611456478 + 94143178827 z. -/
def route1091 : Chain :=
  ⟨⟨50127171251986, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50127171251986 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 5311740 (mod 8388608): B = 50127869603602 (mod 79164837199872), clock 43, endpoint 536510582642 + 847288609443 z. -/
def route1092 : Chain :=
  ⟨⟨50127869603602, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50127869603602 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 5312050 (mod 8388608): B = 50130795130642 (mod 79164837199872), clock 43, endpoint 59615766011 + 94143178827 z. -/
def route1093 : Chain :=
  ⟨⟨50130795130642, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50130795130642 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 5312482 (mod 8388608): B = 50134871994130 (mod 79164837199872), clock 43, endpoint 178861842704 + 282429536481 z. -/
def route1094 : Chain :=
  ⟨⟨50134871994130, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50134871994130 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 5312669 (mod 8388608): B = 50136636747538 (mod 79164837199872), clock 43, endpoint 6624745877 + 10460353203 z. -/
def route1095 : Chain :=
  ⟨⟨50136636747538, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50136636747538 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 5313259 (mod 8388608): B = 50142204686098 (mod 79164837199872), clock 43, endpoint 178888002914 + 282429536481 z. -/
def route1096 : Chain :=
  ⟨⟨50142204686098, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50142204686098 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 5313441 (mod 8388608): B = 50143922253586 (mod 79164837199872), clock 43, endpoint 59631376844 + 94143178827 z. -/
def route1097 : Chain :=
  ⟨⟨50143922253586, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50143922253586 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 5313793 (mod 8388608): B = 50147244142354 (mod 79164837199872), clock 43, endpoint 178905981746 + 282429536481 z. -/
def route1098 : Chain :=
  ⟨⟨50147244142354, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50147244142354 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 5313904 (mod 8388608): B = 50148291669778 (mod 79164837199872), clock 43, endpoint 1610187470264 + 2541865828329 z. -/
def route1099 : Chain :=
  ⟨⟨50148291669778, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50148291669778 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 5314048 (mod 8388608): B = 50149650624274 (mod 79164837199872), clock 43, endpoint 178914567143 + 282429536481 z. -/
def route1100 : Chain :=
  ⟨⟨50149650624274, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50149650624274 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 5314131 (mod 8388608): B = 50150433910546 (mod 79164837199872), clock 43, endpoint 19879706846 + 31381059609 z. -/
def route1101 : Chain :=
  ⟨⟨50150433910546, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50150433910546 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 5314142 (mod 8388608): B = 50150537719570 (mod 79164837199872), clock 43, endpoint 536753195867 + 847288609443 z. -/
def route1102 : Chain :=
  ⟨⟨50150537719570, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50150537719570 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 5314262 (mod 8388608): B = 50151670181650 (mod 79164837199872), clock 43, endpoint 536765316428 + 847288609443 z. -/
def route1103 : Chain :=
  ⟨⟨50151670181650, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50151670181650 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 5314466 (mod 8388608): B = 50153595367186 (mod 79164837199872), clock 43, endpoint 1610357764151 + 2541865828329 z. -/
def route1104 : Chain :=
  ⟨⟨50153595367186, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50153595367186 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 5314833 (mod 8388608): B = 50157058813714 (mod 79164837199872), clock 43, endpoint 59646998900 + 94143178827 z. -/
def route1105 : Chain :=
  ⟨⟨50157058813714, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50157058813714 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 5314973 (mod 8388608): B = 50158380019474 (mod 79164837199872), clock 43, endpoint 59648570084 + 94143178827 z. -/
def route1106 : Chain :=
  ⟨⟨50158380019474, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50158380019474 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 5315550 (mod 8388608): B = 50163825274642 (mod 79164837199872), clock 43, endpoint 536895410447 + 847288609443 z. -/
def route1107 : Chain :=
  ⟨⟨50163825274642, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50163825274642 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 5315800 (mod 8388608): B = 50166184570642 (mod 79164837199872), clock 43, endpoint 178973553872 + 282429536481 z. -/
def route1108 : Chain :=
  ⟨⟨50166184570642, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50166184570642 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 5315956 (mod 8388608): B = 50167656771346 (mod 79164837199872), clock 43, endpoint 536936418344 + 847288609443 z. -/
def route1109 : Chain :=
  ⟨⟨50167656771346, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50167656771346 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 5315963 (mod 8388608): B = 50167722831634 (mod 79164837199872), clock 43, endpoint 178979041793 + 282429536481 z. -/
def route1110 : Chain :=
  ⟨⟨50167722831634, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50167722831634 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 5315982 (mod 8388608): B = 50167902138130 (mod 79164837199872), clock 43, endpoint 59659893830 + 94143178827 z. -/
def route1111 : Chain :=
  ⟨⟨50167902138130, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50167902138130 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 5316145 (mod 8388608): B = 50169440399122 (mod 79164837199872), clock 43, endpoint 6629080349 + 10460353203 z. -/
def route1112 : Chain :=
  ⟨⟨50169440399122, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50169440399122 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 5316310 (mod 8388608): B = 50170997534482 (mod 79164837199872), clock 43, endpoint 1610916521996 + 2541865828329 z. -/
def route1113 : Chain :=
  ⟨⟨50170997534482, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50170997534482 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 5316394 (mod 8388608): B = 50171790257938 (mod 79164837199872), clock 43, endpoint 19888172534 + 31381059609 z. -/
def route1114 : Chain :=
  ⟨⟨50171790257938, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50171790257938 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 5316498 (mod 8388608): B = 50172771725074 (mod 79164837199872), clock 43, endpoint 6629520530 + 10460353203 z. -/
def route1115 : Chain :=
  ⟨⟨50172771725074, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50172771725074 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 5316570 (mod 8388608): B = 50173451202322 (mod 79164837199872), clock 43, endpoint 178999478405 + 282429536481 z. -/
def route1116 : Chain :=
  ⟨⟨50173451202322, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50173451202322 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 5316641 (mod 8388608): B = 50174121242386 (mod 79164837199872), clock 43, endpoint 537005606546 + 847288609443 z. -/
def route1117 : Chain :=
  ⟨⟨50174121242386, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50174121242386 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 5317057 (mod 8388608): B = 50178047110930 (mod 79164837199872), clock 43, endpoint 179015874830 + 282429536481 z. -/
def route1118 : Chain :=
  ⟨⟨50178047110930, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50178047110930 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 5317166 (mod 8388608): B = 50179075763986 (mod 79164837199872), clock 43, endpoint 59673181556 + 94143178827 z. -/
def route1119 : Chain :=
  ⟨⟨50179075763986, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50179075763986 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 5317364 (mod 8388608): B = 50180944326418 (mod 79164837199872), clock 43, endpoint 537078632924 + 847288609443 z. -/
def route1120 : Chain :=
  ⟨⟨50180944326418, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50180944326418 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 5317378 (mod 8388608): B = 50181076446994 (mod 79164837199872), clock 43, endpoint 59675560778 + 94143178827 z. -/
def route1121 : Chain :=
  ⟨⟨50181076446994, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50181076446994 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 5318214 (mod 8388608): B = 50188965932818 (mod 79164837199872), clock 43, endpoint 179054828966 + 282429536481 z. -/
def route1122 : Chain :=
  ⟨⟨50188965932818, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50188965932818 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 5318470 (mod 8388608): B = 50191381851922 (mod 79164837199872), clock 43, endpoint 179063448032 + 282429536481 z. -/
def route1123 : Chain :=
  ⟨⟨50191381851922, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50191381851922 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 5318667 (mod 8388608): B = 50193240977170 (mod 79164837199872), clock 43, endpoint 59690026892 + 94143178827 z. -/
def route1124 : Chain :=
  ⟨⟨50193240977170, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50193240977170 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 5319759 (mod 8388608): B = 50203546382098 (mod 79164837199872), clock 43, endpoint 179106846374 + 282429536481 z. -/
def route1125 : Chain :=
  ⟨⟨50203546382098, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50203546382098 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 5319774 (mod 8388608): B = 50203687939858 (mod 79164837199872), clock 43, endpoint 537322054187 + 847288609443 z. -/
def route1126 : Chain :=
  ⟨⟨50203687939858, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50203687939858 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 5320176 (mod 8388608): B = 50207481687826 (mod 79164837199872), clock 43, endpoint 179120886023 + 282429536481 z. -/
def route1127 : Chain :=
  ⟨⟨50207481687826, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50207481687826 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 5320701 (mod 8388608): B = 50212436209426 (mod 79164837199872), clock 43, endpoint 179138561843 + 282429536481 z. -/
def route1128 : Chain :=
  ⟨⟨50212436209426, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50212436209426 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 5320822 (mod 8388608): B = 50213578108690 (mod 79164837199872), clock 43, endpoint 59714211899 + 94143178827 z. -/
def route1129 : Chain :=
  ⟨⟨50213578108690, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50213578108690 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 5321575 (mod 8388608): B = 50220684308242 (mod 79164837199872), clock 43, endpoint 2211950468 + 3486784401 z. -/
def route1130 : Chain :=
  ⟨⟨50220684308242, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50220684308242 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 5321821 (mod 8388608): B = 50223005855506 (mod 79164837199872), clock 43, endpoint 19908474473 + 31381059609 z. -/
def route1131 : Chain :=
  ⟨⟨50223005855506, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50223005855506 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 5321951 (mod 8388608): B = 50224232689426 (mod 79164837199872), clock 43, endpoint 179180647121 + 282429536481 z. -/
def route1132 : Chain :=
  ⟨⟨50224232689426, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50224232689426 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 5322098 (mod 8388608): B = 50225619955474 (mod 79164837199872), clock 43, endpoint 19909510706 + 31381059609 z. -/
def route1133 : Chain :=
  ⟨⟨50225619955474, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50225619955474 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 5322582 (mod 8388608): B = 50230187552530 (mod 79164837199872), clock 43, endpoint 537605675309 + 847288609443 z. -/
def route1134 : Chain :=
  ⟨⟨50230187552530, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50230187552530 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 5322599 (mod 8388608): B = 50230347984658 (mod 79164837199872), clock 43, endpoint 6637128302 + 10460353203 z. -/
def route1135 : Chain :=
  ⟨⟨50230347984658, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50230347984658 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 5322637 (mod 8388608): B = 50230706597650 (mod 79164837199872), clock 43, endpoint 6637175687 + 10460353203 z. -/
def route1136 : Chain :=
  ⟨⟨50230706597650, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50230706597650 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 5323136 (mod 8388608): B = 50235415752466 (mod 79164837199872), clock 43, endpoint 179220543968 + 282429536481 z. -/
def route1137 : Chain :=
  ⟨⟨50235415752466, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50235415752466 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 5323412 (mod 8388608): B = 50238020415250 (mod 79164837199872), clock 43, endpoint 179229836396 + 282429536481 z. -/
def route1138 : Chain :=
  ⟨⟨50238020415250, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50238020415250 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 5323565 (mod 8388608): B = 50239464304402 (mod 79164837199872), clock 43, endpoint 19914998627 + 31381059609 z. -/
def route1139 : Chain :=
  ⟨⟨50239464304402, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50239464304402 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 5323575 (mod 8388608): B = 50239558676242 (mod 79164837199872), clock 43, endpoint 59745108107 + 94143178827 z. -/
def route1140 : Chain :=
  ⟨⟨50239558676242, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50239558676242 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 5323631 (mod 8388608): B = 50240087158546 (mod 79164837199872), clock 43, endpoint 6638415176 + 10460353203 z. -/
def route1141 : Chain :=
  ⟨⟨50240087158546, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50240087158546 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 5324215 (mod 8388608): B = 50245598474002 (mod 79164837199872), clock 43, endpoint 179256871982 + 282429536481 z. -/
def route1142 : Chain :=
  ⟨⟨50245598474002, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50245598474002 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 5324477 (mod 8388608): B = 50248071016210 (mod 79164837199872), clock 43, endpoint 59755231019 + 94143178827 z. -/
def route1143 : Chain :=
  ⟨⟨50248071016210, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50248071016210 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 5324749 (mod 8388608): B = 50250637930258 (mod 79164837199872), clock 43, endpoint 19919427869 + 31381059609 z. -/
def route1144 : Chain :=
  ⟨⟨50250637930258, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50250637930258 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 5325242 (mod 8388608): B = 50255290461970 (mod 79164837199872), clock 43, endpoint 59763816416 + 94143178827 z. -/
def route1145 : Chain :=
  ⟨⟨50255290461970, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50255290461970 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 5325555 (mod 8388608): B = 50258244300562 (mod 79164837199872), clock 43, endpoint 59767329134 + 94143178827 z. -/
def route1146 : Chain :=
  ⟨⟨50258244300562, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50258244300562 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 5325582 (mod 8388608): B = 50258499104530 (mod 79164837199872), clock 43, endpoint 179302896443 + 282429536481 z. -/
def route1147 : Chain :=
  ⟨⟨50258499104530, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50258499104530 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 5325927 (mod 8388608): B = 50261754933010 (mod 79164837199872), clock 43, endpoint 19923834665 + 31381059609 z. -/
def route1148 : Chain :=
  ⟨⟨50261754933010, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50261754933010 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 5326045 (mod 8388608): B = 50262868520722 (mod 79164837199872), clock 43, endpoint 59772828278 + 94143178827 z. -/
def route1149 : Chain :=
  ⟨⟨50262868520722, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50262868520722 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 5326267 (mod 8388608): B = 50264963575570 (mod 79164837199872), clock 43, endpoint 179325959177 + 282429536481 z. -/
def route1150 : Chain :=
  ⟨⟨50264963575570, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50264963575570 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 5326303 (mod 8388608): B = 50265303314194 (mod 79164837199872), clock 43, endpoint 179327171234 + 282429536481 z. -/
def route1151 : Chain :=
  ⟨⟨50265303314194, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50265303314194 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 5326439 (mod 8388608): B = 50266586771218 (mod 79164837199872), clock 43, endpoint 59777250041 + 94143178827 z. -/
def route1152 : Chain :=
  ⟨⟨50266586771218, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50266586771218 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 5326705 (mod 8388608): B = 50269097062162 (mod 79164837199872), clock 43, endpoint 6642248366 + 10460353203 z. -/
def route1153 : Chain :=
  ⟨⟨50269097062162, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50269097062162 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 5327235 (mod 8388608): B = 50274098769682 (mod 79164837199872), clock 43, endpoint 538075650053 + 847288609443 z. -/
def route1154 : Chain :=
  ⟨⟨50274098769682, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50274098769682 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 5327423 (mod 8388608): B = 50275872960274 (mod 79164837199872), clock 43, endpoint 19929431072 + 31381059609 z. -/
def route1155 : Chain :=
  ⟨⟨50275872960274, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50275872960274 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 5328096 (mod 8388608): B = 50282224185106 (mod 79164837199872), clock 43, endpoint 59795846120 + 94143178827 z. -/
def route1156 : Chain :=
  ⟨⟨50282224185106, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50282224185106 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 5329170 (mod 8388608): B = 50292359720722 (mod 79164837199872), clock 43, endpoint 19935966449 + 31381059609 z. -/
def route1157 : Chain :=
  ⟨⟨50292359720722, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50292359720722 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 5329280 (mod 8388608): B = 50293397810962 (mod 79164837199872), clock 43, endpoint 59809133846 + 94143178827 z. -/
def route1158 : Chain :=
  ⟨⟨50293397810962, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50293397810962 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 5329643 (mod 8388608): B = 50296823508754 (mod 79164837199872), clock 43, endpoint 1614956607920 + 2541865828329 z. -/
def route1159 : Chain :=
  ⟨⟨50296823508754, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50296823508754 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 5329686 (mod 8388608): B = 50297229307666 (mod 79164837199872), clock 43, endpoint 19937896760 + 31381059609 z. -/
def route1160 : Chain :=
  ⟨⟨50297229307666, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50297229307666 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 5329756 (mod 8388608): B = 50297889910546 (mod 79164837199872), clock 43, endpoint 19938158624 + 31381059609 z. -/
def route1161 : Chain :=
  ⟨⟨50297889910546, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50297889910546 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 5329874 (mod 8388608): B = 50299003498258 (mod 79164837199872), clock 43, endpoint 59815800155 + 94143178827 z. -/
def route1162 : Chain :=
  ⟨⟨50299003498258, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50299003498258 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 5330077 (mod 8388608): B = 50300919246610 (mod 79164837199872), clock 43, endpoint 19939359458 + 31381059609 z. -/
def route1163 : Chain :=
  ⟨⟨50300919246610, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50300919246610 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 5330196 (mod 8388608): B = 50302042271506 (mod 79164837199872), clock 43, endpoint 1615124174669 + 2541865828329 z. -/
def route1164 : Chain :=
  ⟨⟨50302042271506, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50302042271506 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 5331070 (mod 8388608): B = 50310290370322 (mod 79164837199872), clock 43, endpoint 1615389008924 + 2541865828329 z. -/
def route1165 : Chain :=
  ⟨⟨50310290370322, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50310290370322 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 5331246 (mod 8388608): B = 50311951314706 (mod 79164837199872), clock 43, endpoint 179493593267 + 282429536481 z. -/
def route1166 : Chain :=
  ⟨⟨50311951314706, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50311951314706 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 5331958 (mod 8388608): B = 50318670589714 (mod 79164837199872), clock 43, endpoint 538552695125 + 847288609443 z. -/
def route1167 : Chain :=
  ⟨⟨50318670589714, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50318670589714 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 5332016 (mod 8388608): B = 50319217946386 (mod 79164837199872), clock 43, endpoint 538558553396 + 847288609443 z. -/
def route1168 : Chain :=
  ⟨⟨50319217946386, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50319217946386 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 5332071 (mod 8388608): B = 50319736991506 (mod 79164837199872), clock 43, endpoint 6648939614 + 10460353203 z. -/
def route1169 : Chain :=
  ⟨⟨50319736991506, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50319736991506 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 5332590 (mod 8388608): B = 50324634890002 (mod 79164837199872), clock 43, endpoint 1615849590233 + 2541865828329 z. -/
def route1170 : Chain :=
  ⟨⟨50324634890002, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50324634890002 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 5332968 (mod 8388608): B = 50328202145554 (mod 79164837199872), clock 43, endpoint 538654709846 + 847288609443 z. -/
def route1171 : Chain :=
  ⟨⟨50328202145554, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50328202145554 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 5333281 (mod 8388608): B = 50331155984146 (mod 79164837199872), clock 43, endpoint 538686324308 + 847288609443 z. -/
def route1172 : Chain :=
  ⟨⟨50331155984146, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50331155984146 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 5333298 (mod 8388608): B = 50331316416274 (mod 79164837199872), clock 43, endpoint 1616064124160 + 2541865828329 z. -/
def route1173 : Chain :=
  ⟨⟨50331316416274, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50331316416274 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 5333380 (mod 8388608): B = 50332090265362 (mod 79164837199872), clock 43, endpoint 179565441257 + 282429536481 z. -/
def route1174 : Chain :=
  ⟨⟨50332090265362, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50332090265362 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 5333563 (mod 8388608): B = 50333817270034 (mod 79164837199872), clock 43, endpoint 59857200848 + 94143178827 z. -/
def route1175 : Chain :=
  ⟨⟨50333817270034, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50333817270034 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 5333820 (mod 8388608): B = 50336242626322 (mod 79164837199872), clock 43, endpoint 1616222297477 + 2541865828329 z. -/
def route1176 : Chain :=
  ⟨⟨50336242626322, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50336242626322 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 5334459 (mod 8388608): B = 50342272986898 (mod 79164837199872), clock 43, endpoint 179601769271 + 282429536481 z. -/
def route1177 : Chain :=
  ⟨⟨50342272986898, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50342272986898 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 5334494 (mod 8388608): B = 50342603288338 (mod 79164837199872), clock 43, endpoint 179602947659 + 282429536481 z. -/
def route1178 : Chain :=
  ⟨⟨50342603288338, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50342603288338 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 5334699 (mod 8388608): B = 50344537911058 (mod 79164837199872), clock 43, endpoint 19956649961 + 31381059609 z. -/
def route1179 : Chain :=
  ⟨⟨50344537911058, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50344537911058 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 5334766 (mod 8388608): B = 50345170202386 (mod 79164837199872), clock 43, endpoint 538836316247 + 847288609443 z. -/
def route1180 : Chain :=
  ⟨⟨50345170202386, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50345170202386 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 5335374 (mod 8388608): B = 50350908010258 (mod 79164837199872), clock 43, endpoint 59877525233 + 94143178827 z. -/
def route1181 : Chain :=
  ⟨⟨50350908010258, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50350908010258 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 5335476 (mod 8388608): B = 50351870603026 (mod 79164837199872), clock 43, endpoint 59878669952 + 94143178827 z. -/
def route1182 : Chain :=
  ⟨⟨50351870603026, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50351870603026 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 5335826 (mod 8388608): B = 50355173617426 (mod 79164837199872), clock 43, endpoint 59882597912 + 94143178827 z. -/
def route1183 : Chain :=
  ⟨⟨50355173617426, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50355173617426 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 5336207 (mod 8388608): B = 50358769184530 (mod 79164837199872), clock 43, endpoint 19962291260 + 31381059609 z. -/
def route1184 : Chain :=
  ⟨⟨50358769184530, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50358769184530 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 5336281 (mod 8388608): B = 50359467536146 (mod 79164837199872), clock 43, endpoint 59887704260 + 94143178827 z. -/
def route1185 : Chain :=
  ⟨⟨50359467536146, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50359467536146 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 5336545 (mod 8388608): B = 50361958952722 (mod 79164837199872), clock 43, endpoint 19963555688 + 31381059609 z. -/
def route1186 : Chain :=
  ⟨⟨50361958952722, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50361958952722 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 5336626 (mod 8388608): B = 50362723364626 (mod 79164837199872), clock 43, endpoint 59891576105 + 94143178827 z. -/
def route1187 : Chain :=
  ⟨⟨50362723364626, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50362723364626 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 5337600 (mod 8388608): B = 50371915181842 (mod 79164837199872), clock 43, endpoint 59902507055 + 94143178827 z. -/
def route1188 : Chain :=
  ⟨⟨50371915181842, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50371915181842 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 5337624 (mod 8388608): B = 50372141674258 (mod 79164837199872), clock 43, endpoint 19967592134 + 31381059609 z. -/
def route1189 : Chain :=
  ⟨⟨50372141674258, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50372141674258 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 5337748 (mod 8388608): B = 50373311885074 (mod 79164837199872), clock 43, endpoint 539137512182 + 847288609443 z. -/
def route1190 : Chain :=
  ⟨⟨50373311885074, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50373311885074 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 5337929 (mod 8388608): B = 50375020015378 (mod 79164837199872), clock 43, endpoint 179718598010 + 282429536481 z. -/
def route1191 : Chain :=
  ⟨⟨50375020015378, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50375020015378 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 5338083 (mod 8388608): B = 50376473341714 (mod 79164837199872), clock 43, endpoint 179723782916 + 282429536481 z. -/
def route1192 : Chain :=
  ⟨⟨50376473341714, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50376473341714 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 5338192 (mod 8388608): B = 50377501994770 (mod 79164837199872), clock 43, endpoint 59909150918 + 94143178827 z. -/
def route1193 : Chain :=
  ⟨⟨50377501994770, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50377501994770 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 5338224 (mod 8388608): B = 50377803984658 (mod 79164837199872), clock 43, endpoint 539185590407 + 847288609443 z. -/
def route1194 : Chain :=
  ⟨⟨50377803984658, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50377803984658 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 5339388 (mod 8388608): B = 50388788866834 (mod 79164837199872), clock 43, endpoint 539303159846 + 847288609443 z. -/
def route1195 : Chain :=
  ⟨⟨50388788866834, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50388788866834 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 5339600 (mod 8388608): B = 50390789549842 (mod 79164837199872), clock 43, endpoint 179774857613 + 282429536481 z. -/
def route1196 : Chain :=
  ⟨⟨50390789549842, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50390789549842 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 5339626 (mod 8388608): B = 50391034916626 (mod 79164837199872), clock 43, endpoint 59925244331 + 94143178827 z. -/
def route1197 : Chain :=
  ⟨⟨50391034916626, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50391034916626 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 5339759 (mod 8388608): B = 50392290062098 (mod 79164837199872), clock 43, endpoint 19975578986 + 31381059609 z. -/
def route1198 : Chain :=
  ⟨⟨50392290062098, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50392290062098 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 5340075 (mod 8388608): B = 50395272212242 (mod 79164837199872), clock 43, endpoint 59930283341 + 94143178827 z. -/
def route1199 : Chain :=
  ⟨⟨50395272212242, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50395272212242 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 5340092 (mod 8388608): B = 50395432644370 (mod 79164837199872), clock 43, endpoint 539374267136 + 847288609443 z. -/
def route1200 : Chain :=
  ⟨⟨50395432644370, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50395432644370 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 5340385 (mod 8388608): B = 50398197739282 (mod 79164837199872), clock 43, endpoint 59933762390 + 94143178827 z. -/
def route1201 : Chain :=
  ⟨⟨50398197739282, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50398197739282 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 5340731 (mod 8388608): B = 50401463004946 (mod 79164837199872), clock 43, endpoint 539438809124 + 847288609443 z. -/
def route1202 : Chain :=
  ⟨⟨50401463004946, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50401463004946 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 5340872 (mod 8388608): B = 50402793647890 (mod 79164837199872), clock 43, endpoint 59939227865 + 94143178827 z. -/
def route1203 : Chain :=
  ⟨⟨50402793647890, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50402793647890 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 5341202 (mod 8388608): B = 50405907918610 (mod 79164837199872), clock 43, endpoint 179828794109 + 282429536481 z. -/
def route1204 : Chain :=
  ⟨⟨50405907918610, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50405907918610 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 5341398 (mod 8388608): B = 50407757606674 (mod 79164837199872), clock 43, endpoint 179835393080 + 282429536481 z. -/
def route1205 : Chain :=
  ⟨⟨50407757606674, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50407757606674 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 5341535 (mod 8388608): B = 50409050500882 (mod 79164837199872), clock 43, endpoint 19982222849 + 31381059609 z. -/
def route1206 : Chain :=
  ⟨⟨50409050500882, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50409050500882 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 5342214 (mod 8388608): B = 50415458348818 (mod 79164837199872), clock 43, endpoint 179862866354 + 282429536481 z. -/
def route1207 : Chain :=
  ⟨⟨50415458348818, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50415458348818 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 5342227 (mod 8388608): B = 50415581032210 (mod 79164837199872), clock 43, endpoint 4856309209019 + 7625597484987 z. -/
def route1208 : Chain :=
  ⟨⟨50415581032210, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50415581032210 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 5342392 (mod 8388608): B = 50417138167570 (mod 79164837199872), clock 43, endpoint 19985428811 + 31381059609 z. -/
def route1209 : Chain :=
  ⟨⟨50417138167570, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50417138167570 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 5342596 (mod 8388608): B = 50419063353106 (mod 79164837199872), clock 43, endpoint 179875727615 + 282429536481 z. -/
def route1210 : Chain :=
  ⟨⟨50419063353106, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50419063353106 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 5342687 (mod 8388608): B = 50419922136850 (mod 79164837199872), clock 43, endpoint 179878791422 + 282429536481 z. -/
def route1211 : Chain :=
  ⟨⟨50419922136850, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50419922136850 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 5343904 (mod 8388608): B = 50431407189778 (mod 79164837199872), clock 43, endpoint 59973255218 + 94143178827 z. -/
def route1212 : Chain :=
  ⟨⟨50431407189778, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50431407189778 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 5344032 (mod 8388608): B = 50432615149330 (mod 79164837199872), clock 43, endpoint 179924075183 + 282429536481 z. -/
def route1213 : Chain :=
  ⟨⟨50432615149330, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50432615149330 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 5344059 (mod 8388608): B = 50432869953298 (mod 79164837199872), clock 43, endpoint 179924984225 + 282429536481 z. -/
def route1214 : Chain :=
  ⟨⟨50432869953298, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50432869953298 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 5344316 (mod 8388608): B = 50435295309586 (mod 79164837199872), clock 43, endpoint 539800910876 + 847288609443 z. -/
def route1215 : Chain :=
  ⟨⟨50435295309586, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50435295309586 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 5344413 (mod 8388608): B = 50436210716434 (mod 79164837199872), clock 43, endpoint 19992989198 + 31381059609 z. -/
def route1216 : Chain :=
  ⟨⟨50436210716434, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50436210716434 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 5344762 (mod 8388608): B = 50439504293650 (mod 79164837199872), clock 43, endpoint 6664764926 + 10460353203 z. -/
def route1217 : Chain :=
  ⟨⟨50439504293650, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50439504293650 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 5344829 (mod 8388608): B = 50440136584978 (mod 79164837199872), clock 43, endpoint 6664848473 + 10460353203 z. -/
def route1218 : Chain :=
  ⟨⟨50440136584978, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50440136584978 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 5345433 (mod 8388608): B = 50445836644114 (mod 79164837199872), clock 43, endpoint 59990414789 + 94143178827 z. -/
def route1219 : Chain :=
  ⟨⟨50445836644114, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50445836644114 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 5345631 (mod 8388608): B = 50447705206546 (mod 79164837199872), clock 43, endpoint 6665848544 + 10460353203 z. -/
def route1220 : Chain :=
  ⟨⟨50447705206546, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50447705206546 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 5345947 (mod 8388608): B = 50450687356690 (mod 79164837199872), clock 43, endpoint 19998727760 + 31381059609 z. -/
def route1221 : Chain :=
  ⟨⟨50450687356690, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50450687356690 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 5346295 (mod 8388608): B = 50453971496722 (mod 79164837199872), clock 43, endpoint 180000266375 + 282429536481 z. -/
def route1222 : Chain :=
  ⟨⟨50453971496722, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50453971496722 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 5346411 (mod 8388608): B = 50455066210066 (mod 79164837199872), clock 43, endpoint 180004171889 + 282429536481 z. -/
def route1223 : Chain :=
  ⟨⟨50455066210066, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50455066210066 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 5346848 (mod 8388608): B = 50459190259474 (mod 79164837199872), clock 43, endpoint 20002098323 + 31381059609 z. -/
def route1224 : Chain :=
  ⟨⟨50459190259474, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50459190259474 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 5347017 (mod 8388608): B = 50460785143570 (mod 79164837199872), clock 43, endpoint 180024574835 + 282429536481 z. -/
def route1225 : Chain :=
  ⟨⟨50460785143570, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50460785143570 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 5347545 (mod 8388608): B = 50465767976722 (mod 79164837199872), clock 43, endpoint 20004705740 + 31381059609 z. -/
def route1226 : Chain :=
  ⟨⟨50465767976722, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50465767976722 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 5347556 (mod 8388608): B = 50465871785746 (mod 79164837199872), clock 43, endpoint 60014240669 + 94143178827 z. -/
def route1227 : Chain :=
  ⟨⟨50465871785746, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50465871785746 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 5347650 (mod 8388608): B = 50466758881042 (mod 79164837199872), clock 43, endpoint 20005098536 + 31381059609 z. -/
def route1228 : Chain :=
  ⟨⟨50466758881042, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50466758881042 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 5347780 (mod 8388608): B = 50467985714962 (mod 79164837199872), clock 43, endpoint 180050263688 + 282429536481 z. -/
def route1229 : Chain :=
  ⟨⟨50467985714962, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50467985714962 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 5347886 (mod 8388608): B = 50468986056466 (mod 79164837199872), clock 43, endpoint 180053832521 + 282429536481 z. -/
def route1230 : Chain :=
  ⟨⟨50468986056466, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50468986056466 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 5347937 (mod 8388608): B = 50469467352850 (mod 79164837199872), clock 43, endpoint 540166648799 + 847288609443 z. -/
def route1231 : Chain :=
  ⟨⟨50469467352850, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50469467352850 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 5348010 (mod 8388608): B = 50470156267282 (mod 79164837199872), clock 43, endpoint 60019335794 + 94143178827 z. -/
def route1232 : Chain :=
  ⟨⟨50470156267282, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50470156267282 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 5348637 (mod 8388608): B = 50476073381650 (mod 79164837199872), clock 43, endpoint 60026372453 + 94143178827 z. -/
def route1233 : Chain :=
  ⟨⟨50476073381650, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50476073381650 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 5348964 (mod 8388608): B = 50479159340818 (mod 79164837199872), clock 43, endpoint 180090126866 + 282429536481 z. -/
def route1234 : Chain :=
  ⟨⟨50479159340818, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50479159340818 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 5349486 (mod 8388608): B = 50484085550866 (mod 79164837199872), clock 43, endpoint 180107701679 + 282429536481 z. -/
def route1235 : Chain :=
  ⟨⟨50484085550866, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50484085550866 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 5349661 (mod 8388608): B = 50485737058066 (mod 79164837199872), clock 43, endpoint 180113593619 + 282429536481 z. -/
def route1236 : Chain :=
  ⟨⟨50485737058066, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50485737058066 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 5349807 (mod 8388608): B = 50487114886930 (mod 79164837199872), clock 43, endpoint 6671055896 + 10460353203 z. -/
def route1237 : Chain :=
  ⟨⟨50487114886930, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50487114886930 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 5349886 (mod 8388608): B = 50487860424466 (mod 79164837199872), clock 43, endpoint 540363506906 + 847288609443 z. -/
def route1238 : Chain :=
  ⟨⟨50487860424466, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50487860424466 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 5350601 (mod 8388608): B = 50494608011026 (mod 79164837199872), clock 43, endpoint 180145241750 + 282429536481 z. -/
def route1239 : Chain :=
  ⟨⟨50494608011026, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50494608011026 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 5350652 (mod 8388608): B = 50495089307410 (mod 79164837199872), clock 43, endpoint 540440876486 + 847288609443 z. -/
def route1240 : Chain :=
  ⟨⟨50495089307410, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50495089307410 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 5351005 (mod 8388608): B = 50498420633362 (mod 79164837199872), clock 43, endpoint 60052947905 + 94143178827 z. -/
def route1241 : Chain :=
  ⟨⟨50498420633362, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50498420633362 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 5351227 (mod 8388608): B = 50500515688210 (mod 79164837199872), clock 43, endpoint 180166318058 + 282429536481 z. -/
def route1242 : Chain :=
  ⟨⟨50500515688210, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50500515688210 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 5352062 (mod 8388608): B = 50508395736850 (mod 79164837199872), clock 43, endpoint 180194431025 + 282429536481 z. -/
def route1243 : Chain :=
  ⟨⟨50508395736850, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50508395736850 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 5352308 (mod 8388608): B = 50510717284114 (mod 79164837199872), clock 43, endpoint 540608140223 + 847288609443 z. -/
def route1244 : Chain :=
  ⟨⟨50510717284114, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50510717284114 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 5352466 (mod 8388608): B = 50512208359186 (mod 79164837199872), clock 43, endpoint 60069344330 + 94143178827 z. -/
def route1245 : Chain :=
  ⟨⟨50512208359186, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50512208359186 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 5352700 (mod 8388608): B = 50514416660242 (mod 79164837199872), clock 43, endpoint 180215911352 + 282429536481 z. -/
def route1246 : Chain :=
  ⟨⟨50514416660242, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50514416660242 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 5353216 (mod 8388608): B = 50519286247186 (mod 79164837199872), clock 43, endpoint 540699852467 + 847288609443 z. -/
def route1247 : Chain :=
  ⟨⟨50519286247186, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50519286247186 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 5353230 (mod 8388608): B = 50519418367762 (mod 79164837199872), clock 43, endpoint 60077918504 + 94143178827 z. -/
def route1248 : Chain :=
  ⟨⟨50519418367762, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50519418367762 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 5353490 (mod 8388608): B = 50521872035602 (mod 79164837199872), clock 43, endpoint 180242509250 + 282429536481 z. -/
def route1249 : Chain :=
  ⟨⟨50521872035602, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50521872035602 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 5353710 (mod 8388608): B = 50523948216082 (mod 79164837199872), clock 43, endpoint 180249916259 + 282429536481 z. -/
def route1250 : Chain :=
  ⟨⟨50523948216082, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50523948216082 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 5354207 (mod 8388608): B = 50528638496530 (mod 79164837199872), clock 43, endpoint 60088883123 + 94143178827 z. -/
def route1251 : Chain :=
  ⟨⟨50528638496530, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50528638496530 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 5354300 (mod 8388608): B = 50529516154642 (mod 79164837199872), clock 43, endpoint 540809341532 + 847288609443 z. -/
def route1252 : Chain :=
  ⟨⟨50529516154642, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50529516154642 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 5354407 (mod 8388608): B = 50530525933330 (mod 79164837199872), clock 43, endpoint 20030375891 + 31381059609 z. -/
def route1253 : Chain :=
  ⟨⟨50530525933330, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50530525933330 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 5354866 (mod 8388608): B = 50534857600786 (mod 79164837199872), clock 43, endpoint 540866510183 + 847288609443 z. -/
def route1254 : Chain :=
  ⟨⟨50534857600786, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50534857600786 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 5354947 (mod 8388608): B = 50535622012690 (mod 79164837199872), clock 43, endpoint 1622624074667 + 2541865828329 z. -/
def route1255 : Chain :=
  ⟨⟨50535622012690, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50535622012690 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 5355102 (mod 8388608): B = 50537084776210 (mod 79164837199872), clock 43, endpoint 180296782427 + 282429536481 z. -/
def route1256 : Chain :=
  ⟨⟨50537084776210, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50537084776210 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 5355103 (mod 8388608): B = 50537094213394 (mod 79164837199872), clock 43, endpoint 6677659856 + 10460353203 z. -/
def route1257 : Chain :=
  ⟨⟨50537094213394, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50537094213394 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 5355215 (mod 8388608): B = 50538151178002 (mod 79164837199872), clock 43, endpoint 60100195646 + 94143178827 z. -/
def route1258 : Chain :=
  ⟨⟨50538151178002, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50538151178002 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 5355297 (mod 8388608): B = 50538925027090 (mod 79164837199872), clock 43, endpoint 540910043192 + 847288609443 z. -/
def route1259 : Chain :=
  ⟨⟨50538925027090, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50538925027090 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 5355623 (mod 8388608): B = 50542001549074 (mod 79164837199872), clock 43, endpoint 20034924842 + 31381059609 z. -/
def route1260 : Chain :=
  ⟨⟨50542001549074, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50542001549074 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 5355678 (mod 8388608): B = 50542520594194 (mod 79164837199872), clock 43, endpoint 1622845577915 + 2541865828329 z. -/
def route1261 : Chain :=
  ⟨⟨50542520594194, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50542520594194 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 5355806 (mod 8388608): B = 50543728553746 (mod 79164837199872), clock 43, endpoint 60106828286 + 94143178827 z. -/
def route1262 : Chain :=
  ⟨⟨50543728553746, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50543728553746 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 5356129 (mod 8388608): B = 50546776764178 (mod 79164837199872), clock 43, endpoint 540994079081 + 847288609443 z. -/
def route1263 : Chain :=
  ⟨⟨50546776764178, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50546776764178 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 5356206 (mod 8388608): B = 50547503427346 (mod 79164837199872), clock 43, endpoint 180333952148 + 282429536481 z. -/
def route1264 : Chain :=
  ⟨⟨50547503427346, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50547503427346 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 5356535 (mod 8388608): B = 50550608260882 (mod 79164837199872), clock 43, endpoint 541035086978 + 847288609443 z. -/
def route1265 : Chain :=
  ⟨⟨50550608260882, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50550608260882 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 5356558 (mod 8388608): B = 50550825316114 (mod 79164837199872), clock 43, endpoint 541037410085 + 847288609443 z. -/
def route1266 : Chain :=
  ⟨⟨50550825316114, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50550825316114 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 5356779 (mod 8388608): B = 50552910933778 (mod 79164837199872), clock 43, endpoint 541059732119 + 847288609443 z. -/
def route1267 : Chain :=
  ⟨⟨50552910933778, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50552910933778 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 5356808 (mod 8388608): B = 50553184612114 (mod 79164837199872), clock 43, endpoint 180354220418 + 282429536481 z. -/
def route1268 : Chain :=
  ⟨⟨50553184612114, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50553184612114 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 5357156 (mod 8388608): B = 50556468752146 (mod 79164837199872), clock 43, endpoint 180365936960 + 282429536481 z. -/
def route1269 : Chain :=
  ⟨⟨50556468752146, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50556468752146 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 5357223 (mod 8388608): B = 50557101043474 (mod 79164837199872), clock 43, endpoint 6680303435 + 10460353203 z. -/
def route1270 : Chain :=
  ⟨⟨50557101043474, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50557101043474 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 5357528 (mod 8388608): B = 50559979384594 (mod 79164837199872), clock 43, endpoint 180378461540 + 282429536481 z. -/
def route1271 : Chain :=
  ⟨⟨50559979384594, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50559979384594 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 5357593 (mod 8388608): B = 50560592801554 (mod 79164837199872), clock 43, endpoint 60126883325 + 94143178827 z. -/
def route1272 : Chain :=
  ⟨⟨50560592801554, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50560592801554 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 5357876 (mod 8388608): B = 50563263524626 (mod 79164837199872), clock 43, endpoint 180390178082 + 282429536481 z. -/
def route1273 : Chain :=
  ⟨⟨50563263524626, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50563263524626 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 5357953 (mod 8388608): B = 50563990187794 (mod 79164837199872), clock 43, endpoint 20043641171 + 31381059609 z. -/
def route1274 : Chain :=
  ⟨⟨50563990187794, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50563990187794 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 5358063 (mod 8388608): B = 50565028278034 (mod 79164837199872), clock 43, endpoint 6681350891 + 10460353203 z. -/
def route1275 : Chain :=
  ⟨⟨50565028278034, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50565028278034 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 5358139 (mod 8388608): B = 50565745504018 (mod 79164837199872), clock 43, endpoint 60133010942 + 94143178827 z. -/
def route1276 : Chain :=
  ⟨⟨50565745504018, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50565745504018 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 5358351 (mod 8388608): B = 50567746187026 (mod 79164837199872), clock 43, endpoint 60135390164 + 94143178827 z. -/
def route1277 : Chain :=
  ⟨⟨50567746187026, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50567746187026 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 5358433 (mod 8388608): B = 50568520036114 (mod 79164837199872), clock 43, endpoint 180408931283 + 282429536481 z. -/
def route1278 : Chain :=
  ⟨⟨50568520036114, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50568520036114 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 5358475 (mod 8388608): B = 50568916397842 (mod 79164837199872), clock 43, endpoint 20045593928 + 31381059609 z. -/
def route1279 : Chain :=
  ⟨⟨50568916397842, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50568916397842 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 5358851 (mod 8388608): B = 50572464779026 (mod 79164837199872), clock 43, endpoint 180423004601 + 282429536481 z. -/
def route1280 : Chain :=
  ⟨⟨50572464779026, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50572464779026 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 5358960 (mod 8388608): B = 50573493432082 (mod 79164837199872), clock 43, endpoint 541280023310 + 847288609443 z. -/
def route1281 : Chain :=
  ⟨⟨50573493432082, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50573493432082 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 5359096 (mod 8388608): B = 50574776889106 (mod 79164837199872), clock 43, endpoint 180431253317 + 282429536481 z. -/
def route1282 : Chain :=
  ⟨⟨50574776889106, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50574776889106 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 5359175 (mod 8388608): B = 50575522426642 (mod 79164837199872), clock 43, endpoint 180433913105 + 282429536481 z. -/
def route1283 : Chain :=
  ⟨⟨50575522426642, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50575522426642 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 5359732 (mod 8388608): B = 50580778938130 (mod 79164837199872), clock 43, endpoint 180452666306 + 282429536481 z. -/
def route1284 : Chain :=
  ⟨⟨50580778938130, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50580778938130 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 5360227 (mod 8388608): B = 50585450344210 (mod 79164837199872), clock 43, endpoint 60156444026 + 94143178827 z. -/
def route1285 : Chain :=
  ⟨⟨50585450344210, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50585450344210 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 5360434 (mod 8388608): B = 50587403841298 (mod 79164837199872), clock 43, endpoint 541428904199 + 847288609443 z. -/
def route1286 : Chain :=
  ⟨⟨50587403841298, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50587403841298 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 5360452 (mod 8388608): B = 50587573710610 (mod 79164837199872), clock 43, endpoint 180476907428 + 282429536481 z. -/
def route1287 : Chain :=
  ⟨⟨50587573710610, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50587573710610 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 5360627 (mod 8388608): B = 50589225217810 (mod 79164837199872), clock 43, endpoint 180482799368 + 282429536481 z. -/
def route1288 : Chain :=
  ⟨⟨50589225217810, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50589225217810 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 5360858 (mod 8388608): B = 50591405207314 (mod 79164837199872), clock 43, endpoint 180490576727 + 282429536481 z. -/
def route1289 : Chain :=
  ⟨⟨50591405207314, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50591405207314 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 5361403 (mod 8388608): B = 50596548472594 (mod 79164837199872), clock 43, endpoint 180508925909 + 282429536481 z. -/
def route1290 : Chain :=
  ⟨⟨50596548472594, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50596548472594 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 5361519 (mod 8388608): B = 50597643185938 (mod 79164837199872), clock 43, endpoint 6685660424 + 10460353203 z. -/
def route1291 : Chain :=
  ⟨⟨50597643185938, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50597643185938 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 5361563 (mod 8388608): B = 50598058422034 (mod 79164837199872), clock 43, endpoint 541542938474 + 847288609443 z. -/
def route1292 : Chain :=
  ⟨⟨50598058422034, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50598058422034 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 5361577 (mod 8388608): B = 50598190542610 (mod 79164837199872), clock 43, endpoint 6685732748 + 10460353203 z. -/
def route1293 : Chain :=
  ⟨⟨50598190542610, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50598190542610 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 5361682 (mod 8388608): B = 50599181446930 (mod 79164837199872), clock 43, endpoint 180518319344 + 282429536481 z. -/
def route1294 : Chain :=
  ⟨⟨50599181446930, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50599181446930 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 5361817 (mod 8388608): B = 50600455466770 (mod 79164837199872), clock 43, endpoint 20058096062 + 31381059609 z. -/
def route1295 : Chain :=
  ⟨⟨50600455466770, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50600455466770 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 5362107 (mod 8388608): B = 50603192250130 (mod 79164837199872), clock 43, endpoint 60177542780 + 94143178827 z. -/
def route1296 : Chain :=
  ⟨⟨50603192250130, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50603192250130 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 5362116 (mod 8388608): B = 50603277184786 (mod 79164837199872), clock 43, endpoint 541598794058 + 847288609443 z. -/
def route1297 : Chain :=
  ⟨⟨50603277184786, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50603277184786 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 5362147 (mod 8388608): B = 50603569737490 (mod 79164837199872), clock 43, endpoint 541601925203 + 847288609443 z. -/
def route1298 : Chain :=
  ⟨⟨50603569737490, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50603569737490 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 5362180 (mod 8388608): B = 50603881164562 (mod 79164837199872), clock 43, endpoint 60178362041 + 94143178827 z. -/
def route1299 : Chain :=
  ⟨⟨50603881164562, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50603881164562 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 5362209 (mod 8388608): B = 50604154842898 (mod 79164837199872), clock 43, endpoint 4874473687439 + 7625597484987 z. -/
def route1300 : Chain :=
  ⟨⟨50604154842898, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50604154842898 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 5362374 (mod 8388608): B = 50605711978258 (mod 79164837199872), clock 43, endpoint 20060179751 + 31381059609 z. -/
def route1301 : Chain :=
  ⟨⟨50605711978258, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50605711978258 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 5362419 (mod 8388608): B = 50606136651538 (mod 79164837199872), clock 43, endpoint 541629398477 + 847288609443 z. -/
def route1302 : Chain :=
  ⟨⟨50606136651538, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50606136651538 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 5362455 (mod 8388608): B = 50606476390162 (mod 79164837199872), clock 43, endpoint 60181448294 + 94143178827 z. -/
def route1303 : Chain :=
  ⟨⟨50606476390162, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50606476390162 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 5362524 (mod 8388608): B = 50607127555858 (mod 79164837199872), clock 43, endpoint 541640003969 + 847288609443 z. -/
def route1304 : Chain :=
  ⟨⟨50607127555858, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50607127555858 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 5362877 (mod 8388608): B = 50610458881810 (mod 79164837199872), clock 43, endpoint 60186184292 + 94143178827 z. -/
def route1305 : Chain :=
  ⟨⟨50610458881810, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50610458881810 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 5362889 (mod 8388608): B = 50610572128018 (mod 79164837199872), clock 43, endpoint 180558956891 + 282429536481 z. -/
def route1306 : Chain :=
  ⟨⟨50610572128018, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50610572128018 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 5363087 (mod 8388608): B = 50612440690450 (mod 79164837199872), clock 43, endpoint 60188541068 + 94143178827 z. -/
def route1307 : Chain :=
  ⟨⟨50612440690450, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50612440690450 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 5363235 (mod 8388608): B = 50613837393682 (mod 79164837199872), clock 43, endpoint 541711818287 + 847288609443 z. -/
def route1308 : Chain :=
  ⟨⟨50613837393682, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50613837393682 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 5363841 (mod 8388608): B = 50619556327186 (mod 79164837199872), clock 43, endpoint 20065667672 + 31381059609 z. -/
def route1309 : Chain :=
  ⟨⟨50619556327186, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50619556327186 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 5363899 (mod 8388608): B = 50620103683858 (mod 79164837199872), clock 43, endpoint 180592961798 + 282429536481 z. -/
def route1310 : Chain :=
  ⟨⟨50620103683858, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50620103683858 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 5364057 (mod 8388608): B = 50621594758930 (mod 79164837199872), clock 43, endpoint 60199427126 + 94143178827 z. -/
def route1311 : Chain :=
  ⟨⟨50621594758930, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50621594758930 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 5364777 (mod 8388608): B = 50628389531410 (mod 79164837199872), clock 43, endpoint 20069169167 + 31381059609 z. -/
def route1312 : Chain :=
  ⟨⟨50628389531410, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50628389531410 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 5364971 (mod 8388608): B = 50630220345106 (mod 79164837199872), clock 43, endpoint 541887162401 + 847288609443 z. -/
def route1313 : Chain :=
  ⟨⟨50630220345106, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50630220345106 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 5365031 (mod 8388608): B = 50630786576146 (mod 79164837199872), clock 43, endpoint 60210358076 + 94143178827 z. -/
def route1314 : Chain :=
  ⟨⟨50630786576146, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50630786576146 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 5365721 (mod 8388608): B = 50637298233106 (mod 79164837199872), clock 43, endpoint 6690900197 + 10460353203 z. -/
def route1315 : Chain :=
  ⟨⟨50637298233106, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50637298233106 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 5365748 (mod 8388608): B = 50637553037074 (mod 79164837199872), clock 43, endpoint 541965643031 + 847288609443 z. -/
def route1316 : Chain :=
  ⟨⟨50637553037074, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50637553037074 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 5365952 (mod 8388608): B = 50639478222610 (mod 79164837199872), clock 43, endpoint 180662082662 + 282429536481 z. -/
def route1317 : Chain :=
  ⟨⟨50639478222610, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50639478222610 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 5366095 (mod 8388608): B = 50640827739922 (mod 79164837199872), clock 43, endpoint 180666897221 + 282429536481 z. -/
def route1318 : Chain :=
  ⟨⟨50640827739922, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50640827739922 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 5366321 (mod 8388608): B = 50642960543506 (mod 79164837199872), clock 43, endpoint 60224835413 + 94143178827 z. -/
def route1319 : Chain :=
  ⟨⟨50642960543506, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50642960543506 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 5366429 (mod 8388608): B = 50643979759378 (mod 79164837199872), clock 43, endpoint 60226047470 + 94143178827 z. -/
def route1320 : Chain :=
  ⟨⟨50643979759378, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50643979759378 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 5366718 (mod 8388608): B = 50646707105554 (mod 79164837199872), clock 43, endpoint 180687872522 + 282429536481 z. -/
def route1321 : Chain :=
  ⟨⟨50646707105554, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50646707105554 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 5366754 (mod 8388608): B = 50647046844178 (mod 79164837199872), clock 43, endpoint 180689084579 + 282429536481 z. -/
def route1322 : Chain :=
  ⟨⟨50647046844178, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50647046844178 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 5366809 (mod 8388608): B = 50647565889298 (mod 79164837199872), clock 43, endpoint 6692256902 + 10460353203 z. -/
def route1323 : Chain :=
  ⟨⟨50647565889298, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50647565889298 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 5367565 (mod 8388608): B = 50654700400402 (mod 79164837199872), clock 43, endpoint 20079598835 + 31381059609 z. -/
def route1324 : Chain :=
  ⟨⟨50654700400402, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50654700400402 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 5368274 (mod 8388608): B = 50661391363858 (mod 79164837199872), clock 43, endpoint 542220780836 + 847288609443 z. -/
def route1325 : Chain :=
  ⟨⟨50661391363858, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50661391363858 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 5368530 (mod 8388608): B = 50663807282962 (mod 79164837199872), clock 43, endpoint 180748879346 + 282429536481 z. -/
def route1326 : Chain :=
  ⟨⟨50663807282962, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50663807282962 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 5368681 (mod 8388608): B = 50665232297746 (mod 79164837199872), clock 43, endpoint 6694591232 + 10460353203 z. -/
def route1327 : Chain :=
  ⟨⟨50665232297746, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50665232297746 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 5368722 (mod 8388608): B = 50665619222290 (mod 79164837199872), clock 43, endpoint 60251781215 + 94143178827 z. -/
def route1328 : Chain :=
  ⟨⟨50665619222290, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50665619222290 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 5368959 (mod 8388608): B = 50667855834898 (mod 79164837199872), clock 43, endpoint 20084813669 + 31381059609 z. -/
def route1329 : Chain :=
  ⟨⟨50667855834898, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50667855834898 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 5368992 (mod 8388608): B = 50668167261970 (mod 79164837199872), clock 43, endpoint 180764434064 + 282429536481 z. -/
def route1330 : Chain :=
  ⟨⟨50668167261970, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50668167261970 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 5369122 (mod 8388608): B = 50669394095890 (mod 79164837199872), clock 43, endpoint 180768810935 + 282429536481 z. -/
def route1331 : Chain :=
  ⟨⟨50669394095890, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50669394095890 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 5369139 (mod 8388608): B = 50669554528018 (mod 79164837199872), clock 43, endpoint 60256461098 + 94143178827 z. -/
def route1332 : Chain :=
  ⟨⟨50669554528018, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50669554528018 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 5369156 (mod 8388608): B = 50669714960146 (mod 79164837199872), clock 43, endpoint 1626929600870 + 2541865828329 z. -/
def route1333 : Chain :=
  ⟨⟨50669714960146, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50669714960146 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 5369522 (mod 8388608): B = 50673168969490 (mod 79164837199872), clock 43, endpoint 20086919804 + 31381059609 z. -/
def route1334 : Chain :=
  ⟨⟨50673168969490, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50673168969490 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 5370513 (mod 8388608): B = 50682521218834 (mod 79164837199872), clock 43, endpoint 180815643434 + 282429536481 z. -/
def route1335 : Chain :=
  ⟨⟨50682521218834, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50682521218834 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 5370653 (mod 8388608): B = 50683842424594 (mod 79164837199872), clock 43, endpoint 180820356986 + 282429536481 z. -/
def route1336 : Chain :=
  ⟨⟨50683842424594, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50683842424594 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 5371035 (mod 8388608): B = 50687447428882 (mod 79164837199872), clock 43, endpoint 180833218247 + 282429536481 z. -/
def route1337 : Chain :=
  ⟨⟨50687447428882, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50687447428882 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 5371139 (mod 8388608): B = 50688428896018 (mod 79164837199872), clock 43, endpoint 180836719742 + 282429536481 z. -/
def route1338 : Chain :=
  ⟨⟨50688428896018, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50688428896018 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 5371297 (mod 8388608): B = 50689919971090 (mod 79164837199872), clock 43, endpoint 60280679774 + 94143178827 z. -/
def route1339 : Chain :=
  ⟨⟨50689919971090, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50689919971090 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 5371332 (mod 8388608): B = 50690250272530 (mod 79164837199872), clock 43, endpoint 60281072570 + 94143178827 z. -/
def route1340 : Chain :=
  ⟨⟨50690250272530, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50690250272530 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 5371337 (mod 8388608): B = 50690297458450 (mod 79164837199872), clock 43, endpoint 60281128685 + 94143178827 z. -/
def route1341 : Chain :=
  ⟨⟨50690297458450, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50690297458450 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 5371892 (mod 8388608): B = 50695535095570 (mod 79164837199872), clock 43, endpoint 1627758647228 + 2541865828329 z. -/
def route1342 : Chain :=
  ⟨⟨50695535095570, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50695535095570 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 5372206 (mod 8388608): B = 50698498371346 (mod 79164837199872), clock 43, endpoint 60290881247 + 94143178827 z. -/
def route1343 : Chain :=
  ⟨⟨50698498371346, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50698498371346 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 5372400 (mod 8388608): B = 50700329185042 (mod 79164837199872), clock 43, endpoint 20097686153 + 31381059609 z. -/
def route1344 : Chain :=
  ⟨⟨50700329185042, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50700329185042 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 5372505 (mod 8388608): B = 50701320089362 (mod 79164837199872), clock 43, endpoint 20098078949 + 31381059609 z. -/
def route1345 : Chain :=
  ⟨⟨50701320089362, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50701320089362 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 5372586 (mod 8388608): B = 50702084501266 (mod 79164837199872), clock 43, endpoint 60295145888 + 94143178827 z. -/
def route1346 : Chain :=
  ⟨⟨50702084501266, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50702084501266 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 5372931 (mod 8388608): B = 50705340329746 (mod 79164837199872), clock 43, endpoint 542691159599 + 847288609443 z. -/
def route1347 : Chain :=
  ⟨⟨50705340329746, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50705340329746 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 5373026 (mod 8388608): B = 50706236862226 (mod 79164837199872), clock 43, endpoint 6700009322 + 10460353203 z. -/
def route1348 : Chain :=
  ⟨⟨50706236862226, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50706236862226 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 5373097 (mod 8388608): B = 50706906902290 (mod 79164837199872), clock 43, endpoint 20100293570 + 31381059609 z. -/
def route1349 : Chain :=
  ⟨⟨50706906902290, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50706906902290 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 5373332 (mod 8388608): B = 50709124640530 (mod 79164837199872), clock 43, endpoint 180910554158 + 282429536481 z. -/
def route1350 : Chain :=
  ⟨⟨50709124640530, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50709124640530 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 5373662 (mod 8388608): B = 50712238911250 (mod 79164837199872), clock 43, endpoint 542764994015 + 847288609443 z. -/
def route1351 : Chain :=
  ⟨⟨50712238911250, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50712238911250 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 5374318 (mod 8388608): B = 50718429703954 (mod 79164837199872), clock 43, endpoint 180943751027 + 282429536481 z. -/
def route1352 : Chain :=
  ⟨⟨50718429703954, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50718429703954 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 5374674 (mod 8388608): B = 50721789341458 (mod 79164837199872), clock 43, endpoint 60318578972 + 94143178827 z. -/
def route1353 : Chain :=
  ⟨⟨50721789341458, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50721789341458 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 5374727 (mod 8388608): B = 50722289512210 (mod 79164837199872), clock 43, endpoint 180957521333 + 282429536481 z. -/
def route1354 : Chain :=
  ⟨⟨50722289512210, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50722289512210 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 5374848 (mod 8388608): B = 50723431411474 (mod 79164837199872), clock 43, endpoint 60320531729 + 94143178827 z. -/
def route1355 : Chain :=
  ⟨⟨50723431411474, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50723431411474 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 5374945 (mod 8388608): B = 50724346818322 (mod 79164837199872), clock 43, endpoint 180964861004 + 282429536481 z. -/
def route1356 : Chain :=
  ⟨⟨50724346818322, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50724346818322 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 5375387 (mod 8388608): B = 50728518053650 (mod 79164837199872), clock 43, endpoint 542939227076 + 847288609443 z. -/
def route1357 : Chain :=
  ⟨⟨50728518053650, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50728518053650 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 5375440 (mod 8388608): B = 50729018224402 (mod 79164837199872), clock 43, endpoint 60327175592 + 94143178827 z. -/
def route1358 : Chain :=
  ⟨⟨50729018224402, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50729018224402 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 5375529 (mod 8388608): B = 50729858133778 (mod 79164837199872), clock 43, endpoint 180984523250 + 282429536481 z. -/
def route1359 : Chain :=
  ⟨⟨50729858133778, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50729858133778 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 5375976 (mod 8388608): B = 50734076555026 (mod 79164837199872), clock 43, endpoint 542998718828 + 847288609443 z. -/
def route1360 : Chain :=
  ⟨⟨50734076555026, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50734076555026 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 5376524 (mod 8388608): B = 50739248131858 (mod 79164837199872), clock 43, endpoint 543054069389 + 847288609443 z. -/
def route1361 : Chain :=
  ⟨⟨50739248131858, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50739248131858 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 5376929 (mod 8388608): B = 50743070191378 (mod 79164837199872), clock 43, endpoint 181031658761 + 282429536481 z. -/
def route1362 : Chain :=
  ⟨⟨50743070191378, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50743070191378 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 5377241 (mod 8388608): B = 50746014592786 (mod 79164837199872), clock 43, endpoint 20115795917 + 31381059609 z. -/
def route1363 : Chain :=
  ⟨⟨50746014592786, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50746014592786 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 5377411 (mod 8388608): B = 50747618914066 (mod 79164837199872), clock 43, endpoint 543143660534 + 847288609443 z. -/
def route1364 : Chain :=
  ⟨⟨50747618914066, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50747618914066 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 5377458 (mod 8388608): B = 50748062461714 (mod 79164837199872), clock 43, endpoint 543148407758 + 847288609443 z. -/
def route1365 : Chain :=
  ⟨⟨50748062461714, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50748062461714 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 5377633 (mod 8388608): B = 50749713968914 (mod 79164837199872), clock 43, endpoint 60351787064 + 94143178827 z. -/
def route1366 : Chain :=
  ⟨⟨50749713968914, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50749713968914 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 5377758 (mod 8388608): B = 50750893616914 (mod 79164837199872), clock 43, endpoint 543178709156 + 847288609443 z. -/
def route1367 : Chain :=
  ⟨⟨50750893616914, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50750893616914 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 5377851 (mod 8388608): B = 50751771275026 (mod 79164837199872), clock 43, endpoint 543188102591 + 847288609443 z. -/
def route1368 : Chain :=
  ⟨⟨50751771275026, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50751771275026 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 5377915 (mod 8388608): B = 50752375254802 (mod 79164837199872), clock 43, endpoint 181064855630 + 282429536481 z. -/
def route1369 : Chain :=
  ⟨⟨50752375254802, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50752375254802 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 5377932 (mod 8388608): B = 50752535686930 (mod 79164837199872), clock 43, endpoint 543196283969 + 847288609443 z. -/
def route1370 : Chain :=
  ⟨⟨50752535686930, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50752535686930 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 5378077 (mod 8388608): B = 50753904078610 (mod 79164837199872), clock 43, endpoint 6706307774 + 10460353203 z. -/
def route1371 : Chain :=
  ⟨⟨50753904078610, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50753904078610 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 5379495 (mod 8388608): B = 50767286005522 (mod 79164837199872), clock 43, endpoint 181118051426 + 282429536481 z. -/
def route1372 : Chain :=
  ⟨⟨50767286005522, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50767286005522 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 5379969 (mod 8388608): B = 50771759230738 (mod 79164837199872), clock 43, endpoint 60378003389 + 94143178827 z. -/
def route1373 : Chain :=
  ⟨⟨50771759230738, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50771759230738 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 5380606 (mod 8388608): B = 50777770716946 (mod 79164837199872), clock 43, endpoint 543466370465 + 847288609443 z. -/
def route1374 : Chain :=
  ⟨⟨50777770716946, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50777770716946 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 5380868 (mod 8388608): B = 50780243259154 (mod 79164837199872), clock 43, endpoint 543492833690 + 847288609443 z. -/
def route1375 : Chain :=
  ⟨⟨50780243259154, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50780243259154 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 5381131 (mod 8388608): B = 50782725238546 (mod 79164837199872), clock 43, endpoint 181173132641 + 282429536481 z. -/
def route1376 : Chain :=
  ⟨⟨50782725238546, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50782725238546 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 5381358 (mod 8388608): B = 50784867479314 (mod 79164837199872), clock 43, endpoint 60393591776 + 94143178827 z. -/
def route1377 : Chain :=
  ⟨⟨50784867479314, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50784867479314 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 5382385 (mod 8388608): B = 50794559467282 (mod 79164837199872), clock 43, endpoint 181215352595 + 282429536481 z. -/
def route1378 : Chain :=
  ⟨⟨50794559467282, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50794559467282 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 5382941 (mod 8388608): B = 50799806541586 (mod 79164837199872), clock 43, endpoint 181234072127 + 282429536481 z. -/
def route1379 : Chain :=
  ⟨⟨50799806541586, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50799806541586 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 5382980 (mod 8388608): B = 50800174591762 (mod 79164837199872), clock 43, endpoint 1631118466676 + 2541865828329 z. -/
def route1380 : Chain :=
  ⟨⟨50800174591762, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50800174591762 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 5383129 (mod 8388608): B = 50801580732178 (mod 79164837199872), clock 43, endpoint 20137822418 + 31381059609 z. -/
def route1381 : Chain :=
  ⟨⟨50801580732178, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50801580732178 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 5383203 (mod 8388608): B = 50802279083794 (mod 79164837199872), clock 43, endpoint 60414297734 + 94143178827 z. -/
def route1382 : Chain :=
  ⟨⟨50802279083794, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50802279083794 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 5383323 (mod 8388608): B = 50803411545874 (mod 79164837199872), clock 43, endpoint 181246933388 + 282429536481 z. -/
def route1383 : Chain :=
  ⟨⟨50803411545874, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50803411545874 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 5383691 (mod 8388608): B = 50806884429586 (mod 79164837199872), clock 43, endpoint 60419774432 + 94143178827 z. -/
def route1384 : Chain :=
  ⟨⟨50806884429586, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50806884429586 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 5383970 (mod 8388608): B = 50809517403922 (mod 79164837199872), clock 43, endpoint 60422905577 + 94143178827 z. -/
def route1385 : Chain :=
  ⟨⟨50809517403922, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50809517403922 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 5384161 (mod 8388608): B = 50811319906066 (mod 79164837199872), clock 43, endpoint 181275147362 + 282429536481 z. -/
def route1386 : Chain :=
  ⟨⟨50811319906066, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50811319906066 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 5384178 (mod 8388608): B = 50811480338194 (mod 79164837199872), clock 43, endpoint 60425239907 + 94143178827 z. -/
def route1387 : Chain :=
  ⟨⟨50811480338194, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50811480338194 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 5384402 (mod 8388608): B = 50813594267410 (mod 79164837199872), clock 43, endpoint 181283261402 + 282429536481 z. -/
def route1388 : Chain :=
  ⟨⟨50813594267410, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50813594267410 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 5384804 (mod 8388608): B = 50817388015378 (mod 79164837199872), clock 43, endpoint 60432265343 + 94143178827 z. -/
def route1389 : Chain :=
  ⟨⟨50817388015378, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50817388015378 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 5385085 (mod 8388608): B = 50820039864082 (mod 79164837199872), clock 43, endpoint 6715046549 + 10460353203 z. -/
def route1390 : Chain :=
  ⟨⟨50820039864082, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50820039864082 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 5385106 (mod 8388608): B = 50820238044946 (mod 79164837199872), clock 43, endpoint 20145218204 + 31381059609 z. -/
def route1391 : Chain :=
  ⟨⟨50820238044946, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50820238044946 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 5385946 (mod 8388608): B = 50828165279506 (mod 79164837199872), clock 43, endpoint 20148360572 + 31381059609 z. -/
def route1392 : Chain :=
  ⟨⟨50828165279506, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50828165279506 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 5386023 (mod 8388608): B = 50828891942674 (mod 79164837199872), clock 43, endpoint 60445945865 + 94143178827 z. -/
def route1393 : Chain :=
  ⟨⟨50828891942674, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50828891942674 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 5386403 (mod 8388608): B = 50832478072594 (mod 79164837199872), clock 43, endpoint 544051894556 + 847288609443 z. -/
def route1394 : Chain :=
  ⟨⟨50832478072594, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50832478072594 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 5386440 (mod 8388608): B = 50832827248402 (mod 79164837199872), clock 43, endpoint 60450625748 + 94143178827 z. -/
def route1395 : Chain :=
  ⟨⟨50832827248402, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50832827248402 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 5386465 (mod 8388608): B = 50833063178002 (mod 79164837199872), clock 43, endpoint 544058156846 + 847288609443 z. -/
def route1396 : Chain :=
  ⟨⟨50833063178002, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50833063178002 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 5386475 (mod 8388608): B = 50833157549842 (mod 79164837199872), clock 43, endpoint 60451018544 + 94143178827 z. -/
def route1397 : Chain :=
  ⟨⟨50833157549842, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50833157549842 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 5386484 (mod 8388608): B = 50833242484498 (mod 79164837199872), clock 43, endpoint 544060075934 + 847288609443 z. -/
def route1398 : Chain :=
  ⟨⟨50833242484498, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50833242484498 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 5386546 (mod 8388608): B = 50833827589906 (mod 79164837199872), clock 43, endpoint 544066338224 + 847288609443 z. -/
def route1399 : Chain :=
  ⟨⟨50833827589906, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50833827589906 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 5386838 (mod 8388608): B = 50836583247634 (mod 79164837199872), clock 43, endpoint 1632287494766 + 2541865828329 z. -/
def route1400 : Chain :=
  ⟨⟨50836583247634, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50836583247634 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 5386881 (mod 8388608): B = 50836989046546 (mod 79164837199872), clock 43, endpoint 6717286109 + 10460353203 z. -/
def route1401 : Chain :=
  ⟨⟨50836989046546, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50836989046546 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 5386919 (mod 8388608): B = 50837347659538 (mod 79164837199872), clock 43, endpoint 6717333494 + 10460353203 z. -/
def route1402 : Chain :=
  ⟨⟨50837347659538, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50837347659538 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 5386978 (mod 8388608): B = 50837904453394 (mod 79164837199872), clock 43, endpoint 1632329916734 + 2541865828329 z. -/
def route1403 : Chain :=
  ⟨⟨50837904453394, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50837904453394 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 5387347 (mod 8388608): B = 50841386774290 (mod 79164837199872), clock 43, endpoint 60460804775 + 94143178827 z. -/
def route1404 : Chain :=
  ⟨⟨50841386774290, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50841386774290 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 5387656 (mod 8388608): B = 50844302864146 (mod 79164837199872), clock 43, endpoint 4897606080701 + 7625597484987 z. -/
def route1405 : Chain :=
  ⟨⟨50844302864146, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50844302864146 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 5387790 (mod 8388608): B = 50845567446802 (mod 79164837199872), clock 43, endpoint 181397329346 + 282429536481 z. -/
def route1406 : Chain :=
  ⟨⟨50845567446802, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50845567446802 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 5388413 (mod 8388608): B = 50851446812434 (mod 79164837199872), clock 43, endpoint 20157589406 + 31381059609 z. -/
def route1407 : Chain :=
  ⟨⟨50851446812434, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50851446812434 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 5388529 (mod 8388608): B = 50852541525778 (mod 79164837199872), clock 43, endpoint 60474070055 + 94143178827 z. -/
def route1408 : Chain :=
  ⟨⟨50852541525778, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50852541525778 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 5388788 (mod 8388608): B = 50854985756434 (mod 79164837199872), clock 43, endpoint 181430930234 + 282429536481 z. -/
def route1409 : Chain :=
  ⟨⟨50854985756434, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50854985756434 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 5389441 (mod 8388608): B = 50861148237586 (mod 79164837199872), clock 43, endpoint 60484305197 + 94143178827 z. -/
def route1410 : Chain :=
  ⟨⟨50861148237586, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50861148237586 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 5389597 (mod 8388608): B = 50862620438290 (mod 79164837199872), clock 43, endpoint 20162018648 + 31381059609 z. -/
def route1411 : Chain :=
  ⟨⟨50862620438290, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50862620438290 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 5389610 (mod 8388608): B = 50862743121682 (mod 79164837199872), clock 43, endpoint 60486201839 + 94143178827 z. -/
def route1412 : Chain :=
  ⟨⟨50862743121682, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50862743121682 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 5389763 (mod 8388608): B = 50864187010834 (mod 79164837199872), clock 43, endpoint 181463756753 + 282429536481 z. -/
def route1413 : Chain :=
  ⟨⟨50864187010834, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50864187010834 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 5389782 (mod 8388608): B = 50864366317330 (mod 79164837199872), clock 43, endpoint 60488132150 + 94143178827 z. -/
def route1414 : Chain :=
  ⟨⟨50864366317330, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50864366317330 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 5389807 (mod 8388608): B = 50864602246930 (mod 79164837199872), clock 43, endpoint 20162804240 + 31381059609 z. -/
def route1415 : Chain :=
  ⟨⟨50864602246930, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50864602246930 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 5390027 (mod 8388608): B = 50866678427410 (mod 79164837199872), clock 43, endpoint 60490881722 + 94143178827 z. -/
def route1416 : Chain :=
  ⟨⟨50866678427410, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50866678427410 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 5390134 (mod 8388608): B = 50867688206098 (mod 79164837199872), clock 43, endpoint 181476247664 + 282429536481 z. -/
def route1417 : Chain :=
  ⟨⟨50867688206098, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50867688206098 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 5390468 (mod 8388608): B = 50870840225554 (mod 79164837199872), clock 43, endpoint 544462478552 + 847288609443 z. -/
def route1418 : Chain :=
  ⟨⟨50870840225554, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50870840225554 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 5390546 (mod 8388608): B = 50871576325906 (mod 79164837199872), clock 43, endpoint 544470356918 + 847288609443 z. -/
def route1419 : Chain :=
  ⟨⟨50871576325906, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50871576325906 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 5390958 (mod 8388608): B = 50875464445714 (mod 79164837199872), clock 43, endpoint 181503990281 + 282429536481 z. -/
def route1420 : Chain :=
  ⟨⟨50875464445714, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50875464445714 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 5391138 (mod 8388608): B = 50877163138834 (mod 79164837199872), clock 43, endpoint 544530151685 + 847288609443 z. -/
def route1421 : Chain :=
  ⟨⟨50877163138834, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50877163138834 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 5391303 (mod 8388608): B = 50878720274194 (mod 79164837199872), clock 43, endpoint 20168400647 + 31381059609 z. -/
def route1422 : Chain :=
  ⟨⟨50878720274194, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50878720274194 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 5391933 (mod 8388608): B = 50884665700114 (mod 79164837199872), clock 43, endpoint 20170757423 + 31381059609 z. -/
def route1423 : Chain :=
  ⟨⟨50884665700114, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50884665700114 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 5392304 (mod 8388608): B = 50888166895378 (mod 79164837199872), clock 43, endpoint 181549307711 + 282429536481 z. -/
def route1424 : Chain :=
  ⟨⟨50888166895378, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50888166895378 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 5392594 (mod 8388608): B = 50890903678738 (mod 79164837199872), clock 43, endpoint 181559071496 + 282429536481 z. -/
def route1425 : Chain :=
  ⟨⟨50890903678738, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50890903678738 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 5392878 (mod 8388608): B = 50893583838994 (mod 79164837199872), clock 43, endpoint 544705899815 + 847288609443 z. -/
def route1426 : Chain :=
  ⟨⟨50893583838994, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50893583838994 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 5393003 (mod 8388608): B = 50894763486994 (mod 79164837199872), clock 43, endpoint 181572841802 + 282429536481 z. -/
def route1427 : Chain :=
  ⟨⟨50894763486994, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50894763486994 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 5393127 (mod 8388608): B = 50895933697810 (mod 79164837199872), clock 43, endpoint 60525672221 + 94143178827 z. -/
def route1428 : Chain :=
  ⟨⟨50895933697810, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50895933697810 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 5393213 (mod 8388608): B = 50896745295634 (mod 79164837199872), clock 43, endpoint 181579912130 + 282429536481 z. -/
def route1429 : Chain :=
  ⟨⟨50896745295634, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50896745295634 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 5393284 (mod 8388608): B = 50897415335698 (mod 79164837199872), clock 43, endpoint 544746907712 + 847288609443 z. -/
def route1430 : Chain :=
  ⟨⟨50897415335698, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50897415335698 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 5393296 (mod 8388608): B = 50897528581906 (mod 79164837199872), clock 43, endpoint 544748119769 + 847288609443 z. -/
def route1431 : Chain :=
  ⟨⟨50897528581906, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50897528581906 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 5393313 (mod 8388608): B = 50897689014034 (mod 79164837199872), clock 43, endpoint 1634249510543 + 2541865828329 z. -/
def route1432 : Chain :=
  ⟨⟨50897689014034, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50897689014034 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 5393366 (mod 8388608): B = 50898189184786 (mod 79164837199872), clock 43, endpoint 544755190097 + 847288609443 z. -/
def route1433 : Chain :=
  ⟨⟨50898189184786, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50898189184786 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 5393426 (mod 8388608): B = 50898755415826 (mod 79164837199872), clock 43, endpoint 20176342607 + 31381059609 z. -/
def route1434 : Chain :=
  ⟨⟨50898755415826, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50898755415826 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 5393577 (mod 8388608): B = 50900180430610 (mod 79164837199872), clock 43, endpoint 60530722454 + 94143178827 z. -/
def route1435 : Chain :=
  ⟨⟨50900180430610, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50900180430610 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 5394082 (mod 8388608): B = 50904946208530 (mod 79164837199872), clock 43, endpoint 181609169816 + 282429536481 z. -/
def route1436 : Chain :=
  ⟨⟨50904946208530, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50904946208530 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 5394505 (mod 8388608): B = 50908938137362 (mod 79164837199872), clock 43, endpoint 20180379053 + 31381059609 z. -/
def route1437 : Chain :=
  ⟨⟨50908938137362, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50908938137362 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 5394740 (mod 8388608): B = 50911155875602 (mod 79164837199872), clock 43, endpoint 1634681911547 + 2541865828329 z. -/
def route1438 : Chain :=
  ⟨⟨50911155875602, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50911155875602 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 5394893 (mod 8388608): B = 50912599764754 (mod 79164837199872), clock 43, endpoint 20181830528 + 31381059609 z. -/
def route1439 : Chain :=
  ⟨⟨50912599764754, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50912599764754 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 5395307 (mod 8388608): B = 50916506758930 (mod 79164837199872), clock 43, endpoint 544951240166 + 847288609443 z. -/
def route1440 : Chain :=
  ⟨⟨50916506758930, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50916506758930 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 5395344 (mod 8388608): B = 50916855934738 (mod 79164837199872), clock 43, endpoint 181651659113 + 282429536481 z. -/
def route1441 : Chain :=
  ⟨⟨50916855934738, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50916855934738 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 5395542 (mod 8388608): B = 50918724497170 (mod 79164837199872), clock 43, endpoint 181658325422 + 282429536481 z. -/
def route1442 : Chain :=
  ⟨⟨50918724497170, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50918724497170 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 5395723 (mod 8388608): B = 50920432627474 (mod 79164837199872), clock 43, endpoint 6728311829 + 10460353203 z. -/
def route1443 : Chain :=
  ⟨⟨50920432627474, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50920432627474 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 5395739 (mod 8388608): B = 50920583622418 (mod 79164837199872), clock 43, endpoint 181664958062 + 282429536481 z. -/
def route1444 : Chain :=
  ⟨⟨50920583622418, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50920583622418 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 5395770 (mod 8388608): B = 50920876175122 (mod 79164837199872), clock 43, endpoint 60555333926 + 94143178827 z. -/
def route1445 : Chain :=
  ⟨⟨50920876175122, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50920876175122 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 5396099 (mod 8388608): B = 50923981008658 (mod 79164837199872), clock 43, endpoint 181677078623 + 282429536481 z. -/
def route1446 : Chain :=
  ⟨⟨50923981008658, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50923981008658 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 5396382 (mod 8388608): B = 50926651731730 (mod 79164837199872), clock 43, endpoint 545059820189 + 847288609443 z. -/
def route1447 : Chain :=
  ⟨⟨50926651731730, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50926651731730 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 5396698 (mod 8388608): B = 50929633881874 (mod 79164837199872), clock 43, endpoint 20188582877 + 31381059609 z. -/
def route1448 : Chain :=
  ⟨⟨50929633881874, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50929633881874 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 5396708 (mod 8388608): B = 50929728253714 (mod 79164837199872), clock 43, endpoint 545092747715 + 847288609443 z. -/
def route1449 : Chain :=
  ⟨⟨50929728253714, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50929728253714 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 5397230 (mod 8388608): B = 50934654463762 (mod 79164837199872), clock 43, endpoint 545145472154 + 847288609443 z. -/
def route1450 : Chain :=
  ⟨⟨50934654463762, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50934654463762 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 5397290 (mod 8388608): B = 50935220694802 (mod 79164837199872), clock 43, endpoint 20190797498 + 31381059609 z. -/
def route1451 : Chain :=
  ⟨⟨50935220694802, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50935220694802 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 5397515 (mod 8388608): B = 50937344061202 (mod 79164837199872), clock 43, endpoint 181724752829 + 282429536481 z. -/
def route1452 : Chain :=
  ⟨⟨50937344061202, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50937344061202 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 5398283 (mod 8388608): B = 50944591818514 (mod 79164837199872), clock 43, endpoint 60583536677 + 94143178827 z. -/
def route1453 : Chain :=
  ⟨⟨50944591818514, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50944591818514 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 5398347 (mod 8388608): B = 50945195798290 (mod 79164837199872), clock 43, endpoint 60584254931 + 94143178827 z. -/
def route1454 : Chain :=
  ⟨⟨50945195798290, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50945195798290 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 5398369 (mod 8388608): B = 50945403416338 (mod 79164837199872), clock 43, endpoint 20194833944 + 31381059609 z. -/
def route1455 : Chain :=
  ⟨⟨50945403416338, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50945403416338 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 5398511 (mod 8388608): B = 50946743496466 (mod 79164837199872), clock 43, endpoint 6731788385 + 10460353203 z. -/
def route1456 : Chain :=
  ⟨⟨50946743496466, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50946743496466 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 5398850 (mod 8388608): B = 50949942701842 (mod 79164837199872), clock 43, endpoint 181769699909 + 282429536481 z. -/
def route1457 : Chain :=
  ⟨⟨50949942701842, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50949942701842 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 5398971 (mod 8388608): B = 50951084601106 (mod 79164837199872), clock 43, endpoint 545321321291 + 847288609443 z. -/
def route1458 : Chain :=
  ⟨⟨50951084601106, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50951084601106 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 5399009 (mod 8388608): B = 50951443214098 (mod 79164837199872), clock 43, endpoint 60591684386 + 94143178827 z. -/
def route1459 : Chain :=
  ⟨⟨50951443214098, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50951443214098 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 5399216 (mod 8388608): B = 50953396711186 (mod 79164837199872), clock 43, endpoint 60594007493 + 94143178827 z. -/
def route1460 : Chain :=
  ⟨⟨50953396711186, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50953396711186 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 5399386 (mod 8388608): B = 50955001032466 (mod 79164837199872), clock 43, endpoint 181787746076 + 282429536481 z. -/
def route1461 : Chain :=
  ⟨⟨50955001032466, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50955001032466 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 5399442 (mod 8388608): B = 50955529514770 (mod 79164837199872), clock 43, endpoint 181789631498 + 282429536481 z. -/
def route1462 : Chain :=
  ⟨⟨50955529514770, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50955529514770 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 5399741 (mod 8388608): B = 50958351232786 (mod 79164837199872), clock 43, endpoint 60599899433 + 94143178827 z. -/
def route1463 : Chain :=
  ⟨⟨50958351232786, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50958351232786 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 5399951 (mod 8388608): B = 50960333041426 (mod 79164837199872), clock 43, endpoint 60602256209 + 94143178827 z. -/
def route1464 : Chain :=
  ⟨⟨50960333041426, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50960333041426 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 5400071 (mod 8388608): B = 50961465503506 (mod 79164837199872), clock 43, endpoint 181810808810 + 282429536481 z. -/
def route1465 : Chain :=
  ⟨⟨50961465503506, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50961465503506 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 5400124 (mod 8388608): B = 50961965674258 (mod 79164837199872), clock 43, endpoint 1636313339027 + 2541865828329 z. -/
def route1466 : Chain :=
  ⟨⟨50961965674258, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50961965674258 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 5400339 (mod 8388608): B = 50963994668818 (mod 79164837199872), clock 43, endpoint 545459495681 + 847288609443 z. -/
def route1467 : Chain :=
  ⟨⟨50963994668818, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50963994668818 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 5400427 (mod 8388608): B = 50964825141010 (mod 79164837199872), clock 43, endpoint 181822794698 + 282429536481 z. -/
def route1468 : Chain :=
  ⟨⟨50964825141010, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50964825141010 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 5400775 (mod 8388608): B = 50968109281042 (mod 79164837199872), clock 43, endpoint 20203834583 + 31381059609 z. -/
def route1469 : Chain :=
  ⟨⟨50968109281042, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50968109281042 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 5400807 (mod 8388608): B = 50968411270930 (mod 79164837199872), clock 43, endpoint 20203954292 + 31381059609 z. -/
def route1470 : Chain :=
  ⟨⟨50968411270930, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50968411270930 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 5401409 (mod 8388608): B = 50974092455698 (mod 79164837199872), clock 43, endpoint 60618618965 + 94143178827 z. -/
def route1471 : Chain :=
  ⟨⟨50974092455698, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50974092455698 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 5401599 (mod 8388608): B = 50975885520658 (mod 79164837199872), clock 43, endpoint 181862253857 + 282429536481 z. -/
def route1472 : Chain :=
  ⟨⟨50975885520658, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50975885520658 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 5401634 (mod 8388608): B = 50976215822098 (mod 79164837199872), clock 43, endpoint 181863432245 + 282429536481 z. -/
def route1473 : Chain :=
  ⟨⟨50976215822098, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50976215822098 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 5401761 (mod 8388608): B = 50977414344466 (mod 79164837199872), clock 43, endpoint 181867708109 + 282429536481 z. -/
def route1474 : Chain :=
  ⟨⟨50977414344466, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50977414344466 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 5402171 (mod 8388608): B = 50981283589906 (mod 79164837199872), clock 43, endpoint 181881512081 + 282429536481 z. -/
def route1475 : Chain :=
  ⟨⟨50981283589906, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50981283589906 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 5402454 (mod 8388608): B = 50983954312978 (mod 79164837199872), clock 43, endpoint 60630346730 + 94143178827 z. -/
def route1476 : Chain :=
  ⟨⟨50983954312978, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50983954312978 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 5402608 (mod 8388608): B = 50985407639314 (mod 79164837199872), clock 43, endpoint 181896225095 + 282429536481 z. -/
def route1477 : Chain :=
  ⟨⟨50985407639314, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50985407639314 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 5402968 (mod 8388608): B = 50988805025554 (mod 79164837199872), clock 43, endpoint 181908345656 + 282429536481 z. -/
def route1478 : Chain :=
  ⟨⟨50988805025554, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50988805025554 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 5403424 (mod 8388608): B = 50993108381458 (mod 79164837199872), clock 43, endpoint 181923698366 + 282429536481 z. -/
def route1479 : Chain :=
  ⟨⟨50993108381458, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50993108381458 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 5403758 (mod 8388608): B = 50996260400914 (mod 79164837199872), clock 43, endpoint 181934943554 + 282429536481 z. -/
def route1480 : Chain :=
  ⟨⟨50996260400914, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50996260400914 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 5403934 (mod 8388608): B = 50997921345298 (mod 79164837199872), clock 43, endpoint 1637467822442 + 2541865828329 z. -/
def route1481 : Chain :=
  ⟨⟨50997921345298, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50997921345298 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 5403972 (mod 8388608): B = 50998279958290 (mod 79164837199872), clock 43, endpoint 545826445658 + 847288609443 z. -/
def route1482 : Chain :=
  ⟨⟨50998279958290, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50998279958290 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 5404125 (mod 8388608): B = 50999723847442 (mod 79164837199872), clock 43, endpoint 60649099931 + 94143178827 z. -/
def route1483 : Chain :=
  ⟨⟨50999723847442, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50999723847442 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 5404350 (mod 8388608): B = 51001847213842 (mod 79164837199872), clock 43, endpoint 181954875143 + 282429536481 z. -/
def route1484 : Chain :=
  ⟨⟨51001847213842, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51001847213842 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 5404439 (mod 8388608): B = 51002687123218 (mod 79164837199872), clock 43, endpoint 60652623872 + 94143178827 z. -/
def route1485 : Chain :=
  ⟨⟨51002687123218, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51002687123218 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 5405505 (mod 8388608): B = 51012747161362 (mod 79164837199872), clock 43, endpoint 20221529105 + 31381059609 z. -/
def route1486 : Chain :=
  ⟨⟨51012747161362, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51012747161362 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 5405521 (mod 8388608): B = 51012898156306 (mod 79164837199872), clock 43, endpoint 60664766879 + 94143178827 z. -/
def route1487 : Chain :=
  ⟨⟨51012898156306, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51012898156306 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 5405718 (mod 8388608): B = 51014757281554 (mod 79164837199872), clock 43, endpoint 182000933273 + 282429536481 z. -/
def route1488 : Chain :=
  ⟨⟨51014757281554, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51014757281554 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 5405828 (mod 8388608): B = 51015795371794 (mod 79164837199872), clock 43, endpoint 546013910333 + 847288609443 z. -/
def route1489 : Chain :=
  ⟨⟨51015795371794, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51015795371794 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 5406702 (mod 8388608): B = 51024043470610 (mod 79164837199872), clock 43, endpoint 60678020936 + 94143178827 z. -/
def route1490 : Chain :=
  ⟨⟨51024043470610, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51024043470610 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 5406750 (mod 8388608): B = 51024496455442 (mod 79164837199872), clock 43, endpoint 1638321109922 + 2541865828329 z. -/
def route1491 : Chain :=
  ⟨⟨51024496455442, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51024496455442 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 5406820 (mod 8388608): B = 51025157058322 (mod 79164837199872), clock 43, endpoint 1638342320906 + 2541865828329 z. -/
def route1492 : Chain :=
  ⟨⟨51025157058322, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51025157058322 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 5406832 (mod 8388608): B = 51025270304530 (mod 79164837199872), clock 43, endpoint 182038439675 + 282429536481 z. -/
def route1493 : Chain :=
  ⟨⟨51025270304530, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51025270304530 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 5407576 (mod 8388608): B = 51032291569426 (mod 79164837199872), clock 43, endpoint 546190466501 + 847288609443 z. -/
def route1494 : Chain :=
  ⟨⟨51032291569426, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51032291569426 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 5407985 (mod 8388608): B = 51036151377682 (mod 79164837199872), clock 43, endpoint 182077259138 + 282429536481 z. -/
def route1495 : Chain :=
  ⟨⟨51036151377682, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51036151377682 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 5408443 (mod 8388608): B = 51040473607954 (mod 79164837199872), clock 43, endpoint 60697559729 + 94143178827 z. -/
def route1496 : Chain :=
  ⟨⟨51040473607954, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51040473607954 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 5408444 (mod 8388608): B = 51040483045138 (mod 79164837199872), clock 43, endpoint 1638834415670 + 2541865828329 z. -/
def route1497 : Chain :=
  ⟨⟨51040483045138, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51040483045138 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 5408546 (mod 8388608): B = 51041445637906 (mod 79164837199872), clock 43, endpoint 60698715671 + 94143178827 z. -/
def route1498 : Chain :=
  ⟨⟨51041445637906, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51041445637906 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 5408700 (mod 8388608): B = 51042898964242 (mod 79164837199872), clock 43, endpoint 182101331918 + 282429536481 z. -/
def route1499 : Chain :=
  ⟨⟨51042898964242, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51042898964242 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 5408875 (mod 8388608): B = 51044550471442 (mod 79164837199872), clock 43, endpoint 182107223858 + 282429536481 z. -/
def route1500 : Chain :=
  ⟨⟨51044550471442, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51044550471442 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 5408961 (mod 8388608): B = 51045362069266 (mod 79164837199872), clock 43, endpoint 546330357974 + 847288609443 z. -/
def route1501 : Chain :=
  ⟨⟨51045362069266, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51045362069266 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 5408963 (mod 8388608): B = 51045380943634 (mod 79164837199872), clock 43, endpoint 60703395554 + 94143178827 z. -/
def route1502 : Chain :=
  ⟨⟨51045380943634, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51045380943634 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 5409129 (mod 8388608): B = 51046947516178 (mod 79164837199872), clock 43, endpoint 6745028726 + 10460353203 z. -/
def route1503 : Chain :=
  ⟨⟨51046947516178, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51046947516178 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 5410081 (mod 8388608): B = 51055931715346 (mod 79164837199872), clock 43, endpoint 182147827736 + 282429536481 z. -/
def route1504 : Chain :=
  ⟨⟨51055931715346, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51055931715346 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 5410287 (mod 8388608): B = 51057875775250 (mod 79164837199872), clock 43, endpoint 60718254464 + 94143178827 z. -/
def route1505 : Chain :=
  ⟨⟨51057875775250, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51057875775250 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 5410582 (mod 8388608): B = 51060659744530 (mod 79164837199872), clock 43, endpoint 182164695518 + 282429536481 z. -/
def route1506 : Chain :=
  ⟨⟨51060659744530, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51060659744530 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 5410609 (mod 8388608): B = 51060914548498 (mod 79164837199872), clock 43, endpoint 20240622731 + 31381059609 z. -/
def route1507 : Chain :=
  ⟨⟨51060914548498, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51060914548498 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 5410704 (mod 8388608): B = 51061811080978 (mod 79164837199872), clock 43, endpoint 60722934347 + 94143178827 z. -/
def route1508 : Chain :=
  ⟨⟨51061811080978, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51061811080978 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 5410887 (mod 8388608): B = 51063538085650 (mod 79164837199872), clock 43, endpoint 546524892974 + 847288609443 z. -/
def route1509 : Chain :=
  ⟨⟨51063538085650, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51063538085650 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 5411207 (mod 8388608): B = 51066557984530 (mod 79164837199872), clock 43, endpoint 182185738157 + 282429536481 z. -/
def route1510 : Chain :=
  ⟨⟨51066557984530, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51066557984530 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 5411215 (mod 8388608): B = 51066633482002 (mod 79164837199872), clock 43, endpoint 20242889723 + 31381059609 z. -/
def route1511 : Chain :=
  ⟨⟨51066633482002, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51066633482002 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 5411226 (mod 8388608): B = 51066737291026 (mod 79164837199872), clock 43, endpoint 60728792618 + 94143178827 z. -/
def route1512 : Chain :=
  ⟨⟨51066737291026, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51066737291026 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 5411328 (mod 8388608): B = 51067699883794 (mod 79164837199872), clock 43, endpoint 546569436035 + 847288609443 z. -/
def route1513 : Chain :=
  ⟨⟨51067699883794, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51067699883794 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 5411590 (mod 8388608): B = 51070172426002 (mod 79164837199872), clock 43, endpoint 182198633087 + 282429536481 z. -/
def route1514 : Chain :=
  ⟨⟨51070172426002, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51070172426002 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 5411677 (mod 8388608): B = 51070993461010 (mod 79164837199872), clock 43, endpoint 546604686668 + 847288609443 z. -/
def route1515 : Chain :=
  ⟨⟨51070993461010, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51070993461010 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 5412205 (mod 8388608): B = 51075976294162 (mod 79164837199872), clock 43, endpoint 60739779683 + 94143178827 z. -/
def route1516 : Chain :=
  ⟨⟨51075976294162, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51075976294162 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 5412719 (mod 8388608): B = 51080827006738 (mod 79164837199872), clock 43, endpoint 6749505353 + 10460353203 z. -/
def route1517 : Chain :=
  ⟨⟨51080827006738, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51080827006738 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 5412794 (mod 8388608): B = 51081534795538 (mod 79164837199872), clock 43, endpoint 60746389877 + 94143178827 z. -/
def route1518 : Chain :=
  ⟨⟨51081534795538, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51081534795538 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 5413281 (mod 8388608): B = 51086130704146 (mod 79164837199872), clock 43, endpoint 60751855352 + 94143178827 z. -/
def route1519 : Chain :=
  ⟨⟨51086130704146, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51086130704146 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 5413504 (mod 8388608): B = 51088235196178 (mod 79164837199872), clock 43, endpoint 1640367666614 + 2541865828329 z. -/
def route1520 : Chain :=
  ⟨⟨51088235196178, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51088235196178 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 5413559 (mod 8388608): B = 51088754241298 (mod 79164837199872), clock 43, endpoint 60754975274 + 94143178827 z. -/
def route1521 : Chain :=
  ⟨⟨51088754241298, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51088754241298 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 5413771 (mod 8388608): B = 51090754924306 (mod 79164837199872), clock 43, endpoint 60757354496 + 94143178827 z. -/
def route1522 : Chain :=
  ⟨⟨51090754924306, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51090754924306 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 5414194 (mod 8388608): B = 51094746853138 (mod 79164837199872), clock 43, endpoint 546858915428 + 847288609443 z. -/
def route1523 : Chain :=
  ⟨⟨51094746853138, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51094746853138 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 5414306 (mod 8388608): B = 51095803817746 (mod 79164837199872), clock 43, endpoint 182290075985 + 282429536481 z. -/
def route1524 : Chain :=
  ⟨⟨51095803817746, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51095803817746 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 5415280 (mod 8388608): B = 51104995634962 (mod 79164837199872), clock 43, endpoint 182322868835 + 282429536481 z. -/
def route1525 : Chain :=
  ⟨⟨51104995634962, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51104995634962 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 5415419 (mod 8388608): B = 51106307403538 (mod 79164837199872), clock 43, endpoint 182327548718 + 282429536481 z. -/
def route1526 : Chain :=
  ⟨⟨51106307403538, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51106307403538 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 5415489 (mod 8388608): B = 51106968006418 (mod 79164837199872), clock 43, endpoint 182329905494 + 282429536481 z. -/
def route1527 : Chain :=
  ⟨⟨51106968006418, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51106968006418 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 5415575 (mod 8388608): B = 51107779604242 (mod 79164837199872), clock 43, endpoint 546998402882 + 847288609443 z. -/
def route1528 : Chain :=
  ⟨⟨51107779604242, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51107779604242 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 5415612 (mod 8388608): B = 51108128780050 (mod 79164837199872), clock 43, endpoint 60778015562 + 94143178827 z. -/
def route1529 : Chain :=
  ⟨⟨51108128780050, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51108128780050 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 5415741 (mod 8388608): B = 51109346176786 (mod 79164837199872), clock 43, endpoint 20259821099 + 31381059609 z. -/
def route1530 : Chain :=
  ⟨⟨51109346176786, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51109346176786 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 5416387 (mod 8388608): B = 51115442597650 (mod 79164837199872), clock 43, endpoint 547080418676 + 847288609443 z. -/
def route1531 : Chain :=
  ⟨⟨51115442597650, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51115442597650 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 5416811 (mod 8388608): B = 51119443963666 (mod 79164837199872), clock 43, endpoint 1641369733976 + 2541865828329 z. -/
def route1532 : Chain :=
  ⟨⟨51119443963666, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51119443963666 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 5416944 (mod 8388608): B = 51120699109138 (mod 79164837199872), clock 43, endpoint 547136678279 + 847288609443 z. -/
def route1533 : Chain :=
  ⟨⟨51120699109138, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51120699109138 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 5417118 (mod 8388608): B = 51122341179154 (mod 79164837199872), clock 43, endpoint 547154253092 + 847288609443 z. -/
def route1534 : Chain :=
  ⟨⟨51122341179154, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51122341179154 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 5417161 (mod 8388608): B = 51122746978066 (mod 79164837199872), clock 43, endpoint 182386198766 + 282429536481 z. -/
def route1535 : Chain :=
  ⟨⟨51122746978066, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51122746978066 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 5417664 (mod 8388608): B = 51127493881618 (mod 79164837199872), clock 43, endpoint 547209401645 + 847288609443 z. -/
def route1536 : Chain :=
  ⟨⟨51127493881618, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51127493881618 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 5417899 (mod 8388608): B = 51129711619858 (mod 79164837199872), clock 43, endpoint 20267893991 + 31381059609 z. -/
def route1537 : Chain :=
  ⟨⟨51129711619858, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51129711619858 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 5418077 (mod 8388608): B = 51131391438610 (mod 79164837199872), clock 43, endpoint 20268559874 + 31381059609 z. -/
def route1538 : Chain :=
  ⟨⟨51131391438610, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51131391438610 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 5418888 (mod 8388608): B = 51139044994834 (mod 79164837199872), clock 43, endpoint 182444343788 + 282429536481 z. -/
def route1539 : Chain :=
  ⟨⟨51139044994834, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51139044994834 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 5419051 (mod 8388608): B = 51140583255826 (mod 79164837199872), clock 43, endpoint 20272203524 + 31381059609 z. -/
def route1540 : Chain :=
  ⟨⟨51140583255826, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51140583255826 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 5419348 (mod 8388608): B = 51143386099474 (mod 79164837199872), clock 43, endpoint 1642138480538 + 2541865828329 z. -/
def route1541 : Chain :=
  ⟨⟨51143386099474, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51143386099474 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 5419799 (mod 8388608): B = 51147642269458 (mod 79164837199872), clock 43, endpoint 547425046622 + 847288609443 z. -/
def route1542 : Chain :=
  ⟨⟨51147642269458, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51147642269458 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 5419876 (mod 8388608): B = 51148368932626 (mod 79164837199872), clock 43, endpoint 182477607995 + 282429536481 z. -/
def route1543 : Chain :=
  ⟨⟨51148368932626, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51148368932626 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 5420057 (mod 8388608): B = 51150077062930 (mod 79164837199872), clock 43, endpoint 20275966883 + 31381059609 z. -/
def route1544 : Chain :=
  ⟨⟨51150077062930, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51150077062930 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 5420107 (mod 8388608): B = 51150548922130 (mod 79164837199872), clock 43, endpoint 182485385354 + 282429536481 z. -/
def route1545 : Chain :=
  ⟨⟨51150548922130, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51150548922130 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 5420713 (mod 8388608): B = 51156267855634 (mod 79164837199872), clock 43, endpoint 182505788300 + 282429536481 z. -/
def route1546 : Chain :=
  ⟨⟨51156267855634, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51156267855634 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 5421217 (mod 8388608): B = 51161024196370 (mod 79164837199872), clock 43, endpoint 60840919028 + 94143178827 z. -/
def route1547 : Chain :=
  ⟨⟨51161024196370, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51161024196370 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 5421346 (mod 8388608): B = 51162241593106 (mod 79164837199872), clock 43, endpoint 20280788921 + 31381059609 z. -/
def route1548 : Chain :=
  ⟨⟨51162241593106, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51162241593106 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 5421668 (mod 8388608): B = 51165280366354 (mod 79164837199872), clock 43, endpoint 547613824358 + 847288609443 z. -/
def route1549 : Chain :=
  ⟨⟨51165280366354, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51165280366354 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 5422532 (mod 8388608): B = 51173434093330 (mod 79164837199872), clock 43, endpoint 182567030798 + 282429536481 z. -/
def route1550 : Chain :=
  ⟨⟨51173434093330, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51173434093330 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 5423036 (mod 8388608): B = 51178190434066 (mod 79164837199872), clock 43, endpoint 547751998748 + 847288609443 z. -/
def route1551 : Chain :=
  ⟨⟨51178190434066, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51178190434066 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 5423471 (mod 8388608): B = 51182295609106 (mod 79164837199872), clock 43, endpoint 6762912788 + 10460353203 z. -/
def route1552 : Chain :=
  ⟨⟨51182295609106, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51182295609106 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 5423585 (mod 8388608): B = 51183371448082 (mod 79164837199872), clock 43, endpoint 60867494480 + 94143178827 z. -/
def route1553 : Chain :=
  ⟨⟨51183371448082, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51183371448082 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 5423786 (mod 8388608): B = 51185268322066 (mod 79164837199872), clock 43, endpoint 182609250752 + 282429536481 z. -/
def route1554 : Chain :=
  ⟨⟨51185268322066, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51185268322066 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 5423950 (mod 8388608): B = 51186816020242 (mod 79164837199872), clock 43, endpoint 182614772342 + 282429536481 z. -/
def route1555 : Chain :=
  ⟨⟨51186816020242, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51186816020242 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 5424594 (mod 8388608): B = 51192893566738 (mod 79164837199872), clock 43, endpoint 60878818226 + 94143178827 z. -/
def route1556 : Chain :=
  ⟨⟨51192893566738, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51192893566738 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 5424978 (mod 8388608): B = 51196517445394 (mod 79164837199872), clock 43, endpoint 60883127759 + 94143178827 z. -/
def route1557 : Chain :=
  ⟨⟨51196517445394, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51196517445394 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 5425186 (mod 8388608): B = 51198480379666 (mod 79164837199872), clock 43, endpoint 60885462089 + 94143178827 z. -/
def route1558 : Chain :=
  ⟨⟨51198480379666, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51198480379666 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 5425247 (mod 8388608): B = 51199056047890 (mod 79164837199872), clock 43, endpoint 6765127409 + 10460353203 z. -/
def route1559 : Chain :=
  ⟨⟨51199056047890, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51199056047890 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 5425257 (mod 8388608): B = 51199150419730 (mod 79164837199872), clock 43, endpoint 20295419636 + 31381059609 z. -/
def route1560 : Chain :=
  ⟨⟨51199150419730, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51199150419730 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 5425385 (mod 8388608): B = 51200358379282 (mod 79164837199872), clock 43, endpoint 20295898472 + 31381059609 z. -/
def route1561 : Chain :=
  ⟨⟨51200358379282, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51200358379282 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 5426160 (mod 8388608): B = 51207672196882 (mod 79164837199872), clock 43, endpoint 60896393039 + 94143178827 z. -/
def route1562 : Chain :=
  ⟨⟨51207672196882, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51207672196882 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 5426162 (mod 8388608): B = 51207691071250 (mod 79164837199872), clock 43, endpoint 60896415485 + 94143178827 z. -/
def route1563 : Chain :=
  ⟨⟨51207691071250, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51207691071250 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 5426686 (mod 8388608): B = 51212636155666 (mod 79164837199872), clock 43, endpoint 182706888602 + 282429536481 z. -/
def route1564 : Chain :=
  ⟨⟨51212636155666, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51212636155666 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 5426942 (mod 8388608): B = 51215052074770 (mod 79164837199872), clock 43, endpoint 182715507668 + 282429536481 z. -/
def route1565 : Chain :=
  ⟨⟨51215052074770, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51215052074770 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 5427101 (mod 8388608): B = 51216552587026 (mod 79164837199872), clock 43, endpoint 548162582753 + 847288609443 z. -/
def route1566 : Chain :=
  ⟨⟨51216552587026, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51216552587026 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 5427534 (mod 8388608): B = 51220638887698 (mod 79164837199872), clock 43, endpoint 182735439257 + 282429536481 z. -/
def route1567 : Chain :=
  ⟨⟨51220638887698, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51220638887698 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 5427831 (mod 8388608): B = 51223441731346 (mod 79164837199872), clock 43, endpoint 60915146240 + 94143178827 z. -/
def route1568 : Chain :=
  ⟨⟨51223441731346, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51223441731346 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 5427956 (mod 8388608): B = 51224621379346 (mod 79164837199872), clock 43, endpoint 548248941740 + 847288609443 z. -/
def route1569 : Chain :=
  ⟨⟨51224621379346, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51224621379346 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 5428135 (mod 8388608): B = 51226310635282 (mod 79164837199872), clock 43, endpoint 20306185985 + 31381059609 z. -/
def route1570 : Chain :=
  ⟨⟨51226310635282, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51226310635282 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 5428258 (mod 8388608): B = 51227471408914 (mod 79164837199872), clock 43, endpoint 548279445152 + 847288609443 z. -/
def route1571 : Chain :=
  ⟨⟨51227471408914, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51227471408914 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 5428388 (mod 8388608): B = 51228698242834 (mod 79164837199872), clock 43, endpoint 60921397307 + 94143178827 z. -/
def route1572 : Chain :=
  ⟨⟨51228698242834, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51228698242834 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 5428447 (mod 8388608): B = 51229255036690 (mod 79164837199872), clock 43, endpoint 20307353150 + 31381059609 z. -/
def route1573 : Chain :=
  ⟨⟨51229255036690, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51229255036690 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 5428810 (mod 8388608): B = 51232680734482 (mod 79164837199872), clock 43, endpoint 60926133305 + 94143178827 z. -/
def route1574 : Chain :=
  ⟨⟨51232680734482, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51232680734482 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 5429609 (mod 8388608): B = 51240221044498 (mod 79164837199872), clock 43, endpoint 60935100275 + 94143178827 z. -/
def route1575 : Chain :=
  ⟨⟨51240221044498, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51240221044498 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 5429668 (mod 8388608): B = 51240777838354 (mod 79164837199872), clock 43, endpoint 182807287247 + 282429536481 z. -/
def route1576 : Chain :=
  ⟨⟨51240777838354, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51240777838354 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 5429762 (mod 8388608): B = 51241664933650 (mod 79164837199872), clock 43, endpoint 182810452061 + 282429536481 z. -/
def route1577 : Chain :=
  ⟨⟨51241664933650, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51241664933650 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 5429848 (mod 8388608): B = 51242476531474 (mod 79164837199872), clock 43, endpoint 548440042583 + 847288609443 z. -/
def route1578 : Chain :=
  ⟨⟨51242476531474, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51242476531474 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 5429991 (mod 8388608): B = 51243826048786 (mod 79164837199872), clock 43, endpoint 60939387362 + 94143178827 z. -/
def route1579 : Chain :=
  ⟨⟨51243826048786, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51243826048786 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 5430318 (mod 8388608): B = 51246912007954 (mod 79164837199872), clock 43, endpoint 182829171593 + 282429536481 z. -/
def route1580 : Chain :=
  ⟨⟨51246912007954, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51246912007954 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 5430388 (mod 8388608): B = 51247572610834 (mod 79164837199872), clock 43, endpoint 182831528369 + 282429536481 z. -/
def route1581 : Chain :=
  ⟨⟨51247572610834, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51247572610834 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 5430423 (mod 8388608): B = 51247902912274 (mod 79164837199872), clock 43, endpoint 182832706757 + 282429536481 z. -/
def route1582 : Chain :=
  ⟨⟨51247902912274, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51247902912274 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 5430550 (mod 8388608): B = 51249101434642 (mod 79164837199872), clock 43, endpoint 182836982621 + 282429536481 z. -/
def route1583 : Chain :=
  ⟨⟨51249101434642, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51249101434642 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 5431455 (mod 8388608): B = 51257642086162 (mod 79164837199872), clock 43, endpoint 60955817456 + 94143178827 z. -/
def route1584 : Chain :=
  ⟨⟨51257642086162, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51257642086162 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 5432392 (mod 8388608): B = 51266484727570 (mod 79164837199872), clock 43, endpoint 60966333164 + 94143178827 z. -/
def route1585 : Chain :=
  ⟨⟨51266484727570, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51266484727570 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 5432588 (mod 8388608): B = 51268334415634 (mod 79164837199872), clock 43, endpoint 1646150386157 + 2541865828329 z. -/
def route1586 : Chain :=
  ⟨⟨51268334415634, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51268334415634 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 5432658 (mod 8388608): B = 51268995018514 (mod 79164837199872), clock 43, endpoint 20323106138 + 31381059609 z. -/
def route1587 : Chain :=
  ⟨⟨51268995018514, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51268995018514 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 5432662 (mod 8388608): B = 51269032767250 (mod 79164837199872), clock 43, endpoint 182908089911 + 282429536481 z. -/
def route1588 : Chain :=
  ⟨⟨51269032767250, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51269032767250 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 5432782 (mod 8388608): B = 51270165229330 (mod 79164837199872), clock 43, endpoint 60970710035 + 94143178827 z. -/
def route1589 : Chain :=
  ⟨⟨51270165229330, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51270165229330 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 5432792 (mod 8388608): B = 51270259601170 (mod 79164837199872), clock 43, endpoint 182912466782 + 282429536481 z. -/
def route1590 : Chain :=
  ⟨⟨51270259601170, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51270259601170 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 5432963 (mod 8388608): B = 51271873359634 (mod 79164837199872), clock 43, endpoint 1646264016416 + 2541865828329 z. -/
def route1591 : Chain :=
  ⟨⟨51271873359634, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51271873359634 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 5433010 (mod 8388608): B = 51272316907282 (mod 79164837199872), clock 43, endpoint 6774807647 + 10460353203 z. -/
def route1592 : Chain :=
  ⟨⟨51272316907282, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51272316907282 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 5433243 (mod 8388608): B = 51274515771154 (mod 79164837199872), clock 43, endpoint 182927651150 + 282429536481 z. -/
def route1593 : Chain :=
  ⟨⟨51274515771154, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51274515771154 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 5433331 (mod 8388608): B = 51275346243346 (mod 79164837199872), clock 43, endpoint 60976871318 + 94143178827 z. -/
def route1594 : Chain :=
  ⟨⟨51275346243346, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51275346243346 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 5433993 (mod 8388608): B = 51281593659154 (mod 79164837199872), clock 43, endpoint 60984300773 + 94143178827 z. -/
def route1595 : Chain :=
  ⟨⟨51281593659154, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51281593659154 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 5434480 (mod 8388608): B = 51286189567762 (mod 79164837199872), clock 43, endpoint 60989766248 + 94143178827 z. -/
def route1596 : Chain :=
  ⟨⟨51286189567762, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51286189567762 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 5434530 (mod 8388608): B = 51286661426962 (mod 79164837199872), clock 43, endpoint 1646738839388 + 2541865828329 z. -/
def route1597 : Chain :=
  ⟨⟨51286661426962, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51286661426962 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 5434619 (mod 8388608): B = 51287501336338 (mod 79164837199872), clock 43, endpoint 60991326209 + 94143178827 z. -/
def route1598 : Chain :=
  ⟨⟨51287501336338, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51287501336338 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 5435245 (mod 8388608): B = 51293409013522 (mod 79164837199872), clock 43, endpoint 20332783883 + 31381059609 z. -/
def route1599 : Chain :=
  ⟨⟨51293409013522, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51293409013522 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 5435715 (mod 8388608): B = 51297844490002 (mod 79164837199872), clock 43, endpoint 549032636999 + 847288609443 z. -/
def route1600 : Chain :=
  ⟨⟨51297844490002, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51297844490002 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 5435807 (mod 8388608): B = 51298712710930 (mod 79164837199872), clock 43, endpoint 6778295426 + 10460353203 z. -/
def route1601 : Chain :=
  ⟨⟨51298712710930, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51298712710930 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 5435958 (mod 8388608): B = 51300137725714 (mod 79164837199872), clock 43, endpoint 183019060379 + 282429536481 z. -/
def route1602 : Chain :=
  ⟨⟨51300137725714, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51300137725714 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 5436175 (mod 8388608): B = 51302185594642 (mod 79164837199872), clock 43, endpoint 20336262932 + 31381059609 z. -/
def route1603 : Chain :=
  ⟨⟨51302185594642, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51302185594642 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 5436637 (mod 8388608): B = 51306545573650 (mod 79164837199872), clock 43, endpoint 549125763311 + 847288609443 z. -/
def route1604 : Chain :=
  ⟨⟨51306545573650, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51306545573650 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 5436767 (mod 8388608): B = 51307772407570 (mod 79164837199872), clock 43, endpoint 20338477553 + 31381059609 z. -/
def route1605 : Chain :=
  ⟨⟨51307772407570, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51307772407570 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 5437405 (mod 8388608): B = 51313793330962 (mod 79164837199872), clock 43, endpoint 1647610004693 + 2541865828329 z. -/
def route1606 : Chain :=
  ⟨⟨51313793330962, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51313793330962 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 5437743 (mod 8388608): B = 51316983099154 (mod 79164837199872), clock 43, endpoint 2260236521 + 3486784401 z. -/
def route1607 : Chain :=
  ⟨⟨51316983099154, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51316983099154 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 5438397 (mod 8388608): B = 51323155017490 (mod 79164837199872), clock 43, endpoint 183101177180 + 282429536481 z. -/
def route1608 : Chain :=
  ⟨⟨51323155017490, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51323155017490 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 5438414 (mod 8388608): B = 51323315449618 (mod 79164837199872), clock 43, endpoint 61033916513 + 94143178827 z. -/
def route1609 : Chain :=
  ⟨⟨51323315449618, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51323315449618 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 5438499 (mod 8388608): B = 51324117610258 (mod 79164837199872), clock 43, endpoint 183104611337 + 282429536481 z. -/
def route1610 : Chain :=
  ⟨⟨51324117610258, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51324117610258 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 5438953 (mod 8388608): B = 51328402091794 (mod 79164837199872), clock 43, endpoint 183119896712 + 282429536481 z. -/
def route1611 : Chain :=
  ⟨⟨51328402091794, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51328402091794 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 5439199 (mod 8388608): B = 51330723639058 (mod 79164837199872), clock 43, endpoint 183128179097 + 282429536481 z. -/
def route1612 : Chain :=
  ⟨⟨51330723639058, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51330723639058 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 5439822 (mod 8388608): B = 51336603004690 (mod 79164837199872), clock 43, endpoint 183149154398 + 282429536481 z. -/
def route1613 : Chain :=
  ⟨⟨51336603004690, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51336603004690 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 5440111 (mod 8388608): B = 51339330350866 (mod 79164837199872), clock 43, endpoint 2261220797 + 3486784401 z. -/
def route1614 : Chain :=
  ⟨⟨51339330350866, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51339330350866 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 5440911 (mod 8388608): B = 51346880098066 (mod 79164837199872), clock 43, endpoint 20353979900 + 31381059609 z. -/
def route1615 : Chain :=
  ⟨⟨51346880098066, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51346880098066 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 5441194 (mod 8388608): B = 51349550821138 (mod 79164837199872), clock 43, endpoint 20355038579 + 31381059609 z. -/
def route1616 : Chain :=
  ⟨⟨51349550821138, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51349550821138 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 5441266 (mod 8388608): B = 51350230298386 (mod 79164837199872), clock 43, endpoint 549593313941 + 847288609443 z. -/
def route1617 : Chain :=
  ⟨⟨51350230298386, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51350230298386 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 5441385 (mod 8388608): B = 51351353323282 (mod 79164837199872), clock 43, endpoint 61067259281 + 94143178827 z. -/
def route1618 : Chain :=
  ⟨⟨51351353323282, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51351353323282 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 5441428 (mod 8388608): B = 51351759122194 (mod 79164837199872), clock 43, endpoint 549609676697 + 847288609443 z. -/
def route1619 : Chain :=
  ⟨⟨51351759122194, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51351759122194 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 5441686 (mod 8388608): B = 51354193915666 (mod 79164837199872), clock 43, endpoint 61070637323 + 94143178827 z. -/
def route1620 : Chain :=
  ⟨⟨51354193915666, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51354193915666 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 5441811 (mod 8388608): B = 51355373563666 (mod 79164837199872), clock 43, endpoint 549648361487 + 847288609443 z. -/
def route1621 : Chain :=
  ⟨⟨51355373563666, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51355373563666 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 5442313 (mod 8388608): B = 51360111030034 (mod 79164837199872), clock 43, endpoint 61077673982 + 94143178827 z. -/
def route1622 : Chain :=
  ⟨⟨51360111030034, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51360111030034 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 5442754 (mod 8388608): B = 51364272828178 (mod 79164837199872), clock 43, endpoint 20360874404 + 31381059609 z. -/
def route1623 : Chain :=
  ⟨⟨51364272828178, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51364272828178 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 5443014 (mod 8388608): B = 51366726496018 (mod 79164837199872), clock 43, endpoint 549769870109 + 847288609443 z. -/
def route1624 : Chain :=
  ⟨⟨51366726496018, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51366726496018 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 5443219 (mod 8388608): B = 51368661118738 (mod 79164837199872), clock 43, endpoint 61087841786 + 94143178827 z. -/
def route1625 : Chain :=
  ⟨⟨51368661118738, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51368661118738 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 5443291 (mod 8388608): B = 51369340595986 (mod 79164837199872), clock 43, endpoint 183265949468 + 282429536481 z. -/
def route1626 : Chain :=
  ⟨⟨51369340595986, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51369340595986 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 5443523 (mod 8388608): B = 51371530022674 (mod 79164837199872), clock 43, endpoint 183273760496 + 282429536481 z. -/
def route1627 : Chain :=
  ⟨⟨51371530022674, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51371530022674 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 5443879 (mod 8388608): B = 51374889660178 (mod 79164837199872), clock 43, endpoint 61095248795 + 94143178827 z. -/
def route1628 : Chain :=
  ⟨⟨51374889660178, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51374889660178 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 5444276 (mod 8388608): B = 51378636222226 (mod 79164837199872), clock 43, endpoint 549897338006 + 847288609443 z. -/
def route1629 : Chain :=
  ⟨⟨51378636222226, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51378636222226 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 5444654 (mod 8388608): B = 51382203477778 (mod 79164837199872), clock 43, endpoint 549935517773 + 847288609443 z. -/
def route1630 : Chain :=
  ⟨⟨51382203477778, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51382203477778 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 5444669 (mod 8388608): B = 51382345035538 (mod 79164837199872), clock 43, endpoint 6789346085 + 10460353203 z. -/
def route1631 : Chain :=
  ⟨⟨51382345035538, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51382345035538 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 5444957 (mod 8388608): B = 51385062944530 (mod 79164837199872), clock 43, endpoint 549966122192 + 847288609443 z. -/
def route1632 : Chain :=
  ⟨⟨51385062944530, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51385062944530 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 5445153 (mod 8388608): B = 51386912632594 (mod 79164837199872), clock 43, endpoint 549985919105 + 847288609443 z. -/
def route1633 : Chain :=
  ⟨⟨51386912632594, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51386912632594 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 5445652 (mod 8388608): B = 51391621787410 (mod 79164837199872), clock 43, endpoint 550036320437 + 847288609443 z. -/
def route1634 : Chain :=
  ⟨⟨51391621787410, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51391621787410 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 5445794 (mod 8388608): B = 51392961867538 (mod 79164837199872), clock 43, endpoint 61116740345 + 94143178827 z. -/
def route1635 : Chain :=
  ⟨⟨51392961867538, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51392961867538 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 5446055 (mod 8388608): B = 51395424972562 (mod 79164837199872), clock 43, endpoint 183359008442 + 282429536481 z. -/
def route1636 : Chain :=
  ⟨⟨51395424972562, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51395424972562 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 5446507 (mod 8388608): B = 51399690579730 (mod 79164837199872), clock 43, endpoint 183374226479 + 282429536481 z. -/
def route1637 : Chain :=
  ⟨⟨51399690579730, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51399690579730 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 5446596 (mod 8388608): B = 51400530489106 (mod 79164837199872), clock 43, endpoint 61125740984 + 94143178827 z. -/
def route1638 : Chain :=
  ⟨⟨51400530489106, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51400530489106 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 5446678 (mod 8388608): B = 51401304338194 (mod 79164837199872), clock 43, endpoint 550139951231 + 847288609443 z. -/
def route1639 : Chain :=
  ⟨⟨51401304338194, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51401304338194 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 5446691 (mod 8388608): B = 51401427021586 (mod 79164837199872), clock 43, endpoint 183380421431 + 282429536481 z. -/
def route1640 : Chain :=
  ⟨⟨51401427021586, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51401427021586 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 5446766 (mod 8388608): B = 51402134810386 (mod 79164837199872), clock 43, endpoint 550148839643 + 847288609443 z. -/
def route1641 : Chain :=
  ⟨⟨51402134810386, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51402134810386 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 5447411 (mod 8388608): B = 51408221794066 (mod 79164837199872), clock 43, endpoint 1650641962979 + 2541865828329 z. -/
def route1642 : Chain :=
  ⟨⟨51408221794066, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51408221794066 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 5447640 (mod 8388608): B = 51410382909202 (mod 79164837199872), clock 43, endpoint 61137457526 + 94143178827 z. -/
def route1643 : Chain :=
  ⟨⟨51410382909202, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51410382909202 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 5447662 (mod 8388608): B = 51410590527250 (mod 79164837199872), clock 43, endpoint 20379234809 + 31381059609 z. -/
def route1644 : Chain :=
  ⟨⟨51410590527250, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51410590527250 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 5447885 (mod 8388608): B = 51412695019282 (mod 79164837199872), clock 43, endpoint 61140207098 + 94143178827 z. -/
def route1645 : Chain :=
  ⟨⟨51412695019282, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51412695019282 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 5447966 (mod 8388608): B = 51413459431186 (mod 79164837199872), clock 43, endpoint 550270045250 + 847288609443 z. -/
def route1646 : Chain :=
  ⟨⟨51413459431186, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51413459431186 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 5448112 (mod 8388608): B = 51414837260050 (mod 79164837199872), clock 43, endpoint 550284791933 + 847288609443 z. -/
def route1647 : Chain :=
  ⟨⟨51414837260050, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51414837260050 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 5448270 (mod 8388608): B = 51416328335122 (mod 79164837199872), clock 43, endpoint 61144527854 + 94143178827 z. -/
def route1648 : Chain :=
  ⟨⟨51416328335122, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51416328335122 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 5448576 (mod 8388608): B = 51419216113426 (mod 79164837199872), clock 43, endpoint 4952984922911 + 7625597484987 z. -/
def route1649 : Chain :=
  ⟨⟨51419216113426, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51419216113426 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 5448776 (mod 8388608): B = 51421103550226 (mod 79164837199872), clock 43, endpoint 20383402187 + 31381059609 z. -/
def route1650 : Chain :=
  ⟨⟨51421103550226, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51421103550226 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 5449031 (mod 8388608): B = 51423510032146 (mod 79164837199872), clock 43, endpoint 61153068359 + 94143178827 z. -/
def route1651 : Chain :=
  ⟨⟨51423510032146, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51423510032146 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 5449161 (mod 8388608): B = 51424736866066 (mod 79164837199872), clock 43, endpoint 20384842439 + 31381059609 z. -/
def route1652 : Chain :=
  ⟨⟨51424736866066, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51424736866066 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 5449451 (mod 8388608): B = 51427473649426 (mod 79164837199872), clock 43, endpoint 61157781911 + 94143178827 z. -/
def route1653 : Chain :=
  ⟨⟨51427473649426, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51427473649426 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 5450030 (mod 8388608): B = 51432937778962 (mod 79164837199872), clock 43, endpoint 20388093293 + 31381059609 z. -/
def route1654 : Chain :=
  ⟨⟨51432937778962, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51432937778962 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 5450172 (mod 8388608): B = 51434277859090 (mod 79164837199872), clock 43, endpoint 183497620520 + 282429536481 z. -/
def route1655 : Chain :=
  ⟨⟨51434277859090, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51434277859090 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 5450551 (mod 8388608): B = 51437854551826 (mod 79164837199872), clock 43, endpoint 6796680770 + 10460353203 z. -/
def route1656 : Chain :=
  ⟨⟨51437854551826, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51437854551826 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 5450564 (mod 8388608): B = 51437977235218 (mod 79164837199872), clock 43, endpoint 550532455391 + 847288609443 z. -/
def route1657 : Chain :=
  ⟨⟨51437977235218, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51437977235218 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 5450567 (mod 8388608): B = 51438005546770 (mod 79164837199872), clock 43, endpoint 183510919469 + 282429536481 z. -/
def route1658 : Chain :=
  ⟨⟨51438005546770, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51438005546770 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 5450648 (mod 8388608): B = 51438769958674 (mod 79164837199872), clock 43, endpoint 1651622819357 + 2541865828329 z. -/
def route1659 : Chain :=
  ⟨⟨51438769958674, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51438769958674 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 5450683 (mod 8388608): B = 51439100260114 (mod 79164837199872), clock 43, endpoint 183514824983 + 282429536481 z. -/
def route1660 : Chain :=
  ⟨⟨51439100260114, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51439100260114 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 5450718 (mod 8388608): B = 51439430561554 (mod 79164837199872), clock 43, endpoint 183516003371 + 282429536481 z. -/
def route1661 : Chain :=
  ⟨⟨51439430561554, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51439430561554 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 5451054 (mod 8388608): B = 51442601455378 (mod 79164837199872), clock 43, endpoint 183527315894 + 282429536481 z. -/
def route1662 : Chain :=
  ⟨⟨51442601455378, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51442601455378 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 5451182 (mod 8388608): B = 51443809414930 (mod 79164837199872), clock 43, endpoint 183531625427 + 282429536481 z. -/
def route1663 : Chain :=
  ⟨⟨51443809414930, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51443809414930 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 5451415 (mod 8388608): B = 51446008278802 (mod 79164837199872), clock 43, endpoint 183539470124 + 282429536481 z. -/
def route1664 : Chain :=
  ⟨⟨51446008278802, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51446008278802 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 5451507 (mod 8388608): B = 51446876499730 (mod 79164837199872), clock 43, endpoint 61180855868 + 94143178827 z. -/
def route1665 : Chain :=
  ⟨⟨51446876499730, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51446876499730 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 5451937 (mod 8388608): B = 51450934488850 (mod 79164837199872), clock 43, endpoint 183557044937 + 282429536481 z. -/
def route1666 : Chain :=
  ⟨⟨51450934488850, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51450934488850 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 5452096 (mod 8388608): B = 51452435001106 (mod 79164837199872), clock 43, endpoint 61187466062 + 94143178827 z. -/
def route1667 : Chain :=
  ⟨⟨51452435001106, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51452435001106 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 5452199 (mod 8388608): B = 51453407031058 (mod 79164837199872), clock 43, endpoint 61188622004 + 94143178827 z. -/
def route1668 : Chain :=
  ⟨⟨51453407031058, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51453407031058 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 5452462 (mod 8388608): B = 51455889010450 (mod 79164837199872), clock 43, endpoint 183574720757 + 282429536481 z. -/
def route1669 : Chain :=
  ⟨⟨51455889010450, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51455889010450 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 5452578 (mod 8388608): B = 51456983723794 (mod 79164837199872), clock 43, endpoint 183578626268 + 282429536481 z. -/
def route1670 : Chain :=
  ⟨⟨51456983723794, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51456983723794 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 5453245 (mod 8388608): B = 51463278325522 (mod 79164837199872), clock 43, endpoint 61200360992 + 94143178827 z. -/
def route1671 : Chain :=
  ⟨⟨51463278325522, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51463278325522 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 5453264 (mod 8388608): B = 51463457632018 (mod 79164837199872), clock 43, endpoint 550805168009 + 847288609443 z. -/
def route1672 : Chain :=
  ⟨⟨51463457632018, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51463457632018 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 5453344 (mod 8388608): B = 51464212606738 (mod 79164837199872), clock 43, endpoint 183604416128 + 282429536481 z. -/
def route1673 : Chain :=
  ⟨⟨51464212606738, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51464212606738 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 5453384 (mod 8388608): B = 51464590094098 (mod 79164837199872), clock 43, endpoint 61201920953 + 94143178827 z. -/
def route1674 : Chain :=
  ⟨⟨51464590094098, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51464590094098 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 5453385 (mod 8388608): B = 51464599531282 (mod 79164837199872), clock 43, endpoint 61201932176 + 94143178827 z. -/
def route1675 : Chain :=
  ⟨⟨51464599531282, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51464599531282 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 5453438 (mod 8388608): B = 51465099702034 (mod 79164837199872), clock 43, endpoint 550822742822 + 847288609443 z. -/
def route1676 : Chain :=
  ⟨⟨51465099702034, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51465099702034 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 5453452 (mod 8388608): B = 51465231822610 (mod 79164837199872), clock 43, endpoint 61202684099 + 94143178827 z. -/
def route1677 : Chain :=
  ⟨⟨51465231822610, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51465231822610 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 5454199 (mod 8388608): B = 51472281399058 (mod 79164837199872), clock 43, endpoint 183633202460 + 282429536481 z. -/
def route1678 : Chain :=
  ⟨⟨51472281399058, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51472281399058 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 5454808 (mod 8388608): B = 51478028644114 (mod 79164837199872), clock 43, endpoint 550961119226 + 847288609443 z. -/
def route1679 : Chain :=
  ⟨⟨51478028644114, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51478028644114 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 5454833 (mod 8388608): B = 51478264573714 (mod 79164837199872), clock 43, endpoint 20406060902 + 31381059609 z. -/
def route1680 : Chain :=
  ⟨⟨51478264573714, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51478264573714 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 5454846 (mod 8388608): B = 51478387257106 (mod 79164837199872), clock 43, endpoint 61218328601 + 94143178827 z. -/
def route1681 : Chain :=
  ⟨⟨51478387257106, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51478387257106 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 5455019 (mod 8388608): B = 51480019889938 (mod 79164837199872), clock 43, endpoint 61220270135 + 94143178827 z. -/
def route1682 : Chain :=
  ⟨⟨51480019889938, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51480019889938 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 5455394 (mod 8388608): B = 51483558833938 (mod 79164837199872), clock 43, endpoint 183673435988 + 282429536481 z. -/
def route1683 : Chain :=
  ⟨⟨51483558833938, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51483558833938 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 5455489 (mod 8388608): B = 51484455366418 (mod 79164837199872), clock 43, endpoint 183676634471 + 282429536481 z. -/
def route1684 : Chain :=
  ⟨⟨51484455366418, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51484455366418 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 5455521 (mod 8388608): B = 51484757356306 (mod 79164837199872), clock 43, endpoint 1653099406670 + 2541865828329 z. -/
def route1685 : Chain :=
  ⟨⟨51484757356306, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51484757356306 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 5455947 (mod 8388608): B = 51488777596690 (mod 79164837199872), clock 43, endpoint 20410228280 + 31381059609 z. -/
def route1686 : Chain :=
  ⟨⟨51488777596690, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51488777596690 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 5456157 (mod 8388608): B = 51490759405330 (mod 79164837199872), clock 43, endpoint 20411013872 + 31381059609 z. -/
def route1687 : Chain :=
  ⟨⟨51490759405330, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51490759405330 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 5456264 (mod 8388608): B = 51491769184018 (mod 79164837199872), clock 43, endpoint 183702727343 + 282429536481 z. -/
def route1688 : Chain :=
  ⟨⟨51491769184018, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51491769184018 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 5456568 (mod 8388608): B = 51494638087954 (mod 79164837199872), clock 43, endpoint 183712962485 + 282429536481 z. -/
def route1689 : Chain :=
  ⟨⟨51494638087954, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51494638087954 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 5456714 (mod 8388608): B = 51496015916818 (mod 79164837199872), clock 43, endpoint 20413097561 + 31381059609 z. -/
def route1690 : Chain :=
  ⟨⟨51496015916818, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51496015916818 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 5456902 (mod 8388608): B = 51497790107410 (mod 79164837199872), clock 43, endpoint 61241402558 + 94143178827 z. -/
def route1691 : Chain :=
  ⟨⟨51497790107410, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51497790107410 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 5457247 (mod 8388608): B = 51501045935890 (mod 79164837199872), clock 43, endpoint 61245274403 + 94143178827 z. -/
def route1692 : Chain :=
  ⟨⟨51501045935890, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51501045935890 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 5457341 (mod 8388608): B = 51501933031186 (mod 79164837199872), clock 43, endpoint 20415443114 + 31381059609 z. -/
def route1693 : Chain :=
  ⟨⟨51501933031186, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51501933031186 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 5457859 (mod 8388608): B = 51506821492498 (mod 79164837199872), clock 43, endpoint 551269284482 + 847288609443 z. -/
def route1694 : Chain :=
  ⟨⟨51506821492498, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51506821492498 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 5457874 (mod 8388608): B = 51506963050258 (mod 79164837199872), clock 43, endpoint 61252311062 + 94143178827 z. -/
def route1695 : Chain :=
  ⟨⟨51506963050258, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51506963050258 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 5457886 (mod 8388608): B = 51507076296466 (mod 79164837199872), clock 43, endpoint 551272011608 + 847288609443 z. -/
def route1696 : Chain :=
  ⟨⟨51507076296466, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51507076296466 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 5458175 (mod 8388608): B = 51509803642642 (mod 79164837199872), clock 43, endpoint 20418563036 + 31381059609 z. -/
def route1697 : Chain :=
  ⟨⟨51509803642642, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51509803642642 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 5458256 (mod 8388608): B = 51510568054546 (mod 79164837199872), clock 43, endpoint 61256598149 + 94143178827 z. -/
def route1698 : Chain :=
  ⟨⟨51510568054546, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51510568054546 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 5458767 (mod 8388608): B = 51515390455570 (mod 79164837199872), clock 43, endpoint 20420777657 + 31381059609 z. -/
def route1699 : Chain :=
  ⟨⟨51515390455570, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51515390455570 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 5458802 (mod 8388608): B = 51515720757010 (mod 79164837199872), clock 43, endpoint 20420908589 + 31381059609 z. -/
def route1700 : Chain :=
  ⟨⟨51515720757010, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51515720757010 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 5458850 (mod 8388608): B = 51516173741842 (mod 79164837199872), clock 43, endpoint 61263264458 + 94143178827 z. -/
def route1701 : Chain :=
  ⟨⟨51516173741842, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51516173741842 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 5459266 (mod 8388608): B = 51520099610386 (mod 79164837199872), clock 43, endpoint 61267933118 + 94143178827 z. -/
def route1702 : Chain :=
  ⟨⟨51520099610386, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51520099610386 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 5460052 (mod 8388608): B = 51527517237010 (mod 79164837199872), clock 43, endpoint 551490787730 + 847288609443 z. -/
def route1703 : Chain :=
  ⟨⟨51527517237010, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51527517237010 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 5460656 (mod 8388608): B = 51533217296146 (mod 79164837199872), clock 43, endpoint 551551794554 + 847288609443 z. -/
def route1704 : Chain :=
  ⟨⟨51533217296146, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51533217296146 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 5460682 (mod 8388608): B = 51533462662930 (mod 79164837199872), clock 43, endpoint 6809313836 + 10460353203 z. -/
def route1705 : Chain :=
  ⟨⟨51533462662930, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51533462662930 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 5460848 (mod 8388608): B = 51535029235474 (mod 79164837199872), clock 43, endpoint 183857062484 + 282429536481 z. -/
def route1706 : Chain :=
  ⟨⟨51535029235474, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51535029235474 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 5460883 (mod 8388608): B = 51535359536914 (mod 79164837199872), clock 43, endpoint 183858240872 + 282429536481 z. -/
def route1707 : Chain :=
  ⟨⟨51535359536914, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51535359536914 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 5460941 (mod 8388608): B = 51535906893586 (mod 79164837199872), clock 43, endpoint 61286731211 + 94143178827 z. -/
def route1708 : Chain :=
  ⟨⟨51535906893586, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51535906893586 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 5461260 (mod 8388608): B = 51538917355282 (mod 79164837199872), clock 43, endpoint 551612801375 + 847288609443 z. -/
def route1709 : Chain :=
  ⟨⟨51538917355282, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51538917355282 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 5461357 (mod 8388608): B = 51539832762130 (mod 79164837199872), clock 43, endpoint 61291399871 + 94143178827 z. -/
def route1710 : Chain :=
  ⟨⟨51539832762130, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51539832762130 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 5461632 (mod 8388608): B = 51542427987730 (mod 79164837199872), clock 43, endpoint 1654951125341 + 2541865828329 z. -/
def route1711 : Chain :=
  ⟨⟨51542427987730, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51542427987730 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 5462814 (mod 8388608): B = 51553582739218 (mod 79164837199872), clock 43, endpoint 551769762638 + 847288609443 z. -/
def route1712 : Chain :=
  ⟨⟨51553582739218, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51553582739218 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 5463238 (mod 8388608): B = 51557584105234 (mod 79164837199872), clock 43, endpoint 183937529540 + 282429536481 z. -/
def route1713 : Chain :=
  ⟨⟨51557584105234, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51557584105234 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 5463327 (mod 8388608): B = 51558424014610 (mod 79164837199872), clock 43, endpoint 6812612075 + 10460353203 z. -/
def route1714 : Chain :=
  ⟨⟨51558424014610, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51558424014610 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 5463963 (mod 8388608): B = 51564426063634 (mod 79164837199872), clock 43, endpoint 551885817008 + 847288609443 z. -/
def route1715 : Chain :=
  ⟨⟨51564426063634, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51564426063634 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 5464190 (mod 8388608): B = 51566568304402 (mod 79164837199872), clock 43, endpoint 183969581690 + 282429536481 z. -/
def route1716 : Chain :=
  ⟨⟨51566568304402, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51566568304402 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 5464225 (mod 8388608): B = 51566898605842 (mod 79164837199872), clock 43, endpoint 183970760078 + 282429536481 z. -/
def route1717 : Chain :=
  ⟨⟨51566898605842, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51566898605842 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 5464477 (mod 8388608): B = 51569276776210 (mod 79164837199872), clock 43, endpoint 20442138275 + 31381059609 z. -/
def route1718 : Chain :=
  ⟨⟨51569276776210, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51569276776210 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 5464508 (mod 8388608): B = 51569569328914 (mod 79164837199872), clock 43, endpoint 551940864554 + 847288609443 z. -/
def route1719 : Chain :=
  ⟨⟨51569569328914, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51569569328914 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 5464685 (mod 8388608): B = 51571239710482 (mod 79164837199872), clock 43, endpoint 20442916385 + 31381059609 z. -/
def route1720 : Chain :=
  ⟨⟨51571239710482, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51571239710482 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 5465079 (mod 8388608): B = 51574957960978 (mod 79164837199872), clock 43, endpoint 61333170914 + 94143178827 z. -/
def route1721 : Chain :=
  ⟨⟨51574957960978, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51574957960978 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 5465304 (mod 8388608): B = 51577081327378 (mod 79164837199872), clock 43, endpoint 184007088092 + 282429536481 z. -/
def route1722 : Chain :=
  ⟨⟨51577081327378, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51577081327378 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 5465532 (mod 8388608): B = 51579233005330 (mod 79164837199872), clock 43, endpoint 61338254816 + 94143178827 z. -/
def route1723 : Chain :=
  ⟨⟨51579233005330, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51579233005330 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 5465905 (mod 8388608): B = 51582753074962 (mod 79164837199872), clock 43, endpoint 6815826767 + 10460353203 z. -/
def route1724 : Chain :=
  ⟨⟨51582753074962, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51582753074962 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 5466174 (mod 8388608): B = 51585291677458 (mod 79164837199872), clock 43, endpoint 184036379447 + 282429536481 z. -/
def route1725 : Chain :=
  ⟨⟨51585291677458, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51585291677458 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 5466592 (mod 8388608): B = 51589236420370 (mod 79164837199872), clock 43, endpoint 184050452765 + 282429536481 z. -/
def route1726 : Chain :=
  ⟨⟨51589236420370, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51589236420370 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 5466812 (mod 8388608): B = 51591312600850 (mod 79164837199872), clock 43, endpoint 184057859774 + 282429536481 z. -/
def route1727 : Chain :=
  ⟨⟨51591312600850, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51591312600850 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 5467122 (mod 8388608): B = 51594238127890 (mod 79164837199872), clock 43, endpoint 20452032992 + 31381059609 z. -/
def route1728 : Chain :=
  ⟨⟨51594238127890, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51594238127890 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 5467136 (mod 8388608): B = 51594370248466 (mod 79164837199872), clock 43, endpoint 1656618914504 + 2541865828329 z. -/
def route1729 : Chain :=
  ⟨⟨51594370248466, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51594370248466 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 5467262 (mod 8388608): B = 51595559333650 (mod 79164837199872), clock 43, endpoint 552219031424 + 847288609443 z. -/
def route1730 : Chain :=
  ⟨⟨51595559333650, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51595559333650 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 5467323 (mod 8388608): B = 51596135001874 (mod 79164837199872), clock 43, endpoint 184075064237 + 282429536481 z. -/
def route1731 : Chain :=
  ⟨⟨51596135001874, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51596135001874 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 5467471 (mod 8388608): B = 51597531705106 (mod 79164837199872), clock 43, endpoint 6817779524 + 10460353203 z. -/
def route1732 : Chain :=
  ⟨⟨51597531705106, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51597531705106 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 5467727 (mod 8388608): B = 51599947624210 (mod 79164837199872), clock 43, endpoint 61362888734 + 94143178827 z. -/
def route1733 : Chain :=
  ⟨⟨51599947624210, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51599947624210 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 5467795 (mod 8388608): B = 51600589352722 (mod 79164837199872), clock 43, endpoint 61363651880 + 94143178827 z. -/
def route1734 : Chain :=
  ⟨⟨51600589352722, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51600589352722 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 5467899 (mod 8388608): B = 51601570819858 (mod 79164837199872), clock 43, endpoint 61364819045 + 94143178827 z. -/
def route1735 : Chain :=
  ⟨⟨51601570819858, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51601570819858 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 5467997 (mod 8388608): B = 51602495663890 (mod 79164837199872), clock 43, endpoint 20455306292 + 31381059609 z. -/
def route1736 : Chain :=
  ⟨⟨51602495663890, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51602495663890 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 5468212 (mod 8388608): B = 51604524658450 (mod 79164837199872), clock 43, endpoint 61368331763 + 94143178827 z. -/
def route1737 : Chain :=
  ⟨⟨51604524658450, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51604524658450 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 5468306 (mod 8388608): B = 51605411753746 (mod 79164837199872), clock 43, endpoint 20456462234 + 31381059609 z. -/
def route1738 : Chain :=
  ⟨⟨51605411753746, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51605411753746 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 5468576 (mod 8388608): B = 51607959793426 (mod 79164837199872), clock 43, endpoint 184117250522 + 282429536481 z. -/
def route1739 : Chain :=
  ⟨⟨51607959793426, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51607959793426 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 5468599 (mod 8388608): B = 51608176848658 (mod 79164837199872), clock 43, endpoint 61372674965 + 94143178827 z. -/
def route1740 : Chain :=
  ⟨⟨51608176848658, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51608176848658 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 5468655 (mod 8388608): B = 51608705330962 (mod 79164837199872), clock 43, endpoint 6819255938 + 10460353203 z. -/
def route1741 : Chain :=
  ⟨⟨51608705330962, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51608705330962 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 5468782 (mod 8388608): B = 51609903853330 (mod 79164837199872), clock 43, endpoint 552372558527 + 847288609443 z. -/
def route1742 : Chain :=
  ⟨⟨51609903853330, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51609903853330 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 5469121 (mod 8388608): B = 51613103058706 (mod 79164837199872), clock 43, endpoint 184135599704 + 282429536481 z. -/
def route1743 : Chain :=
  ⟨⟨51613103058706, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51613103058706 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 5469179 (mod 8388608): B = 51613650415378 (mod 79164837199872), clock 43, endpoint 184137552461 + 282429536481 z. -/
def route1744 : Chain :=
  ⟨⟨51613650415378, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51613650415378 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 5469203 (mod 8388608): B = 51613876907794 (mod 79164837199872), clock 43, endpoint 184138360499 + 282429536481 z. -/
def route1745 : Chain :=
  ⟨⟨51613876907794, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51613876907794 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 5471069 (mod 8388608): B = 51631486693138 (mod 79164837199872), clock 43, endpoint 61400395136 + 94143178827 z. -/
def route1746 : Chain :=
  ⟨⟨51631486693138, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51631486693138 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 5471655 (mod 8388608): B = 51637016882962 (mod 79164837199872), clock 43, endpoint 184220914985 + 282429536481 z. -/
def route1747 : Chain :=
  ⟨⟨51637016882962, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51637016882962 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 5472093 (mod 8388608): B = 51641150369554 (mod 79164837199872), clock 43, endpoint 184235661668 + 282429536481 z. -/
def route1748 : Chain :=
  ⟨⟨51641150369554, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51641150369554 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 5472208 (mod 8388608): B = 51642235645714 (mod 79164837199872), clock 43, endpoint 184239533513 + 282429536481 z. -/
def route1749 : Chain :=
  ⟨⟨51642235645714, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51642235645714 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 5472216 (mod 8388608): B = 51642311143186 (mod 79164837199872), clock 43, endpoint 61413267620 + 94143178827 z. -/
def route1750 : Chain :=
  ⟨⟨51642311143186, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51642311143186 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 5472417 (mod 8388608): B = 51644208017170 (mod 79164837199872), clock 43, endpoint 184246570172 + 282429536481 z. -/
def route1751 : Chain :=
  ⟨⟨51644208017170, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51644208017170 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 5472545 (mod 8388608): B = 51645415976722 (mod 79164837199872), clock 43, endpoint 184250879705 + 282429536481 z. -/
def route1752 : Chain :=
  ⟨⟨51645415976722, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51645415976722 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 5473078 (mod 8388608): B = 51650445995794 (mod 79164837199872), clock 43, endpoint 184268824868 + 282429536481 z. -/
def route1753 : Chain :=
  ⟨⟨51650445995794, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51650445995794 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 5473330 (mod 8388608): B = 51652824166162 (mod 79164837199872), clock 43, endpoint 61425769754 + 94143178827 z. -/
def route1754 : Chain :=
  ⟨⟨51652824166162, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51652824166162 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 5473497 (mod 8388608): B = 51654400175890 (mod 79164837199872), clock 43, endpoint 20475881318 + 31381059609 z. -/
def route1755 : Chain :=
  ⟨⟨51654400175890, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51654400175890 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 5473991 (mod 8388608): B = 51659062144786 (mod 79164837199872), clock 43, endpoint 61433187986 + 94143178827 z. -/
def route1756 : Chain :=
  ⟨⟨51659062144786, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51659062144786 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 5474306 (mod 8388608): B = 51662034857746 (mod 79164837199872), clock 43, endpoint 61436723150 + 94143178827 z. -/
def route1757 : Chain :=
  ⟨⟨51662034857746, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51662034857746 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 5474366 (mod 8388608): B = 51662601088786 (mod 79164837199872), clock 43, endpoint 184312189541 + 282429536481 z. -/
def route1758 : Chain :=
  ⟨⟨51662601088786, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51662601088786 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 5474516 (mod 8388608): B = 51664016666386 (mod 79164837199872), clock 43, endpoint 1658855157968 + 2541865828329 z. -/
def route1759 : Chain :=
  ⟨⟨51664016666386, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51664016666386 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 5474537 (mod 8388608): B = 51664214847250 (mod 79164837199872), clock 43, endpoint 6826590623 + 10460353203 z. -/
def route1760 : Chain :=
  ⟨⟨51664214847250, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51664214847250 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 5474586 (mod 8388608): B = 51664677269266 (mod 79164837199872), clock 43, endpoint 61439865518 + 94143178827 z. -/
def route1761 : Chain :=
  ⟨⟨51664677269266, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51664677269266 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 5474704 (mod 8388608): B = 51665790856978 (mod 79164837199872), clock 43, endpoint 184323569402 + 282429536481 z. -/
def route1762 : Chain :=
  ⟨⟨51665790856978, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51665790856978 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 5474990 (mod 8388608): B = 51668489891602 (mod 79164837199872), clock 43, endpoint 20481466502 + 31381059609 z. -/
def route1763 : Chain :=
  ⟨⟨51668489891602, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51668489891602 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 5475070 (mod 8388608): B = 51669244866322 (mod 79164837199872), clock 43, endpoint 61445297324 + 94143178827 z. -/
def route1764 : Chain :=
  ⟨⟨51669244866322, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51669244866322 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 5475305 (mod 8388608): B = 51671462604562 (mod 79164837199872), clock 43, endpoint 20482644890 + 31381059609 z. -/
def route1765 : Chain :=
  ⟨⟨51671462604562, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51671462604562 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 5475385 (mod 8388608): B = 51672217579282 (mod 79164837199872), clock 43, endpoint 61448832488 + 94143178827 z. -/
def route1766 : Chain :=
  ⟨⟨51672217579282, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51672217579282 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 5475515 (mod 8388608): B = 51673444413202 (mod 79164837199872), clock 43, endpoint 184350874331 + 282429536481 z. -/
def route1767 : Chain :=
  ⟨⟨51673444413202, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51673444413202 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 5475592 (mod 8388608): B = 51674171076370 (mod 79164837199872), clock 43, endpoint 61451155595 + 94143178827 z. -/
def route1768 : Chain :=
  ⟨⟨51674171076370, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51674171076370 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 5475904 (mod 8388608): B = 51677115477778 (mod 79164837199872), clock 43, endpoint 553091913812 + 847288609443 z. -/
def route1769 : Chain :=
  ⟨⟨51677115477778, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51677115477778 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 5475977 (mod 8388608): B = 51677804392210 (mod 79164837199872), clock 43, endpoint 61455476351 + 94143178827 z. -/
def route1770 : Chain :=
  ⟨⟨51677804392210, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51677804392210 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 5476112 (mod 8388608): B = 51679078412050 (mod 79164837199872), clock 43, endpoint 553112922782 + 847288609443 z. -/
def route1771 : Chain :=
  ⟨⟨51679078412050, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51679078412050 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 5476251 (mod 8388608): B = 51680390180626 (mod 79164837199872), clock 43, endpoint 4978142661881 + 7625597484987 z. -/
def route1772 : Chain :=
  ⟨⟨51680390180626, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51680390180626 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 5476257 (mod 8388608): B = 51680446803730 (mod 79164837199872), clock 43, endpoint 61458618719 + 94143178827 z. -/
def route1773 : Chain :=
  ⟨⟨51680446803730, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51680446803730 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 5476385 (mod 8388608): B = 51681654763282 (mod 79164837199872), clock 43, endpoint 184380165686 + 282429536481 z. -/
def route1774 : Chain :=
  ⟨⟨51681654763282, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51681654763282 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 5476653 (mod 8388608): B = 51684183928594 (mod 79164837199872), clock 43, endpoint 184389188771 + 282429536481 z. -/
def route1775 : Chain :=
  ⟨⟨51684183928594, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51684183928594 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 5476674 (mod 8388608): B = 51684382109458 (mod 79164837199872), clock 43, endpoint 61463298602 + 94143178827 z. -/
def route1776 : Chain :=
  ⟨⟨51684382109458, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51684382109458 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 5476862 (mod 8388608): B = 51686156300050 (mod 79164837199872), clock 43, endpoint 184396225430 + 282429536481 z. -/
def route1777 : Chain :=
  ⟨⟨51686156300050, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51686156300050 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 5477312 (mod 8388608): B = 51690403032850 (mod 79164837199872), clock 43, endpoint 553234128389 + 847288609443 z. -/
def route1778 : Chain :=
  ⟨⟨51690403032850, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51690403032850 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 5477360 (mod 8388608): B = 51690856017682 (mod 79164837199872), clock 43, endpoint 184412992205 + 282429536481 z. -/
def route1779 : Chain :=
  ⟨⟨51690856017682, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51690856017682 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 5477488 (mod 8388608): B = 51692063977234 (mod 79164837199872), clock 43, endpoint 184417301738 + 282429536481 z. -/
def route1780 : Chain :=
  ⟨⟨51692063977234, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51692063977234 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 5477499 (mod 8388608): B = 51692167786258 (mod 79164837199872), clock 43, endpoint 184417672088 + 282429536481 z. -/
def route1781 : Chain :=
  ⟨⟨51692167786258, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51692167786258 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 5477821 (mod 8388608): B = 51695206559506 (mod 79164837199872), clock 43, endpoint 61476171086 + 94143178827 z. -/
def route1782 : Chain :=
  ⟨⟨51695206559506, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51695206559506 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 5477955 (mod 8388608): B = 51696471142162 (mod 79164837199872), clock 43, endpoint 1659897223181 + 2541865828329 z. -/
def route1783 : Chain :=
  ⟨⟨51696471142162, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51696471142162 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 5478186 (mod 8388608): B = 51698651131666 (mod 79164837199872), clock 43, endpoint 184440802160 + 282429536481 z. -/
def route1784 : Chain :=
  ⟨⟨51698651131666, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51698651131666 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 5478332 (mod 8388608): B = 51700028960530 (mod 79164837199872), clock 43, endpoint 553337153156 + 847288609443 z. -/
def route1785 : Chain :=
  ⟨⟨51700028960530, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51700028960530 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 5478345 (mod 8388608): B = 51700151643922 (mod 79164837199872), clock 43, endpoint 61482051803 + 94143178827 z. -/
def route1786 : Chain :=
  ⟨⟨51700151643922, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51700151643922 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 5478787 (mod 8388608): B = 51704322879250 (mod 79164837199872), clock 43, endpoint 184461036761 + 282429536481 z. -/
def route1787 : Chain :=
  ⟨⟨51704322879250, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51704322879250 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 5478830 (mod 8388608): B = 51704728678162 (mod 79164837199872), clock 43, endpoint 61487494832 + 94143178827 z. -/
def route1788 : Chain :=
  ⟨⟨51704728678162, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51704728678162 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 5479145 (mod 8388608): B = 51707701391122 (mod 79164837199872), clock 43, endpoint 61491029996 + 94143178827 z. -/
def route1789 : Chain :=
  ⟨⟨51707701391122, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51707701391122 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 5479217 (mod 8388608): B = 51708380868370 (mod 79164837199872), clock 43, endpoint 61491838034 + 94143178827 z. -/
def route1790 : Chain :=
  ⟨⟨51708380868370, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51708380868370 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 5479273 (mod 8388608): B = 51708909350674 (mod 79164837199872), clock 43, endpoint 6832496279 + 10460353203 z. -/
def route1791 : Chain :=
  ⟨⟨51708909350674, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51708909350674 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 5480220 (mod 8388608): B = 51717846363922 (mod 79164837199872), clock 43, endpoint 553527849980 + 847288609443 z. -/
def route1792 : Chain :=
  ⟨⟨51717846363922, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51717846363922 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 5480398 (mod 8388608): B = 51719526182674 (mod 79164837199872), clock 43, endpoint 61505092091 + 94143178827 z. -/
def route1793 : Chain :=
  ⟨⟨51719526182674, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51719526182674 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 5480414 (mod 8388608): B = 51719677177618 (mod 79164837199872), clock 43, endpoint 553547444885 + 847288609443 z. -/
def route1794 : Chain :=
  ⟨⟨51719677177618, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51719677177618 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 5480783 (mod 8388608): B = 51723159498514 (mod 79164837199872), clock 43, endpoint 61509412847 + 94143178827 z. -/
def route1795 : Chain :=
  ⟨⟨51723159498514, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51723159498514 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 5481334 (mod 8388608): B = 51728359386898 (mod 79164837199872), clock 43, endpoint 553640369186 + 847288609443 z. -/
def route1796 : Chain :=
  ⟨⟨51728359386898, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51728359386898 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 5481569 (mod 8388608): B = 51730577125138 (mod 79164837199872), clock 43, endpoint 20506077974 + 31381059609 z. -/
def route1797 : Chain :=
  ⟨⟨51730577125138, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51730577125138 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 5481641 (mod 8388608): B = 51731256602386 (mod 79164837199872), clock 43, endpoint 6835449107 + 10460353203 z. -/
def route1798 : Chain :=
  ⟨⟨51731256602386, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51731256602386 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 5481740 (mod 8388608): B = 51732190883602 (mod 79164837199872), clock 43, endpoint 1661044131245 + 2541865828329 z. -/
def route1799 : Chain :=
  ⟨⟨51732190883602, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51732190883602 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 5481844 (mod 8388608): B = 51733172350738 (mod 79164837199872), clock 43, endpoint 553691881568 + 847288609443 z. -/
def route1800 : Chain :=
  ⟨⟨51733172350738, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51733172350738 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 5481875 (mod 8388608): B = 51733464903442 (mod 79164837199872), clock 43, endpoint 184565004239 + 282429536481 z. -/
def route1801 : Chain :=
  ⟨⟨51733464903442, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51733464903442 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 5481926 (mod 8388608): B = 51733946199826 (mod 79164837199872), clock 43, endpoint 553700163953 + 847288609443 z. -/
def route1802 : Chain :=
  ⟨⟨51733946199826, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51733946199826 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 5482034 (mod 8388608): B = 51734965415698 (mod 79164837199872), clock 43, endpoint 61523452496 + 94143178827 z. -/
def route1803 : Chain :=
  ⟨⟨51734965415698, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51734965415698 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 5482094 (mod 8388608): B = 51735531646738 (mod 79164837199872), clock 43, endpoint 184572377579 + 282429536481 z. -/
def route1804 : Chain :=
  ⟨⟨51735531646738, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51735531646738 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 5482102 (mod 8388608): B = 51735607144210 (mod 79164837199872), clock 43, endpoint 61524215642 + 94143178827 z. -/
def route1805 : Chain :=
  ⟨⟨51735607144210, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51735607144210 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 5482161 (mod 8388608): B = 51736163938066 (mod 79164837199872), clock 43, endpoint 20508292595 + 31381059609 z. -/
def route1806 : Chain :=
  ⟨⟨51736163938066, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51736163938066 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 5482683 (mod 8388608): B = 51741090148114 (mod 79164837199872), clock 43, endpoint 20510245352 + 31381059609 z. -/
def route1807 : Chain :=
  ⟨⟨51741090148114, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51741090148114 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 5482730 (mod 8388608): B = 51741533695762 (mod 79164837199872), clock 43, endpoint 20510421176 + 31381059609 z. -/
def route1808 : Chain :=
  ⟨⟨51741533695762, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51741533695762 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 5483556 (mod 8388608): B = 51749328809746 (mod 79164837199872), clock 43, endpoint 184621600523 + 282429536481 z. -/
def route1809 : Chain :=
  ⟨⟨51749328809746, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51749328809746 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 5483580 (mod 8388608): B = 51749555302162 (mod 79164837199872), clock 43, endpoint 184622408561 + 282429536481 z. -/
def route1810 : Chain :=
  ⟨⟨51749555302162, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51749555302162 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 5483716 (mod 8388608): B = 51750838759186 (mod 79164837199872), clock 43, endpoint 553880962316 + 847288609443 z. -/
def route1811 : Chain :=
  ⟨⟨51750838759186, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51750838759186 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 5483727 (mod 8388608): B = 51750942568210 (mod 79164837199872), clock 43, endpoint 20514150866 + 31381059609 z. -/
def route1812 : Chain :=
  ⟨⟨51750942568210, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51750942568210 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 5484383 (mod 8388608): B = 51757133360914 (mod 79164837199872), clock 43, endpoint 184649444147 + 282429536481 z. -/
def route1813 : Chain :=
  ⟨⟨51757133360914, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51757133360914 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 5484555 (mod 8388608): B = 51758756556562 (mod 79164837199872), clock 43, endpoint 1661897115722 + 2541865828329 z. -/
def route1814 : Chain :=
  ⟨⟨51758756556562, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51758756556562 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 5484794 (mod 8388608): B = 51761012043538 (mod 79164837199872), clock 43, endpoint 61554427262 + 94143178827 z. -/
def route1815 : Chain :=
  ⟨⟨51761012043538, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51761012043538 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 5485016 (mod 8388608): B = 51763107098386 (mod 79164837199872), clock 43, endpoint 20518972904 + 31381059609 z. -/
def route1816 : Chain :=
  ⟨⟨51763107098386, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51763107098386 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 5485050 (mod 8388608): B = 51763427962642 (mod 79164837199872), clock 43, endpoint 6839700032 + 10460353203 z. -/
def route1817 : Chain :=
  ⟨⟨51763427962642, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51763427962642 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 5485072 (mod 8388608): B = 51763635580690 (mod 79164837199872), clock 43, endpoint 1662053773958 + 2541865828329 z. -/
def route1818 : Chain :=
  ⟨⟨51763635580690, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51763635580690 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 5485216 (mod 8388608): B = 51764994535186 (mod 79164837199872), clock 43, endpoint 184677489776 + 282429536481 z. -/
def route1819 : Chain :=
  ⟨⟨51764994535186, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51764994535186 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 5485581 (mod 8388608): B = 51768439107346 (mod 79164837199872), clock 43, endpoint 2280120725 + 3486784401 z. -/
def route1820 : Chain :=
  ⟨⟨51768439107346, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51768439107346 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 5485898 (mod 8388608): B = 51771430694674 (mod 79164837199872), clock 43, endpoint 61566817169 + 94143178827 z. -/
def route1821 : Chain :=
  ⟨⟨51771430694674, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51771430694674 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 5485968 (mod 8388608): B = 51772091297554 (mod 79164837199872), clock 43, endpoint 61567602761 + 94143178827 z. -/
def route1822 : Chain :=
  ⟨⟨51772091297554, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51772091297554 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 5486365 (mod 8388608): B = 51775837859602 (mod 79164837199872), clock 43, endpoint 184716174566 + 282429536481 z. -/
def route1823 : Chain :=
  ⟨⟨51775837859602, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51775837859602 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 5486554 (mod 8388608): B = 51777621487378 (mod 79164837199872), clock 43, endpoint 184722537860 + 282429536481 z. -/
def route1824 : Chain :=
  ⟨⟨51777621487378, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51777621487378 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 5486724 (mod 8388608): B = 51779225808658 (mod 79164837199872), clock 43, endpoint 184728261458 + 282429536481 z. -/
def route1825 : Chain :=
  ⟨⟨51779225808658, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51779225808658 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 5487177 (mod 8388608): B = 51783500853010 (mod 79164837199872), clock 43, endpoint 184743513164 + 282429536481 z. -/
def route1826 : Chain :=
  ⟨⟨51783500853010, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51783500853010 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 5487610 (mod 8388608): B = 51787587153682 (mod 79164837199872), clock 43, endpoint 61586030504 + 94143178827 z. -/
def route1827 : Chain :=
  ⟨⟨51787587153682, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51787587153682 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 5487932 (mod 8388608): B = 51790625926930 (mod 79164837199872), clock 43, endpoint 554306798018 + 847288609443 z. -/
def route1828 : Chain :=
  ⟨⟨51790625926930, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51790625926930 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 5488360 (mod 8388608): B = 51794665041682 (mod 79164837199872), clock 43, endpoint 184783342673 + 282429536481 z. -/
def route1829 : Chain :=
  ⟨⟨51794665041682, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51794665041682 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 5488610 (mod 8388608): B = 51797024337682 (mod 79164837199872), clock 43, endpoint 554375279189 + 847288609443 z. -/
def route1830 : Chain :=
  ⟨⟨51797024337682, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51797024337682 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 5488766 (mod 8388608): B = 51798496538386 (mod 79164837199872), clock 43, endpoint 1663173107750 + 2541865828329 z. -/
def route1831 : Chain :=
  ⟨⟨51798496538386, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51798496538386 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 5488856 (mod 8388608): B = 51799345884946 (mod 79164837199872), clock 43, endpoint 61600014038 + 94143178827 z. -/
def route1832 : Chain :=
  ⟨⟨51799345884946, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51799345884946 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 5489055 (mod 8388608): B = 51801223884562 (mod 79164837199872), clock 43, endpoint 20534082455 + 31381059609 z. -/
def route1833 : Chain :=
  ⟨⟨51801223884562, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51801223884562 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 5489526 (mod 8388608): B = 51805668798226 (mod 79164837199872), clock 43, endpoint 554467799468 + 847288609443 z. -/
def route1834 : Chain :=
  ⟨⟨51805668798226, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51805668798226 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 5490217 (mod 8388608): B = 51812189892370 (mod 79164837199872), clock 43, endpoint 61615288190 + 94143178827 z. -/
def route1835 : Chain :=
  ⟨⟨51812189892370, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51812189892370 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 5491006 (mod 8388608): B = 51819635830546 (mod 79164837199872), clock 43, endpoint 184872428795 + 282429536481 z. -/
def route1836 : Chain :=
  ⟨⟨51819635830546, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51819635830546 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 5491247 (mod 8388608): B = 51821910191890 (mod 79164837199872), clock 43, endpoint 6847427513 + 10460353203 z. -/
def route1837 : Chain :=
  ⟨⟨51821910191890, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51821910191890 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 5491310 (mod 8388608): B = 51822504734482 (mod 79164837199872), clock 43, endpoint 554647991804 + 847288609443 z. -/
def route1838 : Chain :=
  ⟨⟨51822504734482, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51822504734482 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 5491805 (mod 8388608): B = 51827176140562 (mod 79164837199872), clock 43, endpoint 20544369968 + 31381059609 z. -/
def route1839 : Chain :=
  ⟨⟨51827176140562, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51827176140562 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 5491928 (mod 8388608): B = 51828336914194 (mod 79164837199872), clock 43, endpoint 554710412693 + 847288609443 z. -/
def route1840 : Chain :=
  ⟨⟨51828336914194, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51828336914194 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 5492155 (mod 8388608): B = 51830479154962 (mod 79164837199872), clock 43, endpoint 184911113585 + 282429536481 z. -/
def route1841 : Chain :=
  ⟨⟨51830479154962, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51830479154962 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 5492352 (mod 8388608): B = 51832338280210 (mod 79164837199872), clock 43, endpoint 184917746225 + 282429536481 z. -/
def route1842 : Chain :=
  ⟨⟨51832338280210, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51832338280210 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 5492859 (mod 8388608): B = 51837122932498 (mod 79164837199872), clock 43, endpoint 61644938672 + 94143178827 z. -/
def route1843 : Chain :=
  ⟨⟨51837122932498, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51837122932498 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 5492979 (mod 8388608): B = 51838255394578 (mod 79164837199872), clock 43, endpoint 184938856202 + 282429536481 z. -/
def route1844 : Chain :=
  ⟨⟨51838255394578, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51838255394578 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 5493056 (mod 8388608): B = 51838982057746 (mod 79164837199872), clock 43, endpoint 20549049851 + 31381059609 z. -/
def route1845 : Chain :=
  ⟨⟨51838982057746, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51838982057746 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 5493120 (mod 8388608): B = 51839586037522 (mod 79164837199872), clock 43, endpoint 184943603423 + 282429536481 z. -/
def route1846 : Chain :=
  ⟨⟨51839586037522, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51839586037522 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 5493467 (mod 8388608): B = 51842860740370 (mod 79164837199872), clock 43, endpoint 184955286296 + 282429536481 z. -/
def route1847 : Chain :=
  ⟨⟨51842860740370, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51842860740370 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 5493502 (mod 8388608): B = 51843191041810 (mod 79164837199872), clock 43, endpoint 184956464684 + 282429536481 z. -/
def route1848 : Chain :=
  ⟨⟨51843191041810, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51843191041810 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 5493661 (mod 8388608): B = 51844691554066 (mod 79164837199872), clock 43, endpoint 61653939311 + 94143178827 z. -/
def route1849 : Chain :=
  ⟨⟨51844691554066, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51844691554066 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 5493807 (mod 8388608): B = 51846069382930 (mod 79164837199872), clock 43, endpoint 61655577833 + 94143178827 z. -/
def route1850 : Chain :=
  ⟨⟨51846069382930, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51846069382930 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 5493997 (mod 8388608): B = 51847862447890 (mod 79164837199872), clock 43, endpoint 6850856684 + 10460353203 z. -/
def route1851 : Chain :=
  ⟨⟨51847862447890, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51847862447890 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 5494461 (mod 8388608): B = 51852241301266 (mod 79164837199872), clock 43, endpoint 61662917504 + 94143178827 z. -/
def route1852 : Chain :=
  ⟨⟨51852241301266, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51852241301266 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 5494615 (mod 8388608): B = 51853694627602 (mod 79164837199872), clock 43, endpoint 184993937417 + 282429536481 z. -/
def route1853 : Chain :=
  ⟨⟨51853694627602, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51853694627602 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 5495539 (mod 8388608): B = 51862414585618 (mod 79164837199872), clock 43, endpoint 61675015619 + 94143178827 z. -/
def route1854 : Chain :=
  ⟨⟨51862414585618, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51862414585618 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 5495614 (mod 8388608): B = 51863122374418 (mod 79164837199872), clock 43, endpoint 555082715918 + 847288609443 z. -/
def route1855 : Chain :=
  ⟨⟨51863122374418, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51863122374418 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 5496029 (mod 8388608): B = 51867038805778 (mod 79164837199872), clock 43, endpoint 61680514763 + 94143178827 z. -/
def route1856 : Chain :=
  ⟨⟨51867038805778, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51867038805778 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 5496059 (mod 8388608): B = 51867321921298 (mod 79164837199872), clock 43, endpoint 555127662998 + 847288609443 z. -/
def route1857 : Chain :=
  ⟨⟨51867321921298, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51867321921298 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 5496251 (mod 8388608): B = 51869133860626 (mod 79164837199872), clock 43, endpoint 185049018632 + 282429536481 z. -/
def route1858 : Chain :=
  ⟨⟨51869133860626, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51869133860626 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 5496537 (mod 8388608): B = 51871832895250 (mod 79164837199872), clock 43, endpoint 6854023991 + 10460353203 z. -/
def route1859 : Chain :=
  ⟨⟨51871832895250, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51871832895250 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 5496573 (mod 8388608): B = 51872172633874 (mod 79164837199872), clock 43, endpoint 20562206645 + 31381059609 z. -/
def route1860 : Chain :=
  ⟨⟨51872172633874, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51872172633874 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 5497663 (mod 8388608): B = 51882459164434 (mod 79164837199872), clock 43, endpoint 61698852722 + 94143178827 z. -/
def route1861 : Chain :=
  ⟨⟨51882459164434, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51882459164434 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 5497748 (mod 8388608): B = 51883261325074 (mod 79164837199872), clock 43, endpoint 185099419964 + 282429536481 z. -/
def route1862 : Chain :=
  ⟨⟨51883261325074, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51883261325074 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 5497913 (mod 8388608): B = 51884818460434 (mod 79164837199872), clock 43, endpoint 61701658409 + 94143178827 z. -/
def route1863 : Chain :=
  ⟨⟨51884818460434, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51884818460434 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 5497993 (mod 8388608): B = 51885573435154 (mod 79164837199872), clock 43, endpoint 185107668680 + 282429536481 z. -/
def route1864 : Chain :=
  ⟨⟨51885573435154, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51885573435154 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 5498185 (mod 8388608): B = 51887385374482 (mod 79164837199872), clock 43, endpoint 61704710993 + 94143178827 z. -/
def route1865 : Chain :=
  ⟨⟨51887385374482, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51887385374482 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 5498279 (mod 8388608): B = 51888272469778 (mod 79164837199872), clock 43, endpoint 20568588644 + 31381059609 z. -/
def route1866 : Chain :=
  ⟨⟨51888272469778, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51888272469778 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 5498674 (mod 8388608): B = 51892000157458 (mod 79164837199872), clock 43, endpoint 61710198914 + 94143178827 z. -/
def route1867 : Chain :=
  ⟨⟨51892000157458, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51892000157458 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 5498898 (mod 8388608): B = 51894114086674 (mod 79164837199872), clock 43, endpoint 555414415265 + 847288609443 z. -/
def route1868 : Chain :=
  ⟨⟨51894114086674, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51894114086674 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 5499097 (mod 8388608): B = 51895992086290 (mod 79164837199872), clock 43, endpoint 61714946135 + 94143178827 z. -/
def route1869 : Chain :=
  ⟨⟨51895992086290, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51895992086290 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 5499331 (mod 8388608): B = 51898200387346 (mod 79164837199872), clock 43, endpoint 555458150288 + 847288609443 z. -/
def route1870 : Chain :=
  ⟨⟨51898200387346, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51898200387346 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 5499452 (mod 8388608): B = 51899342286610 (mod 79164837199872), clock 43, endpoint 555470371853 + 847288609443 z. -/
def route1871 : Chain :=
  ⟨⟨51899342286610, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51899342286610 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 5499856 (mod 8388608): B = 51903154908946 (mod 79164837199872), clock 43, endpoint 61723464194 + 94143178827 z. -/
def route1872 : Chain :=
  ⟨⟨51903154908946, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51903154908946 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 5499858 (mod 8388608): B = 51903173783314 (mod 79164837199872), clock 43, endpoint 61723486640 + 94143178827 z. -/
def route1873 : Chain :=
  ⟨⟨51903173783314, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51903173783314 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 5499890 (mod 8388608): B = 51903475773202 (mod 79164837199872), clock 43, endpoint 555514611905 + 847288609443 z. -/
def route1874 : Chain :=
  ⟨⟨51903475773202, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51903475773202 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 5499950 (mod 8388608): B = 51904042004242 (mod 79164837199872), clock 43, endpoint 555520672181 + 847288609443 z. -/
def route1875 : Chain :=
  ⟨⟨51904042004242, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51904042004242 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 5500035 (mod 8388608): B = 51904844164882 (mod 79164837199872), clock 43, endpoint 555529257578 + 847288609443 z. -/
def route1876 : Chain :=
  ⟨⟨51904844164882, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51904844164882 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 5500240 (mod 8388608): B = 51906778787602 (mod 79164837199872), clock 43, endpoint 61727773727 + 94143178827 z. -/
def route1877 : Chain :=
  ⟨⟨51906778787602, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51906778787602 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 5500672 (mod 8388608): B = 51910855651090 (mod 79164837199872), clock 43, endpoint 185197865852 + 282429536481 z. -/
def route1878 : Chain :=
  ⟨⟨51910855651090, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51910855651090 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 5501123 (mod 8388608): B = 51915111821074 (mod 79164837199872), clock 43, endpoint 555639150662 + 847288609443 z. -/
def route1879 : Chain :=
  ⟨⟨51915111821074, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51915111821074 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 5501264 (mod 8388608): B = 51916442464018 (mod 79164837199872), clock 43, endpoint 185217797441 + 282429536481 z. -/
def route1880 : Chain :=
  ⟨⟨51916442464018, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51916442464018 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 5502016 (mod 8388608): B = 51923539226386 (mod 79164837199872), clock 43, endpoint 61747705316 + 94143178827 z. -/
def route1881 : Chain :=
  ⟨⟨51923539226386, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51923539226386 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 5502468 (mod 8388608): B = 51927804833554 (mod 79164837199872), clock 43, endpoint 61752777995 + 94143178827 z. -/
def route1882 : Chain :=
  ⟨⟨51927804833554, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51927804833554 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 5502558 (mod 8388608): B = 51928654180114 (mod 79164837199872), clock 43, endpoint 555784092368 + 847288609443 z. -/
def route1883 : Chain :=
  ⟨⟨51928654180114, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51928654180114 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 5503342 (mod 8388608): B = 51936052932370 (mod 79164837199872), clock 43, endpoint 555863280032 + 847288609443 z. -/
def route1884 : Chain :=
  ⟨⟨51936052932370, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51936052932370 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 5503636 (mod 8388608): B = 51938827464466 (mod 79164837199872), clock 43, endpoint 555892975406 + 847288609443 z. -/
def route1885 : Chain :=
  ⟨⟨51938827464466, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51938827464466 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 5504014 (mod 8388608): B = 51942394720018 (mod 79164837199872), clock 43, endpoint 185310385058 + 282429536481 z. -/
def route1886 : Chain :=
  ⟨⟨51942394720018, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51942394720018 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 5504019 (mod 8388608): B = 51942441905938 (mod 79164837199872), clock 43, endpoint 555931660196 + 847288609443 z. -/
def route1887 : Chain :=
  ⟨⟨51942441905938, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51942441905938 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 5504060 (mod 8388608): B = 51942828830482 (mod 79164837199872), clock 43, endpoint 185311933796 + 282429536481 z. -/
def route1888 : Chain :=
  ⟨⟨51942828830482, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51942828830482 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 5504222 (mod 8388608): B = 51944357654290 (mod 79164837199872), clock 43, endpoint 1667856492434 + 2541865828329 z. -/
def route1889 : Chain :=
  ⟨⟨51944357654290, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51944357654290 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 5504328 (mod 8388608): B = 51945357995794 (mod 79164837199872), clock 43, endpoint 185320956881 + 282429536481 z. -/
def route1890 : Chain :=
  ⟨⟨51945357995794, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51945357995794 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 5504425 (mod 8388608): B = 51946273402642 (mod 79164837199872), clock 43, endpoint 61774740902 + 94143178827 z. -/
def route1891 : Chain :=
  ⟨⟨51946273402642, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51946273402642 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 5504712 (mod 8388608): B = 51948981874450 (mod 79164837199872), clock 43, endpoint 185333885480 + 282429536481 z. -/
def route1892 : Chain :=
  ⟨⟨51948981874450, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51948981874450 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 5505356 (mod 8388608): B = 51955059420946 (mod 79164837199872), clock 43, endpoint 61785189272 + 94143178827 z. -/
def route1893 : Chain :=
  ⟨⟨51955059420946, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51955059420946 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 5505392 (mod 8388608): B = 51955399159570 (mod 79164837199872), clock 43, endpoint 556070339612 + 847288609443 z. -/
def route1894 : Chain :=
  ⟨⟨51955399159570, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51955399159570 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 5505417 (mod 8388608): B = 51955635089170 (mod 79164837199872), clock 43, endpoint 6865097096 + 10460353203 z. -/
def route1895 : Chain :=
  ⟨⟨51955635089170, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51955635089170 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 5505450 (mod 8388608): B = 51955946516242 (mod 79164837199872), clock 43, endpoint 20595414737 + 31381059609 z. -/
def route1896 : Chain :=
  ⟨⟨51955946516242, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51955946516242 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 5505743 (mod 8388608): B = 51958711611154 (mod 79164837199872), clock 43, endpoint 61789532474 + 94143178827 z. -/
def route1897 : Chain :=
  ⟨⟨51958711611154, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51958711611154 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 5506067 (mod 8388608): B = 51961769258770 (mod 79164837199872), clock 43, endpoint 1668415553300 + 2541865828329 z. -/
def route1898 : Chain :=
  ⟨⟨51961769258770, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51961769258770 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 5506288 (mod 8388608): B = 51963854876434 (mod 79164837199872), clock 43, endpoint 185386946600 + 282429536481 z. -/
def route1899 : Chain :=
  ⟨⟨51963854876434, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51963854876434 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 5506834 (mod 8388608): B = 51969007578898 (mod 79164837199872), clock 43, endpoint 185405329451 + 282429536481 z. -/
def route1900 : Chain :=
  ⟨⟨51969007578898, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51969007578898 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 5507027 (mod 8388608): B = 51970828955410 (mod 79164837199872), clock 43, endpoint 61803942473 + 94143178827 z. -/
def route1901 : Chain :=
  ⟨⟨51970828955410, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51970828955410 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 5507193 (mod 8388608): B = 51972395527954 (mod 79164837199872), clock 43, endpoint 6867311717 + 10460353203 z. -/
def route1902 : Chain :=
  ⟨⟨51972395527954, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51972395527954 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 5507901 (mod 8388608): B = 51979077054226 (mod 79164837199872), clock 43, endpoint 61813751150 + 94143178827 z. -/
def route1903 : Chain :=
  ⟨⟨51979077054226, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51979077054226 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 5508141 (mod 8388608): B = 51981341978386 (mod 79164837199872), clock 43, endpoint 61816444607 + 94143178827 z. -/
def route1904 : Chain :=
  ⟨⟨51981341978386, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51981341978386 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 5508243 (mod 8388608): B = 51982304571154 (mod 79164837199872), clock 43, endpoint 556358303936 + 847288609443 z. -/
def route1905 : Chain :=
  ⟨⟨51982304571154, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51982304571154 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 5508318 (mod 8388608): B = 51983012359954 (mod 79164837199872), clock 43, endpoint 1669097637857 + 2541865828329 z. -/
def route1906 : Chain :=
  ⟨⟨51983012359954, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51983012359954 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 5508377 (mod 8388608): B = 51983569153810 (mod 79164837199872), clock 43, endpoint 6868788131 + 10460353203 z. -/
def route1907 : Chain :=
  ⟨⟨51983569153810, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51983569153810 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 5508470 (mod 8388608): B = 51984446811922 (mod 79164837199872), clock 43, endpoint 185460410666 + 282429536481 z. -/
def route1908 : Chain :=
  ⟨⟨51984446811922, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51984446811922 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 5508525 (mod 8388608): B = 51984965857042 (mod 79164837199872), clock 43, endpoint 61820754140 + 94143178827 z. -/
def route1909 : Chain :=
  ⟨⟨51984965857042, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51984965857042 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 5508608 (mod 8388608): B = 51985749143314 (mod 79164837199872), clock 43, endpoint 15022669607300 + 22876792454961 z. -/
def route1910 : Chain :=
  ⟨⟨51985749143314, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51985749143314 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 5508687 (mod 8388608): B = 51986494680850 (mod 79164837199872), clock 43, endpoint 20607524075 + 31381059609 z. -/
def route1911 : Chain :=
  ⟨⟨51986494680850, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51986494680850 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 5508864 (mod 8388608): B = 51988165062418 (mod 79164837199872), clock 43, endpoint 185473675946 + 282429536481 z. -/
def route1912 : Chain :=
  ⟨⟨51988165062418, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51988165062418 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 5508969 (mod 8388608): B = 51989155966738 (mod 79164837199872), clock 43, endpoint 6869526338 + 10460353203 z. -/
def route1913 : Chain :=
  ⟨⟨51989155966738, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51989155966738 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 5509464 (mod 8388608): B = 51993827372818 (mod 79164837199872), clock 43, endpoint 61831292294 + 94143178827 z. -/
def route1914 : Chain :=
  ⟨⟨51993827372818, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51993827372818 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 5509608 (mod 8388608): B = 51995186327314 (mod 79164837199872), clock 43, endpoint 556496175314 + 847288609443 z. -/
def route1915 : Chain :=
  ⟨⟨51995186327314, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51995186327314 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 5509620 (mod 8388608): B = 51995299573522 (mod 79164837199872), clock 43, endpoint 1669492162109 + 2541865828329 z. -/
def route1916 : Chain :=
  ⟨⟨51995299573522, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51995299573522 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 5510222 (mod 8388608): B = 52000980758290 (mod 79164837199872), clock 43, endpoint 185519397395 + 282429536481 z. -/
def route1917 : Chain :=
  ⟨⟨52000980758290, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52000980758290 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 5510281 (mod 8388608): B = 52001537552146 (mod 79164837199872), clock 43, endpoint 185521383821 + 282429536481 z. -/
def route1918 : Chain :=
  ⟨⟨52001537552146, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52001537552146 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 5510369 (mod 8388608): B = 52002368024338 (mod 79164837199872), clock 43, endpoint 61841448875 + 94143178827 z. -/
def route1919 : Chain :=
  ⟨⟨52002368024338, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52002368024338 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 5511043 (mod 8388608): B = 52008728686354 (mod 79164837199872), clock 43, endpoint 556641117020 + 847288609443 z. -/
def route1920 : Chain :=
  ⟨⟨52008728686354, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52008728686354 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 5511310 (mod 8388608): B = 52011248414482 (mod 79164837199872), clock 43, endpoint 61852009475 + 94143178827 z. -/
def route1921 : Chain :=
  ⟨⟨52011248414482, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52011248414482 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 5511376 (mod 8388608): B = 52011871268626 (mod 79164837199872), clock 43, endpoint 556674751577 + 847288609443 z. -/
def route1922 : Chain :=
  ⟨⟨52011871268626, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52011871268626 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 5511828 (mod 8388608): B = 52016136875794 (mod 79164837199872), clock 43, endpoint 5010483651194 + 7625597484987 z. -/
def route1923 : Chain :=
  ⟨⟨52016136875794, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52016136875794 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 5511969 (mod 8388608): B = 52017467518738 (mod 79164837199872), clock 43, endpoint 556734647351 + 847288609443 z. -/
def route1924 : Chain :=
  ⟨⟨52017467518738, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52017467518738 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 5512206 (mod 8388608): B = 52019704131346 (mod 79164837199872), clock 43, endpoint 185586195152 + 282429536481 z. -/
def route1925 : Chain :=
  ⟨⟨52019704131346, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52019704131346 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 5512425 (mod 8388608): B = 52021770874642 (mod 79164837199872), clock 43, endpoint 6873835871 + 10460353203 z. -/
def route1926 : Chain :=
  ⟨⟨52021770874642, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52021770874642 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 5513588 (mod 8388608): B = 52032746319634 (mod 79164837199872), clock 43, endpoint 556898173913 + 847288609443 z. -/
def route1927 : Chain :=
  ⟨⟨52032746319634, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52032746319634 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 5513706 (mod 8388608): B = 52033859907346 (mod 79164837199872), clock 43, endpoint 20626299722 + 31381059609 z. -/
def route1928 : Chain :=
  ⟨⟨52033859907346, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52033859907346 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 5513796 (mod 8388608): B = 52034709253906 (mod 79164837199872), clock 43, endpoint 185639727629 + 282429536481 z. -/
def route1929 : Chain :=
  ⟨⟨52034709253906, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52034709253906 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 5514052 (mod 8388608): B = 52037125173010 (mod 79164837199872), clock 43, endpoint 5012505360731 + 7625597484987 z. -/
def route1930 : Chain :=
  ⟨⟨52037125173010, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52037125173010 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 5514098 (mod 8388608): B = 52037559283474 (mod 79164837199872), clock 43, endpoint 61883298479 + 94143178827 z. -/
def route1931 : Chain :=
  ⟨⟨52037559283474, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52037559283474 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 5514198 (mod 8388608): B = 52038503001874 (mod 79164837199872), clock 43, endpoint 61884420752 + 94143178827 z. -/
def route1932 : Chain :=
  ⟨⟨52038503001874, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52038503001874 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 5514318 (mod 8388608): B = 52039635463954 (mod 79164837199872), clock 43, endpoint 1670915721980 + 2541865828329 z. -/
def route1933 : Chain :=
  ⟨⟨52039635463954, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52039635463954 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 5514410 (mod 8388608): B = 52040503684882 (mod 79164837199872), clock 43, endpoint 61886799974 + 94143178827 z. -/
def route1934 : Chain :=
  ⟨⟨52040503684882, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52040503684882 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 5514416 (mod 8388608): B = 52040560307986 (mod 79164837199872), clock 43, endpoint 556981805783 + 847288609443 z. -/
def route1935 : Chain :=
  ⟨⟨52040560307986, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52040560307986 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 5514575 (mod 8388608): B = 52042060820242 (mod 79164837199872), clock 43, endpoint 20629550576 + 31381059609 z. -/
def route1936 : Chain :=
  ⟨⟨52042060820242, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52042060820242 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 5514852 (mod 8388608): B = 52044674920210 (mod 79164837199872), clock 43, endpoint 185675281274 + 282429536481 z. -/
def route1937 : Chain :=
  ⟨⟨52044674920210, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52044674920210 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 5515728 (mod 8388608): B = 52052941893394 (mod 79164837199872), clock 43, endpoint 557114323916 + 847288609443 z. -/
def route1938 : Chain :=
  ⟨⟨52052941893394, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52052941893394 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 5515963 (mod 8388608): B = 52055159631634 (mod 79164837199872), clock 43, endpoint 20634742964 + 31381059609 z. -/
def route1939 : Chain :=
  ⟨⟨52055159631634, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52055159631634 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 5516248 (mod 8388608): B = 52057849229074 (mod 79164837199872), clock 43, endpoint 185722282115 + 282429536481 z. -/
def route1940 : Chain :=
  ⟨⟨52057849229074, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52057849229074 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 5516279 (mod 8388608): B = 52058141781778 (mod 79164837199872), clock 43, endpoint 185723325830 + 282429536481 z. -/
def route1941 : Chain :=
  ⟨⟨52058141781778, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52058141781778 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 5516435 (mod 8388608): B = 52059613982482 (mod 79164837199872), clock 43, endpoint 557185734218 + 847288609443 z. -/
def route1942 : Chain :=
  ⟨⟨52059613982482, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52059613982482 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 5516896 (mod 8388608): B = 52063964524306 (mod 79164837199872), clock 43, endpoint 185744099126 + 282429536481 z. -/
def route1943 : Chain :=
  ⟨⟨52063964524306, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52063964524306 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 5516937 (mod 8388608): B = 52064351448850 (mod 79164837199872), clock 43, endpoint 20638386614 + 31381059609 z. -/
def route1944 : Chain :=
  ⟨⟨52064351448850, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52064351448850 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 5516983 (mod 8388608): B = 52064785559314 (mod 79164837199872), clock 43, endpoint 61915676087 + 94143178827 z. -/
def route1945 : Chain :=
  ⟨⟨52064785559314, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52064785559314 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 5516999 (mod 8388608): B = 52064936554258 (mod 79164837199872), clock 43, endpoint 185747566952 + 282429536481 z. -/
def route1946 : Chain :=
  ⟨⟨52064936554258, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52064936554258 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 5517055 (mod 8388608): B = 52065465036562 (mod 79164837199872), clock 43, endpoint 61916484125 + 94143178827 z. -/
def route1947 : Chain :=
  ⟨⟨52065465036562, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52065465036562 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 5517108 (mod 8388608): B = 52065965207314 (mod 79164837199872), clock 43, endpoint 557253710363 + 847288609443 z. -/
def route1948 : Chain :=
  ⟨⟨52065965207314, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52065965207314 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 5517313 (mod 8388608): B = 52067899830034 (mod 79164837199872), clock 43, endpoint 185758138775 + 282429536481 z. -/
def route1949 : Chain :=
  ⟨⟨52067899830034, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52067899830034 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 5517359 (mod 8388608): B = 52068333940498 (mod 79164837199872), clock 43, endpoint 2293329476 + 3486784401 z. -/
def route1950 : Chain :=
  ⟨⟨52068333940498, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52068333940498 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 5517505 (mod 8388608): B = 52069711769362 (mod 79164837199872), clock 43, endpoint 61921534358 + 94143178827 z. -/
def route1951 : Chain :=
  ⟨⟨52069711769362, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52069711769362 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 5517730 (mod 8388608): B = 52071835135762 (mod 79164837199872), clock 43, endpoint 185772178424 + 282429536481 z. -/
def route1952 : Chain :=
  ⟨⟨52071835135762, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52071835135762 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 5517758 (mod 8388608): B = 52072099376914 (mod 79164837199872), clock 43, endpoint 557319363401 + 847288609443 z. -/
def route1953 : Chain :=
  ⟨⟨52072099376914, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52072099376914 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 5517773 (mod 8388608): B = 52072240934674 (mod 79164837199872), clock 43, endpoint 6880504673 + 10460353203 z. -/
def route1954 : Chain :=
  ⟨⟨52072240934674, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52072240934674 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 5517843 (mod 8388608): B = 52072901537554 (mod 79164837199872), clock 43, endpoint 557327948798 + 847288609443 z. -/
def route1955 : Chain :=
  ⟨⟨52072901537554, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52072901537554 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 5518185 (mod 8388608): B = 52076129054482 (mod 79164837199872), clock 43, endpoint 1672087477214 + 2541865828329 z. -/
def route1956 : Chain :=
  ⟨⟨52076129054482, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52076129054482 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 5518426 (mod 8388608): B = 52078403415826 (mod 79164837199872), clock 43, endpoint 185795611508 + 282429536481 z. -/
def route1957 : Chain :=
  ⟨⟨52078403415826, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52078403415826 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 5518653 (mod 8388608): B = 52080545656594 (mod 79164837199872), clock 43, endpoint 557409762587 + 847288609443 z. -/
def route1958 : Chain :=
  ⟨⟨52080545656594, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52080545656594 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 5518724 (mod 8388608): B = 52081215696658 (mod 79164837199872), clock 43, endpoint 61935214880 + 94143178827 z. -/
def route1959 : Chain :=
  ⟨⟨52081215696658, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52081215696658 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 5518739 (mod 8388608): B = 52081357254418 (mod 79164837199872), clock 43, endpoint 1672255346960 + 2541865828329 z. -/
def route1960 : Chain :=
  ⟨⟨52081357254418, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52081357254418 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 5518948 (mod 8388608): B = 52083329625874 (mod 79164837199872), clock 43, endpoint 185813186321 + 282429536481 z. -/
def route1961 : Chain :=
  ⟨⟨52083329625874, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52083329625874 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 5518958 (mod 8388608): B = 52083423997714 (mod 79164837199872), clock 43, endpoint 557440569008 + 847288609443 z. -/
def route1962 : Chain :=
  ⟨⟨52083423997714, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52083423997714 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 5519064 (mod 8388608): B = 52084424339218 (mod 79164837199872), clock 43, endpoint 185817091835 + 282429536481 z. -/
def route1963 : Chain :=
  ⟨⟨52084424339218, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52084424339218 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 5519159 (mod 8388608): B = 52085320871698 (mod 79164837199872), clock 43, endpoint 185820290318 + 282429536481 z. -/
def route1964 : Chain :=
  ⟨⟨52085320871698, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52085320871698 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 5519336 (mod 8388608): B = 52086991253266 (mod 79164837199872), clock 43, endpoint 557478748775 + 847288609443 z. -/
def route1965 : Chain :=
  ⟨⟨52086991253266, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52086991253266 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 5519390 (mod 8388608): B = 52087500861202 (mod 79164837199872), clock 43, endpoint 557484203027 + 847288609443 z. -/
def route1966 : Chain :=
  ⟨⟨52087500861202, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52087500861202 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 5519684 (mod 8388608): B = 52090275393298 (mod 79164837199872), clock 43, endpoint 557513898401 + 847288609443 z. -/
def route1967 : Chain :=
  ⟨⟨52090275393298, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52090275393298 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 5519888 (mod 8388608): B = 52092200578834 (mod 79164837199872), clock 43, endpoint 185844834452 + 282429536481 z. -/
def route1968 : Chain :=
  ⟨⟨52092200578834, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52092200578834 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 5520098 (mod 8388608): B = 52094182387474 (mod 79164837199872), clock 43, endpoint 185851904780 + 282429536481 z. -/
def route1969 : Chain :=
  ⟨⟨52094182387474, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52094182387474 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 5520132 (mod 8388608): B = 52094503251730 (mod 79164837199872), clock 43, endpoint 185853049499 + 282429536481 z. -/
def route1970 : Chain :=
  ⟨⟨52094503251730, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52094503251730 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 5520141 (mod 8388608): B = 52094588186386 (mod 79164837199872), clock 43, endpoint 6883457501 + 10460353203 z. -/
def route1971 : Chain :=
  ⟨⟨52094588186386, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52094588186386 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 5520209 (mod 8388608): B = 52095229914898 (mod 79164837199872), clock 43, endpoint 20650626884 + 31381059609 z. -/
def route1972 : Chain :=
  ⟨⟨52095229914898, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52095229914898 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 5520333 (mod 8388608): B = 52096400125714 (mod 79164837199872), clock 43, endpoint 61953272273 + 94143178827 z. -/
def route1973 : Chain :=
  ⟨⟨52096400125714, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52096400125714 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 5520539 (mod 8388608): B = 52098344185618 (mod 79164837199872), clock 43, endpoint 557600257397 + 847288609443 z. -/
def route1974 : Chain :=
  ⟨⟨52098344185618, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52098344185618 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 5520882 (mod 8388608): B = 52101581139730 (mod 79164837199872), clock 43, endpoint 61959433556 + 94143178827 z. -/
def route1975 : Chain :=
  ⟨⟨52101581139730, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52101581139730 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 5521358 (mod 8388608): B = 52106073239314 (mod 79164837199872), clock 43, endpoint 20654925194 + 31381059609 z. -/
def route1976 : Chain :=
  ⟨⟨52106073239314, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52106073239314 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 5521806 (mod 8388608): B = 52110301097746 (mod 79164837199872), clock 43, endpoint 185909410106 + 282429536481 z. -/
def route1977 : Chain :=
  ⟨⟨52110301097746, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52110301097746 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 5521890 (mod 8388608): B = 52111093821202 (mod 79164837199872), clock 43, endpoint 557736714713 + 847288609443 z. -/
def route1978 : Chain :=
  ⟨⟨52111093821202, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52111093821202 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 5521988 (mod 8388608): B = 52112018665234 (mod 79164837199872), clock 43, endpoint 185915537723 + 282429536481 z. -/
def route1979 : Chain :=
  ⟨⟨52112018665234, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52112018665234 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 5522109 (mod 8388608): B = 52113160564498 (mod 79164837199872), clock 43, endpoint 61973203862 + 94143178827 z. -/
def route1980 : Chain :=
  ⟨⟨52113160564498, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52113160564498 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 5522432 (mod 8388608): B = 52116208774930 (mod 79164837199872), clock 43, endpoint 1673374377728 + 2541865828329 z. -/
def route1981 : Chain :=
  ⟨⟨52116208774930, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52116208774930 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 5522482 (mod 8388608): B = 52116680634130 (mod 79164837199872), clock 43, endpoint 557796509480 + 847288609443 z. -/
def route1982 : Chain :=
  ⟨⟨52116680634130, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52116680634130 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 5522936 (mod 8388608): B = 52120965115666 (mod 79164837199872), clock 43, endpoint 61982485067 + 94143178827 z. -/
def route1983 : Chain :=
  ⟨⟨52120965115666, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52120965115666 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 5523252 (mod 8388608): B = 52123947265810 (mod 79164837199872), clock 43, endpoint 1673622849224 + 2541865828329 z. -/
def route1984 : Chain :=
  ⟨⟨52123947265810, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52123947265810 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 5523694 (mod 8388608): B = 52128118501138 (mod 79164837199872), clock 43, endpoint 185972975714 + 282429536481 z. -/
def route1985 : Chain :=
  ⟨⟨52128118501138, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52128118501138 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 5524678 (mod 8388608): B = 52137404690194 (mod 79164837199872), clock 43, endpoint 62002035083 + 94143178827 z. -/
def route1986 : Chain :=
  ⟨⟨52137404690194, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52137404690194 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 5524707 (mod 8388608): B = 52137678368530 (mod 79164837199872), clock 43, endpoint 186007081625 + 282429536481 z. -/
def route1987 : Chain :=
  ⟨⟨52137678368530, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52137678368530 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 5524867 (mod 8388608): B = 52139188317970 (mod 79164837199872), clock 43, endpoint 558037405622 + 847288609443 z. -/
def route1988 : Chain :=
  ⟨⟨52139188317970, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52139188317970 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 5524993 (mod 8388608): B = 52140377403154 (mod 79164837199872), clock 43, endpoint 62005570247 + 94143178827 z. -/
def route1989 : Chain :=
  ⟨⟨52140377403154, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52140377403154 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 5525200 (mod 8388608): B = 52142330900242 (mod 79164837199872), clock 43, endpoint 62007893354 + 94143178827 z. -/
def route1990 : Chain :=
  ⟨⟨52142330900242, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52142330900242 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 5525922 (mod 8388608): B = 52149144547090 (mod 79164837199872), clock 43, endpoint 186047988518 + 282429536481 z. -/
def route1991 : Chain :=
  ⟨⟨52149144547090, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52149144547090 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 5526094 (mod 8388608): B = 52150767742738 (mod 79164837199872), clock 43, endpoint 20672642162 + 31381059609 z. -/
def route1992 : Chain :=
  ⟨⟨52150767742738, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52150767742738 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 5526311 (mod 8388608): B = 52152815611666 (mod 79164837199872), clock 43, endpoint 558183256373 + 847288609443 z. -/
def route1993 : Chain :=
  ⟨⟨52152815611666, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52152815611666 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 5526858 (mod 8388608): B = 52157977751314 (mod 79164837199872), clock 43, endpoint 20675500220 + 31381059609 z. -/
def route1994 : Chain :=
  ⟨⟨52157977751314, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52157977751314 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 5526903 (mod 8388608): B = 52158402424594 (mod 79164837199872), clock 43, endpoint 558243051140 + 847288609443 z. -/
def route1995 : Chain :=
  ⟨⟨52158402424594, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52158402424594 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 5527044 (mod 8388608): B = 52159733067538 (mod 79164837199872), clock 43, endpoint 62028588089 + 94143178827 z. -/
def route1996 : Chain :=
  ⟨⟨52159733067538, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52159733067538 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 5527081 (mod 8388608): B = 52160082243346 (mod 79164837199872), clock 43, endpoint 62029003331 + 94143178827 z. -/
def route1997 : Chain :=
  ⟨⟨52160082243346, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52160082243346 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 5527399 (mod 8388608): B = 52163083267858 (mod 79164837199872), clock 43, endpoint 62032572164 + 94143178827 z. -/
def route1998 : Chain :=
  ⟨⟨52163083267858, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52163083267858 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 5527860 (mod 8388608): B = 52167433809682 (mod 79164837199872), clock 43, endpoint 186113237537 + 282429536481 z. -/
def route1999 : Chain :=
  ⟨⟨52167433809682, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52167433809682 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 5528004 (mod 8388608): B = 52168792764178 (mod 79164837199872), clock 43, endpoint 558354257282 + 847288609443 z. -/
def route2000 : Chain :=
  ⟨⟨52168792764178, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52168792764178 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 5528080 (mod 8388608): B = 52169509990162 (mod 79164837199872), clock 43, endpoint 186120644546 + 282429536481 z. -/
def route2001 : Chain :=
  ⟨⟨52169509990162, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52169509990162 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 5528153 (mod 8388608): B = 52170198904594 (mod 79164837199872), clock 43, endpoint 20680344704 + 31381059609 z. -/
def route2002 : Chain :=
  ⟨⟨52170198904594, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52170198904594 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 5528190 (mod 8388608): B = 52170548080402 (mod 79164837199872), clock 43, endpoint 1675119132452 + 2541865828329 z. -/
def route2003 : Chain :=
  ⟨⟨52170548080402, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52170548080402 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 5528333 (mod 8388608): B = 52171897597714 (mod 79164837199872), clock 43, endpoint 6893672690 + 10460353203 z. -/
def route2004 : Chain :=
  ⟨⟨52171897597714, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52171897597714 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 5528417 (mod 8388608): B = 52172690321170 (mod 79164837199872), clock 43, endpoint 186131990738 + 282429536481 z. -/
def route2005 : Chain :=
  ⟨⟨52172690321170, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52172690321170 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 5528424 (mod 8388608): B = 52172756381458 (mod 79164837199872), clock 43, endpoint 20681358491 + 31381059609 z. -/
def route2006 : Chain :=
  ⟨⟨52172756381458, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52172756381458 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 5528452 (mod 8388608): B = 52173020622610 (mod 79164837199872), clock 43, endpoint 186133169126 + 282429536481 z. -/
def route2007 : Chain :=
  ⟨⟨52173020622610, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52173020622610 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 5528669 (mod 8388608): B = 52175068491538 (mod 79164837199872), clock 43, endpoint 20682275015 + 31381059609 z. -/
def route2008 : Chain :=
  ⟨⟨52175068491538, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52175068491538 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 5528750 (mod 8388608): B = 52175832903442 (mod 79164837199872), clock 43, endpoint 62047734086 + 94143178827 z. -/
def route2009 : Chain :=
  ⟨⟨52175832903442, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52175832903442 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 5528851 (mod 8388608): B = 52176786059026 (mod 79164837199872), clock 43, endpoint 5025958274162 + 7625597484987 z. -/
def route2010 : Chain :=
  ⟨⟨52176786059026, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52176786059026 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 5529185 (mod 8388608): B = 52179938078482 (mod 79164837199872), clock 43, endpoint 186157847936 + 282429536481 z. -/
def route2011 : Chain :=
  ⟨⟨52179938078482, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52179938078482 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 5529331 (mod 8388608): B = 52181315907346 (mod 79164837199872), clock 43, endpoint 20684751500 + 31381059609 z. -/
def route2012 : Chain :=
  ⟨⟨52181315907346, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52181315907346 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 5529559 (mod 8388608): B = 52183467585298 (mod 79164837199872), clock 43, endpoint 558511319549 + 847288609443 z. -/
def route2013 : Chain :=
  ⟨⟨52183467585298, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52183467585298 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 5530158 (mod 8388608): B = 52189120458514 (mod 79164837199872), clock 43, endpoint 186190607117 + 282429536481 z. -/
def route2014 : Chain :=
  ⟨⟨52189120458514, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52189120458514 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 5530768 (mod 8388608): B = 52194877140754 (mod 79164837199872), clock 43, endpoint 62070381578 + 94143178827 z. -/
def route2015 : Chain :=
  ⟨⟨52194877140754, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52194877140754 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 5530990 (mod 8388608): B = 52196972195602 (mod 79164837199872), clock 43, endpoint 558655857236 + 847288609443 z. -/
def route2016 : Chain :=
  ⟨⟨52196972195602, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52196972195602 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 5531981 (mod 8388608): B = 52206324444946 (mod 79164837199872), clock 43, endpoint 6898221641 + 10460353203 z. -/
def route2017 : Chain :=
  ⟨⟨52206324444946, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52206324444946 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 5532091 (mod 8388608): B = 52207362535186 (mod 79164837199872), clock 43, endpoint 62085229265 + 94143178827 z. -/
def route2018 : Chain :=
  ⟨⟨52207362535186, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52207362535186 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 5532154 (mod 8388608): B = 52207957077778 (mod 79164837199872), clock 43, endpoint 20695312100 + 31381059609 z. -/
def route2019 : Chain :=
  ⟨⟨52207957077778, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52207957077778 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 5532470 (mod 8388608): B = 52210939227922 (mod 79164837199872), clock 43, endpoint 186268448051 + 282429536481 z. -/
def route2020 : Chain :=
  ⟨⟨52210939227922, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52210939227922 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 5532483 (mod 8388608): B = 52211061911314 (mod 79164837199872), clock 43, endpoint 558806657213 + 847288609443 z. -/
def route2021 : Chain :=
  ⟨⟨52211061911314, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52211061911314 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 5532962 (mod 8388608): B = 52215582322450 (mod 79164837199872), clock 43, endpoint 62095004273 + 94143178827 z. -/
def route2022 : Chain :=
  ⟨⟨52215582322450, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52215582322450 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 5533090 (mod 8388608): B = 52216790282002 (mod 79164837199872), clock 43, endpoint 20698813595 + 31381059609 z. -/
def route2023 : Chain :=
  ⟨⟨52216790282002, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52216790282002 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 5533697 (mod 8388608): B = 52222518652690 (mod 79164837199872), clock 43, endpoint 186309758963 + 282429536481 z. -/
def route2024 : Chain :=
  ⟨⟨52222518652690, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52222518652690 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 5533883 (mod 8388608): B = 52224273968914 (mod 79164837199872), clock 43, endpoint 186316021253 + 282429536481 z. -/
def route2025 : Chain :=
  ⟨⟨52224273968914, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52224273968914 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 5533952 (mod 8388608): B = 52224925134610 (mod 79164837199872), clock 43, endpoint 186318344360 + 282429536481 z. -/
def route2026 : Chain :=
  ⟨⟨52224925134610, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52224925134610 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 5533953 (mod 8388608): B = 52224934571794 (mod 79164837199872), clock 43, endpoint 186318378029 + 282429536481 z. -/
def route2027 : Chain :=
  ⟨⟨52224934571794, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52224934571794 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 5534634 (mod 8388608): B = 52231361294098 (mod 79164837199872), clock 43, endpoint 62113768697 + 94143178827 z. -/
def route2028 : Chain :=
  ⟨⟨52231361294098, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52231361294098 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 5534866 (mod 8388608): B = 52233550720786 (mod 79164837199872), clock 43, endpoint 20705457458 + 31381059609 z. -/
def route2029 : Chain :=
  ⟨⟨52233550720786, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52233550720786 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 5534970 (mod 8388608): B = 52234532187922 (mod 79164837199872), clock 43, endpoint 6901948838 + 10460353203 z. -/
def route2030 : Chain :=
  ⟨⟨52234532187922, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52234532187922 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 5535562 (mod 8388608): B = 52240119000850 (mod 79164837199872), clock 43, endpoint 6902687045 + 10460353203 z. -/
def route2031 : Chain :=
  ⟨⟨52240119000850, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52240119000850 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 5535678 (mod 8388608): B = 52241213714194 (mod 79164837199872), clock 43, endpoint 62125485239 + 94143178827 z. -/
def route2032 : Chain :=
  ⟨⟨52241213714194, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52241213714194 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 5536098 (mod 8388608): B = 52245177331474 (mod 79164837199872), clock 43, endpoint 62130198791 + 94143178827 z. -/
def route2033 : Chain :=
  ⟨⟨52245177331474, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52245177331474 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 5536196 (mod 8388608): B = 52246102175506 (mod 79164837199872), clock 43, endpoint 5032635188078 + 7625597484987 z. -/
def route2034 : Chain :=
  ⟨⟨52246102175506, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52246102175506 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 5536316 (mod 8388608): B = 52247234637586 (mod 79164837199872), clock 43, endpoint 559193808125 + 847288609443 z. -/
def route2035 : Chain :=
  ⟨⟨52247234637586, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52247234637586 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 5536651 (mod 8388608): B = 52250396094226 (mod 79164837199872), clock 43, endpoint 20712134990 + 31381059609 z. -/
def route2036 : Chain :=
  ⟨⟨52250396094226, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52250396094226 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 5536847 (mod 8388608): B = 52252245782290 (mod 79164837199872), clock 43, endpoint 559247441609 + 847288609443 z. -/
def route2037 : Chain :=
  ⟨⟨52252245782290, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52252245782290 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 5537167 (mod 8388608): B = 52255265681170 (mod 79164837199872), clock 43, endpoint 20714065301 + 31381059609 z. -/
def route2038 : Chain :=
  ⟨⟨52255265681170, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52255265681170 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 5538027 (mod 8388608): B = 52263381659410 (mod 79164837199872), clock 43, endpoint 186455542376 + 282429536481 z. -/
def route2039 : Chain :=
  ⟨⟨52263381659410, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52263381659410 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 5538036 (mod 8388608): B = 52263466594066 (mod 79164837199872), clock 43, endpoint 186455845388 + 282429536481 z. -/
def route2040 : Chain :=
  ⟨⟨52263466594066, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52263466594066 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 5538114 (mod 8388608): B = 52264202694418 (mod 79164837199872), clock 43, endpoint 62152823837 + 94143178827 z. -/
def route2041 : Chain :=
  ⟨⟨52264202694418, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52264202694418 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 5538183 (mod 8388608): B = 52264853860114 (mod 79164837199872), clock 43, endpoint 62153598206 + 94143178827 z. -/
def route2042 : Chain :=
  ⟨⟨52264853860114, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52264853860114 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 5538207 (mod 8388608): B = 52265080352530 (mod 79164837199872), clock 43, endpoint 6905985284 + 10460353203 z. -/
def route2043 : Chain :=
  ⟨⟨52265080352530, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52265080352530 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 5538351 (mod 8388608): B = 52266439307026 (mod 79164837199872), clock 43, endpoint 20718494543 + 31381059609 z. -/
def route2044 : Chain :=
  ⟨⟨52266439307026, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52266439307026 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 5538390 (mod 8388608): B = 52266807357202 (mod 79164837199872), clock 43, endpoint 559403291819 + 847288609443 z. -/
def route2045 : Chain :=
  ⟨⟨52266807357202, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52266807357202 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 5538706 (mod 8388608): B = 52269789507346 (mod 79164837199872), clock 43, endpoint 62159467700 + 94143178827 z. -/
def route2046 : Chain :=
  ⟨⟨52269789507346, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52269789507346 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 5539017 (mod 8388608): B = 52272724471570 (mod 79164837199872), clock 43, endpoint 559466621750 + 847288609443 z. -/
def route2047 : Chain :=
  ⟨⟨52272724471570, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52272724471570 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 5539158 (mod 8388608): B = 52274055114514 (mod 79164837199872), clock 43, endpoint 62164540379 + 94143178827 z. -/
def route2048 : Chain :=
  ⟨⟨52274055114514, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52274055114514 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 5539262 (mod 8388608): B = 52275036581650 (mod 79164837199872), clock 43, endpoint 62165707544 + 94143178827 z. -/
def route2049 : Chain :=
  ⟨⟨52275036581650, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52275036581650 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 5539504 (mod 8388608): B = 52277320380178 (mod 79164837199872), clock 43, endpoint 559515811025 + 847288609443 z. -/
def route2050 : Chain :=
  ⟨⟨52277320380178, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52277320380178 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 5539634 (mod 8388608): B = 52278547214098 (mod 79164837199872), clock 43, endpoint 20723294135 + 31381059609 z. -/
def route2051 : Chain :=
  ⟨⟨52278547214098, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52278547214098 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 5539647 (mod 8388608): B = 52278669897490 (mod 79164837199872), clock 43, endpoint 62170028300 + 94143178827 z. -/
def route2052 : Chain :=
  ⟨⟨52278669897490, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52278669897490 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 5539854 (mod 8388608): B = 52280623394578 (mod 79164837199872), clock 43, endpoint 62172351407 + 94143178827 z. -/
def route2053 : Chain :=
  ⟨⟨52280623394578, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52280623394578 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 5540029 (mod 8388608): B = 52282274901778 (mod 79164837199872), clock 43, endpoint 62174315387 + 94143178827 z. -/
def route2054 : Chain :=
  ⟨⟨52282274901778, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52282274901778 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 5540050 (mod 8388608): B = 52282473082642 (mod 79164837199872), clock 43, endpoint 559570959575 + 847288609443 z. -/
def route2055 : Chain :=
  ⟨⟨52282473082642, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52282473082642 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 5540420 (mod 8388608): B = 52285964840722 (mod 79164837199872), clock 43, endpoint 559608331304 + 847288609443 z. -/
def route2056 : Chain :=
  ⟨⟨52285964840722, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52285964840722 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 5540566 (mod 8388608): B = 52287342669586 (mod 79164837199872), clock 43, endpoint 186541025996 + 282429536481 z. -/
def route2057 : Chain :=
  ⟨⟨52287342669586, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52287342669586 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 5540612 (mod 8388608): B = 52287776780050 (mod 79164837199872), clock 43, endpoint 186542574734 + 282429536481 z. -/
def route2058 : Chain :=
  ⟨⟨52287776780050, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52287776780050 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 5541455 (mod 8388608): B = 52295732326162 (mod 79164837199872), clock 43, endpoint 559712871146 + 847288609443 z. -/
def route2059 : Chain :=
  ⟨⟨52295732326162, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52295732326162 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 5541552 (mod 8388608): B = 52296647733010 (mod 79164837199872), clock 43, endpoint 186574222865 + 282429536481 z. -/
def route2060 : Chain :=
  ⟨⟨52296647733010, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52296647733010 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 5541611 (mod 8388608): B = 52297204526866 (mod 79164837199872), clock 43, endpoint 186576209291 + 282429536481 z. -/
def route2061 : Chain :=
  ⟨⟨52297204526866, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52297204526866 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 5541789 (mod 8388608): B = 52298884345618 (mod 79164837199872), clock 43, endpoint 186582202238 + 282429536481 z. -/
def route2062 : Chain :=
  ⟨⟨52298884345618, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52298884345618 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 5541888 (mod 8388608): B = 52299818626834 (mod 79164837199872), clock 43, endpoint 1679269818494 + 2541865828329 z. -/
def route2063 : Chain :=
  ⟨⟨52299818626834, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52299818626834 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 5542254 (mod 8388608): B = 52303272636178 (mod 79164837199872), clock 43, endpoint 559793573876 + 847288609443 z. -/
def route2064 : Chain :=
  ⟨⟨52303272636178, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52303272636178 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 5542292 (mod 8388608): B = 52303631249170 (mod 79164837199872), clock 43, endpoint 62199712451 + 94143178827 z. -/
def route2065 : Chain :=
  ⟨⟨52303631249170, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52303631249170 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 5542562 (mod 8388608): B = 52306179288850 (mod 79164837199872), clock 43, endpoint 186608227772 + 282429536481 z. -/
def route2066 : Chain :=
  ⟨⟨52306179288850, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52306179288850 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 5542570 (mod 8388608): B = 52306254786322 (mod 79164837199872), clock 43, endpoint 62202832373 + 94143178827 z. -/
def route2067 : Chain :=
  ⟨⟨52306254786322, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52306254786322 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 5542887 (mod 8388608): B = 52309246373650 (mod 79164837199872), clock 43, endpoint 62206389983 + 94143178827 z. -/
def route2068 : Chain :=
  ⟨⟨52309246373650, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52309246373650 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 5542983 (mod 8388608): B = 52310152343314 (mod 79164837199872), clock 43, endpoint 186622402094 + 282429536481 z. -/
def route2069 : Chain :=
  ⟨⟨52310152343314, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52310152343314 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 5543307 (mod 8388608): B = 52313209990930 (mod 79164837199872), clock 43, endpoint 62211103535 + 94143178827 z. -/
def route2070 : Chain :=
  ⟨⟨52313209990930, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52313209990930 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 5543649 (mod 8388608): B = 52316437507858 (mod 79164837199872), clock 43, endpoint 62214941711 + 94143178827 z. -/
def route2071 : Chain :=
  ⟨⟨52316437507858, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52316437507858 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 5543746 (mod 8388608): B = 52317352914706 (mod 79164837199872), clock 43, endpoint 20738676773 + 31381059609 z. -/
def route2072 : Chain :=
  ⟨⟨52317352914706, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52317352914706 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 5543858 (mod 8388608): B = 52318409879314 (mod 79164837199872), clock 43, endpoint 62217287264 + 94143178827 z. -/
def route2073 : Chain :=
  ⟨⟨52318409879314, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52318409879314 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 5543954 (mod 8388608): B = 52319315848978 (mod 79164837199872), clock 43, endpoint 186655093940 + 282429536481 z. -/
def route2074 : Chain :=
  ⟨⟨52319315848978, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52319315848978 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 5544136 (mod 8388608): B = 52321033416466 (mod 79164837199872), clock 43, endpoint 62220407186 + 94143178827 z. -/
def route2075 : Chain :=
  ⟨⟨52321033416466, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52321033416466 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 5544233 (mod 8388608): B = 52321948823314 (mod 79164837199872), clock 43, endpoint 20740498598 + 31381059609 z. -/
def route2076 : Chain :=
  ⟨⟨52321948823314, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52321948823314 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 5544302 (mod 8388608): B = 52322599989010 (mod 79164837199872), clock 43, endpoint 186666810482 + 282429536481 z. -/
def route2077 : Chain :=
  ⟨⟨52322599989010, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52322599989010 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 5544303 (mod 8388608): B = 52322609426194 (mod 79164837199872), clock 43, endpoint 2304528941 + 3486784401 z. -/
def route2078 : Chain :=
  ⟨⟨52322609426194, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52322609426194 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 5544572 (mod 8388608): B = 52325148028690 (mod 79164837199872), clock 43, endpoint 1680083108120 + 2541865828329 z. -/
def route2079 : Chain :=
  ⟨⟨52325148028690, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52325148028690 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 5544636 (mod 8388608): B = 52325752008466 (mod 79164837199872), clock 43, endpoint 560034167006 + 847288609443 z. -/
def route2080 : Chain :=
  ⟨⟨52325752008466, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52325752008466 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 5544673 (mod 8388608): B = 52326101184274 (mod 79164837199872), clock 43, endpoint 15121023412853 + 22876792454961 z. -/
def route2081 : Chain :=
  ⟨⟨52326101184274, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52326101184274 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 5544765 (mod 8388608): B = 52326969405202 (mod 79164837199872), clock 43, endpoint 62227466291 + 94143178827 z. -/
def route2082 : Chain :=
  ⟨⟨52326969405202, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52326969405202 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 5544930 (mod 8388608): B = 52328526540562 (mod 79164837199872), clock 43, endpoint 20743106015 + 31381059609 z. -/
def route2083 : Chain :=
  ⟨⟨52328526540562, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52328526540562 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 5545311 (mod 8388608): B = 52332122107666 (mod 79164837199872), clock 43, endpoint 6914843768 + 10460353203 z. -/
def route2084 : Chain :=
  ⟨⟨52332122107666, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52332122107666 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 5545417 (mod 8388608): B = 52333122449170 (mod 79164837199872), clock 43, endpoint 20744927840 + 31381059609 z. -/
def route2085 : Chain :=
  ⟨⟨52333122449170, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52333122449170 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 5545456 (mod 8388608): B = 52333490499346 (mod 79164837199872), clock 43, endpoint 5041052917544 + 7625597484987 z. -/
def route2086 : Chain :=
  ⟨⟨52333490499346, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52333490499346 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 5545618 (mod 8388608): B = 52335019323154 (mod 79164837199872), clock 43, endpoint 186711117869 + 282429536481 z. -/
def route2087 : Chain :=
  ⟨⟨52335019323154, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52335019323154 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 5545726 (mod 8388608): B = 52336038539026 (mod 79164837199872), clock 43, endpoint 20746083782 + 31381059609 z. -/
def route2088 : Chain :=
  ⟨⟨52336038539026, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52336038539026 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 5545831 (mod 8388608): B = 52337029443346 (mod 79164837199872), clock 43, endpoint 20746476578 + 31381059609 z. -/
def route2089 : Chain :=
  ⟨⟨52337029443346, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52337029443346 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 5546113 (mod 8388608): B = 52339690729234 (mod 79164837199872), clock 43, endpoint 6915843839 + 10460353203 z. -/
def route2090 : Chain :=
  ⟨⟨52339690729234, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52339690729234 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 5546147 (mod 8388608): B = 52340011593490 (mod 79164837199872), clock 43, endpoint 186728928356 + 282429536481 z. -/
def route2091 : Chain :=
  ⟨⟨52340011593490, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52340011593490 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 5546171 (mod 8388608): B = 52340238085906 (mod 79164837199872), clock 43, endpoint 186729736394 + 282429536481 z. -/
def route2092 : Chain :=
  ⟨⟨52340238085906, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52340238085906 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 5546182 (mod 8388608): B = 52340341894930 (mod 79164837199872), clock 43, endpoint 186730106744 + 282429536481 z. -/
def route2093 : Chain :=
  ⟨⟨52340341894930, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52340341894930 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 5546225 (mod 8388608): B = 52340747693842 (mod 79164837199872), clock 43, endpoint 62243851493 + 94143178827 z. -/
def route2094 : Chain :=
  ⟨⟨52340747693842, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52340747693842 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 5546226 (mod 8388608): B = 52340757131026 (mod 79164837199872), clock 43, endpoint 560194764437 + 847288609443 z. -/
def route2095 : Chain :=
  ⟨⟨52340757131026, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52340757131026 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 5546423 (mod 8388608): B = 52342616256274 (mod 79164837199872), clock 43, endpoint 20748691199 + 31381059609 z. -/
def route2096 : Chain :=
  ⟨⟨52342616256274, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52342616256274 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 5546512 (mod 8388608): B = 52343456165650 (mod 79164837199872), clock 43, endpoint 560223651773 + 847288609443 z. -/
def route2097 : Chain :=
  ⟨⟨52343456165650, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52343456165650 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 5546739 (mod 8388608): B = 52345598406418 (mod 79164837199872), clock 43, endpoint 186748859945 + 282429536481 z. -/
def route2098 : Chain :=
  ⟨⟨52345598406418, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52345598406418 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 5547267 (mod 8388608): B = 52350581239570 (mod 79164837199872), clock 43, endpoint 560299910303 + 847288609443 z. -/
def route2099 : Chain :=
  ⟨⟨52350581239570, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52350581239570 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 5547298 (mod 8388608): B = 52350873792274 (mod 79164837199872), clock 43, endpoint 20751964499 + 31381059609 z. -/
def route2100 : Chain :=
  ⟨⟨52350873792274, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52350873792274 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 5547824 (mod 8388608): B = 52355837751058 (mod 79164837199872), clock 43, endpoint 560356169906 + 847288609443 z. -/
def route2101 : Chain :=
  ⟨⟨52355837751058, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52355837751058 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 5547853 (mod 8388608): B = 52356111429394 (mod 79164837199872), clock 43, endpoint 20754040706 + 31381059609 z. -/
def route2102 : Chain :=
  ⟨⟨52356111429394, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52356111429394 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 5547930 (mod 8388608): B = 52356838092562 (mod 79164837199872), clock 43, endpoint 62262986267 + 94143178827 z. -/
def route2103 : Chain :=
  ⟨⟨52356838092562, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52356838092562 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 5548002 (mod 8388608): B = 52357517569810 (mod 79164837199872), clock 43, endpoint 62263794305 + 94143178827 z. -/
def route2104 : Chain :=
  ⟨⟨52357517569810, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52357517569810 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 5548129 (mod 8388608): B = 52358716092178 (mod 79164837199872), clock 43, endpoint 20755073198 + 31381059609 z. -/
def route2105 : Chain :=
  ⟨⟨52358716092178, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52358716092178 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 5548167 (mod 8388608): B = 52359074705170 (mod 79164837199872), clock 43, endpoint 20755215353 + 31381059609 z. -/
def route2106 : Chain :=
  ⟨⟨52359074705170, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52359074705170 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 5548263 (mod 8388608): B = 52359980674834 (mod 79164837199872), clock 43, endpoint 186800170322 + 282429536481 z. -/
def route2107 : Chain :=
  ⟨⟨52359980674834, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52359980674834 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 5548270 (mod 8388608): B = 52360046735122 (mod 79164837199872), clock 43, endpoint 1681203653966 + 2541865828329 z. -/
def route2108 : Chain :=
  ⟨⟨52360046735122, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52360046735122 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 5548377 (mod 8388608): B = 52361056513810 (mod 79164837199872), clock 43, endpoint 20756000945 + 31381059609 z. -/
def route2109 : Chain :=
  ⟨⟨52361056513810, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52361056513810 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 5548825 (mod 8388608): B = 52365284372242 (mod 79164837199872), clock 43, endpoint 6919225625 + 10460353203 z. -/
def route2110 : Chain :=
  ⟨⟨52365284372242, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52365284372242 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 5548874 (mod 8388608): B = 52365746794258 (mod 79164837199872), clock 43, endpoint 62273580536 + 94143178827 z. -/
def route2111 : Chain :=
  ⟨⟨52365746794258, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52365746794258 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 5548963 (mod 8388608): B = 52366586703634 (mod 79164837199872), clock 43, endpoint 20758193120 + 31381059609 z. -/
def route2112 : Chain :=
  ⟨⟨52366586703634, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52366586703634 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 5549026 (mod 8388608): B = 52367181246226 (mod 79164837199872), clock 43, endpoint 186825859175 + 282429536481 z. -/
def route2113 : Chain :=
  ⟨⟨52367181246226, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52367181246226 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 5549479 (mod 8388608): B = 52371456290578 (mod 79164837199872), clock 43, endpoint 186841110881 + 282429536481 z. -/
def route2114 : Chain :=
  ⟨⟨52371456290578, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52371456290578 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 5549737 (mod 8388608): B = 52373891084050 (mod 79164837199872), clock 43, endpoint 186849797282 + 282429536481 z. -/
def route2115 : Chain :=
  ⟨⟨52373891084050, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52373891084050 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 5549790 (mod 8388608): B = 52374391254802 (mod 79164837199872), clock 43, endpoint 1681664235275 + 2541865828329 z. -/
def route2116 : Chain :=
  ⟨⟨52374391254802, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52374391254802 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 5550135 (mod 8388608): B = 52377647083282 (mod 79164837199872), clock 43, endpoint 62287732412 + 94143178827 z. -/
def route2117 : Chain :=
  ⟨⟨52377647083282, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52377647083282 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 5550568 (mod 8388608): B = 52381733383954 (mod 79164837199872), clock 43, endpoint 186877775576 + 282429536481 z. -/
def route2118 : Chain :=
  ⟨⟨52381733383954, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52381733383954 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 5550592 (mod 8388608): B = 52381959876370 (mod 79164837199872), clock 43, endpoint 186878583614 + 282429536481 z. -/
def route2119 : Chain :=
  ⟨⟨52381959876370, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52381959876370 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 5550639 (mod 8388608): B = 52382403424018 (mod 79164837199872), clock 43, endpoint 6921487631 + 10460353203 z. -/
def route2120 : Chain :=
  ⟨⟨52382403424018, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52382403424018 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 5550847 (mod 8388608): B = 52384366358290 (mod 79164837199872), clock 43, endpoint 186887169011 + 282429536481 z. -/
def route2121 : Chain :=
  ⟨⟨52384366358290, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52384366358290 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 5550890 (mod 8388608): B = 52384772157202 (mod 79164837199872), clock 43, endpoint 62296205582 + 94143178827 z. -/
def route2122 : Chain :=
  ⟨⟨52384772157202, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52384772157202 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 5551342 (mod 8388608): B = 52389037764370 (mod 79164837199872), clock 43, endpoint 62301278261 + 94143178827 z. -/
def route2123 : Chain :=
  ⟨⟨52389037764370, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52389037764370 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 5551719 (mod 8388608): B = 52392595582738 (mod 79164837199872), clock 43, endpoint 20768503079 + 31381059609 z. -/
def route2124 : Chain :=
  ⟨⟨52392595582738, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52392595582738 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 5551891 (mod 8388608): B = 52394218778386 (mod 79164837199872), clock 43, endpoint 186922318637 + 282429536481 z. -/
def route2125 : Chain :=
  ⟨⟨52394218778386, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52394218778386 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 5551966 (mod 8388608): B = 52394926567186 (mod 79164837199872), clock 43, endpoint 560774531261 + 847288609443 z. -/
def route2126 : Chain :=
  ⟨⟨52394926567186, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52394926567186 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 5552228 (mod 8388608): B = 52397399109394 (mod 79164837199872), clock 43, endpoint 186933664829 + 282429536481 z. -/
def route2127 : Chain :=
  ⟨⟨52397399109394, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52397399109394 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 5552436 (mod 8388608): B = 52399362043666 (mod 79164837199872), clock 43, endpoint 1682466010373 + 2541865828329 z. -/
def route2128 : Chain :=
  ⟨⟨52399362043666, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52399362043666 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 5552587 (mod 8388608): B = 52400787058450 (mod 79164837199872), clock 43, endpoint 6923916731 + 10460353203 z. -/
def route2129 : Chain :=
  ⟨⟨52400787058450, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52400787058450 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 5553887 (mod 8388608): B = 52413055397650 (mod 79164837199872), clock 43, endpoint 62329840139 + 94143178827 z. -/
def route2130 : Chain :=
  ⟨⟨52413055397650, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52413055397650 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 5553899 (mod 8388608): B = 52413168643858 (mod 79164837199872), clock 43, endpoint 186989924432 + 282429536481 z. -/
def route2131 : Chain :=
  ⟨⟨52413168643858, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52413168643858 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 5554441 (mod 8388608): B = 52418283597586 (mod 79164837199872), clock 43, endpoint 561024517835 + 847288609443 z. -/
def route2132 : Chain :=
  ⟨⟨52418283597586, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52418283597586 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 5554788 (mod 8388608): B = 52421558300434 (mod 79164837199872), clock 43, endpoint 62339951828 + 94143178827 z. -/
def route2133 : Chain :=
  ⟨⟨52421558300434, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52421558300434 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 5554980 (mod 8388608): B = 52423370239762 (mod 79164837199872), clock 43, endpoint 561078959345 + 847288609443 z. -/
def route2134 : Chain :=
  ⟨⟨52423370239762, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52423370239762 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 5555024 (mod 8388608): B = 52423785475858 (mod 79164837199872), clock 43, endpoint 187027801184 + 282429536481 z. -/
def route2135 : Chain :=
  ⟨⟨52423785475858, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52423785475858 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 5555345 (mod 8388608): B = 52426814811922 (mod 79164837199872), clock 43, endpoint 62346202895 + 94143178827 z. -/
def route2136 : Chain :=
  ⟨⟨52426814811922, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52426814811922 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 5555442 (mod 8388608): B = 52427730218770 (mod 79164837199872), clock 43, endpoint 187041874502 + 282429536481 z. -/
def route2137 : Chain :=
  ⟨⟨52427730218770, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52427730218770 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 5555763 (mod 8388608): B = 52430759554834 (mod 79164837199872), clock 43, endpoint 62350894001 + 94143178827 z. -/
def route2138 : Chain :=
  ⟨⟨52430759554834, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52430759554834 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 5555883 (mod 8388608): B = 52431892016914 (mod 79164837199872), clock 43, endpoint 1683510499703 + 2541865828329 z. -/
def route2139 : Chain :=
  ⟨⟨52431892016914, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52431892016914 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 5556355 (mod 8388608): B = 52436346367762 (mod 79164837199872), clock 43, endpoint 62357537864 + 94143178827 z. -/
def route2140 : Chain :=
  ⟨⟨52436346367762, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52436346367762 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 5556704 (mod 8388608): B = 52439639944978 (mod 79164837199872), clock 43, endpoint 62361454601 + 94143178827 z. -/
def route2141 : Chain :=
  ⟨⟨52439639944978, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52439639944978 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 5556986 (mod 8388608): B = 52442301230866 (mod 79164837199872), clock 43, endpoint 187093858241 + 282429536481 z. -/
def route2142 : Chain :=
  ⟨⟨52442301230866, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52442301230866 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 5557295 (mod 8388608): B = 52445217320722 (mod 79164837199872), clock 43, endpoint 20789362415 + 31381059609 z. -/
def route2143 : Chain :=
  ⟨⟨52445217320722, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52445217320722 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 5557948 (mod 8388608): B = 52451379801874 (mod 79164837199872), clock 43, endpoint 187126247072 + 282429536481 z. -/
def route2144 : Chain :=
  ⟨⟨52451379801874, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52451379801874 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 5558227 (mod 8388608): B = 52454012776210 (mod 79164837199872), clock 43, endpoint 187135640507 + 282429536481 z. -/
def route2145 : Chain :=
  ⟨⟨52454012776210, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52454012776210 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 5558397 (mod 8388608): B = 52455617097490 (mod 79164837199872), clock 43, endpoint 20793484901 + 31381059609 z. -/
def route2146 : Chain :=
  ⟨⟨52455617097490, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52455617097490 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 5558912 (mod 8388608): B = 52460477247250 (mod 79164837199872), clock 43, endpoint 187158703241 + 282429536481 z. -/
def route2147 : Chain :=
  ⟨⟨52460477247250, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52460477247250 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 5558967 (mod 8388608): B = 52460996292370 (mod 79164837199872), clock 43, endpoint 62386851665 + 94143178827 z. -/
def route2148 : Chain :=
  ⟨⟨52460996292370, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52460996292370 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 5559329 (mod 8388608): B = 52464412552978 (mod 79164837199872), clock 43, endpoint 187172742890 + 282429536481 z. -/
def route2149 : Chain :=
  ⟨⟨52464412552978, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52464412552978 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 5559451 (mod 8388608): B = 52465563889426 (mod 79164837199872), clock 43, endpoint 561530551241 + 847288609443 z. -/
def route2150 : Chain :=
  ⟨⟨52465563889426, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52465563889426 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 5559594 (mod 8388608): B = 52466913406738 (mod 79164837199872), clock 43, endpoint 62393888324 + 94143178827 z. -/
def route2151 : Chain :=
  ⟨⟨52466913406738, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52466913406738 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 5559766 (mod 8388608): B = 52468536602386 (mod 79164837199872), clock 43, endpoint 62395818635 + 94143178827 z. -/
def route2152 : Chain :=
  ⟨⟨52468536602386, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52468536602386 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 5560019 (mod 8388608): B = 52470924209938 (mod 79164837199872), clock 43, endpoint 561587921894 + 847288609443 z. -/
def route2153 : Chain :=
  ⟨⟨52470924209938, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52470924209938 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 5560207 (mod 8388608): B = 52472698400530 (mod 79164837199872), clock 43, endpoint 6933418652 + 10460353203 z. -/
def route2154 : Chain :=
  ⟨⟨52472698400530, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52472698400530 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 5560289 (mod 8388608): B = 52473472249618 (mod 79164837199872), clock 43, endpoint 62401688129 + 94143178827 z. -/
def route2155 : Chain :=
  ⟨⟨52473472249618, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52473472249618 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 5560339 (mod 8388608): B = 52473944108818 (mod 79164837199872), clock 43, endpoint 187206747797 + 282429536481 z. -/
def route2156 : Chain :=
  ⟨⟨52473944108818, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52473944108818 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 5560372 (mod 8388608): B = 52474255535890 (mod 79164837199872), clock 43, endpoint 561623576543 + 847288609443 z. -/
def route2157 : Chain :=
  ⟨⟨52474255535890, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52474255535890 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 5560513 (mod 8388608): B = 52475586178834 (mod 79164837199872), clock 43, endpoint 187212606068 + 282429536481 z. -/
def route2158 : Chain :=
  ⟨⟨52475586178834, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52475586178834 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 5561303 (mod 8388608): B = 52483041554194 (mod 79164837199872), clock 43, endpoint 561717611894 + 847288609443 z. -/
def route2159 : Chain :=
  ⟨⟨52483041554194, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52483041554194 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 5561855 (mod 8388608): B = 52488250879762 (mod 79164837199872), clock 43, endpoint 62419262942 + 94143178827 z. -/
def route2160 : Chain :=
  ⟨⟨52488250879762, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52488250879762 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 5562137 (mod 8388608): B = 52490912165650 (mod 79164837199872), clock 43, endpoint 62422427756 + 94143178827 z. -/
def route2161 : Chain :=
  ⟨⟨52490912165650, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52490912165650 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 5562347 (mod 8388608): B = 52492893974290 (mod 79164837199872), clock 43, endpoint 62424784532 + 94143178827 z. -/
def route2162 : Chain :=
  ⟨⟨52492893974290, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52492893974290 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 5562767 (mod 8388608): B = 52496857591570 (mod 79164837199872), clock 43, endpoint 62429498084 + 94143178827 z. -/
def route2163 : Chain :=
  ⟨⟨52496857591570, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52496857591570 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 5562987 (mod 8388608): B = 52498933772050 (mod 79164837199872), clock 43, endpoint 187295901257 + 282429536481 z. -/
def route2164 : Chain :=
  ⟨⟨52498933772050, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52498933772050 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 5563977 (mod 8388608): B = 52508276584210 (mod 79164837199872), clock 43, endpoint 561987698393 + 847288609443 z. -/
def route2165 : Chain :=
  ⟨⟨52508276584210, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52508276584210 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 5564107 (mod 8388608): B = 52509503418130 (mod 79164837199872), clock 43, endpoint 20814845519 + 31381059609 z. -/
def route2166 : Chain :=
  ⟨⟨52509503418130, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52509503418130 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 5564399 (mod 8388608): B = 52512259075858 (mod 79164837199872), clock 43, endpoint 20815937867 + 31381059609 z. -/
def route2167 : Chain :=
  ⟨⟨52512259075858, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52512259075858 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 5564666 (mod 8388608): B = 52514778803986 (mod 79164837199872), clock 43, endpoint 6938978897 + 10460353203 z. -/
def route2168 : Chain :=
  ⟨⟨52514778803986, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52514778803986 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 5564733 (mod 8388608): B = 52515411095314 (mod 79164837199872), clock 43, endpoint 6939062444 + 10460353203 z. -/
def route2169 : Chain :=
  ⟨⟨52515411095314, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52515411095314 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 5564760 (mod 8388608): B = 52515665899282 (mod 79164837199872), clock 43, endpoint 187355595017 + 282429536481 z. -/
def route2170 : Chain :=
  ⟨⟨52515665899282, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52515665899282 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 5564916 (mod 8388608): B = 52517138099986 (mod 79164837199872), clock 43, endpoint 562082541779 + 847288609443 z. -/
def route2171 : Chain :=
  ⟨⟨52517138099986, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52517138099986 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 5565051 (mod 8388608): B = 52518412119826 (mod 79164837199872), clock 43, endpoint 562096177409 + 847288609443 z. -/
def route2172 : Chain :=
  ⟨⟨52518412119826, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52518412119826 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 5565135 (mod 8388608): B = 52519204843282 (mod 79164837199872), clock 43, endpoint 62456073536 + 94143178827 z. -/
def route2173 : Chain :=
  ⟨⟨52519204843282, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52519204843282 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 5565737 (mod 8388608): B = 52524886028050 (mod 79164837199872), clock 43, endpoint 187388488874 + 282429536481 z. -/
def route2174 : Chain :=
  ⟨⟨52524886028050, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52524886028050 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 5566160 (mod 8388608): B = 52528877956882 (mod 79164837199872), clock 43, endpoint 20822525615 + 31381059609 z. -/
def route2175 : Chain :=
  ⟨⟨52528877956882, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52528877956882 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 5566195 (mod 8388608): B = 52529208258322 (mod 79164837199872), clock 43, endpoint 20822656547 + 31381059609 z. -/
def route2176 : Chain :=
  ⟨⟨52529208258322, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52529208258322 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 5566370 (mod 8388608): B = 52530859765522 (mod 79164837199872), clock 43, endpoint 20823311207 + 31381059609 z. -/
def route2177 : Chain :=
  ⟨⟨52530859765522, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52530859765522 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 5566442 (mod 8388608): B = 52531539242770 (mod 79164837199872), clock 43, endpoint 6941193518 + 10460353203 z. -/
def route2178 : Chain :=
  ⟨⟨52531539242770, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52531539242770 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 5566475 (mod 8388608): B = 52531850669842 (mod 79164837199872), clock 43, endpoint 20823704003 + 31381059609 z. -/
def route2179 : Chain :=
  ⟨⟨52531850669842, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52531850669842 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 5566647 (mod 8388608): B = 52533473865490 (mod 79164837199872), clock 43, endpoint 20824347440 + 31381059609 z. -/
def route2180 : Chain :=
  ⟨⟨52533473865490, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52533473865490 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 5567150 (mod 8388608): B = 52538220769042 (mod 79164837199872), clock 43, endpoint 62478687359 + 94143178827 z. -/
def route2181 : Chain :=
  ⟨⟨52538220769042, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52538220769042 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 5567274 (mod 8388608): B = 52539390979858 (mod 79164837199872), clock 43, endpoint 20826692993 + 31381059609 z. -/
def route2182 : Chain :=
  ⟨⟨52539390979858, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52539390979858 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 5567492 (mod 8388608): B = 52541448285970 (mod 79164837199872), clock 43, endpoint 562342729817 + 847288609443 z. -/
def route2183 : Chain :=
  ⟨⟨52541448285970, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52541448285970 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 5567868 (mod 8388608): B = 52544996667154 (mod 79164837199872), clock 43, endpoint 562380707573 + 847288609443 z. -/
def route2184 : Chain :=
  ⟨⟨52544996667154, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52544996667154 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 5567876 (mod 8388608): B = 52545072164626 (mod 79164837199872), clock 43, endpoint 562381515614 + 847288609443 z. -/
def route2185 : Chain :=
  ⟨⟨52545072164626, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52545072164626 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 5568095 (mod 8388608): B = 52547138907922 (mod 79164837199872), clock 43, endpoint 62489292851 + 94143178827 z. -/
def route2186 : Chain :=
  ⟨⟨52547138907922, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52547138907922 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 5568242 (mod 8388608): B = 52548526173970 (mod 79164837199872), clock 43, endpoint 187472827775 + 282429536481 z. -/
def route2187 : Chain :=
  ⟨⟨52548526173970, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52548526173970 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 5568606 (mod 8388608): B = 52551961308946 (mod 79164837199872), clock 43, endpoint 562455249023 + 847288609443 z. -/
def route2188 : Chain :=
  ⟨⟨52551961308946, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52551961308946 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 5568974 (mod 8388608): B = 52555434192658 (mod 79164837199872), clock 43, endpoint 187497472916 + 282429536481 z. -/
def route2189 : Chain :=
  ⟨⟨52555434192658, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52555434192658 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 5569076 (mod 8388608): B = 52556396785426 (mod 79164837199872), clock 43, endpoint 187500907073 + 282429536481 z. -/
def route2190 : Chain :=
  ⟨⟨52556396785426, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52556396785426 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 5569341 (mod 8388608): B = 52558897639186 (mod 79164837199872), clock 43, endpoint 62503276385 + 94143178827 z. -/
def route2191 : Chain :=
  ⟨⟨52558897639186, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52558897639186 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 5569618 (mod 8388608): B = 52561511739154 (mod 79164837199872), clock 43, endpoint 62506385084 + 94143178827 z. -/
def route2192 : Chain :=
  ⟨⟨52561511739154, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52561511739154 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 5569725 (mod 8388608): B = 52562521517842 (mod 79164837199872), clock 43, endpoint 62507585918 + 94143178827 z. -/
def route2193 : Chain :=
  ⟨⟨52562521517842, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52562521517842 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 5569947 (mod 8388608): B = 52564616572690 (mod 79164837199872), clock 43, endpoint 187530232097 + 282429536481 z. -/
def route2194 : Chain :=
  ⟨⟨52564616572690, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52564616572690 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 5570205 (mod 8388608): B = 52567051366162 (mod 79164837199872), clock 43, endpoint 20837657612 + 31381059609 z. -/
def route2195 : Chain :=
  ⟨⟨52567051366162, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52567051366162 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 5570384 (mod 8388608): B = 52568740622098 (mod 79164837199872), clock 43, endpoint 62514981704 + 94143178827 z. -/
def route2196 : Chain :=
  ⟨⟨52568740622098, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52568740622098 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 5570594 (mod 8388608): B = 52570722430738 (mod 79164837199872), clock 43, endpoint 62517338480 + 94143178827 z. -/
def route2197 : Chain :=
  ⟨⟨52570722430738, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52570722430738 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 5570643 (mod 8388608): B = 52571184852754 (mod 79164837199872), clock 43, endpoint 187553665181 + 282429536481 z. -/
def route2198 : Chain :=
  ⟨⟨52571184852754, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52571184852754 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 5571033 (mod 8388608): B = 52574865354514 (mod 79164837199872), clock 43, endpoint 6946918364 + 10460353203 z. -/
def route2199 : Chain :=
  ⟨⟨52574865354514, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52574865354514 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 5571072 (mod 8388608): B = 52575233404690 (mod 79164837199872), clock 43, endpoint 187568108849 + 282429536481 z. -/
def route2200 : Chain :=
  ⟨⟨52575233404690, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52575233404690 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 5571278 (mod 8388608): B = 52577177464594 (mod 79164837199872), clock 43, endpoint 20841671612 + 31381059609 z. -/
def route2201 : Chain :=
  ⟨⟨52577177464594, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52577177464594 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 5571778 (mod 8388608): B = 52581896056594 (mod 79164837199872), clock 43, endpoint 62530626206 + 94143178827 z. -/
def route2202 : Chain :=
  ⟨⟨52581896056594, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52581896056594 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 5572297 (mod 8388608): B = 52586793955090 (mod 79164837199872), clock 43, endpoint 562828057274 + 847288609443 z. -/
def route2203 : Chain :=
  ⟨⟨52586793955090, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52586793955090 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 5572752 (mod 8388608): B = 52591087873810 (mod 79164837199872), clock 43, endpoint 62541557156 + 94143178827 z. -/
def route2204 : Chain :=
  ⟨⟨52591087873810, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52591087873810 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 5572952 (mod 8388608): B = 52592975310610 (mod 79164837199872), clock 43, endpoint 187631405111 + 282429536481 z. -/
def route2205 : Chain :=
  ⟨⟨52592975310610, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52592975310610 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 5573447 (mod 8388608): B = 52597646716690 (mod 79164837199872), clock 43, endpoint 62549356961 + 94143178827 z. -/
def route2206 : Chain :=
  ⟨⟨52597646716690, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52597646716690 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 5574039 (mod 8388608): B = 52603233529618 (mod 79164837199872), clock 43, endpoint 62556000824 + 94143178827 z. -/
def route2207 : Chain :=
  ⟨⟨52603233529618, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52603233529618 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 5574377 (mod 8388608): B = 52606423297810 (mod 79164837199872), clock 43, endpoint 6951088235 + 10460353203 z. -/
def route2208 : Chain :=
  ⟨⟨52606423297810, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52606423297810 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 5574512 (mod 8388608): B = 52607697317650 (mod 79164837199872), clock 43, endpoint 563051782622 + 847288609443 z. -/
def route2209 : Chain :=
  ⟨⟨52607697317650, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52607697317650 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 5574588 (mod 8388608): B = 52608414543634 (mod 79164837199872), clock 43, endpoint 187686486326 + 282429536481 z. -/
def route2210 : Chain :=
  ⟨⟨52608414543634, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52608414543634 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 5574963 (mod 8388608): B = 52611953487634 (mod 79164837199872), clock 43, endpoint 187699111910 + 282429536481 z. -/
def route2211 : Chain :=
  ⟨⟨52611953487634, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52611953487634 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 5574967 (mod 8388608): B = 52611991236370 (mod 79164837199872), clock 43, endpoint 20855471843 + 31381059609 z. -/
def route2212 : Chain :=
  ⟨⟨52611991236370, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52611991236370 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 5575118 (mod 8388608): B = 52613416251154 (mod 79164837199872), clock 43, endpoint 62568110162 + 94143178827 z. -/
def route2213 : Chain :=
  ⟨⟨52613416251154, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52613416251154 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 5575319 (mod 8388608): B = 52615313125138 (mod 79164837199872), clock 43, endpoint 187711097798 + 282429536481 z. -/
def route2214 : Chain :=
  ⟨⟨52615313125138, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52615313125138 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 5575497 (mod 8388608): B = 52616992943890 (mod 79164837199872), clock 43, endpoint 187717090742 + 282429536481 z. -/
def route2215 : Chain :=
  ⟨⟨52616992943890, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52616992943890 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 5575702 (mod 8388608): B = 52618927566610 (mod 79164837199872), clock 43, endpoint 187723992728 + 282429536481 z. -/
def route2216 : Chain :=
  ⟨⟨52618927566610, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52618927566610 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 5576199 (mod 8388608): B = 52623617847058 (mod 79164837199872), clock 43, endpoint 62580241946 + 94143178827 z. -/
def route2217 : Chain :=
  ⟨⟨52623617847058, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52623617847058 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 5576304 (mod 8388608): B = 52624608751378 (mod 79164837199872), clock 43, endpoint 62581420334 + 94143178827 z. -/
def route2218 : Chain :=
  ⟨⟨52624608751378, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52624608751378 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 5576371 (mod 8388608): B = 52625241042706 (mod 79164837199872), clock 43, endpoint 62582172257 + 94143178827 z. -/
def route2219 : Chain :=
  ⟨⟨52625241042706, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52625241042706 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 5576631 (mod 8388608): B = 52627694710546 (mod 79164837199872), clock 43, endpoint 187755270509 + 282429536481 z. -/
def route2220 : Chain :=
  ⟨⟨52627694710546, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52627694710546 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 5576718 (mod 8388608): B = 52628515745554 (mod 79164837199872), clock 43, endpoint 563274598934 + 847288609443 z. -/
def route2221 : Chain :=
  ⟨⟨52628515745554, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52628515745554 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 5577560 (mod 8388608): B = 52636461854482 (mod 79164837199872), clock 43, endpoint 563359644866 + 847288609443 z. -/
def route2222 : Chain :=
  ⟨⟨52636461854482, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52636461854482 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 5579834 (mod 8388608): B = 52657922010898 (mod 79164837199872), clock 43, endpoint 187863109832 + 282429536481 z. -/
def route2223 : Chain :=
  ⟨⟨52657922010898, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52657922010898 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 5579972 (mod 8388608): B = 52659224342290 (mod 79164837199872), clock 43, endpoint 187867756046 + 282429536481 z. -/
def route2224 : Chain :=
  ⟨⟨52659224342290, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52659224342290 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 5580607 (mod 8388608): B = 52665216954130 (mod 79164837199872), clock 43, endpoint 20876570597 + 31381059609 z. -/
def route2225 : Chain :=
  ⟨⟨52665216954130, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52665216954130 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 5580861 (mod 8388608): B = 52667613998866 (mod 79164837199872), clock 43, endpoint 20877520790 + 31381059609 z. -/
def route2226 : Chain :=
  ⟨⟨52667613998866, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52667613998866 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 5581280 (mod 8388608): B = 52671568178962 (mod 79164837199872), clock 43, endpoint 62637264695 + 94143178827 z. -/
def route2227 : Chain :=
  ⟨⟨52671568178962, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52671568178962 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 5581423 (mod 8388608): B = 52672917696274 (mod 79164837199872), clock 43, endpoint 6959874395 + 10460353203 z. -/
def route2228 : Chain :=
  ⟨⟨52672917696274, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52672917696274 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 5581598 (mod 8388608): B = 52674569203474 (mod 79164837199872), clock 43, endpoint 563767501736 + 847288609443 z. -/
def route2229 : Chain :=
  ⟨⟨52674569203474, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52674569203474 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 5581610 (mod 8388608): B = 52674682449682 (mod 79164837199872), clock 43, endpoint 187922904599 + 282429536481 z. -/
def route2230 : Chain :=
  ⟨⟨52674682449682, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52674682449682 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 5582097 (mod 8388608): B = 52679278358290 (mod 79164837199872), clock 43, endpoint 187939301024 + 282429536481 z. -/
def route2231 : Chain :=
  ⟨⟨52679278358290, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52679278358290 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 5582666 (mod 8388608): B = 52684648115986 (mod 79164837199872), clock 43, endpoint 20884273139 + 31381059609 z. -/
def route2232 : Chain :=
  ⟨⟨52684648115986, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52684648115986 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 5582832 (mod 8388608): B = 52686214688530 (mod 79164837199872), clock 43, endpoint 563892141503 + 847288609443 z. -/
def route2233 : Chain :=
  ⟨⟨52686214688530, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52686214688530 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 5583099 (mod 8388608): B = 52688734416658 (mod 79164837199872), clock 43, endpoint 563919109751 + 847288609443 z. -/
def route2234 : Chain :=
  ⟨⟨52688734416658, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52688734416658 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 5583280 (mod 8388608): B = 52690442546962 (mod 79164837199872), clock 43, endpoint 187979130533 + 282429536481 z. -/
def route2235 : Chain :=
  ⟨⟨52690442546962, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52690442546962 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 5583291 (mod 8388608): B = 52690546355986 (mod 79164837199872), clock 43, endpoint 187979500883 + 282429536481 z. -/
def route2236 : Chain :=
  ⟨⟨52690546355986, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52690546355986 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 5583768 (mod 8388608): B = 52695047892754 (mod 79164837199872), clock 43, endpoint 187995560627 + 282429536481 z. -/
def route2237 : Chain :=
  ⟨⟨52695047892754, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52695047892754 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 5583879 (mod 8388608): B = 52696095420178 (mod 79164837199872), clock 43, endpoint 20888810867 + 31381059609 z. -/
def route2238 : Chain :=
  ⟨⟨52696095420178, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52696095420178 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 5583965 (mod 8388608): B = 52696907018002 (mod 79164837199872), clock 43, endpoint 62667397757 + 94143178827 z. -/
def route2239 : Chain :=
  ⟨⟨52696907018002, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52696907018002 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 5584290 (mod 8388608): B = 52699974102802 (mod 79164837199872), clock 43, endpoint 188013135440 + 282429536481 z. -/
def route2240 : Chain :=
  ⟨⟨52699974102802, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52699974102802 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 5584719 (mod 8388608): B = 52704022654738 (mod 79164837199872), clock 43, endpoint 20891953235 + 31381059609 z. -/
def route2241 : Chain :=
  ⟨⟨52704022654738, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52704022654738 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 5585133 (mod 8388608): B = 52707929648914 (mod 79164837199872), clock 43, endpoint 20893501973 + 31381059609 z. -/
def route2242 : Chain :=
  ⟨⟨52707929648914, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52707929648914 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 5585206 (mod 8388608): B = 52708618563346 (mod 79164837199872), clock 43, endpoint 20893775060 + 31381059609 z. -/
def route2243 : Chain :=
  ⟨⟨52708618563346, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52708618563346 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 5585283 (mod 8388608): B = 52709345226514 (mod 79164837199872), clock 43, endpoint 62682189329 + 94143178827 z. -/
def route2244 : Chain :=
  ⟨⟨52709345226514, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52709345226514 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 5585682 (mod 8388608): B = 52713110662930 (mod 79164837199872), clock 43, endpoint 188060001608 + 282429536481 z. -/
def route2245 : Chain :=
  ⟨⟨52713110662930, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52713110662930 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 5585738 (mod 8388608): B = 52713639145234 (mod 79164837199872), clock 43, endpoint 62687295677 + 94143178827 z. -/
def route2246 : Chain :=
  ⟨⟨52713639145234, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52713639145234 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 5586030 (mod 8388608): B = 52716394802962 (mod 79164837199872), clock 43, endpoint 188071718150 + 282429536481 z. -/
def route2247 : Chain :=
  ⟨⟨52716394802962, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52716394802962 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 5586082 (mod 8388608): B = 52716885536530 (mod 79164837199872), clock 43, endpoint 564220406693 + 847288609443 z. -/
def route2248 : Chain :=
  ⟨⟨52716885536530, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52716885536530 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 5586994 (mod 8388608): B = 52725492248338 (mod 79164837199872), clock 43, endpoint 564312522953 + 847288609443 z. -/
def route2249 : Chain :=
  ⟨⟨52725492248338, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52725492248338 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 5587056 (mod 8388608): B = 52726077353746 (mod 79164837199872), clock 43, endpoint 564318785243 + 847288609443 z. -/
def route2250 : Chain :=
  ⟨⟨52726077353746, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52726077353746 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 5587267 (mod 8388608): B = 52728068599570 (mod 79164837199872), clock 43, endpoint 62704455248 + 94143178827 z. -/
def route2251 : Chain :=
  ⟨⟨52728068599570, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52728068599570 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 5587666 (mod 8388608): B = 52731834035986 (mod 79164837199872), clock 43, endpoint 188126799365 + 282429536481 z. -/
def route2252 : Chain :=
  ⟨⟨52731834035986, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52731834035986 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 5587984 (mod 8388608): B = 52734835060498 (mod 79164837199872), clock 43, endpoint 564412517579 + 847288609443 z. -/
def route2253 : Chain :=
  ⟨⟨52734835060498, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52734835060498 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 5588310 (mod 8388608): B = 52737911582482 (mod 79164837199872), clock 43, endpoint 564445445105 + 847288609443 z. -/
def route2254 : Chain :=
  ⟨⟨52737911582482, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52737911582482 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 5588924 (mod 8388608): B = 52743706013458 (mod 79164837199872), clock 43, endpoint 564507461972 + 847288609443 z. -/
def route2255 : Chain :=
  ⟨⟨52743706013458, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52743706013458 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 5588954 (mod 8388608): B = 52743989128978 (mod 79164837199872), clock 43, endpoint 188170164038 + 282429536481 z. -/
def route2256 : Chain :=
  ⟨⟨52743989128978, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52743989128978 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 5589618 (mod 8388608): B = 52750255419154 (mod 79164837199872), clock 43, endpoint 188192519741 + 282429536481 z. -/
def route2257 : Chain :=
  ⟨⟨52750255419154, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52750255419154 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 5589914 (mod 8388608): B = 52753048825618 (mod 79164837199872), clock 43, endpoint 62734161845 + 94143178827 z. -/
def route2258 : Chain :=
  ⟨⟨52753048825618, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52753048825618 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 5589936 (mod 8388608): B = 52753256443666 (mod 79164837199872), clock 43, endpoint 20911469582 + 31381059609 z. -/
def route2259 : Chain :=
  ⟨⟨52753256443666, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52753256443666 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 5590041 (mod 8388608): B = 52754247347986 (mod 79164837199872), clock 43, endpoint 20911862378 + 31381059609 z. -/
def route2260 : Chain :=
  ⟨⟨52754247347986, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52754247347986 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 5590639 (mod 8388608): B = 52759890784018 (mod 79164837199872), clock 43, endpoint 20914099445 + 31381059609 z. -/
def route2261 : Chain :=
  ⟨⟨52759890784018, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52759890784018 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 5590751 (mod 8388608): B = 52760947748626 (mod 79164837199872), clock 43, endpoint 62743555280 + 94143178827 z. -/
def route2262 : Chain :=
  ⟨⟨52760947748626, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52760947748626 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 5590887 (mod 8388608): B = 52762231205650 (mod 79164837199872), clock 43, endpoint 20915027192 + 31381059609 z. -/
def route2263 : Chain :=
  ⟨⟨52762231205650, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52762231205650 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 5591024 (mod 8388608): B = 52763524099858 (mod 79164837199872), clock 43, endpoint 5082476146067 + 7625597484987 z. -/
def route2264 : Chain :=
  ⟨⟨52763524099858, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52763524099858 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 5591152 (mod 8388608): B = 52764732059410 (mod 79164837199872), clock 43, endpoint 564732500384 + 847288609443 z. -/
def route2265 : Chain :=
  ⟨⟨52764732059410, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52764732059410 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 5591415 (mod 8388608): B = 52767214038802 (mod 79164837199872), clock 43, endpoint 564759064613 + 847288609443 z. -/
def route2266 : Chain :=
  ⟨⟨52767214038802, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52767214038802 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 5591746 (mod 8388608): B = 52770337746706 (mod 79164837199872), clock 43, endpoint 6972746879 + 10460353203 z. -/
def route2267 : Chain :=
  ⟨⟨52770337746706, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52770337746706 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 5591817 (mod 8388608): B = 52771007786770 (mod 79164837199872), clock 43, endpoint 20918506241 + 31381059609 z. -/
def route2268 : Chain :=
  ⟨⟨52771007786770, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52771007786770 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 5591860 (mod 8388608): B = 52771413585682 (mod 79164837199872), clock 43, endpoint 1694412035075 + 2541865828329 z. -/
def route2269 : Chain :=
  ⟨⟨52771413585682, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52771413585682 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 5592041 (mod 8388608): B = 52773121715986 (mod 79164837199872), clock 43, endpoint 6973114736 + 10460353203 z. -/
def route2270 : Chain :=
  ⟨⟨52773121715986, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52773121715986 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 5592087 (mod 8388608): B = 52773555826450 (mod 79164837199872), clock 43, endpoint 188275646585 + 282429536481 z. -/
def route2271 : Chain :=
  ⟨⟨52773555826450, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52773555826450 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 5592609 (mod 8388608): B = 52778482036498 (mod 79164837199872), clock 43, endpoint 188293221398 + 282429536481 z. -/
def route2272 : Chain :=
  ⟨⟨52778482036498, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52778482036498 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 5593001 (mod 8388608): B = 52782181412626 (mod 79164837199872), clock 43, endpoint 20922935483 + 31381059609 z. -/
def route2273 : Chain :=
  ⟨⟨52782181412626, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52782181412626 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 5593209 (mod 8388608): B = 52784144346898 (mod 79164837199872), clock 43, endpoint 20923713593 + 31381059609 z. -/
def route2274 : Chain :=
  ⟨⟨52784144346898, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52784144346898 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 5593374 (mod 8388608): B = 52785701482258 (mod 79164837199872), clock 43, endpoint 1694870798303 + 2541865828329 z. -/
def route2275 : Chain :=
  ⟨⟨52785701482258, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52785701482258 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 5593531 (mod 8388608): B = 52787183120146 (mod 79164837199872), clock 43, endpoint 564972790502 + 847288609443 z. -/
def route2276 : Chain :=
  ⟨⟨52787183120146, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52787183120146 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 5593673 (mod 8388608): B = 52788523200274 (mod 79164837199872), clock 43, endpoint 62776348130 + 94143178827 z. -/
def route2277 : Chain :=
  ⟨⟨52788523200274, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52788523200274 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23J
