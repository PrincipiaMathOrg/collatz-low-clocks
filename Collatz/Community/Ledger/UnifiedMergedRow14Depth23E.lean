import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 E: 2278 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23E
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 2250003 (mod 8388608): B = 21233694174994 (mod 79164837199872), clock 43, endpoint 25251204179 + 94143178827 z. -/
def route0 : Chain :=
  ⟨⟨21233694174994, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21233694174994 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 2250262 (mod 8388608): B = 21236138405650 (mod 79164837199872), clock 43, endpoint 75762332606 + 282429536481 z. -/
def route1 : Chain :=
  ⟨⟨21236138405650, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21236138405650 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2250304 (mod 8388608): B = 21236534767378 (mod 79164837199872), clock 43, endpoint 8418194075 + 31381059609 z. -/
def route2 : Chain :=
  ⟨⟨21236534767378, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21236534767378 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2250514 (mod 8388608): B = 21238516576018 (mod 79164837199872), clock 43, endpoint 8418979667 + 31381059609 z. -/
def route3 : Chain :=
  ⟨⟨21238516576018, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21238516576018 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2250941 (mod 8388608): B = 21242546253586 (mod 79164837199872), clock 43, endpoint 227355579992 + 847288609443 z. -/
def route4 : Chain :=
  ⟨⟨21242546253586, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21242546253586 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2251709 (mod 8388608): B = 21249794010898 (mod 79164837199872), clock 43, endpoint 25270350176 + 94143178827 z. -/
def route5 : Chain :=
  ⟨⟨21249794010898, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21249794010898 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2252061 (mod 8388608): B = 21253115899666 (mod 79164837199872), clock 43, endpoint 25274300582 + 94143178827 z. -/
def route6 : Chain :=
  ⟨⟨21253115899666, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21253115899666 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2252091 (mod 8388608): B = 21253399015186 (mod 79164837199872), clock 43, endpoint 25274637263 + 94143178827 z. -/
def route7 : Chain :=
  ⟨⟨21253399015186, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21253399015186 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2252228 (mod 8388608): B = 21254691909394 (mod 79164837199872), clock 43, endpoint 227485573004 + 847288609443 z. -/
def route8 : Chain :=
  ⟨⟨21254691909394, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21254691909394 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2252289 (mod 8388608): B = 21255267577618 (mod 79164837199872), clock 43, endpoint 2808539930 + 10460353203 z. -/
def route9 : Chain :=
  ⟨⟨21255267577618, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21255267577618 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2252930 (mod 8388608): B = 21261316812562 (mod 79164837199872), clock 43, endpoint 25284053144 + 94143178827 z. -/
def route10 : Chain :=
  ⟨⟨21261316812562, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21261316812562 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2253569 (mod 8388608): B = 21267347173138 (mod 79164837199872), clock 43, endpoint 75873673424 + 282429536481 z. -/
def route11 : Chain :=
  ⟨⟨21267347173138, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21267347173138 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2253751 (mod 8388608): B = 21269064740626 (mod 79164837199872), clock 43, endpoint 8431089005 + 31381059609 z. -/
def route12 : Chain :=
  ⟨⟨21269064740626, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21269064740626 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2253800 (mod 8388608): B = 21269527162642 (mod 79164837199872), clock 43, endpoint 682933057049 + 2541865828329 z. -/
def route13 : Chain :=
  ⟨⟨21269527162642, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21269527162642 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2253821 (mod 8388608): B = 21269725343506 (mod 79164837199872), clock 43, endpoint 8431350869 + 31381059609 z. -/
def route14 : Chain :=
  ⟨⟨21269725343506, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21269725343506 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2253902 (mod 8388608): B = 21270489755410 (mod 79164837199872), clock 43, endpoint 25294961648 + 94143178827 z. -/
def route15 : Chain :=
  ⟨⟨21270489755410, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21270489755410 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2254114 (mod 8388608): B = 21272490438418 (mod 79164837199872), clock 43, endpoint 25297340870 + 94143178827 z. -/
def route16 : Chain :=
  ⟨⟨21272490438418, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21272490438418 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2254148 (mod 8388608): B = 21272811302674 (mod 79164837199872), clock 43, endpoint 683038505927 + 2541865828329 z. -/
def route17 : Chain :=
  ⟨⟨21272811302674, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21272811302674 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2254354 (mod 8388608): B = 21274755362578 (mod 79164837199872), clock 43, endpoint 25300034327 + 94143178827 z. -/
def route18 : Chain :=
  ⟨⟨21274755362578, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21274755362578 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2254625 (mod 8388608): B = 21277312839442 (mod 79164837199872), clock 43, endpoint 75909227069 + 282429536481 z. -/
def route19 : Chain :=
  ⟨⟨21277312839442, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21277312839442 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2254859 (mod 8388608): B = 21279521140498 (mod 79164837199872), clock 43, endpoint 75917105435 + 282429536481 z. -/
def route20 : Chain :=
  ⟨⟨21279521140498, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21279521140498 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2255018 (mod 8388608): B = 21281021652754 (mod 79164837199872), clock 43, endpoint 25307486228 + 94143178827 z. -/
def route21 : Chain :=
  ⟨⟨21281021652754, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21281021652754 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2255468 (mod 8388608): B = 21285268385554 (mod 79164837199872), clock 43, endpoint 25312536461 + 94143178827 z. -/
def route22 : Chain :=
  ⟨⟨21285268385554, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21285268385554 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2255607 (mod 8388608): B = 21286580154130 (mod 79164837199872), clock 43, endpoint 25314096422 + 94143178827 z. -/
def route23 : Chain :=
  ⟨⟨21286580154130, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21286580154130 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2256272 (mod 8388608): B = 21292855881490 (mod 79164837199872), clock 43, endpoint 25321559546 + 94143178827 z. -/
def route24 : Chain :=
  ⟨⟨21292855881490, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21292855881490 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2256582 (mod 8388608): B = 21295781408530 (mod 79164837199872), clock 43, endpoint 25325038595 + 94143178827 z. -/
def route25 : Chain :=
  ⟨⟨21295781408530, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21295781408530 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2256702 (mod 8388608): B = 21296913870610 (mod 79164837199872), clock 43, endpoint 75979155971 + 282429536481 z. -/
def route26 : Chain :=
  ⟨⟨21296913870610, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21296913870610 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2256749 (mod 8388608): B = 21297357418258 (mod 79164837199872), clock 43, endpoint 8442304265 + 31381059609 z. -/
def route27 : Chain :=
  ⟨⟨21297357418258, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21297357418258 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 2256818 (mod 8388608): B = 21298008583954 (mod 79164837199872), clock 43, endpoint 75983061485 + 282429536481 z. -/
def route28 : Chain :=
  ⟨⟨21298008583954, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21298008583954 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 2256826 (mod 8388608): B = 21298084081426 (mod 79164837199872), clock 43, endpoint 227949992498 + 847288609443 z. -/
def route29 : Chain :=
  ⟨⟨21298084081426, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21298084081426 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 2256991 (mod 8388608): B = 21299641216786 (mod 79164837199872), clock 43, endpoint 8443209566 + 31381059609 z. -/
def route30 : Chain :=
  ⟨⟨21299641216786, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21299641216786 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 2257139 (mod 8388608): B = 21301037920018 (mod 79164837199872), clock 43, endpoint 25331289662 + 94143178827 z. -/
def route31 : Chain :=
  ⟨⟨21301037920018, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21301037920018 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 2257340 (mod 8388608): B = 21302934794002 (mod 79164837199872), clock 43, endpoint 76000636298 + 282429536481 z. -/
def route32 : Chain :=
  ⟨⟨21302934794002, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21302934794002 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 2257520 (mod 8388608): B = 21304633487122 (mod 79164837199872), clock 43, endpoint 228020089736 + 847288609443 z. -/
def route33 : Chain :=
  ⟨⟨21304633487122, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21304633487122 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 2257862 (mod 8388608): B = 21307861004050 (mod 79164837199872), clock 43, endpoint 76018211111 + 282429536481 z. -/
def route34 : Chain :=
  ⟨⟨21307861004050, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21307861004050 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 2258036 (mod 8388608): B = 21309503074066 (mod 79164837199872), clock 43, endpoint 76024069382 + 282429536481 z. -/
def route35 : Chain :=
  ⟨⟨21309503074066, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21309503074066 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 2258242 (mod 8388608): B = 21311447133970 (mod 79164837199872), clock 43, endpoint 8447889449 + 31381059609 z. -/
def route36 : Chain :=
  ⟨⟨21311447133970, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21311447133970 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 2258288 (mod 8388608): B = 21311881244434 (mod 79164837199872), clock 43, endpoint 684292983968 + 2541865828329 z. -/
def route37 : Chain :=
  ⟨⟨21311881244434, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21311881244434 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 2258323 (mod 8388608): B = 21312211545874 (mod 79164837199872), clock 43, endpoint 25344577388 + 94143178827 z. -/
def route38 : Chain :=
  ⟨⟨21312211545874, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21312211545874 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 2258621 (mod 8388608): B = 21315023826706 (mod 79164837199872), clock 43, endpoint 76043765297 + 282429536481 z. -/
def route39 : Chain :=
  ⟨⟨21315023826706, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21315023826706 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 2258834 (mod 8388608): B = 21317033946898 (mod 79164837199872), clock 43, endpoint 8450104070 + 31381059609 z. -/
def route40 : Chain :=
  ⟨⟨21317033946898, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21317033946898 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 2259312 (mod 8388608): B = 21321544920850 (mod 79164837199872), clock 43, endpoint 684603270326 + 2541865828329 z. -/
def route41 : Chain :=
  ⟨⟨21321544920850, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21321544920850 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 2259403 (mod 8388608): B = 21322403704594 (mod 79164837199872), clock 43, endpoint 8452232651 + 31381059609 z. -/
def route42 : Chain :=
  ⟨⟨21322403704594, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21322403704594 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 2259426 (mod 8388608): B = 21322620759826 (mod 79164837199872), clock 43, endpoint 8452318691 + 31381059609 z. -/
def route43 : Chain :=
  ⟨⟨21322620759826, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21322620759826 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 2259678 (mod 8388608): B = 21324998930194 (mod 79164837199872), clock 43, endpoint 228238057820 + 847288609443 z. -/
def route44 : Chain :=
  ⟨⟨21324998930194, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21324998930194 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 2259707 (mod 8388608): B = 21325272608530 (mod 79164837199872), clock 43, endpoint 76080328985 + 282429536481 z. -/
def route45 : Chain :=
  ⟨⟨21325272608530, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21325272608530 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 2260270 (mod 8388608): B = 21330585743122 (mod 79164837199872), clock 43, endpoint 228297852587 + 847288609443 z. -/
def route46 : Chain :=
  ⟨⟨21330585743122, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21330585743122 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 2260505 (mod 8388608): B = 21332803481362 (mod 79164837199872), clock 43, endpoint 8456355137 + 31381059609 z. -/
def route47 : Chain :=
  ⟨⟨21332803481362, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21332803481362 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 2260690 (mod 8388608): B = 21334549360402 (mod 79164837199872), clock 43, endpoint 25371141617 + 94143178827 z. -/
def route48 : Chain :=
  ⟨⟨21334549360402, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21334549360402 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 2260790 (mod 8388608): B = 21335493078802 (mod 79164837199872), clock 43, endpoint 76116791672 + 282429536481 z. -/
def route49 : Chain :=
  ⟨⟨21335493078802, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21335493078802 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 2260922 (mod 8388608): B = 21336738787090 (mod 79164837199872), clock 43, endpoint 8457915098 + 31381059609 z. -/
def route50 : Chain :=
  ⟨⟨21336738787090, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21336738787090 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 2260964 (mod 8388608): B = 21337135148818 (mod 79164837199872), clock 43, endpoint 76122649943 + 282429536481 z. -/
def route51 : Chain :=
  ⟨⟨21337135148818, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21337135148818 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 2261266 (mod 8388608): B = 21339985178386 (mod 79164837199872), clock 43, endpoint 76132817750 + 282429536481 z. -/
def route52 : Chain :=
  ⟨⟨21339985178386, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21339985178386 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 2261726 (mod 8388608): B = 21344326283026 (mod 79164837199872), clock 43, endpoint 76148305130 + 282429536481 z. -/
def route53 : Chain :=
  ⟨⟨21344326283026, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21344326283026 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 2261774 (mod 8388608): B = 21344779267858 (mod 79164837199872), clock 43, endpoint 228449763614 + 847288609443 z. -/
def route54 : Chain :=
  ⟨⟨21344779267858, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21344779267858 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 2261874 (mod 8388608): B = 21345722986258 (mod 79164837199872), clock 43, endpoint 25384429343 + 94143178827 z. -/
def route55 : Chain :=
  ⟨⟨21345722986258, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21345722986258 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 2262152 (mod 8388608): B = 21348346523410 (mod 79164837199872), clock 43, endpoint 25387549265 + 94143178827 z. -/
def route56 : Chain :=
  ⟨⟨21348346523410, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21348346523410 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 2262514 (mod 8388608): B = 21351762784018 (mod 79164837199872), clock 43, endpoint 228524507072 + 847288609443 z. -/
def route57 : Chain :=
  ⟨⟨21351762784018, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21351762784018 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 2262527 (mod 8388608): B = 21351885467410 (mod 79164837199872), clock 43, endpoint 76175273378 + 282429536481 z. -/
def route58 : Chain :=
  ⟨⟨21351885467410, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21351885467410 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 2262571 (mod 8388608): B = 21352300703506 (mod 79164837199872), clock 43, endpoint 25392251594 + 94143178827 z. -/
def route59 : Chain :=
  ⟨⟨21352300703506, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21352300703506 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 2262604 (mod 8388608): B = 21352612130578 (mod 79164837199872), clock 43, endpoint 25392621944 + 94143178827 z. -/
def route60 : Chain :=
  ⟨⟨21352612130578, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21352612130578 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 2262735 (mod 8388608): B = 21353848401682 (mod 79164837199872), clock 43, endpoint 2821565792 + 10460353203 z. -/
def route61 : Chain :=
  ⟨⟨21353848401682, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21353848401682 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 2262864 (mod 8388608): B = 21355065798418 (mod 79164837199872), clock 43, endpoint 76186619570 + 282429536481 z. -/
def route62 : Chain :=
  ⟨⟨21355065798418, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21355065798418 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 2262887 (mod 8388608): B = 21355282853650 (mod 79164837199872), clock 43, endpoint 2821755332 + 10460353203 z. -/
def route63 : Chain :=
  ⟨⟨21355282853650, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21355282853650 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 2263138 (mod 8388608): B = 21357651586834 (mod 79164837199872), clock 43, endpoint 25398614888 + 94143178827 z. -/
def route64 : Chain :=
  ⟨⟨21357651586834, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21357651586834 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 2264048 (mod 8388608): B = 21366239424274 (mod 79164837199872), clock 43, endpoint 76226482748 + 282429536481 z. -/
def route65 : Chain :=
  ⟨⟨21366239424274, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21366239424274 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 2264175 (mod 8388608): B = 21367437946642 (mod 79164837199872), clock 43, endpoint 25410252872 + 94143178827 z. -/
def route66 : Chain :=
  ⟨⟨21367437946642, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21367437946642 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 2264334 (mod 8388608): B = 21368938458898 (mod 79164837199872), clock 43, endpoint 8470679096 + 31381059609 z. -/
def route67 : Chain :=
  ⟨⟨21368938458898, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21368938458898 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 2264640 (mod 8388608): B = 21371826237202 (mod 79164837199872), clock 43, endpoint 76246414337 + 282429536481 z. -/
def route68 : Chain :=
  ⟨⟨21371826237202, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21371826237202 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 2264832 (mod 8388608): B = 21373638176530 (mod 79164837199872), clock 43, endpoint 25417626212 + 94143178827 z. -/
def route69 : Chain :=
  ⟨⟨21373638176530, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21373638176530 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 2265217 (mod 8388608): B = 21377271492370 (mod 79164837199872), clock 43, endpoint 2824660775 + 10460353203 z. -/
def route70 : Chain :=
  ⟨⟨21377271492370, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21377271492370 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 2265389 (mod 8388608): B = 21378894688018 (mod 79164837199872), clock 43, endpoint 25423877279 + 94143178827 z. -/
def route71 : Chain :=
  ⟨⟨21378894688018, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21378894688018 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 2265424 (mod 8388608): B = 21379224989458 (mod 79164837199872), clock 43, endpoint 25424270075 + 94143178827 z. -/
def route72 : Chain :=
  ⟨⟨21379224989458, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21379224989458 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 2265453 (mod 8388608): B = 21379498667794 (mod 79164837199872), clock 43, endpoint 941651687 + 3486784401 z. -/
def route73 : Chain :=
  ⟨⟨21379498667794, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21379498667794 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 2265598 (mod 8388608): B = 21380867059474 (mod 79164837199872), clock 43, endpoint 25426222832 + 94143178827 z. -/
def route74 : Chain :=
  ⟨⟨21380867059474, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21380867059474 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 2266240 (mod 8388608): B = 21386925731602 (mod 79164837199872), clock 43, endpoint 76300283495 + 282429536481 z. -/
def route75 : Chain :=
  ⟨⟨21386925731602, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21386925731602 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 2266468 (mod 8388608): B = 21389077409554 (mod 79164837199872), clock 43, endpoint 25435986617 + 94143178827 z. -/
def route76 : Chain :=
  ⟨⟨21389077409554, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21389077409554 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 2266659 (mod 8388608): B = 21390879911698 (mod 79164837199872), clock 43, endpoint 228943171442 + 847288609443 z. -/
def route77 : Chain :=
  ⟨⟨21390879911698, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21390879911698 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 2267041 (mod 8388608): B = 21394484915986 (mod 79164837199872), clock 43, endpoint 76327251743 + 282429536481 z. -/
def route78 : Chain :=
  ⟨⟨21394484915986, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21394484915986 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 2267095 (mod 8388608): B = 21394994523922 (mod 79164837199872), clock 43, endpoint 25443023276 + 94143178827 z. -/
def route79 : Chain :=
  ⟨⟨21394994523922, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21394994523922 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 2267367 (mod 8388608): B = 21397561437970 (mod 79164837199872), clock 43, endpoint 8482025288 + 31381059609 z. -/
def route80 : Chain :=
  ⟨⟨21397561437970, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21397561437970 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 2267549 (mod 8388608): B = 21399279005458 (mod 79164837199872), clock 43, endpoint 25448118401 + 94143178827 z. -/
def route81 : Chain :=
  ⟨⟨21399279005458, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21399279005458 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 2267689 (mod 8388608): B = 21400600211218 (mod 79164837199872), clock 43, endpoint 25449689585 + 94143178827 z. -/
def route82 : Chain :=
  ⟨⟨21400600211218, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21400600211218 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 2268027 (mod 8388608): B = 21403789979410 (mod 79164837199872), clock 43, endpoint 76360448612 + 282429536481 z. -/
def route83 : Chain :=
  ⟨⟨21403789979410, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21403789979410 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 2268122 (mod 8388608): B = 21404686511890 (mod 79164837199872), clock 43, endpoint 76363647095 + 282429536481 z. -/
def route84 : Chain :=
  ⟨⟨21404686511890, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21404686511890 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 2268174 (mod 8388608): B = 21405177245458 (mod 79164837199872), clock 43, endpoint 25455132614 + 94143178827 z. -/
def route85 : Chain :=
  ⟨⟨21405177245458, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21405177245458 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 2268311 (mod 8388608): B = 21406470139666 (mod 79164837199872), clock 43, endpoint 229110031163 + 847288609443 z. -/
def route86 : Chain :=
  ⟨⟨21406470139666, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21406470139666 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 2268383 (mod 8388608): B = 21407149616914 (mod 79164837199872), clock 43, endpoint 25457478167 + 94143178827 z. -/
def route87 : Chain :=
  ⟨⟨21407149616914, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21407149616914 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 2268887 (mod 8388608): B = 21411905957650 (mod 79164837199872), clock 43, endpoint 229168209854 + 847288609443 z. -/
def route88 : Chain :=
  ⟨⟨21411905957650, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21411905957650 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 2269234 (mod 8388608): B = 21415180660498 (mod 79164837199872), clock 43, endpoint 76401086159 + 282429536481 z. -/
def route89 : Chain :=
  ⟨⟨21415180660498, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21415180660498 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 2269315 (mod 8388608): B = 21415945072402 (mod 79164837199872), clock 43, endpoint 76403813285 + 282429536481 z. -/
def route90 : Chain :=
  ⟨⟨21415945072402, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21415945072402 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 2269358 (mod 8388608): B = 21416350871314 (mod 79164837199872), clock 43, endpoint 25468420340 + 94143178827 z. -/
def route91 : Chain :=
  ⟨⟨21416350871314, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21416350871314 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 2269514 (mod 8388608): B = 21417823072018 (mod 79164837199872), clock 43, endpoint 76410513263 + 282429536481 z. -/
def route92 : Chain :=
  ⟨⟨21417823072018, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21417823072018 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 2269793 (mod 8388608): B = 21420456046354 (mod 79164837199872), clock 43, endpoint 76419906698 + 282429536481 z. -/
def route93 : Chain :=
  ⟨⟨21420456046354, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21420456046354 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 2269880 (mod 8388608): B = 21421277081362 (mod 79164837199872), clock 43, endpoint 25474278611 + 94143178827 z. -/
def route94 : Chain :=
  ⟨⟨21421277081362, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21421277081362 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 2270220 (mod 8388608): B = 21424485723922 (mod 79164837199872), clock 43, endpoint 76434283028 + 282429536481 z. -/
def route95 : Chain :=
  ⟨⟨21424485723922, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21424485723922 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 2270439 (mod 8388608): B = 21426552467218 (mod 79164837199872), clock 43, endpoint 25480552124 + 94143178827 z. -/
def route96 : Chain :=
  ⟨⟨21426552467218, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21426552467218 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 2270670 (mod 8388608): B = 21428732456722 (mod 79164837199872), clock 43, endpoint 2831460509 + 10460353203 z. -/
def route97 : Chain :=
  ⟨⟨21428732456722, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21428732456722 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 2270891 (mod 8388608): B = 21430818074386 (mod 79164837199872), clock 43, endpoint 25485624803 + 94143178827 z. -/
def route98 : Chain :=
  ⟨⟨21430818074386, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21430818074386 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 2271031 (mod 8388608): B = 21432139280146 (mod 79164837199872), clock 43, endpoint 25487195987 + 94143178827 z. -/
def route99 : Chain :=
  ⟨⟨21432139280146, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21432139280146 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 2271131 (mod 8388608): B = 21433082998546 (mod 79164837199872), clock 43, endpoint 229394864342 + 847288609443 z. -/
def route100 : Chain :=
  ⟨⟨21433082998546, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21433082998546 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 2271891 (mod 8388608): B = 21440255258386 (mod 79164837199872), clock 43, endpoint 76490542631 + 282429536481 z. -/
def route101 : Chain :=
  ⟨⟨21440255258386, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21440255258386 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 2271953 (mod 8388608): B = 21440840363794 (mod 79164837199872), clock 43, endpoint 76492630061 + 282429536481 z. -/
def route102 : Chain :=
  ⟨⟨21440840363794, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21440840363794 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 2271970 (mod 8388608): B = 21441000795922 (mod 79164837199872), clock 43, endpoint 25497734141 + 94143178827 z. -/
def route103 : Chain :=
  ⟨⟨21441000795922, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21441000795922 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 2272454 (mod 8388608): B = 21445568392978 (mod 79164837199872), clock 43, endpoint 229528493525 + 847288609443 z. -/
def route104 : Chain :=
  ⟨⟨21445568392978, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21445568392978 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 2272619 (mod 8388608): B = 21447125528338 (mod 79164837199872), clock 43, endpoint 8501672567 + 31381059609 z. -/
def route105 : Chain :=
  ⟨⟨21447125528338, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21447125528338 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 2272665 (mod 8388608): B = 21447559638802 (mod 79164837199872), clock 43, endpoint 25505533946 + 94143178827 z. -/
def route106 : Chain :=
  ⟨⟨21447559638802, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21447559638802 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 2272700 (mod 8388608): B = 21447889940242 (mod 79164837199872), clock 43, endpoint 25505926742 + 94143178827 z. -/
def route107 : Chain :=
  ⟨⟨21447889940242, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21447889940242 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 2272735 (mod 8388608): B = 21448220241682 (mod 79164837199872), clock 43, endpoint 25506319538 + 94143178827 z. -/
def route108 : Chain :=
  ⟨⟨21448220241682, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21448220241682 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 2273259 (mod 8388608): B = 21453165326098 (mod 79164837199872), clock 43, endpoint 25512200255 + 94143178827 z. -/
def route109 : Chain :=
  ⟨⟨21453165326098, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21453165326098 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 2273747 (mod 8388608): B = 21457770671890 (mod 79164837199872), clock 43, endpoint 688977277697 + 2541865828329 z. -/
def route110 : Chain :=
  ⟨⟨21457770671890, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21457770671890 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 2274567 (mod 8388608): B = 21465509162770 (mod 79164837199872), clock 43, endpoint 76580638805 + 282429536481 z. -/
def route111 : Chain :=
  ⟨⟨21465509162770, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21465509162770 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 2275152 (mod 8388608): B = 21471029915410 (mod 79164837199872), clock 43, endpoint 76600334711 + 282429536481 z. -/
def route112 : Chain :=
  ⟨⟨21471029915410, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21471029915410 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 2275204 (mod 8388608): B = 21471520648978 (mod 79164837199872), clock 43, endpoint 229806256376 + 847288609443 z. -/
def route113 : Chain :=
  ⟨⟨21471520648978, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21471520648978 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 2275782 (mod 8388608): B = 21476975341330 (mod 79164837199872), clock 43, endpoint 76621545692 + 282429536481 z. -/
def route114 : Chain :=
  ⟨⟨21476975341330, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21476975341330 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 2276840 (mod 8388608): B = 21486959882002 (mod 79164837199872), clock 43, endpoint 229971500021 + 847288609443 z. -/
def route115 : Chain :=
  ⟨⟨21486959882002, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21486959882002 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 2276881 (mod 8388608): B = 21487346806546 (mod 79164837199872), clock 43, endpoint 76658547071 + 282429536481 z. -/
def route116 : Chain :=
  ⟨⟨21487346806546, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21487346806546 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 2277190 (mod 8388608): B = 21490262896402 (mod 79164837199872), clock 43, endpoint 25556316851 + 94143178827 z. -/
def route117 : Chain :=
  ⟨⟨21490262896402, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21490262896402 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 2277252 (mod 8388608): B = 21490848001810 (mod 79164837199872), clock 43, endpoint 76671037982 + 282429536481 z. -/
def route118 : Chain :=
  ⟨⟨21490848001810, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21490848001810 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 2277524 (mod 8388608): B = 21493414915858 (mod 79164837199872), clock 43, endpoint 230040587216 + 847288609443 z. -/
def route119 : Chain :=
  ⟨⟨21493414915858, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21493414915858 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 2278097 (mod 8388608): B = 21498822422290 (mod 79164837199872), clock 43, endpoint 25566495878 + 94143178827 z. -/
def route120 : Chain :=
  ⟨⟨21498822422290, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21498822422290 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 2278479 (mod 8388608): B = 21502427426578 (mod 79164837199872), clock 43, endpoint 25570782965 + 94143178827 z. -/
def route121 : Chain :=
  ⟨⟨21502427426578, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21502427426578 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 2278494 (mod 8388608): B = 21502568984338 (mod 79164837199872), clock 43, endpoint 76712853917 + 282429536481 z. -/
def route122 : Chain :=
  ⟨⟨21502568984338, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21502568984338 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 2278616 (mod 8388608): B = 21503720320786 (mod 79164837199872), clock 43, endpoint 230150884322 + 847288609443 z. -/
def route123 : Chain :=
  ⟨⟨21503720320786, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21503720320786 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 2278689 (mod 8388608): B = 21504409235218 (mod 79164837199872), clock 43, endpoint 25573139741 + 94143178827 z. -/
def route124 : Chain :=
  ⟨⟨21504409235218, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21504409235218 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 2278781 (mod 8388608): B = 21505277456146 (mod 79164837199872), clock 43, endpoint 8524724078 + 31381059609 z. -/
def route125 : Chain :=
  ⟨⟨21505277456146, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21505277456146 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 2278888 (mod 8388608): B = 21506287234834 (mod 79164837199872), clock 43, endpoint 76726119197 + 282429536481 z. -/
def route126 : Chain :=
  ⟨⟨21506287234834, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21506287234834 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 2278958 (mod 8388608): B = 21506947837714 (mod 79164837199872), clock 43, endpoint 76728475973 + 282429536481 z. -/
def route127 : Chain :=
  ⟨⟨21506947837714, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21506947837714 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 2279341 (mod 8388608): B = 21510562279186 (mod 79164837199872), clock 43, endpoint 8526818990 + 31381059609 z. -/
def route128 : Chain :=
  ⟨⟨21510562279186, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21510562279186 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 2279400 (mod 8388608): B = 21511119073042 (mod 79164837199872), clock 43, endpoint 230230071983 + 847288609443 z. -/
def route129 : Chain :=
  ⟨⟨21511119073042, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21511119073042 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 2279650 (mod 8388608): B = 21513478369042 (mod 79164837199872), clock 43, endpoint 8527974932 + 31381059609 z. -/
def route130 : Chain :=
  ⟨⟨21513478369042, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21513478369042 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 2280576 (mod 8388608): B = 21522217201426 (mod 79164837199872), clock 43, endpoint 230348853479 + 847288609443 z. -/
def route131 : Chain :=
  ⟨⟨21522217201426, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21522217201426 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 2280783 (mod 8388608): B = 21524170698514 (mod 79164837199872), clock 43, endpoint 25596640163 + 94143178827 z. -/
def route132 : Chain :=
  ⟨⟨21524170698514, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21524170698514 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 2280939 (mod 8388608): B = 21525642899218 (mod 79164837199872), clock 43, endpoint 8532796970 + 31381059609 z. -/
def route133 : Chain :=
  ⟨⟨21525642899218, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21525642899218 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 2281054 (mod 8388608): B = 21526728175378 (mod 79164837199872), clock 43, endpoint 25599681524 + 94143178827 z. -/
def route134 : Chain :=
  ⟨⟨21526728175378, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21526728175378 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 2281296 (mod 8388608): B = 21529011973906 (mod 79164837199872), clock 43, endpoint 230421576845 + 847288609443 z. -/
def route135 : Chain :=
  ⟨⟨21529011973906, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21529011973906 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 2281522 (mod 8388608): B = 21531144777490 (mod 79164837199872), clock 43, endpoint 691333211702 + 2541865828329 z. -/
def route136 : Chain :=
  ⟨⟨21531144777490, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21531144777490 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 2281864 (mod 8388608): B = 21534372294418 (mod 79164837199872), clock 43, endpoint 230478947498 + 847288609443 z. -/
def route137 : Chain :=
  ⟨⟨21534372294418, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21534372294418 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 2282090 (mod 8388608): B = 21536505098002 (mod 79164837199872), clock 43, endpoint 2845700921 + 10460353203 z. -/
def route138 : Chain :=
  ⟨⟨21536505098002, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21536505098002 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 2282203 (mod 8388608): B = 21537571499794 (mod 79164837199872), clock 43, endpoint 25612576454 + 94143178827 z. -/
def route139 : Chain :=
  ⟨⟨21537571499794, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21537571499794 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 2282439 (mod 8388608): B = 21539798675218 (mod 79164837199872), clock 43, endpoint 76845675062 + 282429536481 z. -/
def route140 : Chain :=
  ⟨⟨21539798675218, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21539798675218 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 2282553 (mod 8388608): B = 21540874514194 (mod 79164837199872), clock 43, endpoint 25616504414 + 94143178827 z. -/
def route141 : Chain :=
  ⟨⟨21540874514194, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21540874514194 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 2282683 (mod 8388608): B = 21542101348114 (mod 79164837199872), clock 43, endpoint 76853890109 + 282429536481 z. -/
def route142 : Chain :=
  ⟨⟨21542101348114, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21542101348114 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 2282950 (mod 8388608): B = 21544621076242 (mod 79164837199872), clock 43, endpoint 76862879525 + 282429536481 z. -/
def route143 : Chain :=
  ⟨⟨21544621076242, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21544621076242 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 2283517 (mod 8388608): B = 21549971959570 (mod 79164837199872), clock 43, endpoint 8542441046 + 31381059609 z. -/
def route144 : Chain :=
  ⟨⟨21549971959570, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21549971959570 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 2283549 (mod 8388608): B = 21550273949458 (mod 79164837199872), clock 43, endpoint 8542560755 + 31381059609 z. -/
def route145 : Chain :=
  ⟨⟨21550273949458, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21550273949458 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 2283584 (mod 8388608): B = 21550604250898 (mod 79164837199872), clock 43, endpoint 8542691687 + 31381059609 z. -/
def route146 : Chain :=
  ⟨⟨21550604250898, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21550604250898 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 2283700 (mod 8388608): B = 21551698964242 (mod 79164837199872), clock 43, endpoint 25629376898 + 94143178827 z. -/
def route147 : Chain :=
  ⟨⟨21551698964242, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21551698964242 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 2283794 (mod 8388608): B = 21552586059538 (mod 79164837199872), clock 43, endpoint 8543477279 + 31381059609 z. -/
def route148 : Chain :=
  ⟨⟨21552586059538, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21552586059538 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 2283839 (mod 8388608): B = 21553010732818 (mod 79164837199872), clock 43, endpoint 25630936859 + 94143178827 z. -/
def route149 : Chain :=
  ⟨⟨21553010732818, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21553010732818 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 2283982 (mod 8388608): B = 21554360250130 (mod 79164837199872), clock 43, endpoint 25632541712 + 94143178827 z. -/
def route150 : Chain :=
  ⟨⟨21554360250130, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21554360250130 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 2284071 (mod 8388608): B = 21555200159506 (mod 79164837199872), clock 43, endpoint 8544513512 + 31381059609 z. -/
def route151 : Chain :=
  ⟨⟨21555200159506, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21555200159506 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 2284781 (mod 8388608): B = 21561900560146 (mod 79164837199872), clock 43, endpoint 25641508682 + 94143178827 z. -/
def route152 : Chain :=
  ⟨⟨21561900560146, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21561900560146 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 2284946 (mod 8388608): B = 21563457695506 (mod 79164837199872), clock 43, endpoint 8547786812 + 31381059609 z. -/
def route153 : Chain :=
  ⟨⟨21563457695506, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21563457695506 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 2285050 (mod 8388608): B = 21564439162642 (mod 79164837199872), clock 43, endpoint 2849391956 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨21564439162642, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21564439162642 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 2285198 (mod 8388608): B = 21565835865874 (mod 79164837199872), clock 43, endpoint 25646188565 + 94143178827 z. -/
def route155 : Chain :=
  ⟨⟨21565835865874, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21565835865874 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 2285255 (mod 8388608): B = 21566373785362 (mod 79164837199872), clock 43, endpoint 8548942754 + 31381059609 z. -/
def route156 : Chain :=
  ⟨⟨21566373785362, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21566373785362 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 2285405 (mod 8388608): B = 21567789362962 (mod 79164837199872), clock 43, endpoint 230836605050 + 847288609443 z. -/
def route157 : Chain :=
  ⟨⟨21567789362962, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21567789362962 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 2285952 (mod 8388608): B = 21572951502610 (mod 79164837199872), clock 43, endpoint 8551550171 + 31381059609 z. -/
def route158 : Chain :=
  ⟨⟨21572951502610, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21572951502610 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 2286094 (mod 8388608): B = 21574291582738 (mod 79164837199872), clock 43, endpoint 76968732422 + 282429536481 z. -/
def route159 : Chain :=
  ⟨⟨21574291582738, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21574291582738 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 2286779 (mod 8388608): B = 21580756053778 (mod 79164837199872), clock 43, endpoint 76991795156 + 282429536481 z. -/
def route160 : Chain :=
  ⟨⟨21580756053778, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21580756053778 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 2286866 (mod 8388608): B = 21581577088786 (mod 79164837199872), clock 43, endpoint 2078857555877 + 7625597484987 z. -/
def route161 : Chain :=
  ⟨⟨21581577088786, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21581577088786 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 2286976 (mod 8388608): B = 21582615179026 (mod 79164837199872), clock 43, endpoint 76998427796 + 282429536481 z. -/
def route162 : Chain :=
  ⟨⟨21582615179026, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21582615179026 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 2287970 (mod 8388608): B = 21591995739922 (mod 79164837199872), clock 43, endpoint 8559099335 + 31381059609 z. -/
def route163 : Chain :=
  ⟨⟨21591995739922, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21591995739922 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 2288174 (mod 8388608): B = 21593920925458 (mod 79164837199872), clock 43, endpoint 77038762331 + 282429536481 z. -/
def route164 : Chain :=
  ⟨⟨21593920925458, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21593920925458 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 2288531 (mod 8388608): B = 21597290000146 (mod 79164837199872), clock 43, endpoint 77050781885 + 282429536481 z. -/
def route165 : Chain :=
  ⟨⟨21597290000146, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21597290000146 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 2288713 (mod 8388608): B = 21599007567634 (mod 79164837199872), clock 43, endpoint 25685636501 + 94143178827 z. -/
def route166 : Chain :=
  ⟨⟨21599007567634, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21599007567634 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 2288844 (mod 8388608): B = 21600243838738 (mod 79164837199872), clock 43, endpoint 77061320039 + 282429536481 z. -/
def route167 : Chain :=
  ⟨⟨21600243838738, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21600243838738 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 2289006 (mod 8388608): B = 21601772662546 (mod 79164837199872), clock 43, endpoint 693600968621 + 2541865828329 z. -/
def route168 : Chain :=
  ⟨⟨21601772662546, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21601772662546 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 2289119 (mod 8388608): B = 21602839064338 (mod 79164837199872), clock 43, endpoint 8563397645 + 31381059609 z. -/
def route169 : Chain :=
  ⟨⟨21602839064338, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21602839064338 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 2289202 (mod 8388608): B = 21603622350610 (mod 79164837199872), clock 43, endpoint 25691124422 + 94143178827 z. -/
def route170 : Chain :=
  ⟨⟨21603622350610, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21603622350610 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 2289390 (mod 8388608): B = 21605396541202 (mod 79164837199872), clock 43, endpoint 77079702890 + 282429536481 z. -/
def route171 : Chain :=
  ⟨⟨21605396541202, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21605396541202 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 2289634 (mod 8388608): B = 21607699214098 (mod 79164837199872), clock 43, endpoint 77087917937 + 282429536481 z. -/
def route172 : Chain :=
  ⟨⟨21607699214098, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21607699214098 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 2289778 (mod 8388608): B = 21609058168594 (mod 79164837199872), clock 43, endpoint 231278298482 + 847288609443 z. -/
def route173 : Chain :=
  ⟨⟨21609058168594, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21609058168594 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 2289862 (mod 8388608): B = 21609850892050 (mod 79164837199872), clock 43, endpoint 25698531431 + 94143178827 z. -/
def route174 : Chain :=
  ⟨⟨21609850892050, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21609850892050 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 2290025 (mod 8388608): B = 21611389153042 (mod 79164837199872), clock 43, endpoint 2855595638 + 10460353203 z. -/
def route175 : Chain :=
  ⟨⟨21611389153042, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21611389153042 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 2290144 (mod 8388608): B = 21612512177938 (mod 79164837199872), clock 43, endpoint 77105088731 + 282429536481 z. -/
def route176 : Chain :=
  ⟨⟨21612512177938, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21612512177938 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 2290768 (mod 8388608): B = 21618400980754 (mod 79164837199872), clock 43, endpoint 25708699235 + 94143178827 z. -/
def route177 : Chain :=
  ⟨⟨21618400980754, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21618400980754 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 2290906 (mod 8388608): B = 21619703312146 (mod 79164837199872), clock 43, endpoint 25710247973 + 94143178827 z. -/
def route178 : Chain :=
  ⟨⟨21619703312146, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21619703312146 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 2291873 (mod 8388608): B = 21628829069074 (mod 79164837199872), clock 43, endpoint 77163301091 + 282429536481 z. -/
def route179 : Chain :=
  ⟨⟨21628829069074, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21628829069074 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 2291951 (mod 8388608): B = 21629565169426 (mod 79164837199872), clock 43, endpoint 25721975738 + 94143178827 z. -/
def route180 : Chain :=
  ⟨⟨21629565169426, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21629565169426 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 2291985 (mod 8388608): B = 21629886033682 (mod 79164837199872), clock 43, endpoint 25722357311 + 94143178827 z. -/
def route181 : Chain :=
  ⟨⟨21629886033682, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21629886033682 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 2291988 (mod 8388608): B = 21629914345234 (mod 79164837199872), clock 43, endpoint 694504556426 + 2541865828329 z. -/
def route182 : Chain :=
  ⟨⟨21629914345234, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21629914345234 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 2292020 (mod 8388608): B = 21630216335122 (mod 79164837199872), clock 43, endpoint 25722750107 + 94143178827 z. -/
def route183 : Chain :=
  ⟨⟨21630216335122, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21630216335122 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 2292052 (mod 8388608): B = 21630518325010 (mod 79164837199872), clock 43, endpoint 231507983108 + 847288609443 z. -/
def route184 : Chain :=
  ⟨⟨21630518325010, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21630518325010 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 2292431 (mod 8388608): B = 21634095017746 (mod 79164837199872), clock 43, endpoint 77182087961 + 282429536481 z. -/
def route185 : Chain :=
  ⟨⟨21634095017746, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21634095017746 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 2292601 (mod 8388608): B = 21635699339026 (mod 79164837199872), clock 43, endpoint 8576423507 + 31381059609 z. -/
def route186 : Chain :=
  ⟨⟨21635699339026, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21635699339026 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 2293064 (mod 8388608): B = 21640068755218 (mod 79164837199872), clock 43, endpoint 25734466649 + 94143178827 z. -/
def route187 : Chain :=
  ⟨⟨21640068755218, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21640068755218 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 2293136 (mod 8388608): B = 21640748232466 (mod 79164837199872), clock 43, endpoint 25735274687 + 94143178827 z. -/
def route188 : Chain :=
  ⟨⟨21640748232466, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21640748232466 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 2293610 (mod 8388608): B = 21645221457682 (mod 79164837199872), clock 43, endpoint 8580198089 + 31381059609 z. -/
def route189 : Chain :=
  ⟨⟨21645221457682, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21645221457682 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 2293615 (mod 8388608): B = 21645268643602 (mod 79164837199872), clock 43, endpoint 2860072265 + 10460353203 z. -/
def route190 : Chain :=
  ⟨⟨21645268643602, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21645268643602 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 2293623 (mod 8388608): B = 21645344141074 (mod 79164837199872), clock 43, endpoint 25740740162 + 94143178827 z. -/
def route191 : Chain :=
  ⟨⟨21645344141074, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21645344141074 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 2293656 (mod 8388608): B = 21645655568146 (mod 79164837199872), clock 43, endpoint 25741110512 + 94143178827 z. -/
def route192 : Chain :=
  ⟨⟨21645655568146, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21645655568146 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 2293892 (mod 8388608): B = 21647882743570 (mod 79164837199872), clock 43, endpoint 77231277236 + 282429536481 z. -/
def route193 : Chain :=
  ⟨⟨21647882743570, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21647882743570 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 2294020 (mod 8388608): B = 21649090703122 (mod 79164837199872), clock 43, endpoint 77235586769 + 282429536481 z. -/
def route194 : Chain :=
  ⟨⟨21649090703122, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21649090703122 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 2294237 (mod 8388608): B = 21651138572050 (mod 79164837199872), clock 43, endpoint 8582543642 + 31381059609 z. -/
def route195 : Chain :=
  ⟨⟨21651138572050, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21651138572050 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 2294361 (mod 8388608): B = 21652308782866 (mod 79164837199872), clock 43, endpoint 25749022547 + 94143178827 z. -/
def route196 : Chain :=
  ⟨⟨21652308782866, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21652308782866 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 2294739 (mod 8388608): B = 21655876038418 (mod 79164837199872), clock 43, endpoint 77259794222 + 282429536481 z. -/
def route197 : Chain :=
  ⟨⟨21655876038418, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21655876038418 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 2295391 (mod 8388608): B = 21662029082386 (mod 79164837199872), clock 43, endpoint 2862286886 + 10460353203 z. -/
def route198 : Chain :=
  ⟨⟨21662029082386, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21662029082386 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 2295458 (mod 8388608): B = 21662661373714 (mod 79164837199872), clock 43, endpoint 2862370433 + 10460353203 z. -/
def route199 : Chain :=
  ⟨⟨21662661373714, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21662661373714 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 2295467 (mod 8388608): B = 21662746308370 (mod 79164837199872), clock 43, endpoint 25761434897 + 94143178827 z. -/
def route200 : Chain :=
  ⟨⟨21662746308370, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21662746308370 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 2295547 (mod 8388608): B = 21663501283090 (mod 79164837199872), clock 43, endpoint 695582983322 + 2541865828329 z. -/
def route201 : Chain :=
  ⟨⟨21663501283090, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21663501283090 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 2295587 (mod 8388608): B = 21663878770450 (mod 79164837199872), clock 43, endpoint 77288344877 + 282429536481 z. -/
def route202 : Chain :=
  ⟨⟨21663878770450, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21663878770450 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 2295607 (mod 8388608): B = 21664067514130 (mod 79164837199872), clock 43, endpoint 25763006081 + 94143178827 z. -/
def route203 : Chain :=
  ⟨⟨21664067514130, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21664067514130 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 2296093 (mod 8388608): B = 21668653985554 (mod 79164837199872), clock 43, endpoint 25768460333 + 94143178827 z. -/
def route204 : Chain :=
  ⟨⟨21668653985554, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21668653985554 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 2296255 (mod 8388608): B = 21670182809362 (mod 79164837199872), clock 43, endpoint 8590092806 + 31381059609 z. -/
def route205 : Chain :=
  ⟨⟨21670182809362, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21670182809362 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 2296537 (mod 8388608): B = 21672844095250 (mod 79164837199872), clock 43, endpoint 2863715915 + 10460353203 z. -/
def route206 : Chain :=
  ⟨⟨21672844095250, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21672844095250 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 2296882 (mod 8388608): B = 21676099923730 (mod 79164837199872), clock 43, endpoint 8592438359 + 31381059609 z. -/
def route207 : Chain :=
  ⟨⟨21676099923730, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21676099923730 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 2297582 (mod 8388608): B = 21682705952530 (mod 79164837199872), clock 43, endpoint 77355512984 + 282429536481 z. -/
def route208 : Chain :=
  ⟨⟨21682705952530, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21682705952530 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 2298075 (mod 8388608): B = 21687358484242 (mod 79164837199872), clock 43, endpoint 232116334256 + 847288609443 z. -/
def route209 : Chain :=
  ⟨⟨21687358484242, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21687358484242 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 2298216 (mod 8388608): B = 21688689127186 (mod 79164837199872), clock 43, endpoint 25792286213 + 94143178827 z. -/
def route210 : Chain :=
  ⟨⟨21688689127186, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21688689127186 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 2298324 (mod 8388608): B = 21689708343058 (mod 79164837199872), clock 43, endpoint 696424453253 + 2541865828329 z. -/
def route211 : Chain :=
  ⟨⟨21689708343058, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21689708343058 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 2298487 (mod 8388608): B = 21691246604050 (mod 79164837199872), clock 43, endpoint 77385982727 + 282429536481 z. -/
def route212 : Chain :=
  ⟨⟨21691246604050, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21691246604050 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 2299347 (mod 8388608): B = 21699362582290 (mod 79164837199872), clock 43, endpoint 232244812199 + 847288609443 z. -/
def route213 : Chain :=
  ⟨⟨21699362582290, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21699362582290 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 2299495 (mod 8388608): B = 21700759285522 (mod 79164837199872), clock 43, endpoint 8602213367 + 31381059609 z. -/
def route214 : Chain :=
  ⟨⟨21700759285522, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21700759285522 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 2299993 (mod 8388608): B = 21705459003154 (mod 79164837199872), clock 43, endpoint 2868025448 + 10460353203 z. -/
def route215 : Chain :=
  ⟨⟨21705459003154, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21705459003154 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 2300136 (mod 8388608): B = 21706808520466 (mod 79164837199872), clock 43, endpoint 232324504886 + 847288609443 z. -/
def route216 : Chain :=
  ⟨⟨21706808520466, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21706808520466 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 2300270 (mod 8388608): B = 21708073103122 (mod 79164837199872), clock 43, endpoint 25815337724 + 94143178827 z. -/
def route217 : Chain :=
  ⟨⟨21708073103122, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21708073103122 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 2300399 (mod 8388608): B = 21709290499858 (mod 79164837199872), clock 43, endpoint 8605595153 + 31381059609 z. -/
def route218 : Chain :=
  ⟨⟨21709290499858, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21709290499858 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 2300607 (mod 8388608): B = 21711253434130 (mod 79164837199872), clock 43, endpoint 8606373263 + 31381059609 z. -/
def route219 : Chain :=
  ⟨⟨21711253434130, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21711253434130 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 2300705 (mod 8388608): B = 21712178278162 (mod 79164837199872), clock 43, endpoint 77460658850 + 282429536481 z. -/
def route220 : Chain :=
  ⟨⟨21712178278162, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21712178278162 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 2301106 (mod 8388608): B = 21715962588946 (mod 79164837199872), clock 43, endpoint 25824719936 + 94143178827 z. -/
def route221 : Chain :=
  ⟨⟨21715962588946, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21715962588946 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 2301965 (mod 8388608): B = 21724069130002 (mod 79164837199872), clock 43, endpoint 8611453424 + 31381059609 z. -/
def route222 : Chain :=
  ⟨⟨21724069130002, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21724069130002 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 2302078 (mod 8388608): B = 21725135531794 (mod 79164837199872), clock 43, endpoint 232520655962 + 847288609443 z. -/
def route223 : Chain :=
  ⟨⟨21725135531794, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21725135531794 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 2302105 (mod 8388608): B = 21725390335762 (mod 79164837199872), clock 43, endpoint 8611977152 + 31381059609 z. -/
def route224 : Chain :=
  ⟨⟨21725390335762, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21725390335762 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 2302113 (mod 8388608): B = 21725465833234 (mod 79164837199872), clock 43, endpoint 232524191126 + 847288609443 z. -/
def route225 : Chain :=
  ⟨⟨21725465833234, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21725465833234 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 2302143 (mod 8388608): B = 21725748948754 (mod 79164837199872), clock 43, endpoint 8612119307 + 31381059609 z. -/
def route226 : Chain :=
  ⟨⟨21725748948754, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21725748948754 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 2302832 (mod 8388608): B = 21732251168530 (mod 79164837199872), clock 43, endpoint 232596813485 + 847288609443 z. -/
def route227 : Chain :=
  ⟨⟨21732251168530, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21732251168530 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 2303079 (mod 8388608): B = 21734582152978 (mod 79164837199872), clock 43, endpoint 8615620802 + 31381059609 z. -/
def route228 : Chain :=
  ⟨⟨21734582152978, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21734582152978 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 2303454 (mod 8388608): B = 21738121096978 (mod 79164837199872), clock 43, endpoint 77553212798 + 282429536481 z. -/
def route229 : Chain :=
  ⟨⟨21738121096978, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21738121096978 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 2303455 (mod 8388608): B = 21738130534162 (mod 79164837199872), clock 43, endpoint 77553246467 + 282429536481 z. -/
def route230 : Chain :=
  ⟨⟨21738130534162, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21738130534162 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 2303531 (mod 8388608): B = 21738847760146 (mod 79164837199872), clock 43, endpoint 8617311695 + 31381059609 z. -/
def route231 : Chain :=
  ⟨⟨21738847760146, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21738847760146 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 2303764 (mod 8388608): B = 21741046624018 (mod 79164837199872), clock 43, endpoint 232690949840 + 847288609443 z. -/
def route232 : Chain :=
  ⟨⟨21741046624018, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21741046624018 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 2303890 (mod 8388608): B = 21742235709202 (mod 79164837199872), clock 43, endpoint 8618654684 + 31381059609 z. -/
def route233 : Chain :=
  ⟨⟨21742235709202, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21742235709202 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 2304022 (mod 8388608): B = 21743481417490 (mod 79164837199872), clock 43, endpoint 77572336349 + 282429536481 z. -/
def route234 : Chain :=
  ⟨⟨21743481417490, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21743481417490 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 2304034 (mod 8388608): B = 21743594663698 (mod 79164837199872), clock 43, endpoint 25857580124 + 94143178827 z. -/
def route235 : Chain :=
  ⟨⟨21743594663698, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21743594663698 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 2304046 (mod 8388608): B = 21743707909906 (mod 79164837199872), clock 43, endpoint 77573144387 + 282429536481 z. -/
def route236 : Chain :=
  ⟨⟨21743707909906, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21743707909906 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 2304123 (mod 8388608): B = 21744434573074 (mod 79164837199872), clock 43, endpoint 8619526316 + 31381059609 z. -/
def route237 : Chain :=
  ⟨⟨21744434573074, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21744434573074 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 2304233 (mod 8388608): B = 21745472663314 (mod 79164837199872), clock 43, endpoint 2873312606 + 10460353203 z. -/
def route238 : Chain :=
  ⟨⟨21745472663314, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21745472663314 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 2304254 (mod 8388608): B = 21745670844178 (mod 79164837199872), clock 43, endpoint 698221326395 + 2541865828329 z. -/
def route239 : Chain :=
  ⟨⟨21745670844178, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21745670844178 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 2304534 (mod 8388608): B = 21748313255698 (mod 79164837199872), clock 43, endpoint 77589574481 + 282429536481 z. -/
def route240 : Chain :=
  ⟨⟨21748313255698, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21748313255698 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 2304585 (mod 8388608): B = 21748794552082 (mod 79164837199872), clock 43, endpoint 232773874679 + 847288609443 z. -/
def route241 : Chain :=
  ⟨⟨21748794552082, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21748794552082 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 2304749 (mod 8388608): B = 21750342250258 (mod 79164837199872), clock 43, endpoint 2873956043 + 10460353203 z. -/
def route242 : Chain :=
  ⟨⟨21750342250258, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21750342250258 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 2304756 (mod 8388608): B = 21750408310546 (mod 79164837199872), clock 43, endpoint 698373439427 + 2541865828329 z. -/
def route243 : Chain :=
  ⟨⟨21750408310546, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21750408310546 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 2304916 (mod 8388608): B = 21751918259986 (mod 79164837199872), clock 43, endpoint 77602435742 + 282429536481 z. -/
def route244 : Chain :=
  ⟨⟨21751918259986, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21751918259986 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 2305310 (mod 8388608): B = 21755636510482 (mod 79164837199872), clock 43, endpoint 77615701022 + 282429536481 z. -/
def route245 : Chain :=
  ⟨⟨21755636510482, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21755636510482 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 2305389 (mod 8388608): B = 21756382048018 (mod 79164837199872), clock 43, endpoint 8624262314 + 31381059609 z. -/
def route246 : Chain :=
  ⟨⟨21756382048018, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21756382048018 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 2305858 (mod 8388608): B = 21760808087314 (mod 79164837199872), clock 43, endpoint 77634151211 + 282429536481 z. -/
def route247 : Chain :=
  ⟨⟨21760808087314, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21760808087314 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 2307056 (mod 8388608): B = 21772113833746 (mod 79164837199872), clock 43, endpoint 233023457225 + 847288609443 z. -/
def route248 : Chain :=
  ⟨⟨21772113833746, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21772113833746 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 2307127 (mod 8388608): B = 21772783873810 (mod 79164837199872), clock 43, endpoint 8630764022 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨21772783873810, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21772783873810 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 2307300 (mod 8388608): B = 21774416506642 (mod 79164837199872), clock 43, endpoint 233048102366 + 847288609443 z. -/
def route250 : Chain :=
  ⟨⟨21774416506642, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21774416506642 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 2307309 (mod 8388608): B = 21774501441298 (mod 79164837199872), clock 43, endpoint 25894334603 + 94143178827 z. -/
def route251 : Chain :=
  ⟨⟨21774501441298, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21774501441298 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 2307389 (mod 8388608): B = 21775256416018 (mod 79164837199872), clock 43, endpoint 77685697262 + 282429536481 z. -/
def route252 : Chain :=
  ⟨⟨21775256416018, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21775256416018 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 2308048 (mod 8388608): B = 21781475520274 (mod 79164837199872), clock 43, endpoint 699370961582 + 2541865828329 z. -/
def route253 : Chain :=
  ⟨⟨21781475520274, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21781475520274 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 2308267 (mod 8388608): B = 21783542263570 (mod 79164837199872), clock 43, endpoint 8635028663 + 31381059609 z. -/
def route254 : Chain :=
  ⟨⟨21783542263570, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21783542263570 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 2308339 (mod 8388608): B = 21784221740818 (mod 79164837199872), clock 43, endpoint 77717682074 + 282429536481 z. -/
def route255 : Chain :=
  ⟨⟨21784221740818, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21784221740818 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 2308414 (mod 8388608): B = 21784929529618 (mod 79164837199872), clock 43, endpoint 233160621572 + 847288609443 z. -/
def route256 : Chain :=
  ⟨⟨21784929529618, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21784929529618 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 2308452 (mod 8388608): B = 21785288142610 (mod 79164837199872), clock 43, endpoint 25907162195 + 94143178827 z. -/
def route257 : Chain :=
  ⟨⟨21785288142610, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21785288142610 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 2308594 (mod 8388608): B = 21786628222738 (mod 79164837199872), clock 43, endpoint 77726267471 + 282429536481 z. -/
def route258 : Chain :=
  ⟨⟨21786628222738, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21786628222738 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 2308850 (mod 8388608): B = 21789044141842 (mod 79164837199872), clock 43, endpoint 77734886537 + 282429536481 z. -/
def route259 : Chain :=
  ⟨⟨21789044141842, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21789044141842 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 2309000 (mod 8388608): B = 21790459719442 (mod 79164837199872), clock 43, endpoint 77739936770 + 282429536481 z. -/
def route260 : Chain :=
  ⟨⟨21790459719442, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21790459719442 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 2309574 (mod 8388608): B = 21795876663058 (mod 79164837199872), clock 43, endpoint 233277786992 + 847288609443 z. -/
def route261 : Chain :=
  ⟨⟨21795876663058, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21795876663058 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 2309625 (mod 8388608): B = 21796357959442 (mod 79164837199872), clock 43, endpoint 960012092 + 3486784401 z. -/
def route262 : Chain :=
  ⟨⟨21796357959442, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21796357959442 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 2309833 (mod 8388608): B = 21798320893714 (mod 79164837199872), clock 43, endpoint 8640886934 + 31381059609 z. -/
def route263 : Chain :=
  ⟨⟨21798320893714, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21798320893714 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 2310279 (mod 8388608): B = 21802529877778 (mod 79164837199872), clock 43, endpoint 77782998431 + 282429536481 z. -/
def route264 : Chain :=
  ⟨⟨21802529877778, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21802529877778 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 2310288 (mod 8388608): B = 21802614812434 (mod 79164837199872), clock 43, endpoint 77783301443 + 282429536481 z. -/
def route265 : Chain :=
  ⟨⟨21802614812434, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21802614812434 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 2310296 (mod 8388608): B = 21802690309906 (mod 79164837199872), clock 43, endpoint 25927856930 + 94143178827 z. -/
def route266 : Chain :=
  ⟨⟨21802690309906, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21802690309906 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 2310626 (mod 8388608): B = 21805804580626 (mod 79164837199872), clock 43, endpoint 77794681304 + 282429536481 z. -/
def route267 : Chain :=
  ⟨⟨21805804580626, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21805804580626 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 2310948 (mod 8388608): B = 21808843353874 (mod 79164837199872), clock 43, endpoint 233416567412 + 847288609443 z. -/
def route268 : Chain :=
  ⟨⟨21808843353874, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21808843353874 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 2311023 (mod 8388608): B = 21809551142674 (mod 79164837199872), clock 43, endpoint 8645338622 + 31381059609 z. -/
def route269 : Chain :=
  ⟨⟨21809551142674, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21809551142674 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 2311218 (mod 8388608): B = 21811391393554 (mod 79164837199872), clock 43, endpoint 77814612893 + 282429536481 z. -/
def route270 : Chain :=
  ⟨⟨21811391393554, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21811391393554 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 2311261 (mod 8388608): B = 21811797192466 (mod 79164837199872), clock 43, endpoint 2882076320 + 10460353203 z. -/
def route271 : Chain :=
  ⟨⟨21811797192466, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21811797192466 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 2311512 (mod 8388608): B = 21814165925650 (mod 79164837199872), clock 43, endpoint 233473534049 + 847288609443 z. -/
def route272 : Chain :=
  ⟨⟨21814165925650, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21814165925650 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 2312084 (mod 8388608): B = 21819563994898 (mod 79164837199872), clock 43, endpoint 233531308721 + 847288609443 z. -/
def route273 : Chain :=
  ⟨⟨21819563994898, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21819563994898 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 2312467 (mod 8388608): B = 21823178436370 (mod 79164837199872), clock 43, endpoint 233569993511 + 847288609443 z. -/
def route274 : Chain :=
  ⟨⟨21823178436370, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21823178436370 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 2312960 (mod 8388608): B = 21827830968082 (mod 79164837199872), clock 43, endpoint 700859366444 + 2541865828329 z. -/
def route275 : Chain :=
  ⟨⟨21827830968082, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21827830968082 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 2313067 (mod 8388608): B = 21828840746770 (mod 79164837199872), clock 43, endpoint 233630596316 + 847288609443 z. -/
def route276 : Chain :=
  ⟨⟨21828840746770, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21828840746770 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 2313177 (mod 8388608): B = 21829878837010 (mod 79164837199872), clock 43, endpoint 961488506 + 3486784401 z. -/
def route277 : Chain :=
  ⟨⟨21829878837010, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21829878837010 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 2313707 (mod 8388608): B = 21834880544530 (mod 79164837199872), clock 43, endpoint 233695239311 + 847288609443 z. -/
def route278 : Chain :=
  ⟨⟨21834880544530, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21834880544530 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 2313906 (mod 8388608): B = 21836758544146 (mod 79164837199872), clock 43, endpoint 2885374559 + 10460353203 z. -/
def route279 : Chain :=
  ⟨⟨21836758544146, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21836758544146 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 2313947 (mod 8388608): B = 21837145468690 (mod 79164837199872), clock 43, endpoint 77906493476 + 282429536481 z. -/
def route280 : Chain :=
  ⟨⟨21837145468690, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21837145468690 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 2314025 (mod 8388608): B = 21837881569042 (mod 79164837199872), clock 43, endpoint 77909119598 + 282429536481 z. -/
def route281 : Chain :=
  ⟨⟨21837881569042, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21837881569042 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 2314262 (mod 8388608): B = 21840118181650 (mod 79164837199872), clock 43, endpoint 233751296900 + 847288609443 z. -/
def route282 : Chain :=
  ⟨⟨21840118181650, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21840118181650 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 2314350 (mod 8388608): B = 21840948653842 (mod 79164837199872), clock 43, endpoint 77920061771 + 282429536481 z. -/
def route283 : Chain :=
  ⟨⟨21840948653842, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21840948653842 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 2315047 (mod 8388608): B = 21847526371090 (mod 79164837199872), clock 43, endpoint 77943528524 + 282429536481 z. -/
def route284 : Chain :=
  ⟨⟨21847526371090, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21847526371090 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 2315321 (mod 8388608): B = 21850112159506 (mod 79164837199872), clock 43, endpoint 25984251206 + 94143178827 z. -/
def route285 : Chain :=
  ⟨⟨21850112159506, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21850112159506 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 2315559 (mod 8388608): B = 21852358209298 (mod 79164837199872), clock 43, endpoint 25986922220 + 94143178827 z. -/
def route286 : Chain :=
  ⟨⟨21852358209298, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21852358209298 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 2315639 (mod 8388608): B = 21853113184018 (mod 79164837199872), clock 43, endpoint 77963460113 + 282429536481 z. -/
def route287 : Chain :=
  ⟨⟨21853113184018, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21853113184018 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 2316135 (mod 8388608): B = 21857794027282 (mod 79164837199872), clock 43, endpoint 8664462173 + 31381059609 z. -/
def route288 : Chain :=
  ⟨⟨21857794027282, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21857794027282 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 2316388 (mod 8388608): B = 21860181634834 (mod 79164837199872), clock 43, endpoint 25996225871 + 94143178827 z. -/
def route289 : Chain :=
  ⟨⟨21860181634834, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21860181634834 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 2317642 (mod 8388608): B = 21872015863570 (mod 79164837199872), clock 43, endpoint 26010299189 + 94143178827 z. -/
def route290 : Chain :=
  ⟨⟨21872015863570, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21872015863570 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 2317784 (mod 8388608): B = 21873355943698 (mod 79164837199872), clock 43, endpoint 26011892819 + 94143178827 z. -/
def route291 : Chain :=
  ⟨⟨21873355943698, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21873355943698 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 2318736 (mod 8388608): B = 21882340142866 (mod 79164837199872), clock 43, endpoint 78067730603 + 282429536481 z. -/
def route292 : Chain :=
  ⟨⟨21882340142866, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21882340142866 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 2319662 (mod 8388608): B = 21891078975250 (mod 79164837199872), clock 43, endpoint 26032969127 + 94143178827 z. -/
def route293 : Chain :=
  ⟨⟨21891078975250, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21891078975250 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 2320024 (mod 8388608): B = 21894495235858 (mod 79164837199872), clock 43, endpoint 78111095276 + 282429536481 z. -/
def route294 : Chain :=
  ⟨⟨21894495235858, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21894495235858 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 2320598 (mod 8388608): B = 21899912179474 (mod 79164837199872), clock 43, endpoint 234391262510 + 847288609443 z. -/
def route295 : Chain :=
  ⟨⟨21899912179474, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21899912179474 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 2320627 (mod 8388608): B = 21900185857810 (mod 79164837199872), clock 43, endpoint 78131397215 + 282429536481 z. -/
def route296 : Chain :=
  ⟨⟨21900185857810, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21900185857810 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 2321641 (mod 8388608): B = 21909755162386 (mod 79164837199872), clock 43, endpoint 8685059645 + 31381059609 z. -/
def route297 : Chain :=
  ⟨⟨21909755162386, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21909755162386 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 2321817 (mod 8388608): B = 21911416106770 (mod 79164837199872), clock 43, endpoint 234514387208 + 847288609443 z. -/
def route298 : Chain :=
  ⟨⟨21911416106770, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21911416106770 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 2321842 (mod 8388608): B = 21911652036370 (mod 79164837199872), clock 43, endpoint 8685811568 + 31381059609 z. -/
def route299 : Chain :=
  ⟨⟨21911652036370, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21911652036370 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 2321844 (mod 8388608): B = 21911670910738 (mod 79164837199872), clock 43, endpoint 234517114331 + 847288609443 z. -/
def route300 : Chain :=
  ⟨⟨21911670910738, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21911670910738 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 2321915 (mod 8388608): B = 21912340950802 (mod 79164837199872), clock 43, endpoint 78174761888 + 282429536481 z. -/
def route301 : Chain :=
  ⟨⟨21912340950802, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21912340950802 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 2321993 (mod 8388608): B = 21913077051154 (mod 79164837199872), clock 43, endpoint 26059129337 + 94143178827 z. -/
def route302 : Chain :=
  ⟨⟨21913077051154, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21913077051154 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 2322043 (mod 8388608): B = 21913548910354 (mod 79164837199872), clock 43, endpoint 78179071421 + 282429536481 z. -/
def route303 : Chain :=
  ⟨⟨21913548910354, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21913548910354 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 2322090 (mod 8388608): B = 21913992458002 (mod 79164837199872), clock 43, endpoint 8686739315 + 31381059609 z. -/
def route304 : Chain :=
  ⟨⟨21913992458002, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21913992458002 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 2322619 (mod 8388608): B = 21918984728338 (mod 79164837199872), clock 43, endpoint 26066154773 + 94143178827 z. -/
def route305 : Chain :=
  ⟨⟨21918984728338, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21918984728338 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 2322646 (mod 8388608): B = 21919239532306 (mod 79164837199872), clock 43, endpoint 78199373360 + 282429536481 z. -/
def route306 : Chain :=
  ⟨⟨21919239532306, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21919239532306 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 2324081 (mod 8388608): B = 21932781891346 (mod 79164837199872), clock 43, endpoint 26082562421 + 94143178827 z. -/
def route307 : Chain :=
  ⟨⟨21932781891346, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21932781891346 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 2324802 (mod 8388608): B = 21939586101010 (mod 79164837199872), clock 43, endpoint 8696884673 + 31381059609 z. -/
def route308 : Chain :=
  ⟨⟨21939586101010, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21939586101010 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 2324906 (mod 8388608): B = 21940567568146 (mod 79164837199872), clock 43, endpoint 2899091243 + 10460353203 z. -/
def route309 : Chain :=
  ⟨⟨21940567568146, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21940567568146 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 2325211 (mod 8388608): B = 21943445909266 (mod 79164837199872), clock 43, endpoint 78285732356 + 282429536481 z. -/
def route310 : Chain :=
  ⟨⟨21943445909266, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21943445909266 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 2325492 (mod 8388608): B = 21946097757970 (mod 79164837199872), clock 43, endpoint 704656738136 + 2541865828329 z. -/
def route311 : Chain :=
  ⟨⟨21946097757970, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21946097757970 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 2325498 (mod 8388608): B = 21946154381074 (mod 79164837199872), clock 43, endpoint 2899829450 + 10460353203 z. -/
def route312 : Chain :=
  ⟨⟨21946154381074, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21946154381074 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 2325543 (mod 8388608): B = 21946579054354 (mod 79164837199872), clock 43, endpoint 26098970069 + 94143178827 z. -/
def route313 : Chain :=
  ⟨⟨21946579054354, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21946579054354 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 2325611 (mod 8388608): B = 21947220782866 (mod 79164837199872), clock 43, endpoint 234897598937 + 847288609443 z. -/
def route314 : Chain :=
  ⟨⟨21947220782866, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21947220782866 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 2325675 (mod 8388608): B = 21947824762642 (mod 79164837199872), clock 43, endpoint 78301354412 + 282429536481 z. -/
def route315 : Chain :=
  ⟨⟨21947824762642, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21947824762642 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 2325787 (mod 8388608): B = 21948881727250 (mod 79164837199872), clock 43, endpoint 26101708418 + 94143178827 z. -/
def route316 : Chain :=
  ⟨⟨21948881727250, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21948881727250 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 2325818 (mod 8388608): B = 21949174279954 (mod 79164837199872), clock 43, endpoint 78306168968 + 282429536481 z. -/
def route317 : Chain :=
  ⟨⟨21949174279954, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21949174279954 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 2325951 (mod 8388608): B = 21950429425426 (mod 79164837199872), clock 43, endpoint 8701182983 + 31381059609 z. -/
def route318 : Chain :=
  ⟨⟨21950429425426, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21950429425426 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 2326808 (mod 8388608): B = 21958517092114 (mod 79164837199872), clock 43, endpoint 26113166837 + 94143178827 z. -/
def route319 : Chain :=
  ⟨⟨21958517092114, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21958517092114 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 2326928 (mod 8388608): B = 21959649554194 (mod 79164837199872), clock 43, endpoint 78343540697 + 282429536481 z. -/
def route320 : Chain :=
  ⟨⟨21959649554194, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21959649554194 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 2327075 (mod 8388608): B = 21961036820242 (mod 79164837199872), clock 43, endpoint 26116163309 + 94143178827 z. -/
def route321 : Chain :=
  ⟨⟨21961036820242, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21961036820242 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 2327348 (mod 8388608): B = 21963613171474 (mod 79164837199872), clock 43, endpoint 235073044052 + 847288609443 z. -/
def route322 : Chain :=
  ⟨⟨21963613171474, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21963613171474 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 2327517 (mod 8388608): B = 21965208055570 (mod 79164837199872), clock 43, endpoint 8707041254 + 31381059609 z. -/
def route323 : Chain :=
  ⟨⟨21965208055570, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21965208055570 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 2327563 (mod 8388608): B = 21965642166034 (mod 79164837199872), clock 43, endpoint 26121640007 + 94143178827 z. -/
def route324 : Chain :=
  ⟨⟨21965642166034, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21965642166034 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 2327659 (mod 8388608): B = 21966548135698 (mod 79164837199872), clock 43, endpoint 78368152169 + 282429536481 z. -/
def route325 : Chain :=
  ⟨⟨21966548135698, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21966548135698 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 2327965 (mod 8388608): B = 21969435914002 (mod 79164837199872), clock 43, endpoint 78378454646 + 282429536481 z. -/
def route326 : Chain :=
  ⟨⟨21969435914002, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21969435914002 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 2327995 (mod 8388608): B = 21969719029522 (mod 79164837199872), clock 43, endpoint 705415182230 + 2541865828329 z. -/
def route327 : Chain :=
  ⟨⟨21969719029522, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21969719029522 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 2328132 (mod 8388608): B = 21971011923730 (mod 79164837199872), clock 43, endpoint 235152231716 + 847288609443 z. -/
def route328 : Chain :=
  ⟨⟨21971011923730, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21971011923730 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 2329147 (mod 8388608): B = 21980590665490 (mod 79164837199872), clock 43, endpoint 78418250489 + 282429536481 z. -/
def route329 : Chain :=
  ⟨⟨21980590665490, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21980590665490 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 2329293 (mod 8388608): B = 21981968494354 (mod 79164837199872), clock 43, endpoint 8713685117 + 31381059609 z. -/
def route330 : Chain :=
  ⟨⟨21981968494354, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21981968494354 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 2329860 (mod 8388608): B = 21987319377682 (mod 79164837199872), clock 43, endpoint 26147418644 + 94143178827 z. -/
def route331 : Chain :=
  ⟨⟨21987319377682, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21987319377682 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 2329885 (mod 8388608): B = 21987555307282 (mod 79164837199872), clock 43, endpoint 8715899738 + 31381059609 z. -/
def route332 : Chain :=
  ⟨⟨21987555307282, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21987555307282 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 2329949 (mod 8388608): B = 21988159287058 (mod 79164837199872), clock 43, endpoint 78445252406 + 282429536481 z. -/
def route333 : Chain :=
  ⟨⟨21988159287058, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21988159287058 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 2330162 (mod 8388608): B = 21990169407250 (mod 79164837199872), clock 43, endpoint 8716935971 + 31381059609 z. -/
def route334 : Chain :=
  ⟨⟨21990169407250, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21990169407250 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 2330235 (mod 8388608): B = 21990858321682 (mod 79164837199872), clock 43, endpoint 78454881515 + 282429536481 z. -/
def route335 : Chain :=
  ⟨⟨21990858321682, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21990858321682 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 2330363 (mod 8388608): B = 21992066281234 (mod 79164837199872), clock 43, endpoint 78459191048 + 282429536481 z. -/
def route336 : Chain :=
  ⟨⟨21992066281234, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21992066281234 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 2330396 (mod 8388608): B = 21992377708306 (mod 79164837199872), clock 43, endpoint 235380906296 + 847288609443 z. -/
def route337 : Chain :=
  ⟨⟨21992377708306, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21992377708306 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 2330649 (mod 8388608): B = 21994765315858 (mod 79164837199872), clock 43, endpoint 8718757796 + 31381059609 z. -/
def route338 : Chain :=
  ⟨⟨21994765315858, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21994765315858 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 2330770 (mod 8388608): B = 21995907215122 (mod 79164837199872), clock 43, endpoint 26157631340 + 94143178827 z. -/
def route339 : Chain :=
  ⟨⟨21995907215122, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21995907215122 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 2331114 (mod 8388608): B = 21999153606418 (mod 79164837199872), clock 43, endpoint 235453427660 + 847288609443 z. -/
def route340 : Chain :=
  ⟨⟨21999153606418, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21999153606418 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 2331359 (mod 8388608): B = 22001465716498 (mod 79164837199872), clock 43, endpoint 26164241534 + 94143178827 z. -/
def route341 : Chain :=
  ⟨⟨22001465716498, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22001465716498 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 2331536 (mod 8388608): B = 22003136098066 (mod 79164837199872), clock 43, endpoint 235496051624 + 847288609443 z. -/
def route342 : Chain :=
  ⟨⟨22003136098066, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22003136098066 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 2331741 (mod 8388608): B = 22005070720786 (mod 79164837199872), clock 43, endpoint 26168528621 + 94143178827 z. -/
def route343 : Chain :=
  ⟨⟨22005070720786, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22005070720786 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 2331772 (mod 8388608): B = 22005363273490 (mod 79164837199872), clock 43, endpoint 235519888727 + 847288609443 z. -/
def route344 : Chain :=
  ⟨⟨22005363273490, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22005363273490 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 2332007 (mod 8388608): B = 22007581011730 (mod 79164837199872), clock 43, endpoint 969315329 + 3486784401 z. -/
def route345 : Chain :=
  ⟨⟨22007581011730, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22007581011730 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 2332043 (mod 8388608): B = 22007920750354 (mod 79164837199872), clock 43, endpoint 8723972630 + 31381059609 z. -/
def route346 : Chain :=
  ⟨⟨22007920750354, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22007920750354 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 2332080 (mod 8388608): B = 22008269926162 (mod 79164837199872), clock 43, endpoint 78516999389 + 282429536481 z. -/
def route347 : Chain :=
  ⟨⟨22008269926162, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22008269926162 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 2332660 (mod 8388608): B = 22013743492882 (mod 79164837199872), clock 43, endpoint 78536526959 + 282429536481 z. -/
def route348 : Chain :=
  ⟨⟨22013743492882, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22013743492882 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 2332882 (mod 8388608): B = 22015838547730 (mod 79164837199872), clock 43, endpoint 235632003914 + 847288609443 z. -/
def route349 : Chain :=
  ⟨⟨22015838547730, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22015838547730 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 2333090 (mod 8388608): B = 22017801482002 (mod 79164837199872), clock 43, endpoint 78551004296 + 282429536481 z. -/
def route350 : Chain :=
  ⟨⟨22017801482002, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22017801482002 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 2333415 (mod 8388608): B = 22020868566802 (mod 79164837199872), clock 43, endpoint 26187315491 + 94143178827 z. -/
def route351 : Chain :=
  ⟨⟨22020868566802, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22020868566802 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 2333463 (mod 8388608): B = 22021321551634 (mod 79164837199872), clock 43, endpoint 78563562545 + 282429536481 z. -/
def route352 : Chain :=
  ⟨⟨22021321551634, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22021321551634 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 2333714 (mod 8388608): B = 22023690284818 (mod 79164837199872), clock 43, endpoint 8730223697 + 31381059609 z. -/
def route353 : Chain :=
  ⟨⟨22023690284818, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22023690284818 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 2333896 (mod 8388608): B = 22025407852306 (mod 79164837199872), clock 43, endpoint 235734422654 + 847288609443 z. -/
def route354 : Chain :=
  ⟨⟨22025407852306, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22025407852306 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 2333969 (mod 8388608): B = 22026096766738 (mod 79164837199872), clock 43, endpoint 26193532889 + 94143178827 z. -/
def route355 : Chain :=
  ⟨⟨22026096766738, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22026096766738 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 2334107 (mod 8388608): B = 22027399098130 (mod 79164837199872), clock 43, endpoint 26195081627 + 94143178827 z. -/
def route356 : Chain :=
  ⟨⟨22027399098130, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22027399098130 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 2334109 (mod 8388608): B = 22027417972498 (mod 79164837199872), clock 43, endpoint 26195104073 + 94143178827 z. -/
def route357 : Chain :=
  ⟨⟨22027417972498, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22027417972498 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 2334561 (mod 8388608): B = 22031683579666 (mod 79164837199872), clock 43, endpoint 26200176752 + 94143178827 z. -/
def route358 : Chain :=
  ⟨⟨22031683579666, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22031683579666 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 2334583 (mod 8388608): B = 22031891197714 (mod 79164837199872), clock 43, endpoint 8733474551 + 31381059609 z. -/
def route359 : Chain :=
  ⟨⟨22031891197714, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22031891197714 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 2334866 (mod 8388608): B = 22034561920786 (mod 79164837199872), clock 43, endpoint 8734533230 + 31381059609 z. -/
def route360 : Chain :=
  ⟨⟨22034561920786, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22034561920786 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 2335164 (mod 8388608): B = 22037374201618 (mod 79164837199872), clock 43, endpoint 235862496578 + 847288609443 z. -/
def route361 : Chain :=
  ⟨⟨22037374201618, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22037374201618 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 2335640 (mod 8388608): B = 22041866301202 (mod 79164837199872), clock 43, endpoint 26212286090 + 94143178827 z. -/
def route362 : Chain :=
  ⟨⟨22041866301202, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22041866301202 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 2335872 (mod 8388608): B = 22044055727890 (mod 79164837199872), clock 43, endpoint 235934007887 + 847288609443 z. -/
def route363 : Chain :=
  ⟨⟨22044055727890, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22044055727890 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 2335952 (mod 8388608): B = 22044810702610 (mod 79164837199872), clock 43, endpoint 26215787585 + 94143178827 z. -/
def route364 : Chain :=
  ⟨⟨22044810702610, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22044810702610 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 2335977 (mod 8388608): B = 22045046632210 (mod 79164837199872), clock 43, endpoint 8738689385 + 31381059609 z. -/
def route365 : Chain :=
  ⟨⟨22045046632210, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22045046632210 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 2336130 (mod 8388608): B = 22046490521362 (mod 79164837199872), clock 43, endpoint 78653355698 + 282429536481 z. -/
def route366 : Chain :=
  ⟨⟨22046490521362, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22046490521362 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 2336267 (mod 8388608): B = 22047783415570 (mod 79164837199872), clock 43, endpoint 26219322749 + 94143178827 z. -/
def route367 : Chain :=
  ⟨⟨22047783415570, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22047783415570 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 2336754 (mod 8388608): B = 22052379324178 (mod 79164837199872), clock 43, endpoint 26224788224 + 94143178827 z. -/
def route368 : Chain :=
  ⟨⟨22052379324178, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22052379324178 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 2337075 (mod 8388608): B = 22055408660242 (mod 79164837199872), clock 43, endpoint 236055516509 + 847288609443 z. -/
def route369 : Chain :=
  ⟨⟨22055408660242, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22055408660242 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 2337186 (mod 8388608): B = 22056456187666 (mod 79164837199872), clock 43, endpoint 78688909343 + 282429536481 z. -/
def route370 : Chain :=
  ⟨⟨22056456187666, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22056456187666 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 2337441 (mod 8388608): B = 22058862669586 (mod 79164837199872), clock 43, endpoint 78697494740 + 282429536481 z. -/
def route371 : Chain :=
  ⟨⟨22058862669586, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22058862669586 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 2337553 (mod 8388608): B = 22059919634194 (mod 79164837199872), clock 43, endpoint 26233755194 + 94143178827 z. -/
def route372 : Chain :=
  ⟨⟨22059919634194, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22059919634194 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 2337744 (mod 8388608): B = 22061722136338 (mod 79164837199872), clock 43, endpoint 78707696213 + 282429536481 z. -/
def route373 : Chain :=
  ⟨⟨22061722136338, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22061722136338 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 2338299 (mod 8388608): B = 22066959773458 (mod 79164837199872), clock 43, endpoint 708537438686 + 2541865828329 z. -/
def route374 : Chain :=
  ⟨⟨22066959773458, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22066959773458 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 2338555 (mod 8388608): B = 22069375692562 (mod 79164837199872), clock 43, endpoint 78735001142 + 282429536481 z. -/
def route375 : Chain :=
  ⟨⟨22069375692562, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22069375692562 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 2338810 (mod 8388608): B = 22071782174482 (mod 79164837199872), clock 43, endpoint 26247862181 + 94143178827 z. -/
def route376 : Chain :=
  ⟨⟨22071782174482, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22071782174482 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 2339251 (mod 8388608): B = 22075943972626 (mod 79164837199872), clock 43, endpoint 78758434226 + 282429536481 z. -/
def route377 : Chain :=
  ⟨⟨22075943972626, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22075943972626 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 2339326 (mod 8388608): B = 22076651761426 (mod 79164837199872), clock 43, endpoint 2126545902254 + 7625597484987 z. -/
def route378 : Chain :=
  ⟨⟨22076651761426, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22076651761426 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 2339526 (mod 8388608): B = 22078539198226 (mod 79164837199872), clock 43, endpoint 8751965888 + 31381059609 z. -/
def route379 : Chain :=
  ⟨⟨22078539198226, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22078539198226 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 2340041 (mod 8388608): B = 22083399347986 (mod 79164837199872), clock 43, endpoint 78785032124 + 282429536481 z. -/
def route380 : Chain :=
  ⟨⟨22083399347986, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22083399347986 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 2340318 (mod 8388608): B = 22086013447954 (mod 79164837199872), clock 43, endpoint 709149223991 + 2541865828329 z. -/
def route381 : Chain :=
  ⟨⟨22086013447954, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22086013447954 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 2340481 (mod 8388608): B = 22087551708946 (mod 79164837199872), clock 43, endpoint 26266615382 + 94143178827 z. -/
def route382 : Chain :=
  ⟨⟨22087551708946, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22087551708946 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 2340791 (mod 8388608): B = 22090477235986 (mod 79164837199872), clock 43, endpoint 26270094431 + 94143178827 z. -/
def route383 : Chain :=
  ⟨⟨22090477235986, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22090477235986 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 2340860 (mod 8388608): B = 22091128401682 (mod 79164837199872), clock 43, endpoint 26270868800 + 94143178827 z. -/
def route384 : Chain :=
  ⟨⟨22091128401682, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22091128401682 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 2341016 (mod 8388608): B = 22092600602386 (mod 79164837199872), clock 43, endpoint 78817858643 + 282429536481 z. -/
def route385 : Chain :=
  ⟨⟨22092600602386, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22092600602386 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 2341243 (mod 8388608): B = 22094742843154 (mod 79164837199872), clock 43, endpoint 26275167110 + 94143178827 z. -/
def route386 : Chain :=
  ⟨⟨22094742843154, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22094742843154 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 2341870 (mod 8388608): B = 22100659957522 (mod 79164837199872), clock 43, endpoint 26282203769 + 94143178827 z. -/
def route387 : Chain :=
  ⟨⟨22100659957522, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22100659957522 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 2341905 (mod 8388608): B = 22100990258962 (mod 79164837199872), clock 43, endpoint 26282596565 + 94143178827 z. -/
def route388 : Chain :=
  ⟨⟨22100990258962, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22100990258962 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 2342088 (mod 8388608): B = 22102717263634 (mod 79164837199872), clock 43, endpoint 236561852936 + 847288609443 z. -/
def route389 : Chain :=
  ⟨⟨22102717263634, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22102717263634 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 2342313 (mod 8388608): B = 22104840630034 (mod 79164837199872), clock 43, endpoint 2920797272 + 10460353203 z. -/
def route390 : Chain :=
  ⟨⟨22104840630034, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22104840630034 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 2342427 (mod 8388608): B = 22105916469010 (mod 79164837199872), clock 43, endpoint 26288454836 + 94143178827 z. -/
def route391 : Chain :=
  ⟨⟨22105916469010, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22105916469010 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 2342503 (mod 8388608): B = 22106633694994 (mod 79164837199872), clock 43, endpoint 2921034197 + 10460353203 z. -/
def route392 : Chain :=
  ⟨⟨22106633694994, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22106633694994 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 2342833 (mod 8388608): B = 22109747965714 (mod 79164837199872), clock 43, endpoint 8764337090 + 31381059609 z. -/
def route393 : Chain :=
  ⟨⟨22109747965714, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22109747965714 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 2342846 (mod 8388608): B = 22109870649106 (mod 79164837199872), clock 43, endpoint 26293157165 + 94143178827 z. -/
def route394 : Chain :=
  ⟨⟨22109870649106, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22109870649106 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 2342900 (mod 8388608): B = 22110380257042 (mod 79164837199872), clock 43, endpoint 236643868730 + 847288609443 z. -/
def route395 : Chain :=
  ⟨⟨22110380257042, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22110380257042 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 2342962 (mod 8388608): B = 22110965362450 (mod 79164837199872), clock 43, endpoint 236650131020 + 847288609443 z. -/
def route396 : Chain :=
  ⟨⟨22110965362450, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22110965362450 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 2343019 (mod 8388608): B = 22111503281938 (mod 79164837199872), clock 43, endpoint 26295098699 + 94143178827 z. -/
def route397 : Chain :=
  ⟨⟨22111503281938, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22111503281938 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 2343278 (mod 8388608): B = 22113947512594 (mod 79164837199872), clock 43, endpoint 78894016166 + 282429536481 z. -/
def route398 : Chain :=
  ⟨⟨22113947512594, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22113947512594 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 2343320 (mod 8388608): B = 22114343874322 (mod 79164837199872), clock 43, endpoint 8766158915 + 31381059609 z. -/
def route399 : Chain :=
  ⟨⟨22114343874322, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22114343874322 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 2343355 (mod 8388608): B = 22114674175762 (mod 79164837199872), clock 43, endpoint 8766289847 + 31381059609 z. -/
def route400 : Chain :=
  ⟨⟨22114674175762, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22114674175762 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 2343835 (mod 8388608): B = 22119204024082 (mod 79164837199872), clock 43, endpoint 78912769367 + 282429536481 z. -/
def route401 : Chain :=
  ⟨⟨22119204024082, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22119204024082 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 2343947 (mod 8388608): B = 22120260988690 (mod 79164837199872), clock 43, endpoint 8768504468 + 31381059609 z. -/
def route402 : Chain :=
  ⟨⟨22120260988690, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22120260988690 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 2344033 (mod 8388608): B = 22121072586514 (mod 79164837199872), clock 43, endpoint 26306478560 + 94143178827 z. -/
def route403 : Chain :=
  ⟨⟨22121072586514, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22121072586514 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 2344098 (mod 8388608): B = 22121686003474 (mod 79164837199872), clock 43, endpoint 26307208037 + 94143178827 z. -/
def route404 : Chain :=
  ⟨⟨22121686003474, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22121686003474 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 2344188 (mod 8388608): B = 22122535350034 (mod 79164837199872), clock 43, endpoint 236773962749 + 847288609443 z. -/
def route405 : Chain :=
  ⟨⟨22122535350034, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22122535350034 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 2344915 (mod 8388608): B = 22129396182802 (mod 79164837199872), clock 43, endpoint 78949131050 + 282429536481 z. -/
def route406 : Chain :=
  ⟨⟨22129396182802, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22129396182802 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 2345131 (mod 8388608): B = 22131434614546 (mod 79164837199872), clock 43, endpoint 8772933710 + 31381059609 z. -/
def route407 : Chain :=
  ⟨⟨22131434614546, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22131434614546 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 2345201 (mod 8388608): B = 22132095217426 (mod 79164837199872), clock 43, endpoint 8773195574 + 31381059609 z. -/
def route408 : Chain :=
  ⟨⟨22132095217426, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22132095217426 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 2347108 (mod 8388608): B = 22150091927314 (mod 79164837199872), clock 43, endpoint 79022965466 + 282429536481 z. -/
def route409 : Chain :=
  ⟨⟨22150091927314, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22150091927314 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 2347318 (mod 8388608): B = 22152073735954 (mod 79164837199872), clock 43, endpoint 79030035794 + 282429536481 z. -/
def route410 : Chain :=
  ⟨⟨22152073735954, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22152073735954 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 2347337 (mod 8388608): B = 22152253042450 (mod 79164837199872), clock 43, endpoint 26343558497 + 94143178827 z. -/
def route411 : Chain :=
  ⟨⟨22152253042450, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22152253042450 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 2347824 (mod 8388608): B = 22156848951058 (mod 79164837199872), clock 43, endpoint 26349023972 + 94143178827 z. -/
def route412 : Chain :=
  ⟨⟨22156848951058, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22156848951058 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 2347962 (mod 8388608): B = 22158151282450 (mod 79164837199872), clock 43, endpoint 26350572710 + 94143178827 z. -/
def route413 : Chain :=
  ⟨⟨22158151282450, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22158151282450 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 2348129 (mod 8388608): B = 22159727292178 (mod 79164837199872), clock 43, endpoint 8784148970 + 31381059609 z. -/
def route414 : Chain :=
  ⟨⟨22159727292178, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22159727292178 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 2348291 (mod 8388608): B = 22161256115986 (mod 79164837199872), clock 43, endpoint 79062794975 + 282429536481 z. -/
def route415 : Chain :=
  ⟨⟨22161256115986, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22161256115986 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 2348378 (mod 8388608): B = 22162077150994 (mod 79164837199872), clock 43, endpoint 237197172332 + 847288609443 z. -/
def route416 : Chain :=
  ⟨⟨22162077150994, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22162077150994 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 2348720 (mod 8388608): B = 22165304667922 (mod 79164837199872), clock 43, endpoint 79077238643 + 282429536481 z. -/
def route417 : Chain :=
  ⟨⟨22165304667922, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22165304667922 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 2348874 (mod 8388608): B = 22166757994258 (mod 79164837199872), clock 43, endpoint 26360807852 + 94143178827 z. -/
def route418 : Chain :=
  ⟨⟨22166757994258, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22166757994258 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 2349495 (mod 8388608): B = 22172618485522 (mod 79164837199872), clock 43, endpoint 26367777173 + 94143178827 z. -/
def route419 : Chain :=
  ⟨⟨22172618485522, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22172618485522 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 2349773 (mod 8388608): B = 22175242022674 (mod 79164837199872), clock 43, endpoint 26370897095 + 94143178827 z. -/
def route420 : Chain :=
  ⟨⟨22175242022674, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22175242022674 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 2350102 (mod 8388608): B = 22178346856210 (mod 79164837199872), clock 43, endpoint 237371304386 + 847288609443 z. -/
def route421 : Chain :=
  ⟨⟨22178346856210, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22178346856210 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 2350155 (mod 8388608): B = 22178847026962 (mod 79164837199872), clock 43, endpoint 26375184182 + 94143178827 z. -/
def route422 : Chain :=
  ⟨⟨22178847026962, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22178847026962 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 2350275 (mod 8388608): B = 22179979489042 (mod 79164837199872), clock 43, endpoint 79129592732 + 282429536481 z. -/
def route423 : Chain :=
  ⟨⟨22179979489042, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22179979489042 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 2350628 (mod 8388608): B = 22183310814994 (mod 79164837199872), clock 43, endpoint 237424432844 + 847288609443 z. -/
def route424 : Chain :=
  ⟨⟨22183310814994, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22183310814994 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 2350692 (mod 8388608): B = 22183914794770 (mod 79164837199872), clock 43, endpoint 712292691431 + 2541865828329 z. -/
def route425 : Chain :=
  ⟨⟨22183914794770, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22183914794770 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 2350714 (mod 8388608): B = 22184122412818 (mod 79164837199872), clock 43, endpoint 26381457695 + 94143178827 z. -/
def route426 : Chain :=
  ⟨⟨22184122412818, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22184122412818 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 2351122 (mod 8388608): B = 22187972783890 (mod 79164837199872), clock 43, endpoint 79158109718 + 282429536481 z. -/
def route427 : Chain :=
  ⟨⟨22187972783890, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22187972783890 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 2351598 (mod 8388608): B = 22192464883474 (mod 79164837199872), clock 43, endpoint 79174135793 + 282429536481 z. -/
def route428 : Chain :=
  ⟨⟨22192464883474, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22192464883474 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 2351640 (mod 8388608): B = 22192861245202 (mod 79164837199872), clock 43, endpoint 8797283318 + 31381059609 z. -/
def route429 : Chain :=
  ⟨⟨22192861245202, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22192861245202 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 2352382 (mod 8388608): B = 22199863635730 (mod 79164837199872), clock 43, endpoint 712804785122 + 2541865828329 z. -/
def route430 : Chain :=
  ⟨⟨22199863635730, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22199863635730 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 2352383 (mod 8388608): B = 22199873072914 (mod 79164837199872), clock 43, endpoint 26400188450 + 94143178827 z. -/
def route431 : Chain :=
  ⟨⟨22199873072914, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22199873072914 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 2352477 (mod 8388608): B = 22200760168210 (mod 79164837199872), clock 43, endpoint 8800414463 + 31381059609 z. -/
def route432 : Chain :=
  ⟨⟨22200760168210, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22200760168210 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 2353304 (mod 8388608): B = 22208564719378 (mod 79164837199872), clock 43, endpoint 79231573784 + 282429536481 z. -/
def route433 : Chain :=
  ⟨⟨22208564719378, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22208564719378 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 2353307 (mod 8388608): B = 22208593030930 (mod 79164837199872), clock 43, endpoint 79231674788 + 282429536481 z. -/
def route434 : Chain :=
  ⟨⟨22208593030930, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22208593030930 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 2353825 (mod 8388608): B = 22213481492242 (mod 79164837199872), clock 43, endpoint 713242034354 + 2541865828329 z. -/
def route435 : Chain :=
  ⟨⟨22213481492242, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22213481492242 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 2353938 (mod 8388608): B = 22214547894034 (mod 79164837199872), clock 43, endpoint 8805879938 + 31381059609 z. -/
def route436 : Chain :=
  ⟨⟨22214547894034, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22214547894034 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 2354635 (mod 8388608): B = 22221125611282 (mod 79164837199872), clock 43, endpoint 8808487355 + 31381059609 z. -/
def route437 : Chain :=
  ⟨⟨22221125611282, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22221125611282 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 2355079 (mod 8388608): B = 22225315720978 (mod 79164837199872), clock 43, endpoint 79291334882 + 282429536481 z. -/
def route438 : Chain :=
  ⟨⟨22225315720978, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22225315720978 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 2355405 (mod 8388608): B = 22228392242962 (mod 79164837199872), clock 43, endpoint 8811367859 + 31381059609 z. -/
def route439 : Chain :=
  ⟨⟨22228392242962, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22228392242962 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 2355415 (mod 8388608): B = 22228486614802 (mod 79164837199872), clock 43, endpoint 79302647405 + 282429536481 z. -/
def route440 : Chain :=
  ⟨⟨22228486614802, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22228486614802 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 2355520 (mod 8388608): B = 22229477519122 (mod 79164837199872), clock 43, endpoint 26435394191 + 94143178827 z. -/
def route441 : Chain :=
  ⟨⟨22229477519122, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22229477519122 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 2356265 (mod 8388608): B = 22236508221202 (mod 79164837199872), clock 43, endpoint 79331265398 + 282429536481 z. -/
def route442 : Chain :=
  ⟨⟨22236508221202, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22236508221202 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 2356612 (mod 8388608): B = 22239782924050 (mod 79164837199872), clock 43, endpoint 79342948271 + 282429536481 z. -/
def route443 : Chain :=
  ⟨⟨22239782924050, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22239782924050 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 2356978 (mod 8388608): B = 22243236933394 (mod 79164837199872), clock 43, endpoint 26451756947 + 94143178827 z. -/
def route444 : Chain :=
  ⟨⟨22243236933394, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22243236933394 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 2356992 (mod 8388608): B = 22243369053970 (mod 79164837199872), clock 43, endpoint 238067226584 + 847288609443 z. -/
def route445 : Chain :=
  ⟨⟨22243369053970, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22243369053970 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 2357179 (mod 8388608): B = 22245133807378 (mod 79164837199872), clock 43, endpoint 79362038153 + 282429536481 z. -/
def route446 : Chain :=
  ⟨⟨22245133807378, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22245133807378 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 2357260 (mod 8388608): B = 22245898219282 (mod 79164837199872), clock 43, endpoint 79364765279 + 282429536481 z. -/
def route447 : Chain :=
  ⟨⟨22245898219282, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22245898219282 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 2357293 (mod 8388608): B = 22246209646354 (mod 79164837199872), clock 43, endpoint 26455292111 + 94143178827 z. -/
def route448 : Chain :=
  ⟨⟨22246209646354, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22246209646354 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 2357886 (mod 8388608): B = 22251805896466 (mod 79164837199872), clock 43, endpoint 714472574285 + 2541865828329 z. -/
def route449 : Chain :=
  ⟨⟨22251805896466, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22251805896466 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 2357934 (mod 8388608): B = 22252258881298 (mod 79164837199872), clock 43, endpoint 79387457663 + 282429536481 z. -/
def route450 : Chain :=
  ⟨⟨22252258881298, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22252258881298 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 2357993 (mod 8388608): B = 22252815675154 (mod 79164837199872), clock 43, endpoint 26463148031 + 94143178827 z. -/
def route451 : Chain :=
  ⟨⟨22252815675154, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22252815675154 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 2358022 (mod 8388608): B = 22253089353490 (mod 79164837199872), clock 43, endpoint 26463473489 + 94143178827 z. -/
def route452 : Chain :=
  ⟨⟨22253089353490, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22253089353490 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 2358082 (mod 8388608): B = 22253655584530 (mod 79164837199872), clock 43, endpoint 8821382285 + 31381059609 z. -/
def route453 : Chain :=
  ⟨⟨22253655584530, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22253655584530 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 2358221 (mod 8388608): B = 22254967353106 (mod 79164837199872), clock 43, endpoint 2940634091 + 10460353203 z. -/
def route454 : Chain :=
  ⟨⟨22254967353106, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22254967353106 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 2358251 (mod 8388608): B = 22255250468626 (mod 79164837199872), clock 43, endpoint 79398130493 + 282429536481 z. -/
def route455 : Chain :=
  ⟨⟨22255250468626, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22255250468626 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 2358283 (mod 8388608): B = 22255552458514 (mod 79164837199872), clock 43, endpoint 79399207874 + 282429536481 z. -/
def route456 : Chain :=
  ⟨⟨22255552458514, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22255552458514 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 2358365 (mod 8388608): B = 22256326307602 (mod 79164837199872), clock 43, endpoint 8822440964 + 31381059609 z. -/
def route457 : Chain :=
  ⟨⟨22256326307602, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22256326307602 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 2358467 (mod 8388608): B = 22257288900370 (mod 79164837199872), clock 43, endpoint 79405402826 + 282429536481 z. -/
def route458 : Chain :=
  ⟨⟨22257288900370, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22257288900370 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 2358545 (mod 8388608): B = 22258025000722 (mod 79164837199872), clock 43, endpoint 26469342983 + 94143178827 z. -/
def route459 : Chain :=
  ⟨⟨22258025000722, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22258025000722 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 2358674 (mod 8388608): B = 22259242397458 (mod 79164837199872), clock 43, endpoint 8823596906 + 31381059609 z. -/
def route460 : Chain :=
  ⟨⟨22259242397458, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22259242397458 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 2358770 (mod 8388608): B = 22260148367122 (mod 79164837199872), clock 43, endpoint 79415604299 + 282429536481 z. -/
def route461 : Chain :=
  ⟨⟨22260148367122, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22260148367122 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 2358989 (mod 8388608): B = 22262215110418 (mod 79164837199872), clock 43, endpoint 8824775294 + 31381059609 z. -/
def route462 : Chain :=
  ⟨⟨22262215110418, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22262215110418 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 2359137 (mod 8388608): B = 22263611813650 (mod 79164837199872), clock 43, endpoint 26475986846 + 94143178827 z. -/
def route463 : Chain :=
  ⟨⟨22263611813650, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22263611813650 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 2359372 (mod 8388608): B = 22265829551890 (mod 79164837199872), clock 43, endpoint 79435872569 + 282429536481 z. -/
def route464 : Chain :=
  ⟨⟨22265829551890, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22265829551890 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 2359396 (mod 8388608): B = 22266056044306 (mod 79164837199872), clock 43, endpoint 79436680607 + 282429536481 z. -/
def route465 : Chain :=
  ⟨⟨22266056044306, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22266056044306 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 2359659 (mod 8388608): B = 22268538023698 (mod 79164837199872), clock 43, endpoint 26481845117 + 94143178827 z. -/
def route466 : Chain :=
  ⟨⟨22268538023698, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22268538023698 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 2359997 (mod 8388608): B = 22271727791890 (mod 79164837199872), clock 43, endpoint 2942848712 + 10460353203 z. -/
def route467 : Chain :=
  ⟨⟨22271727791890, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22271727791890 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 2360161 (mod 8388608): B = 22273275490066 (mod 79164837199872), clock 43, endpoint 715161931184 + 2541865828329 z. -/
def route468 : Chain :=
  ⟨⟨22273275490066, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22273275490066 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 2360207 (mod 8388608): B = 22273709600530 (mod 79164837199872), clock 43, endpoint 2943110576 + 10460353203 z. -/
def route469 : Chain :=
  ⟨⟨22273709600530, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22273709600530 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 2360285 (mod 8388608): B = 22274445700882 (mod 79164837199872), clock 43, endpoint 238399834979 + 847288609443 z. -/
def route470 : Chain :=
  ⟨⟨22274445700882, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22274445700882 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 2360475 (mod 8388608): B = 22276238765842 (mod 79164837199872), clock 43, endpoint 79473008621 + 282429536481 z. -/
def route471 : Chain :=
  ⟨⟨22276238765842, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22276238765842 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 2360915 (mod 8388608): B = 22280391126802 (mod 79164837199872), clock 43, endpoint 26495940881 + 94143178827 z. -/
def route472 : Chain :=
  ⟨⟨22280391126802, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22280391126802 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 2361010 (mod 8388608): B = 22281287659282 (mod 79164837199872), clock 43, endpoint 8832335681 + 31381059609 z. -/
def route473 : Chain :=
  ⟨⟨22281287659282, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22281287659282 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 2361033 (mod 8388608): B = 22281504714514 (mod 79164837199872), clock 43, endpoint 79491795491 + 282429536481 z. -/
def route474 : Chain :=
  ⟨⟨22281504714514, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22281504714514 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 2361310 (mod 8388608): B = 22284118814482 (mod 79164837199872), clock 43, endpoint 79501121588 + 282429536481 z. -/
def route475 : Chain :=
  ⟨⟨22284118814482, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22284118814482 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 2361362 (mod 8388608): B = 22284609548050 (mod 79164837199872), clock 43, endpoint 238508617007 + 847288609443 z. -/
def route476 : Chain :=
  ⟨⟨22284609548050, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22284609548050 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 2361426 (mod 8388608): B = 22285213527826 (mod 79164837199872), clock 43, endpoint 79505027102 + 282429536481 z. -/
def route477 : Chain :=
  ⟨⟨22285213527826, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22285213527826 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 2361556 (mod 8388608): B = 22286440361746 (mod 79164837199872), clock 43, endpoint 238528211912 + 847288609443 z. -/
def route478 : Chain :=
  ⟨⟨22286440361746, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22286440361746 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 2361714 (mod 8388608): B = 22287931436818 (mod 79164837199872), clock 43, endpoint 26504907851 + 94143178827 z. -/
def route479 : Chain :=
  ⟨⟨22287931436818, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22287931436818 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 2361745 (mod 8388608): B = 22288223989522 (mod 79164837199872), clock 43, endpoint 238547301797 + 847288609443 z. -/
def route480 : Chain :=
  ⟨⟨22288223989522, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22288223989522 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 2362137 (mod 8388608): B = 22291923365650 (mod 79164837199872), clock 43, endpoint 26509655072 + 94143178827 z. -/
def route481 : Chain :=
  ⟨⟨22291923365650, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22291923365650 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 2362338 (mod 8388608): B = 22293820239634 (mod 79164837199872), clock 43, endpoint 238607197571 + 847288609443 z. -/
def route482 : Chain :=
  ⟨⟨22293820239634, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22293820239634 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 2362503 (mod 8388608): B = 22295377374994 (mod 79164837199872), clock 43, endpoint 8837920865 + 31381059609 z. -/
def route483 : Chain :=
  ⟨⟨22295377374994, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22295377374994 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 2363663 (mod 8388608): B = 22306324508434 (mod 79164837199872), clock 43, endpoint 2947420109 + 10460353203 z. -/
def route484 : Chain :=
  ⟨⟨22306324508434, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22306324508434 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 2363818 (mod 8388608): B = 22307787271954 (mod 79164837199872), clock 43, endpoint 716270053466 + 2541865828329 z. -/
def route485 : Chain :=
  ⟨⟨22307787271954, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22307787271954 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 2364041 (mod 8388608): B = 22309891763986 (mod 79164837199872), clock 43, endpoint 79593069509 + 282429536481 z. -/
def route486 : Chain :=
  ⟨⟨22309891763986, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22309891763986 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 2365287 (mod 8388608): B = 22321650495250 (mod 79164837199872), clock 43, endpoint 2949445190 + 10460353203 z. -/
def route487 : Chain :=
  ⟨⟨22321650495250, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22321650495250 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 2365454 (mod 8388608): B = 22323226504978 (mod 79164837199872), clock 43, endpoint 79640642711 + 282429536481 z. -/
def route488 : Chain :=
  ⟨⟨22323226504978, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22323226504978 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 2365545 (mod 8388608): B = 22324085288722 (mod 79164837199872), clock 43, endpoint 8849300726 + 31381059609 z. -/
def route489 : Chain :=
  ⟨⟨22324085288722, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22324085288722 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 2365681 (mod 8388608): B = 22325368745746 (mod 79164837199872), clock 43, endpoint 26549428466 + 94143178827 z. -/
def route490 : Chain :=
  ⟨⟨22325368745746, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22325368745746 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 2365748 (mod 8388608): B = 22326001037074 (mod 79164837199872), clock 43, endpoint 238951623503 + 847288609443 z. -/
def route491 : Chain :=
  ⟨⟨22326001037074, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22326001037074 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 2365847 (mod 8388608): B = 22326935318290 (mod 79164837199872), clock 43, endpoint 79653874322 + 282429536481 z. -/
def route492 : Chain :=
  ⟨⟨22326935318290, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22326935318290 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 2366052 (mod 8388608): B = 22328869941010 (mod 79164837199872), clock 43, endpoint 8851197368 + 31381059609 z. -/
def route493 : Chain :=
  ⟨⟨22328869941010, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22328869941010 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 2366080 (mod 8388608): B = 22329134182162 (mod 79164837199872), clock 43, endpoint 79661719019 + 282429536481 z. -/
def route494 : Chain :=
  ⟨⟨22329134182162, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22329134182162 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 2366135 (mod 8388608): B = 22329653227282 (mod 79164837199872), clock 43, endpoint 26554523591 + 94143178827 z. -/
def route495 : Chain :=
  ⟨⟨22329653227282, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22329653227282 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 2366340 (mod 8388608): B = 22331587850002 (mod 79164837199872), clock 43, endpoint 239011418270 + 847288609443 z. -/
def route496 : Chain :=
  ⟨⟨22331587850002, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22331587850002 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 2366363 (mod 8388608): B = 22331804905234 (mod 79164837199872), clock 43, endpoint 239013741377 + 847288609443 z. -/
def route497 : Chain :=
  ⟨⟨22331804905234, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22331804905234 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 2366654 (mod 8388608): B = 22334551125778 (mod 79164837199872), clock 43, endpoint 239043133739 + 847288609443 z. -/
def route498 : Chain :=
  ⟨⟨22334551125778, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22334551125778 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 2366692 (mod 8388608): B = 22334909738770 (mod 79164837199872), clock 43, endpoint 26560774658 + 94143178827 z. -/
def route499 : Chain :=
  ⟨⟨22334909738770, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22334909738770 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 2366714 (mod 8388608): B = 22335117356818 (mod 79164837199872), clock 43, endpoint 8853673853 + 31381059609 z. -/
def route500 : Chain :=
  ⟨⟨22335117356818, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22335117356818 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 2366749 (mod 8388608): B = 22335447658258 (mod 79164837199872), clock 43, endpoint 8853804785 + 31381059609 z. -/
def route501 : Chain :=
  ⟨⟨22335447658258, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22335447658258 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 2367351 (mod 8388608): B = 22341128843026 (mod 79164837199872), clock 43, endpoint 239113533998 + 847288609443 z. -/
def route502 : Chain :=
  ⟨⟨22341128843026, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22341128843026 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 2367507 (mod 8388608): B = 22342601043730 (mod 79164837199872), clock 43, endpoint 79709763575 + 282429536481 z. -/
def route503 : Chain :=
  ⟨⟨22342601043730, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22342601043730 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 2367588 (mod 8388608): B = 22343365455634 (mod 79164837199872), clock 43, endpoint 79712490701 + 282429536481 z. -/
def route504 : Chain :=
  ⟨⟨22343365455634, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22343365455634 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 2367704 (mod 8388608): B = 22344460168978 (mod 79164837199872), clock 43, endpoint 26572132073 + 94143178827 z. -/
def route505 : Chain :=
  ⟨⟨22344460168978, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22344460168978 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 2367903 (mod 8388608): B = 22346338168594 (mod 79164837199872), clock 43, endpoint 2952707267 + 10460353203 z. -/
def route506 : Chain :=
  ⟨⟨22346338168594, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22346338168594 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 2367914 (mod 8388608): B = 22346441977618 (mod 79164837199872), clock 43, endpoint 26574488849 + 94143178827 z. -/
def route507 : Chain :=
  ⟨⟨22346441977618, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22346441977618 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 2367979 (mod 8388608): B = 22347055394578 (mod 79164837199872), clock 43, endpoint 26575218326 + 94143178827 z. -/
def route508 : Chain :=
  ⟨⟨22347055394578, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22347055394578 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 2368062 (mod 8388608): B = 22347838680850 (mod 79164837199872), clock 43, endpoint 239185348316 + 847288609443 z. -/
def route509 : Chain :=
  ⟨⟨22347838680850, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22347838680850 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 2368088 (mod 8388608): B = 22348084047634 (mod 79164837199872), clock 43, endpoint 239187974438 + 847288609443 z. -/
def route510 : Chain :=
  ⟨⟨22348084047634, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22348084047634 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 2368110 (mod 8388608): B = 22348291665682 (mod 79164837199872), clock 43, endpoint 79730065514 + 282429536481 z. -/
def route511 : Chain :=
  ⟨⟨22348291665682, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22348291665682 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 2368255 (mod 8388608): B = 22349660057362 (mod 79164837199872), clock 43, endpoint 239204842220 + 847288609443 z. -/
def route512 : Chain :=
  ⟨⟨22349660057362, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22349660057362 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 2368462 (mod 8388608): B = 22351613554450 (mod 79164837199872), clock 43, endpoint 79741916729 + 282429536481 z. -/
def route513 : Chain :=
  ⟨⟨22351613554450, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22351613554450 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 2368841 (mod 8388608): B = 22355190247186 (mod 79164837199872), clock 43, endpoint 79754676986 + 282429536481 z. -/
def route514 : Chain :=
  ⟨⟨22355190247186, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22355190247186 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 2368874 (mod 8388608): B = 22355501674258 (mod 79164837199872), clock 43, endpoint 984639359 + 3486784401 z. -/
def route515 : Chain :=
  ⟨⟨22355501674258, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22355501674258 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 2369212 (mod 8388608): B = 22358691442450 (mod 79164837199872), clock 43, endpoint 79767167897 + 282429536481 z. -/
def route516 : Chain :=
  ⟨⟨22358691442450, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22358691442450 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 2369387 (mod 8388608): B = 22360342949650 (mod 79164837199872), clock 43, endpoint 79773059837 + 282429536481 z. -/
def route517 : Chain :=
  ⟨⟨22360342949650, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22360342949650 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 2369444 (mod 8388608): B = 22360880869138 (mod 79164837199872), clock 43, endpoint 79774978925 + 282429536481 z. -/
def route518 : Chain :=
  ⟨⟨22360880869138, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22360880869138 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 2369473 (mod 8388608): B = 22361154547474 (mod 79164837199872), clock 43, endpoint 239327865911 + 847288609443 z. -/
def route519 : Chain :=
  ⟨⟨22361154547474, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22361154547474 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 2369479 (mod 8388608): B = 22361211170578 (mod 79164837199872), clock 43, endpoint 79776157313 + 282429536481 z. -/
def route520 : Chain :=
  ⟨⟨22361211170578, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22361211170578 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 2371428 (mod 8388608): B = 22379604242194 (mod 79164837199872), clock 43, endpoint 26613925562 + 94143178827 z. -/
def route521 : Chain :=
  ⟨⟨22379604242194, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22379604242194 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 2371514 (mod 8388608): B = 22380415840018 (mod 79164837199872), clock 43, endpoint 79844672153 + 282429536481 z. -/
def route522 : Chain :=
  ⟨⟨22380415840018, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22380415840018 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 2371840 (mod 8388608): B = 22383492362002 (mod 79164837199872), clock 43, endpoint 239566943972 + 847288609443 z. -/
def route523 : Chain :=
  ⟨⟨22383492362002, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22383492362002 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 2372400 (mod 8388608): B = 22388777185042 (mod 79164837199872), clock 43, endpoint 26624834066 + 94143178827 z. -/
def route524 : Chain :=
  ⟨⟨22388777185042, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22388777185042 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 2373026 (mod 8388608): B = 22394684862226 (mod 79164837199872), clock 43, endpoint 26631859502 + 94143178827 z. -/
def route525 : Chain :=
  ⟨⟨22394684862226, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22394684862226 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 2373231 (mod 8388608): B = 22396619484946 (mod 79164837199872), clock 43, endpoint 2959351130 + 10460353203 z. -/
def route526 : Chain :=
  ⟨⟨22396619484946, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22396619484946 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 2373755 (mod 8388608): B = 22401564569362 (mod 79164837199872), clock 43, endpoint 239760367922 + 847288609443 z. -/
def route527 : Chain :=
  ⟨⟨22401564569362, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22401564569362 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 2373819 (mod 8388608): B = 22402168549138 (mod 79164837199872), clock 43, endpoint 79922277407 + 282429536481 z. -/
def route528 : Chain :=
  ⟨⟨22402168549138, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22402168549138 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 2373820 (mod 8388608): B = 22402177986322 (mod 79164837199872), clock 43, endpoint 239766933224 + 847288609443 z. -/
def route529 : Chain :=
  ⟨⟨22402177986322, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22402177986322 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 2373949 (mod 8388608): B = 22403395383058 (mod 79164837199872), clock 43, endpoint 79926654278 + 282429536481 z. -/
def route530 : Chain :=
  ⟨⟨22403395383058, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22403395383058 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 2374279 (mod 8388608): B = 22406509653778 (mod 79164837199872), clock 43, endpoint 26645921597 + 94143178827 z. -/
def route531 : Chain :=
  ⟨⟨22406509653778, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22406509653778 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 2374295 (mod 8388608): B = 22406660648722 (mod 79164837199872), clock 43, endpoint 79938303482 + 282429536481 z. -/
def route532 : Chain :=
  ⟨⟨22406660648722, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22406660648722 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 2375082 (mod 8388608): B = 22414087712530 (mod 79164837199872), clock 43, endpoint 26654933459 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨22414087712530, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22414087712530 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 2375133 (mod 8388608): B = 22414569008914 (mod 79164837199872), clock 43, endpoint 79966517456 + 282429536481 z. -/
def route534 : Chain :=
  ⟨⟨22414569008914, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22414569008914 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 2375182 (mod 8388608): B = 22415031430930 (mod 79164837199872), clock 43, endpoint 239904501590 + 847288609443 z. -/
def route535 : Chain :=
  ⟨⟨22415031430930, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22415031430930 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 2375209 (mod 8388608): B = 22415286234898 (mod 79164837199872), clock 43, endpoint 8885452916 + 31381059609 z. -/
def route536 : Chain :=
  ⟨⟨22415286234898, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22415286234898 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 2375228 (mod 8388608): B = 22415465541394 (mod 79164837199872), clock 43, endpoint 239909147804 + 847288609443 z. -/
def route537 : Chain :=
  ⟨⟨22415465541394, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22415465541394 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 2375410 (mod 8388608): B = 22417183108882 (mod 79164837199872), clock 43, endpoint 79975843553 + 282429536481 z. -/
def route538 : Chain :=
  ⟨⟨22417183108882, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22417183108882 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 2375811 (mod 8388608): B = 22420967419666 (mod 79164837199872), clock 43, endpoint 26663114837 + 94143178827 z. -/
def route539 : Chain :=
  ⟨⟨22420967419666, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22420967419666 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 2375954 (mod 8388608): B = 22422316936978 (mod 79164837199872), clock 43, endpoint 26664719690 + 94143178827 z. -/
def route540 : Chain :=
  ⟨⟨22422316936978, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22422316936978 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 2375966 (mod 8388608): B = 22422430183186 (mod 79164837199872), clock 43, endpoint 79994563085 + 282429536481 z. -/
def route541 : Chain :=
  ⟨⟨22422430183186, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22422430183186 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 2376161 (mod 8388608): B = 22424270434066 (mod 79164837199872), clock 43, endpoint 26667042797 + 94143178827 z. -/
def route542 : Chain :=
  ⟨⟨22424270434066, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22424270434066 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 2376430 (mod 8388608): B = 22426809036562 (mod 79164837199872), clock 43, endpoint 80010185141 + 282429536481 z. -/
def route543 : Chain :=
  ⟨⟨22426809036562, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22426809036562 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 2376809 (mod 8388608): B = 22430385729298 (mod 79164837199872), clock 43, endpoint 987937598 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨22430385729298, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22430385729298 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 2377046 (mod 8388608): B = 22432622341906 (mod 79164837199872), clock 43, endpoint 80030924768 + 282429536481 z. -/
def route545 : Chain :=
  ⟨⟨22432622341906, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22432622341906 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 2377695 (mod 8388608): B = 22438747074322 (mod 79164837199872), clock 43, endpoint 80052775445 + 282429536481 z. -/
def route546 : Chain :=
  ⟨⟨22438747074322, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22438747074322 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 2377833 (mod 8388608): B = 22440049405714 (mod 79164837199872), clock 43, endpoint 2965089692 + 10460353203 z. -/
def route547 : Chain :=
  ⟨⟨22440049405714, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22440049405714 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 2377853 (mod 8388608): B = 22440238149394 (mod 79164837199872), clock 43, endpoint 2965114631 + 10460353203 z. -/
def route548 : Chain :=
  ⟨⟨22440238149394, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22440238149394 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 2378194 (mod 8388608): B = 22443456229138 (mod 79164837199872), clock 43, endpoint 80069575889 + 282429536481 z. -/
def route549 : Chain :=
  ⟨⟨22443456229138, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22443456229138 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 2378281 (mod 8388608): B = 22444277264146 (mod 79164837199872), clock 43, endpoint 240217515074 + 847288609443 z. -/
def route550 : Chain :=
  ⟨⟨22444277264146, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22444277264146 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 2378799 (mod 8388608): B = 22449165725458 (mod 79164837199872), clock 43, endpoint 8898882797 + 31381059609 z. -/
def route551 : Chain :=
  ⟨⟨22449165725458, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22449165725458 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 2378946 (mod 8388608): B = 22450552991506 (mod 79164837199872), clock 43, endpoint 26698298132 + 94143178827 z. -/
def route552 : Chain :=
  ⟨⟨22450552991506, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22450552991506 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 2379049 (mod 8388608): B = 22451525021458 (mod 79164837199872), clock 43, endpoint 26699454074 + 94143178827 z. -/
def route553 : Chain :=
  ⟨⟨22451525021458, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22451525021458 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 2379132 (mod 8388608): B = 22452308307730 (mod 79164837199872), clock 43, endpoint 240303470048 + 847288609443 z. -/
def route554 : Chain :=
  ⟨⟨22452308307730, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22452308307730 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 2379554 (mod 8388608): B = 22456290799378 (mod 79164837199872), clock 43, endpoint 80115364676 + 282429536481 z. -/
def route555 : Chain :=
  ⟨⟨22456290799378, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22456290799378 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 2380093 (mod 8388608): B = 22461377441554 (mod 79164837199872), clock 43, endpoint 26711170616 + 94143178827 z. -/
def route556 : Chain :=
  ⟨⟨22461377441554, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22461377441554 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 2380224 (mod 8388608): B = 22462613712658 (mod 79164837199872), clock 43, endpoint 80137922384 + 282429536481 z. -/
def route557 : Chain :=
  ⟨⟨22462613712658, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22462613712658 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 2381161 (mod 8388608): B = 22471456354066 (mod 79164837199872), clock 43, endpoint 8907718835 + 31381059609 z. -/
def route558 : Chain :=
  ⟨⟨22471456354066, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22471456354066 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 2381195 (mod 8388608): B = 22471777218322 (mod 79164837199872), clock 43, endpoint 2969282009 + 10460353203 z. -/
def route559 : Chain :=
  ⟨⟨22471777218322, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22471777218322 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 2381277 (mod 8388608): B = 22472551067410 (mod 79164837199872), clock 43, endpoint 26724458342 + 94143178827 z. -/
def route560 : Chain :=
  ⟨⟨22472551067410, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22472551067410 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 2381483 (mod 8388608): B = 22474495127314 (mod 79164837199872), clock 43, endpoint 2164868388326 + 7625597484987 z. -/
def route561 : Chain :=
  ⟨⟨22474495127314, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22474495127314 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 2381648 (mod 8388608): B = 22476052262674 (mod 79164837199872), clock 43, endpoint 8909540660 + 31381059609 z. -/
def route562 : Chain :=
  ⟨⟨22476052262674, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22476052262674 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 2381673 (mod 8388608): B = 22476288192274 (mod 79164837199872), clock 43, endpoint 26728902551 + 94143178827 z. -/
def route563 : Chain :=
  ⟨⟨22476288192274, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22476288192274 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 2381938 (mod 8388608): B = 22478789046034 (mod 79164837199872), clock 43, endpoint 26731876574 + 94143178827 z. -/
def route564 : Chain :=
  ⟨⟨22478789046034, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22478789046034 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 2382251 (mod 8388608): B = 22481742884626 (mod 79164837199872), clock 43, endpoint 26735389292 + 94143178827 z. -/
def route565 : Chain :=
  ⟨⟨22481742884626, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22481742884626 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 2383102 (mod 8388608): B = 22489773928210 (mod 79164837199872), clock 43, endpoint 80234819534 + 282429536481 z. -/
def route566 : Chain :=
  ⟨⟨22489773928210, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22489773928210 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 2383259 (mod 8388608): B = 22491255566098 (mod 79164837199872), clock 43, endpoint 240720316337 + 847288609443 z. -/
def route567 : Chain :=
  ⟨⟨22491255566098, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22491255566098 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 2383424 (mod 8388608): B = 22492812701458 (mod 79164837199872), clock 43, endpoint 8916184523 + 31381059609 z. -/
def route568 : Chain :=
  ⟨⟨22492812701458, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22492812701458 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 2383548 (mod 8388608): B = 22493982912274 (mod 79164837199872), clock 43, endpoint 240749506685 + 847288609443 z. -/
def route569 : Chain :=
  ⟨⟨22493982912274, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22493982912274 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 2383806 (mod 8388608): B = 22496417705746 (mod 79164837199872), clock 43, endpoint 8917613552 + 31381059609 z. -/
def route570 : Chain :=
  ⟨⟨22496417705746, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22496417705746 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 2383868 (mod 8388608): B = 22497002811154 (mod 79164837199872), clock 43, endpoint 80260609394 + 282429536481 z. -/
def route571 : Chain :=
  ⟨⟨22497002811154, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22497002811154 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 2383870 (mod 8388608): B = 22497021685522 (mod 79164837199872), clock 43, endpoint 80260676732 + 282429536481 z. -/
def route572 : Chain :=
  ⟨⟨22497021685522, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22497021685522 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 2384059 (mod 8388608): B = 22498805313298 (mod 79164837199872), clock 43, endpoint 240801120074 + 847288609443 z. -/
def route573 : Chain :=
  ⟨⟨22498805313298, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22498805313298 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 2384082 (mod 8388608): B = 22499022368530 (mod 79164837199872), clock 43, endpoint 240803443181 + 847288609443 z. -/
def route574 : Chain :=
  ⟨⟨22499022368530, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22499022368530 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 2384642 (mod 8388608): B = 22504307191570 (mod 79164837199872), clock 43, endpoint 2973580319 + 10460353203 z. -/
def route575 : Chain :=
  ⟨⟨22504307191570, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22504307191570 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 2384688 (mod 8388608): B = 22504741302034 (mod 79164837199872), clock 43, endpoint 26762739113 + 94143178827 z. -/
def route576 : Chain :=
  ⟨⟨22504741302034, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22504741302034 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 2384808 (mod 8388608): B = 22505873764114 (mod 79164837199872), clock 43, endpoint 80292257525 + 282429536481 z. -/
def route577 : Chain :=
  ⟨⟨22505873764114, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22505873764114 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 2385067 (mod 8388608): B = 22508317994770 (mod 79164837199872), clock 43, endpoint 80300977595 + 282429536481 z. -/
def route578 : Chain :=
  ⟨⟨22508317994770, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22508317994770 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 2385663 (mod 8388608): B = 22513942556434 (mod 79164837199872), clock 43, endpoint 26773681286 + 94143178827 z. -/
def route579 : Chain :=
  ⟨⟨22513942556434, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22513942556434 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 2385903 (mod 8388608): B = 22516207480594 (mod 79164837199872), clock 43, endpoint 8925458249 + 31381059609 z. -/
def route580 : Chain :=
  ⟨⟨22516207480594, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22516207480594 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 2386130 (mod 8388608): B = 22518349721362 (mod 79164837199872), clock 43, endpoint 723030902255 + 2541865828329 z. -/
def route581 : Chain :=
  ⟨⟨22518349721362, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22518349721362 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 2386569 (mod 8388608): B = 22522492645138 (mod 79164837199872), clock 43, endpoint 26783849090 + 94143178827 z. -/
def route582 : Chain :=
  ⟨⟨22522492645138, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22522492645138 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 2386871 (mod 8388608): B = 22525342674706 (mod 79164837199872), clock 43, endpoint 241085145215 + 847288609443 z. -/
def route583 : Chain :=
  ⟨⟨22525342674706, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22525342674706 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 2387036 (mod 8388608): B = 22526899810066 (mod 79164837199872), clock 43, endpoint 80367270329 + 282429536481 z. -/
def route584 : Chain :=
  ⟨⟨22526899810066, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22526899810066 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 2387099 (mod 8388608): B = 22527494352658 (mod 79164837199872), clock 43, endpoint 241108174280 + 847288609443 z. -/
def route585 : Chain :=
  ⟨⟨22527494352658, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22527494352658 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 2387106 (mod 8388608): B = 22527560412946 (mod 79164837199872), clock 43, endpoint 80369627105 + 282429536481 z. -/
def route586 : Chain :=
  ⟨⟨22527560412946, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22527560412946 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 2387250 (mod 8388608): B = 22528919367442 (mod 79164837199872), clock 43, endpoint 241123425986 + 847288609443 z. -/
def route587 : Chain :=
  ⟨⟨22528919367442, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22528919367442 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 2387264 (mod 8388608): B = 22529051488018 (mod 79164837199872), clock 43, endpoint 26791648895 + 94143178827 z. -/
def route588 : Chain :=
  ⟨⟨22529051488018, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22529051488018 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 2387305 (mod 8388608): B = 22529438412562 (mod 79164837199872), clock 43, endpoint 2976901004 + 10460353203 z. -/
def route589 : Chain :=
  ⟨⟨22529438412562, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22529438412562 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 2387604 (mod 8388608): B = 22532260130578 (mod 79164837199872), clock 43, endpoint 80386393880 + 282429536481 z. -/
def route590 : Chain :=
  ⟨⟨22532260130578, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22532260130578 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 2387700 (mod 8388608): B = 22533166100242 (mod 79164837199872), clock 43, endpoint 723506634263 + 2541865828329 z. -/
def route591 : Chain :=
  ⟨⟨22533166100242, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22533166100242 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 2387856 (mod 8388608): B = 22534638300946 (mod 79164837199872), clock 43, endpoint 26798292758 + 94143178827 z. -/
def route592 : Chain :=
  ⟨⟨22534638300946, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22534638300946 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 2387888 (mod 8388608): B = 22534940290834 (mod 79164837199872), clock 43, endpoint 241187866967 + 847288609443 z. -/
def route593 : Chain :=
  ⟨⟨22534940290834, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22534940290834 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 2387923 (mod 8388608): B = 22535270592274 (mod 79164837199872), clock 43, endpoint 241191402131 + 847288609443 z. -/
def route594 : Chain :=
  ⟨⟨22535270592274, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22535270592274 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 2388080 (mod 8388608): B = 22536752230162 (mod 79164837199872), clock 43, endpoint 80402419955 + 282429536481 z. -/
def route595 : Chain :=
  ⟨⟨22536752230162, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22536752230162 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 2388313 (mod 8388608): B = 22538951094034 (mod 79164837199872), clock 43, endpoint 80410264652 + 282429536481 z. -/
def route596 : Chain :=
  ⟨⟨22538951094034, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22538951094034 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 2388566 (mod 8388608): B = 22541338701586 (mod 79164837199872), clock 43, endpoint 241256348135 + 847288609443 z. -/
def route597 : Chain :=
  ⟨⟨22541338701586, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22541338701586 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 2388935 (mod 8388608): B = 22544821022482 (mod 79164837199872), clock 43, endpoint 26810402096 + 94143178827 z. -/
def route598 : Chain :=
  ⟨⟨22544821022482, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22544821022482 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 2388950 (mod 8388608): B = 22544962580242 (mod 79164837199872), clock 43, endpoint 723885401792 + 2541865828329 z. -/
def route599 : Chain :=
  ⟨⟨22544962580242, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22544962580242 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 2389281 (mod 8388608): B = 22548086288146 (mod 79164837199872), clock 43, endpoint 241328566478 + 847288609443 z. -/
def route600 : Chain :=
  ⟨⟨22548086288146, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22548086288146 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 2389417 (mod 8388608): B = 22549369745170 (mod 79164837199872), clock 43, endpoint 8938603820 + 31381059609 z. -/
def route601 : Chain :=
  ⟨⟨22549369745170, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22549369745170 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 2389774 (mod 8388608): B = 22552738819858 (mod 79164837199872), clock 43, endpoint 80459453927 + 282429536481 z. -/
def route602 : Chain :=
  ⟨⟨22552738819858, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22552738819858 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 2389854 (mod 8388608): B = 22553493794578 (mod 79164837199872), clock 43, endpoint 241386442154 + 847288609443 z. -/
def route603 : Chain :=
  ⟨⟨22553493794578, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22553493794578 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 2389943 (mod 8388608): B = 22554333703954 (mod 79164837199872), clock 43, endpoint 241395431573 + 847288609443 z. -/
def route604 : Chain :=
  ⟨⟨22554333703954, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22554333703954 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 2390226 (mod 8388608): B = 22557004427026 (mod 79164837199872), clock 43, endpoint 724272047678 + 2541865828329 z. -/
def route605 : Chain :=
  ⟨⟨22557004427026, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22557004427026 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 2390247 (mod 8388608): B = 22557202607890 (mod 79164837199872), clock 43, endpoint 2980569593 + 10460353203 z. -/
def route606 : Chain :=
  ⟨⟨22557202607890, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22557202607890 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 2390990 (mod 8388608): B = 22564214435602 (mod 79164837199872), clock 43, endpoint 26833464830 + 94143178827 z. -/
def route607 : Chain :=
  ⟨⟨22564214435602, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22564214435602 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 2391329 (mod 8388608): B = 22567413640978 (mod 79164837199872), clock 43, endpoint 80511808016 + 282429536481 z. -/
def route608 : Chain :=
  ⟨⟨22567413640978, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22567413640978 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 2391422 (mod 8388608): B = 22568291299090 (mod 79164837199872), clock 43, endpoint 80514939161 + 282429536481 z. -/
def route609 : Chain :=
  ⟨⟨22568291299090, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22568291299090 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 2391492 (mod 8388608): B = 22568951901970 (mod 79164837199872), clock 43, endpoint 80517295937 + 282429536481 z. -/
def route610 : Chain :=
  ⟨⟨22568951901970, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22568951901970 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 2392764 (mod 8388608): B = 22580956000018 (mod 79164837199872), clock 43, endpoint 26853373973 + 94143178827 z. -/
def route611 : Chain :=
  ⟨⟨22580956000018, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22580956000018 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 2392766 (mod 8388608): B = 22580974874386 (mod 79164837199872), clock 43, endpoint 26853396419 + 94143178827 z. -/
def route612 : Chain :=
  ⟨⟨22580974874386, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22580974874386 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 2393651 (mod 8388608): B = 22589326782226 (mod 79164837199872), clock 43, endpoint 80589985634 + 282429536481 z. -/
def route613 : Chain :=
  ⟨⟨22589326782226, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22589326782226 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 2393878 (mod 8388608): B = 22591469022994 (mod 79164837199872), clock 43, endpoint 26865876107 + 94143178827 z. -/
def route614 : Chain :=
  ⟨⟨22591469022994, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22591469022994 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 2394280 (mod 8388608): B = 22595262770962 (mod 79164837199872), clock 43, endpoint 80611162946 + 282429536481 z. -/
def route615 : Chain :=
  ⟨⟨22595262770962, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22595262770962 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 2394541 (mod 8388608): B = 22597725875986 (mod 79164837199872), clock 43, endpoint 26873316785 + 94143178827 z. -/
def route616 : Chain :=
  ⟨⟨22597725875986, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22597725875986 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 2394542 (mod 8388608): B = 22597735313170 (mod 79164837199872), clock 43, endpoint 26873328008 + 94143178827 z. -/
def route617 : Chain :=
  ⟨⟨22597735313170, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22597735313170 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 2394602 (mod 8388608): B = 22598301544210 (mod 79164837199872), clock 43, endpoint 8958000458 + 31381059609 z. -/
def route618 : Chain :=
  ⟨⟨22598301544210, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22598301544210 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 2394889 (mod 8388608): B = 22601010016018 (mod 79164837199872), clock 43, endpoint 26877222299 + 94143178827 z. -/
def route619 : Chain :=
  ⟨⟨22601010016018, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22601010016018 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 2395027 (mod 8388608): B = 22602312347410 (mod 79164837199872), clock 43, endpoint 26878771037 + 94143178827 z. -/
def route620 : Chain :=
  ⟨⟨22602312347410, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22602312347410 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 2395462 (mod 8388608): B = 22606417522450 (mod 79164837199872), clock 43, endpoint 80650958789 + 282429536481 z. -/
def route621 : Chain :=
  ⟨⟨22606417522450, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22606417522450 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 2395818 (mod 8388608): B = 22609777159954 (mod 79164837199872), clock 43, endpoint 8962549409 + 31381059609 z. -/
def route622 : Chain :=
  ⟨⟨22609777159954, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22609777159954 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 2396002 (mod 8388608): B = 22611513601810 (mod 79164837199872), clock 43, endpoint 26889713210 + 94143178827 z. -/
def route623 : Chain :=
  ⟨⟨22611513601810, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22611513601810 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 2396018 (mod 8388608): B = 22611664596754 (mod 79164837199872), clock 43, endpoint 80669678321 + 282429536481 z. -/
def route624 : Chain :=
  ⟨⟨22611664596754, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22611664596754 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 2396167 (mod 8388608): B = 22613070737170 (mod 79164837199872), clock 43, endpoint 2987951663 + 10460353203 z. -/
def route625 : Chain :=
  ⟨⟨22613070737170, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22613070737170 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 2396324 (mod 8388608): B = 22614552375058 (mod 79164837199872), clock 43, endpoint 242039942390 + 847288609443 z. -/
def route626 : Chain :=
  ⟨⟨22614552375058, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22614552375058 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 2396552 (mod 8388608): B = 22616704053010 (mod 79164837199872), clock 43, endpoint 242062971455 + 847288609443 z. -/
def route627 : Chain :=
  ⟨⟨22616704053010, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22616704053010 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 2396687 (mod 8388608): B = 22617978072850 (mod 79164837199872), clock 43, endpoint 8965800263 + 31381059609 z. -/
def route628 : Chain :=
  ⟨⟨22617978072850, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22617978072850 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 2397038 (mod 8388608): B = 22621290524434 (mod 79164837199872), clock 43, endpoint 80704019909 + 282429536481 z. -/
def route629 : Chain :=
  ⟨⟨22621290524434, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22621290524434 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 2397725 (mod 8388608): B = 22627773869842 (mod 79164837199872), clock 43, endpoint 80727149981 + 282429536481 z. -/
def route630 : Chain :=
  ⟨⟨22627773869842, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22627773869842 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 2397756 (mod 8388608): B = 22628066422546 (mod 79164837199872), clock 43, endpoint 242184581081 + 847288609443 z. -/
def route631 : Chain :=
  ⟨⟨22628066422546, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22628066422546 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 2398177 (mod 8388608): B = 22632039477010 (mod 79164837199872), clock 43, endpoint 80742368018 + 282429536481 z. -/
def route632 : Chain :=
  ⟨⟨22632039477010, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22632039477010 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 2398366 (mod 8388608): B = 22633823104786 (mod 79164837199872), clock 43, endpoint 242246193932 + 847288609443 z. -/
def route633 : Chain :=
  ⟨⟨22633823104786, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22633823104786 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 2398498 (mod 8388608): B = 22635068813074 (mod 79164837199872), clock 43, endpoint 8972575058 + 31381059609 z. -/
def route634 : Chain :=
  ⟨⟨22635068813074, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22635068813074 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 2398785 (mod 8388608): B = 22637777284882 (mod 79164837199872), clock 43, endpoint 242288514893 + 847288609443 z. -/
def route635 : Chain :=
  ⟨⟨22637777284882, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22637777284882 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 2399011 (mod 8388608): B = 22639910088466 (mod 79164837199872), clock 43, endpoint 80770447316 + 282429536481 z. -/
def route636 : Chain :=
  ⟨⟨22639910088466, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22639910088466 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 2399030 (mod 8388608): B = 22640089394962 (mod 79164837199872), clock 43, endpoint 26923695671 + 94143178827 z. -/
def route637 : Chain :=
  ⟨⟨22640089394962, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22640089394962 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 2399310 (mod 8388608): B = 22642731806482 (mod 79164837199872), clock 43, endpoint 26926838039 + 94143178827 z. -/
def route638 : Chain :=
  ⟨⟨22642731806482, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22642731806482 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 2399358 (mod 8388608): B = 22643184791314 (mod 79164837199872), clock 43, endpoint 6543352545329 + 22876792454961 z. -/
def route639 : Chain :=
  ⟨⟨22643184791314, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22643184791314 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 2399437 (mod 8388608): B = 22643930328850 (mod 79164837199872), clock 43, endpoint 8976087776 + 31381059609 z. -/
def route640 : Chain :=
  ⟨⟨22643930328850, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22643930328850 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 2399614 (mod 8388608): B = 22645600710418 (mod 79164837199872), clock 43, endpoint 80790749255 + 282429536481 z. -/
def route641 : Chain :=
  ⟨⟨22645600710418, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22645600710418 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 2399647 (mod 8388608): B = 22645912137490 (mod 79164837199872), clock 43, endpoint 8976873368 + 31381059609 z. -/
def route642 : Chain :=
  ⟨⟨22645912137490, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22645912137490 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 2399969 (mod 8388608): B = 22648950910738 (mod 79164837199872), clock 43, endpoint 242408104427 + 847288609443 z. -/
def route643 : Chain :=
  ⟨⟨22648950910738, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22648950910738 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 2400001 (mod 8388608): B = 22649252900626 (mod 79164837199872), clock 43, endpoint 80803778858 + 282429536481 z. -/
def route644 : Chain :=
  ⟨⟨22649252900626, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22649252900626 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 2400020 (mod 8388608): B = 22649432207122 (mod 79164837199872), clock 43, endpoint 80804418554 + 282429536481 z. -/
def route645 : Chain :=
  ⟨⟨22649432207122, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22649432207122 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 2400322 (mod 8388608): B = 22652282236690 (mod 79164837199872), clock 43, endpoint 26938195454 + 94143178827 z. -/
def route646 : Chain :=
  ⟨⟨22652282236690, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22652282236690 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 2401213 (mod 8388608): B = 22660690767634 (mod 79164837199872), clock 43, endpoint 8982731639 + 31381059609 z. -/
def route647 : Chain :=
  ⟨⟨22660690767634, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22660690767634 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 2401587 (mod 8388608): B = 22664220274450 (mod 79164837199872), clock 43, endpoint 80857176662 + 282429536481 z. -/
def route648 : Chain :=
  ⟨⟨22664220274450, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22664220274450 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 2402292 (mod 8388608): B = 22670873489170 (mod 79164837199872), clock 43, endpoint 242642738279 + 847288609443 z. -/
def route649 : Chain :=
  ⟨⟨22670873489170, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22670873489170 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 2402365 (mod 8388608): B = 22671562403602 (mod 79164837199872), clock 43, endpoint 8987041172 + 31381059609 z. -/
def route650 : Chain :=
  ⟨⟨22671562403602, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22671562403602 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 2402577 (mod 8388608): B = 22673563086610 (mod 79164837199872), clock 43, endpoint 80890508204 + 282429536481 z. -/
def route651 : Chain :=
  ⟨⟨22673563086610, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22673563086610 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 2403154 (mod 8388608): B = 22679008341778 (mod 79164837199872), clock 43, endpoint 80909934770 + 282429536481 z. -/
def route652 : Chain :=
  ⟨⟨22679008341778, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22679008341778 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 2403432 (mod 8388608): B = 22681631878930 (mod 79164837199872), clock 43, endpoint 80919294536 + 282429536481 z. -/
def route653 : Chain :=
  ⟨⟨22681631878930, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22681631878930 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 2403451 (mod 8388608): B = 22681811185426 (mod 79164837199872), clock 43, endpoint 26973311411 + 94143178827 z. -/
def route654 : Chain :=
  ⟨⟨22681811185426, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22681811185426 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 2404151 (mod 8388608): B = 22688417214226 (mod 79164837199872), clock 43, endpoint 26981167331 + 94143178827 z. -/
def route655 : Chain :=
  ⟨⟨22688417214226, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22688417214226 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 2404333 (mod 8388608): B = 22690134781714 (mod 79164837199872), clock 43, endpoint 26983209869 + 94143178827 z. -/
def route656 : Chain :=
  ⟨⟨22690134781714, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22690134781714 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 2404409 (mod 8388608): B = 22690852007698 (mod 79164837199872), clock 43, endpoint 80952188393 + 282429536481 z. -/
def route657 : Chain :=
  ⟨⟨22690852007698, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22690852007698 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 2404801 (mod 8388608): B = 22694551383826 (mod 79164837199872), clock 43, endpoint 80965386335 + 282429536481 z. -/
def route658 : Chain :=
  ⟨⟨22694551383826, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22694551383826 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 2405166 (mod 8388608): B = 22697995955986 (mod 79164837199872), clock 43, endpoint 242933025710 + 847288609443 z. -/
def route659 : Chain :=
  ⟨⟨22697995955986, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22697995955986 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 2405243 (mod 8388608): B = 22698722619154 (mod 79164837199872), clock 43, endpoint 80980267691 + 282429536481 z. -/
def route660 : Chain :=
  ⟨⟨22698722619154, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22698722619154 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 2405325 (mod 8388608): B = 22699496468242 (mod 79164837199872), clock 43, endpoint 8998114277 + 31381059609 z. -/
def route661 : Chain :=
  ⟨⟨22699496468242, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22699496468242 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 2405602 (mod 8388608): B = 22702110568210 (mod 79164837199872), clock 43, endpoint 8999150510 + 31381059609 z. -/
def route662 : Chain :=
  ⟨⟨22702110568210, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22702110568210 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 2405983 (mod 8388608): B = 22705706135314 (mod 79164837199872), clock 43, endpoint 3000191933 + 10460353203 z. -/
def route663 : Chain :=
  ⟨⟨22705706135314, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22705706135314 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 2406237 (mod 8388608): B = 22708103180050 (mod 79164837199872), clock 43, endpoint 27004577969 + 94143178827 z. -/
def route664 : Chain :=
  ⟨⟨22708103180050, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22708103180050 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 2406388 (mod 8388608): B = 22709528194834 (mod 79164837199872), clock 43, endpoint 243056453420 + 847288609443 z. -/
def route665 : Chain :=
  ⟨⟨22709528194834, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22709528194834 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 2406689 (mod 8388608): B = 22712368787218 (mod 79164837199872), clock 43, endpoint 27009650648 + 94143178827 z. -/
def route666 : Chain :=
  ⟨⟨22712368787218, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22712368787218 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 2406882 (mod 8388608): B = 22714190163730 (mod 79164837199872), clock 43, endpoint 81035449913 + 282429536481 z. -/
def route667 : Chain :=
  ⟨⟨22714190163730, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22714190163730 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 2407457 (mod 8388608): B = 22719616544530 (mod 79164837199872), clock 43, endpoint 243164427416 + 847288609443 z. -/
def route668 : Chain :=
  ⟨⟨22719616544530, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22719616544530 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 2407684 (mod 8388608): B = 22721758785298 (mod 79164837199872), clock 43, endpoint 243187355477 + 847288609443 z. -/
def route669 : Chain :=
  ⟨⟨22721758785298, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22721758785298 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 2407687 (mod 8388608): B = 22721787096850 (mod 79164837199872), clock 43, endpoint 9006950315 + 31381059609 z. -/
def route670 : Chain :=
  ⟨⟨22721787096850, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22721787096850 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 2407768 (mod 8388608): B = 22722551508754 (mod 79164837199872), clock 43, endpoint 27021759986 + 94143178827 z. -/
def route671 : Chain :=
  ⟨⟨22722551508754, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22722551508754 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 2407872 (mod 8388608): B = 22723532975890 (mod 79164837199872), clock 43, endpoint 27022927151 + 94143178827 z. -/
def route672 : Chain :=
  ⟨⟨22723532975890, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22723532975890 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 2407888 (mod 8388608): B = 22723683970834 (mod 79164837199872), clock 43, endpoint 81069320144 + 282429536481 z. -/
def route673 : Chain :=
  ⟨⟨22723683970834, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22723683970834 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 2408063 (mod 8388608): B = 22725335478034 (mod 79164837199872), clock 43, endpoint 81075212084 + 282429536481 z. -/
def route674 : Chain :=
  ⟨⟨22725335478034, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22725335478034 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 2408295 (mod 8388608): B = 22727524904722 (mod 79164837199872), clock 43, endpoint 27027674372 + 94143178827 z. -/
def route675 : Chain :=
  ⟨⟨22727524904722, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22727524904722 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 2408457 (mod 8388608): B = 22729053728530 (mod 79164837199872), clock 43, endpoint 9009830819 + 31381059609 z. -/
def route676 : Chain :=
  ⟨⟨22729053728530, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22729053728530 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 2408478 (mod 8388608): B = 22729251909394 (mod 79164837199872), clock 43, endpoint 243267553187 + 847288609443 z. -/
def route677 : Chain :=
  ⟨⟨22729251909394, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22729251909394 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 2408723 (mod 8388608): B = 22731564019474 (mod 79164837199872), clock 43, endpoint 81097433111 + 282429536481 z. -/
def route678 : Chain :=
  ⟨⟨22731564019474, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22731564019474 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 2409083 (mod 8388608): B = 22734961405714 (mod 79164837199872), clock 43, endpoint 81109553672 + 282429536481 z. -/
def route679 : Chain :=
  ⟨⟨22734961405714, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22734961405714 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 2409524 (mod 8388608): B = 22739123203858 (mod 79164837199872), clock 43, endpoint 81124401359 + 282429536481 z. -/
def route680 : Chain :=
  ⟨⟨22739123203858, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22739123203858 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 2409641 (mod 8388608): B = 22740227354386 (mod 79164837199872), clock 43, endpoint 9014260061 + 31381059609 z. -/
def route681 : Chain :=
  ⟨⟨22740227354386, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22740227354386 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 2410023 (mod 8388608): B = 22743832358674 (mod 79164837199872), clock 43, endpoint 9015689090 + 31381059609 z. -/
def route682 : Chain :=
  ⟨⟨22743832358674, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22743832358674 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 2410483 (mod 8388608): B = 22748173463314 (mod 79164837199872), clock 43, endpoint 27052229729 + 94143178827 z. -/
def route683 : Chain :=
  ⟨⟨22748173463314, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22748173463314 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 2410857 (mod 8388608): B = 22751702970130 (mod 79164837199872), clock 43, endpoint 9018809012 + 31381059609 z. -/
def route684 : Chain :=
  ⟨⟨22751702970130, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22751702970130 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 2410889 (mod 8388608): B = 22752004960018 (mod 79164837199872), clock 43, endpoint 9018928721 + 31381059609 z. -/
def route685 : Chain :=
  ⟨⟨22752004960018, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22752004960018 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 2410899 (mod 8388608): B = 22752099331858 (mod 79164837199872), clock 43, endpoint 243512085503 + 847288609443 z. -/
def route686 : Chain :=
  ⟨⟨22752099331858, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22752099331858 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 2411007 (mod 8388608): B = 22753118547730 (mod 79164837199872), clock 43, endpoint 27058110446 + 94143178827 z. -/
def route687 : Chain :=
  ⟨⟨22753118547730, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22753118547730 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 2411239 (mod 8388608): B = 22755307974418 (mod 79164837199872), clock 43, endpoint 9020238041 + 31381059609 z. -/
def route688 : Chain :=
  ⟨⟨22755307974418, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22755307974418 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 2411335 (mod 8388608): B = 22756213944082 (mod 79164837199872), clock 43, endpoint 81185374514 + 282429536481 z. -/
def route689 : Chain :=
  ⟨⟨22756213944082, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22756213944082 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 2411624 (mod 8388608): B = 22758941290258 (mod 79164837199872), clock 43, endpoint 81195104630 + 282429536481 z. -/
def route690 : Chain :=
  ⟨⟨22758941290258, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22758941290258 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 2411714 (mod 8388608): B = 22759790636818 (mod 79164837199872), clock 43, endpoint 27066044924 + 94143178827 z. -/
def route691 : Chain :=
  ⟨⟨22759790636818, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22759790636818 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 2412121 (mod 8388608): B = 22763631570706 (mod 79164837199872), clock 43, endpoint 27070612580 + 94143178827 z. -/
def route692 : Chain :=
  ⟨⟨22763631570706, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22763631570706 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 2412391 (mod 8388608): B = 22766179610386 (mod 79164837199872), clock 43, endpoint 9024547574 + 31381059609 z. -/
def route693 : Chain :=
  ⟨⟨22766179610386, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22766179610386 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 2412457 (mod 8388608): B = 22766802464530 (mod 79164837199872), clock 43, endpoint 3008264825 + 10460353203 z. -/
def route694 : Chain :=
  ⟨⟨22766802464530, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22766802464530 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 2412745 (mod 8388608): B = 22769520373522 (mod 79164837199872), clock 43, endpoint 243698540132 + 847288609443 z. -/
def route695 : Chain :=
  ⟨⟨22769520373522, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22769520373522 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 2413094 (mod 8388608): B = 22772813950738 (mod 79164837199872), clock 43, endpoint 27081532307 + 94143178827 z. -/
def route696 : Chain :=
  ⟨⟨22772813950738, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22772813950738 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 2413182 (mod 8388608): B = 22773644422930 (mod 79164837199872), clock 43, endpoint 731228037509 + 2541865828329 z. -/
def route697 : Chain :=
  ⟨⟨22773644422930, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22773644422930 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 2413226 (mod 8388608): B = 22774059659026 (mod 79164837199872), clock 43, endpoint 81249041126 + 282429536481 z. -/
def route698 : Chain :=
  ⟨⟨22774059659026, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22774059659026 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 2413738 (mod 8388608): B = 22778891497234 (mod 79164837199872), clock 43, endpoint 81266279258 + 282429536481 z. -/
def route699 : Chain :=
  ⟨⟨22778891497234, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22778891497234 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 2413831 (mod 8388608): B = 22779769155346 (mod 79164837199872), clock 43, endpoint 3009978164 + 10460353203 z. -/
def route700 : Chain :=
  ⟨⟨22779769155346, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22779769155346 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 2414177 (mod 8388608): B = 22783034421010 (mod 79164837199872), clock 43, endpoint 27093686537 + 94143178827 z. -/
def route701 : Chain :=
  ⟨⟨22783034421010, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22783034421010 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 2414482 (mod 8388608): B = 22785912762130 (mod 79164837199872), clock 43, endpoint 9032369825 + 31381059609 z. -/
def route702 : Chain :=
  ⟨⟨22785912762130, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22785912762130 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 2414792 (mod 8388608): B = 22788838289170 (mod 79164837199872), clock 43, endpoint 81301765565 + 282429536481 z. -/
def route703 : Chain :=
  ⟨⟨22788838289170, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22788838289170 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 2414871 (mod 8388608): B = 22789583826706 (mod 79164837199872), clock 43, endpoint 27101475119 + 94143178827 z. -/
def route704 : Chain :=
  ⟨⟨22789583826706, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22789583826706 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 2415310 (mod 8388608): B = 22793726750482 (mod 79164837199872), clock 43, endpoint 9035467301 + 31381059609 z. -/
def route705 : Chain :=
  ⟨⟨22793726750482, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22793726750482 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 2415743 (mod 8388608): B = 22797813051154 (mod 79164837199872), clock 43, endpoint 27111261350 + 94143178827 z. -/
def route706 : Chain :=
  ⟨⟨22797813051154, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22797813051154 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 2415840 (mod 8388608): B = 22798728458002 (mod 79164837199872), clock 43, endpoint 81337049864 + 282429536481 z. -/
def route707 : Chain :=
  ⟨⟨22798728458002, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22798728458002 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 2415919 (mod 8388608): B = 22799473995538 (mod 79164837199872), clock 43, endpoint 1004193947 + 3486784401 z. -/
def route708 : Chain :=
  ⟨⟨22799473995538, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22799473995538 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 2416014 (mod 8388608): B = 22800370528018 (mod 79164837199872), clock 43, endpoint 81342908135 + 282429536481 z. -/
def route709 : Chain :=
  ⟨⟨22800370528018, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22800370528018 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 2416080 (mod 8388608): B = 22800993382162 (mod 79164837199872), clock 43, endpoint 81345130238 + 282429536481 z. -/
def route710 : Chain :=
  ⟨⟨22800993382162, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22800993382162 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 2416335 (mod 8388608): B = 22803399864082 (mod 79164837199872), clock 43, endpoint 27117905213 + 94143178827 z. -/
def route711 : Chain :=
  ⟨⟨22803399864082, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22803399864082 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 2416459 (mod 8388608): B = 22804570074898 (mod 79164837199872), clock 43, endpoint 9039765611 + 31381059609 z. -/
def route712 : Chain :=
  ⟨⟨22804570074898, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22804570074898 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 2416783 (mod 8388608): B = 22807627722514 (mod 79164837199872), clock 43, endpoint 9040977668 + 31381059609 z. -/
def route713 : Chain :=
  ⟨⟨22807627722514, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22807627722514 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 2416784 (mod 8388608): B = 22807637159698 (mod 79164837199872), clock 43, endpoint 27122944223 + 94143178827 z. -/
def route714 : Chain :=
  ⟨⟨22807637159698, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22807637159698 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 2416974 (mod 8388608): B = 22809430224658 (mod 79164837199872), clock 43, endpoint 81375229631 + 282429536481 z. -/
def route715 : Chain :=
  ⟨⟨22809430224658, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22809430224658 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 2417121 (mod 8388608): B = 22810817490706 (mod 79164837199872), clock 43, endpoint 9042242096 + 31381059609 z. -/
def route716 : Chain :=
  ⟨⟨22810817490706, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22810817490706 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 2417167 (mod 8388608): B = 22811251601170 (mod 79164837199872), clock 43, endpoint 27127242533 + 94143178827 z. -/
def route717 : Chain :=
  ⟨⟨22811251601170, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22811251601170 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 2417623 (mod 8388608): B = 22815554957074 (mod 79164837199872), clock 43, endpoint 81397080308 + 282429536481 z. -/
def route718 : Chain :=
  ⟨⟨22815554957074, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22815554957074 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 2417640 (mod 8388608): B = 22815715389202 (mod 79164837199872), clock 43, endpoint 244192958003 + 847288609443 z. -/
def route719 : Chain :=
  ⟨⟨22815715389202, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22815715389202 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 2417716 (mod 8388608): B = 22816432615186 (mod 79164837199872), clock 43, endpoint 81400211453 + 282429536481 z. -/
def route720 : Chain :=
  ⟨⟨22816432615186, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22816432615186 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 2418283 (mod 8388608): B = 22821783498514 (mod 79164837199872), clock 43, endpoint 27139767113 + 94143178827 z. -/
def route721 : Chain :=
  ⟨⟨22821783498514, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22821783498514 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 2418305 (mod 8388608): B = 22821991116562 (mod 79164837199872), clock 43, endpoint 9046671338 + 31381059609 z. -/
def route722 : Chain :=
  ⟨⟨22821991116562, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22821991116562 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 2418745 (mod 8388608): B = 22826143477522 (mod 79164837199872), clock 43, endpoint 27144952019 + 94143178827 z. -/
def route723 : Chain :=
  ⟨⟨22826143477522, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22826143477522 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 2419935 (mod 8388608): B = 22837373726482 (mod 79164837199872), clock 43, endpoint 81474921245 + 282429536481 z. -/
def route724 : Chain :=
  ⟨⟨22837373726482, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22837373726482 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 2419987 (mod 8388608): B = 22837864460050 (mod 79164837199872), clock 43, endpoint 27158890664 + 94143178827 z. -/
def route725 : Chain :=
  ⟨⟨22837864460050, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22837864460050 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 2420371 (mod 8388608): B = 22841488338706 (mod 79164837199872), clock 43, endpoint 27163200197 + 94143178827 z. -/
def route726 : Chain :=
  ⟨⟨22841488338706, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22841488338706 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 2420894 (mod 8388608): B = 22846423985938 (mod 79164837199872), clock 43, endpoint 244521627209 + 847288609443 z. -/
def route727 : Chain :=
  ⟨⟨22846423985938, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22846423985938 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 2421168 (mod 8388608): B = 22849009774354 (mod 79164837199872), clock 43, endpoint 244549302491 + 847288609443 z. -/
def route728 : Chain :=
  ⟨⟨22849009774354, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22849009774354 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 2421518 (mod 8388608): B = 22852312788754 (mod 79164837199872), clock 43, endpoint 27176072681 + 94143178827 z. -/
def route729 : Chain :=
  ⟨⟨22852312788754, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22852312788754 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 2421556 (mod 8388608): B = 22852671401746 (mod 79164837199872), clock 43, endpoint 733765476908 + 2541865828329 z. -/
def route730 : Chain :=
  ⟨⟨22852671401746, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22852671401746 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 2422404 (mod 8388608): B = 22860674133778 (mod 79164837199872), clock 43, endpoint 81558048089 + 282429536481 z. -/
def route731 : Chain :=
  ⟨⟨22860674133778, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22860674133778 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 2422529 (mod 8388608): B = 22861853781778 (mod 79164837199872), clock 43, endpoint 27187418873 + 94143178827 z. -/
def route732 : Chain :=
  ⟨⟨22861853781778, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22861853781778 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 2422663 (mod 8388608): B = 22863118364434 (mod 79164837199872), clock 43, endpoint 81566768159 + 282429536481 z. -/
def route733 : Chain :=
  ⟨⟨22863118364434, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22863118364434 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 2423204 (mod 8388608): B = 22868223880978 (mod 79164837199872), clock 43, endpoint 734264844014 + 2541865828329 z. -/
def route734 : Chain :=
  ⟨⟨22868223880978, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22868223880978 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 2423329 (mod 8388608): B = 22869403528978 (mod 79164837199872), clock 43, endpoint 27196397066 + 94143178827 z. -/
def route735 : Chain :=
  ⟨⟨22869403528978, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22869403528978 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 2423630 (mod 8388608): B = 22872244121362 (mod 79164837199872), clock 43, endpoint 9066591704 + 31381059609 z. -/
def route736 : Chain :=
  ⟨⟨22872244121362, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22872244121362 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 2424226 (mod 8388608): B = 22877868683026 (mod 79164837199872), clock 43, endpoint 81619391594 + 282429536481 z. -/
def route737 : Chain :=
  ⟨⟨22877868683026, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22877868683026 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 2424388 (mod 8388608): B = 22879397506834 (mod 79164837199872), clock 43, endpoint 81624845846 + 282429536481 z. -/
def route738 : Chain :=
  ⟨⟨22879397506834, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22879397506834 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 2424447 (mod 8388608): B = 22879954300690 (mod 79164837199872), clock 43, endpoint 81626832272 + 282429536481 z. -/
def route739 : Chain :=
  ⟨⟨22879954300690, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22879954300690 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 2424468 (mod 8388608): B = 22880152481554 (mod 79164837199872), clock 43, endpoint 244882617911 + 847288609443 z. -/
def route740 : Chain :=
  ⟨⟨22880152481554, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22880152481554 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 2424702 (mod 8388608): B = 22882360782610 (mod 79164837199872), clock 43, endpoint 81635417669 + 282429536481 z. -/
def route741 : Chain :=
  ⟨⟨22882360782610, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22882360782610 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 2424703 (mod 8388608): B = 22882370219794 (mod 79164837199872), clock 43, endpoint 81635451338 + 282429536481 z. -/
def route742 : Chain :=
  ⟨⟨22882370219794, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22882370219794 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 2425032 (mod 8388608): B = 22885475053330 (mod 79164837199872), clock 43, endpoint 244939584548 + 847288609443 z. -/
def route743 : Chain :=
  ⟨⟨22885475053330, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22885475053330 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 2425615 (mod 8388608): B = 22890976931602 (mod 79164837199872), clock 43, endpoint 3024672473 + 10460353203 z. -/
def route744 : Chain :=
  ⟨⟨22890976931602, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22890976931602 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 2426173 (mod 8388608): B = 22896242880274 (mod 79164837199872), clock 43, endpoint 9076104848 + 31381059609 z. -/
def route745 : Chain :=
  ⟨⟨22896242880274, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22896242880274 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 2426344 (mod 8388608): B = 22897856638738 (mod 79164837199872), clock 43, endpoint 245072102678 + 847288609443 z. -/
def route746 : Chain :=
  ⟨⟨22897856638738, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22897856638738 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 2426403 (mod 8388608): B = 22898413432594 (mod 79164837199872), clock 43, endpoint 735234185861 + 2541865828329 z. -/
def route747 : Chain :=
  ⟨⟨22898413432594, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22898413432594 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 2426555 (mod 8388608): B = 22899847884562 (mod 79164837199872), clock 43, endpoint 9077533877 + 31381059609 z. -/
def route748 : Chain :=
  ⟨⟨22899847884562, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22899847884562 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 2426756 (mod 8388608): B = 22901744758546 (mod 79164837199872), clock 43, endpoint 81704572202 + 282429536481 z. -/
def route749 : Chain :=
  ⟨⟨22901744758546, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22901744758546 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 2427248 (mod 8388608): B = 22906387853074 (mod 79164837199872), clock 43, endpoint 245163410903 + 847288609443 z. -/
def route750 : Chain :=
  ⟨⟨22906387853074, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22906387853074 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 2427300 (mod 8388608): B = 22906878586642 (mod 79164837199872), clock 43, endpoint 735505989437 + 2541865828329 z. -/
def route751 : Chain :=
  ⟨⟨22906878586642, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22906878586642 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 2427634 (mod 8388608): B = 22910030606098 (mod 79164837199872), clock 43, endpoint 9081570323 + 31381059609 z. -/
def route752 : Chain :=
  ⟨⟨22910030606098, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22910030606098 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 2427711 (mod 8388608): B = 22910757269266 (mod 79164837199872), clock 43, endpoint 81736725356 + 282429536481 z. -/
def route753 : Chain :=
  ⟨⟨22910757269266, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22910757269266 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 2427917 (mod 8388608): B = 22912701329170 (mod 79164837199872), clock 43, endpoint 9082629002 + 31381059609 z. -/
def route754 : Chain :=
  ⟨⟨22912701329170, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22912701329170 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 2428299 (mod 8388608): B = 22916306333458 (mod 79164837199872), clock 43, endpoint 9084058031 + 31381059609 z. -/
def route755 : Chain :=
  ⟨⟨22916306333458, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22916306333458 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 2428356 (mod 8388608): B = 22916844252946 (mod 79164837199872), clock 43, endpoint 735825972242 + 2541865828329 z. -/
def route756 : Chain :=
  ⟨⟨22916844252946, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22916844252946 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 2428831 (mod 8388608): B = 22921326915346 (mod 79164837199872), clock 43, endpoint 27258144590 + 94143178827 z. -/
def route757 : Chain :=
  ⟨⟨22921326915346, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22921326915346 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 2428957 (mod 8388608): B = 22922516000530 (mod 79164837199872), clock 43, endpoint 3028839851 + 10460353203 z. -/
def route758 : Chain :=
  ⟨⟨22922516000530, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22922516000530 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 2428985 (mod 8388608): B = 22922780241682 (mod 79164837199872), clock 43, endpoint 81779618675 + 282429536481 z. -/
def route759 : Chain :=
  ⟨⟨22922780241682, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22922780241682 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 2429192 (mod 8388608): B = 22924733738770 (mod 79164837199872), clock 43, endpoint 81786587996 + 282429536481 z. -/
def route760 : Chain :=
  ⟨⟨22924733738770, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22924733738770 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 2429305 (mod 8388608): B = 22925800140562 (mod 79164837199872), clock 43, endpoint 9087821390 + 31381059609 z. -/
def route761 : Chain :=
  ⟨⟨22925800140562, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22925800140562 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 2429410 (mod 8388608): B = 22926791044882 (mod 79164837199872), clock 43, endpoint 9088214186 + 31381059609 z. -/
def route762 : Chain :=
  ⟨⟨22926791044882, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22926791044882 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 2429483 (mod 8388608): B = 22927479959314 (mod 79164837199872), clock 43, endpoint 9088487273 + 31381059609 z. -/
def route763 : Chain :=
  ⟨⟨22927479959314, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22927479959314 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 2429488 (mod 8388608): B = 22927527145234 (mod 79164837199872), clock 43, endpoint 245389661372 + 847288609443 z. -/
def route764 : Chain :=
  ⟨⟨22927527145234, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22927527145234 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 2429838 (mod 8388608): B = 22930830159634 (mod 79164837199872), clock 43, endpoint 27269445890 + 94143178827 z. -/
def route765 : Chain :=
  ⟨⟨22930830159634, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22930830159634 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 2430254 (mod 8388608): B = 22934756028178 (mod 79164837199872), clock 43, endpoint 245467030952 + 847288609443 z. -/
def route766 : Chain :=
  ⟨⟨22934756028178, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22934756028178 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 2430674 (mod 8388608): B = 22938719645458 (mod 79164837199872), clock 43, endpoint 27278828102 + 94143178827 z. -/
def route767 : Chain :=
  ⟨⟨22938719645458, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22938719645458 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 2430683 (mod 8388608): B = 22938804580114 (mod 79164837199872), clock 43, endpoint 245510361956 + 847288609443 z. -/
def route768 : Chain :=
  ⟨⟨22938804580114, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22938804580114 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 2430747 (mod 8388608): B = 22939408559890 (mod 79164837199872), clock 43, endpoint 81838942085 + 282429536481 z. -/
def route769 : Chain :=
  ⟨⟨22939408559890, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22939408559890 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 2430948 (mod 8388608): B = 22941305433874 (mod 79164837199872), clock 43, endpoint 81845709398 + 282429536481 z. -/
def route770 : Chain :=
  ⟨⟨22941305433874, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22941305433874 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 2430952 (mod 8388608): B = 22941343182610 (mod 79164837199872), clock 43, endpoint 27281948024 + 94143178827 z. -/
def route771 : Chain :=
  ⟨⟨22941343182610, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22941343182610 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 2431351 (mod 8388608): B = 22945108619026 (mod 79164837199872), clock 43, endpoint 81859277693 + 282429536481 z. -/
def route772 : Chain :=
  ⟨⟨22945108619026, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22945108619026 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 2431420 (mod 8388608): B = 22945759784722 (mod 79164837199872), clock 43, endpoint 81861600800 + 282429536481 z. -/
def route773 : Chain :=
  ⟨⟨22945759784722, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22945759784722 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 2432128 (mod 8388608): B = 22952441310994 (mod 79164837199872), clock 43, endpoint 81885437903 + 282429536481 z. -/
def route774 : Chain :=
  ⟨⟨22952441310994, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22952441310994 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 2432302 (mod 8388608): B = 22954083381010 (mod 79164837199872), clock 43, endpoint 81891296174 + 282429536481 z. -/
def route775 : Chain :=
  ⟨⟨22954083381010, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22954083381010 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 2432466 (mod 8388608): B = 22955631079186 (mod 79164837199872), clock 43, endpoint 81896817764 + 282429536481 z. -/
def route776 : Chain :=
  ⟨⟨22955631079186, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22955631079186 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 2432511 (mod 8388608): B = 22956055752466 (mod 79164837199872), clock 43, endpoint 81898332833 + 282429536481 z. -/
def route777 : Chain :=
  ⟨⟨22956055752466, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22956055752466 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 2432555 (mod 8388608): B = 22956470988562 (mod 79164837199872), clock 43, endpoint 27299938079 + 94143178827 z. -/
def route778 : Chain :=
  ⟨⟨22956470988562, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22956470988562 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 2432638 (mod 8388608): B = 22957254274834 (mod 79164837199872), clock 43, endpoint 737123478275 + 2541865828329 z. -/
def route779 : Chain :=
  ⟨⟨22957254274834, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22957254274834 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 2432682 (mod 8388608): B = 22957669510930 (mod 79164837199872), clock 43, endpoint 9100454456 + 31381059609 z. -/
def route780 : Chain :=
  ⟨⟨22957669510930, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22957669510930 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 2433046 (mod 8388608): B = 22961104645906 (mod 79164837199872), clock 43, endpoint 245749035998 + 847288609443 z. -/
def route781 : Chain :=
  ⟨⟨22961104645906, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22961104645906 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 2433198 (mod 8388608): B = 22962539097874 (mod 79164837199872), clock 43, endpoint 81921462905 + 282429536481 z. -/
def route782 : Chain :=
  ⟨⟨22962539097874, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22962539097874 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 2433831 (mod 8388608): B = 22968512835346 (mod 79164837199872), clock 43, endpoint 9104752766 + 31381059609 z. -/
def route783 : Chain :=
  ⟨⟨22968512835346, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22968512835346 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 2434414 (mod 8388608): B = 22974014713618 (mod 79164837199872), clock 43, endpoint 81962403464 + 282429536481 z. -/
def route784 : Chain :=
  ⟨⟨22974014713618, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22974014713618 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 2434466 (mod 8388608): B = 22974505447186 (mod 79164837199872), clock 43, endpoint 245892462635 + 847288609443 z. -/
def route785 : Chain :=
  ⟨⟨22974505447186, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22974505447186 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 2434649 (mod 8388608): B = 22976232451858 (mod 79164837199872), clock 43, endpoint 27323438501 + 94143178827 z. -/
def route786 : Chain :=
  ⟨⟨22976232451858, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22976232451858 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 2434729 (mod 8388608): B = 22976987426578 (mod 79164837199872), clock 43, endpoint 81973008956 + 282429536481 z. -/
def route787 : Chain :=
  ⟨⟨22976987426578, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22976987426578 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 2434738 (mod 8388608): B = 22977072361234 (mod 79164837199872), clock 43, endpoint 9108145775 + 31381059609 z. -/
def route788 : Chain :=
  ⟨⟨22977072361234, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22977072361234 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 2434818 (mod 8388608): B = 22977827335954 (mod 79164837199872), clock 43, endpoint 27325335143 + 94143178827 z. -/
def route789 : Chain :=
  ⟨⟨22977827335954, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22977827335954 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 2434886 (mod 8388608): B = 22978469064466 (mod 79164837199872), clock 43, endpoint 27326098289 + 94143178827 z. -/
def route790 : Chain :=
  ⟨⟨22978469064466, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22978469064466 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 2435306 (mod 8388608): B = 22982432681746 (mod 79164837199872), clock 43, endpoint 3036756872 + 10460353203 z. -/
def route791 : Chain :=
  ⟨⟨22982432681746, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22982432681746 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 2435930 (mod 8388608): B = 22988321484562 (mod 79164837199872), clock 43, endpoint 27337814831 + 94143178827 z. -/
def route792 : Chain :=
  ⟨⟨22988321484562, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22988321484562 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 2436175 (mod 8388608): B = 22990633594642 (mod 79164837199872), clock 43, endpoint 27340564403 + 94143178827 z. -/
def route793 : Chain :=
  ⟨⟨22990633594642, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22990633594642 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 2436206 (mod 8388608): B = 22990926147346 (mod 79164837199872), clock 43, endpoint 2214613896887 + 7625597484987 z. -/
def route794 : Chain :=
  ⟨⟨22990926147346, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22990926147346 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 2436334 (mod 8388608): B = 22992134106898 (mod 79164837199872), clock 43, endpoint 246081139364 + 847288609443 z. -/
def route795 : Chain :=
  ⟨⟨22992134106898, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22992134106898 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 2436592 (mod 8388608): B = 22994568900370 (mod 79164837199872), clock 43, endpoint 27345244286 + 94143178827 z. -/
def route796 : Chain :=
  ⟨⟨22994568900370, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22994568900370 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 2437587 (mod 8388608): B = 23003958898450 (mod 79164837199872), clock 43, endpoint 246207698219 + 847288609443 z. -/
def route797 : Chain :=
  ⟨⟨23003958898450, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23003958898450 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 2437799 (mod 8388608): B = 23005959581458 (mod 79164837199872), clock 43, endpoint 3039865571 + 10460353203 z. -/
def route798 : Chain :=
  ⟨⟨23005959581458, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23005959581458 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 2437837 (mod 8388608): B = 23006318194450 (mod 79164837199872), clock 43, endpoint 3039912956 + 10460353203 z. -/
def route799 : Chain :=
  ⟨⟨23006318194450, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23006318194450 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 2437966 (mod 8388608): B = 23007535591186 (mod 79164837199872), clock 43, endpoint 82081992998 + 282429536481 z. -/
def route800 : Chain :=
  ⟨⟨23007535591186, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23007535591186 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 2438057 (mod 8388608): B = 23008394374930 (mod 79164837199872), clock 43, endpoint 9120561869 + 31381059609 z. -/
def route801 : Chain :=
  ⟨⟨23008394374930, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23008394374930 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 2438058 (mod 8388608): B = 23008403812114 (mod 79164837199872), clock 43, endpoint 27361696826 + 94143178827 z. -/
def route802 : Chain :=
  ⟨⟨23008403812114, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23008403812114 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 2438071 (mod 8388608): B = 23008526495506 (mod 79164837199872), clock 43, endpoint 82085528162 + 282429536481 z. -/
def route803 : Chain :=
  ⟨⟨23008526495506, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23008526495506 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 2438601 (mod 8388608): B = 23013528203026 (mod 79164837199872), clock 43, endpoint 3040865642 + 10460353203 z. -/
def route804 : Chain :=
  ⟨⟨23013528203026, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23013528203026 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 2438678 (mod 8388608): B = 23014254866194 (mod 79164837199872), clock 43, endpoint 246317894318 + 847288609443 z. -/
def route805 : Chain :=
  ⟨⟨23014254866194, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23014254866194 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 2438855 (mod 8388608): B = 23015925247762 (mod 79164837199872), clock 43, endpoint 27370641350 + 94143178827 z. -/
def route806 : Chain :=
  ⟨⟨23015925247762, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23015925247762 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 2438879 (mod 8388608): B = 23016151740178 (mod 79164837199872), clock 43, endpoint 9123636899 + 31381059609 z. -/
def route807 : Chain :=
  ⟨⟨23016151740178, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23016151740178 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 2439342 (mod 8388608): B = 23020521156370 (mod 79164837199872), clock 43, endpoint 27376106825 + 94143178827 z. -/
def route808 : Chain :=
  ⟨⟨23020521156370, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23020521156370 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 2439449 (mod 8388608): B = 23021530935058 (mod 79164837199872), clock 43, endpoint 27377307659 + 94143178827 z. -/
def route809 : Chain :=
  ⟨⟨23021530935058, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23021530935058 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 2439635 (mod 8388608): B = 23023286251282 (mod 79164837199872), clock 43, endpoint 739243667369 + 2541865828329 z. -/
def route810 : Chain :=
  ⟨⟨23023286251282, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23023286251282 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 2439966 (mod 8388608): B = 23026409959186 (mod 79164837199872), clock 43, endpoint 246447988337 + 847288609443 z. -/
def route811 : Chain :=
  ⟨⟨23026409959186, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23026409959186 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 2440482 (mod 8388608): B = 23031279546130 (mod 79164837199872), clock 43, endpoint 3043211195 + 10460353203 z. -/
def route812 : Chain :=
  ⟨⟨23031279546130, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23031279546130 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 2441002 (mod 8388608): B = 23036186881810 (mod 79164837199872), clock 43, endpoint 9131578859 + 31381059609 z. -/
def route813 : Chain :=
  ⟨⟨23036186881810, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23036186881810 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 2441257 (mod 8388608): B = 23038593363730 (mod 79164837199872), clock 43, endpoint 27397598375 + 94143178827 z. -/
def route814 : Chain :=
  ⟨⟨23038593363730, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23038593363730 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 2441342 (mod 8388608): B = 23039395524370 (mod 79164837199872), clock 43, endpoint 82195656923 + 282429536481 z. -/
def route815 : Chain :=
  ⟨⟨23039395524370, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23039395524370 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 2441951 (mod 8388608): B = 23045142769426 (mod 79164837199872), clock 43, endpoint 246648482615 + 847288609443 z. -/
def route816 : Chain :=
  ⟨⟨23045142769426, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23045142769426 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 2442579 (mod 8388608): B = 23051069320978 (mod 79164837199872), clock 43, endpoint 27412434839 + 94143178827 z. -/
def route817 : Chain :=
  ⟨⟨23051069320978, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23051069320978 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 2442684 (mod 8388608): B = 23052060225298 (mod 79164837199872), clock 43, endpoint 27413613227 + 94143178827 z. -/
def route818 : Chain :=
  ⟨⟨23052060225298, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23052060225298 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 2442719 (mod 8388608): B = 23052390526738 (mod 79164837199872), clock 43, endpoint 27414006023 + 94143178827 z. -/
def route819 : Chain :=
  ⟨⟨23052390526738, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23052390526738 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 2443224 (mod 8388608): B = 23057156304658 (mod 79164837199872), clock 43, endpoint 82259020523 + 282429536481 z. -/
def route820 : Chain :=
  ⟨⟨23057156304658, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23057156304658 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 2443375 (mod 8388608): B = 23058581319442 (mod 79164837199872), clock 43, endpoint 3046818683 + 10460353203 z. -/
def route821 : Chain :=
  ⟨⟨23058581319442, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23058581319442 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 2443825 (mod 8388608): B = 23062828052242 (mod 79164837199872), clock 43, endpoint 9142139459 + 31381059609 z. -/
def route822 : Chain :=
  ⟨⟨23062828052242, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23062828052242 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 2443964 (mod 8388608): B = 23064139820818 (mod 79164837199872), clock 43, endpoint 82283935007 + 282429536481 z. -/
def route823 : Chain :=
  ⟨⟨23064139820818, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23064139820818 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 2444179 (mod 8388608): B = 23066168815378 (mod 79164837199872), clock 43, endpoint 246873521027 + 847288609443 z. -/
def route824 : Chain :=
  ⟨⟨23066168815378, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23066168815378 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 2444459 (mod 8388608): B = 23068811226898 (mod 79164837199872), clock 43, endpoint 27433533593 + 94143178827 z. -/
def route825 : Chain :=
  ⟨⟨23068811226898, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23068811226898 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 2444637 (mod 8388608): B = 23070491045650 (mod 79164837199872), clock 43, endpoint 27435531242 + 94143178827 z. -/
def route826 : Chain :=
  ⟨⟨23070491045650, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23070491045650 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 2444944 (mod 8388608): B = 23073388261138 (mod 79164837199872), clock 43, endpoint 246950789600 + 847288609443 z. -/
def route827 : Chain :=
  ⟨⟨23073388261138, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23073388261138 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 2445153 (mod 8388608): B = 23075360632594 (mod 79164837199872), clock 43, endpoint 2222747096195 + 7625597484987 z. -/
def route828 : Chain :=
  ⟨⟨23075360632594, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23075360632594 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 2445226 (mod 8388608): B = 23076049547026 (mod 79164837199872), clock 43, endpoint 27442141436 + 94143178827 z. -/
def route829 : Chain :=
  ⟨⟨23076049547026, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23076049547026 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 2445738 (mod 8388608): B = 23080881385234 (mod 79164837199872), clock 43, endpoint 9149295827 + 31381059609 z. -/
def route830 : Chain :=
  ⟨⟨23080881385234, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23080881385234 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 2445802 (mod 8388608): B = 23081485365010 (mod 79164837199872), clock 43, endpoint 82345817207 + 282429536481 z. -/
def route831 : Chain :=
  ⟨⟨23081485365010, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23081485365010 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 2446216 (mod 8388608): B = 23085392359186 (mod 79164837199872), clock 43, endpoint 82359755849 + 282429536481 z. -/
def route832 : Chain :=
  ⟨⟨23085392359186, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23085392359186 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 2446320 (mod 8388608): B = 23086373826322 (mod 79164837199872), clock 43, endpoint 82363257344 + 282429536481 z. -/
def route833 : Chain :=
  ⟨⟨23086373826322, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23086373826322 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 2446412 (mod 8388608): B = 23087242047250 (mod 79164837199872), clock 43, endpoint 82366354820 + 282429536481 z. -/
def route834 : Chain :=
  ⟨⟨23087242047250, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23087242047250 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 2446464 (mod 8388608): B = 23087732780818 (mod 79164837199872), clock 43, endpoint 247104316703 + 847288609443 z. -/
def route835 : Chain :=
  ⟨⟨23087732780818, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23087732780818 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 2446890 (mod 8388608): B = 23091753021202 (mod 79164837199872), clock 43, endpoint 9153605360 + 31381059609 z. -/
def route836 : Chain :=
  ⟨⟨23091753021202, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23091753021202 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 2447645 (mod 8388608): B = 23098878095122 (mod 79164837199872), clock 43, endpoint 82407867743 + 282429536481 z. -/
def route837 : Chain :=
  ⟨⟨23098878095122, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23098878095122 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 2447662 (mod 8388608): B = 23099038527250 (mod 79164837199872), clock 43, endpoint 27469480034 + 94143178827 z. -/
def route838 : Chain :=
  ⟨⟨23099038527250, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23099038527250 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 2447747 (mod 8388608): B = 23099840687890 (mod 79164837199872), clock 43, endpoint 82411301900 + 282429536481 z. -/
def route839 : Chain :=
  ⟨⟨23099840687890, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23099840687890 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 2448046 (mod 8388608): B = 23102662405906 (mod 79164837199872), clock 43, endpoint 27473789567 + 94143178827 z. -/
def route840 : Chain :=
  ⟨⟨23102662405906, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23102662405906 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 2448103 (mod 8388608): B = 23103200325394 (mod 79164837199872), clock 43, endpoint 9158143088 + 31381059609 z. -/
def route841 : Chain :=
  ⟨⟨23103200325394, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23103200325394 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 2448896 (mod 8388608): B = 23110684012306 (mod 79164837199872), clock 43, endpoint 82449986690 + 282429536481 z. -/
def route842 : Chain :=
  ⟨⟨23110684012306, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23110684012306 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 2449028 (mod 8388608): B = 23111929720594 (mod 79164837199872), clock 43, endpoint 2226269634158 + 7625597484987 z. -/
def route843 : Chain :=
  ⟨⟨23111929720594, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23111929720594 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 2449058 (mod 8388608): B = 23112212836114 (mod 79164837199872), clock 43, endpoint 27485146982 + 94143178827 z. -/
def route844 : Chain :=
  ⟨⟨23112212836114, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23112212836114 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 2449357 (mod 8388608): B = 23115034554130 (mod 79164837199872), clock 43, endpoint 9162834194 + 31381059609 z. -/
def route845 : Chain :=
  ⟨⟨23115034554130, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23115034554130 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 2449662 (mod 8388608): B = 23117912895250 (mod 79164837199872), clock 43, endpoint 82475776550 + 282429536481 z. -/
def route846 : Chain :=
  ⟨⟨23117912895250, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23117912895250 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 2450239 (mod 8388608): B = 23123358150418 (mod 79164837199872), clock 43, endpoint 27498401039 + 94143178827 z. -/
def route847 : Chain :=
  ⟨⟨23123358150418, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23123358150418 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 2451280 (mod 8388608): B = 23133182258962 (mod 79164837199872), clock 43, endpoint 247590755210 + 847288609443 z. -/
def route848 : Chain :=
  ⟨⟨23133182258962, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23133182258962 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 2451369 (mod 8388608): B = 23134022168338 (mod 79164837199872), clock 43, endpoint 742799233892 + 2541865828329 z. -/
def route849 : Chain :=
  ⟨⟨23134022168338, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23134022168338 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 2452467 (mod 8388608): B = 23144384196370 (mod 79164837199872), clock 43, endpoint 27523405307 + 94143178827 z. -/
def route850 : Chain :=
  ⟨⟨23144384196370, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23144384196370 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 2452489 (mod 8388608): B = 23144591814418 (mod 79164837199872), clock 43, endpoint 9174550736 + 31381059609 z. -/
def route851 : Chain :=
  ⟨⟨23144591814418, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23144591814418 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 2452553 (mod 8388608): B = 23145195794194 (mod 79164837199872), clock 43, endpoint 82573111388 + 282429536481 z. -/
def route852 : Chain :=
  ⟨⟨23145195794194, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23145195794194 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 2452658 (mod 8388608): B = 23146186698514 (mod 79164837199872), clock 43, endpoint 82576646552 + 282429536481 z. -/
def route853 : Chain :=
  ⟨⟨23146186698514, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23146186698514 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 2452771 (mod 8388608): B = 23147253100306 (mod 79164837199872), clock 43, endpoint 82580451059 + 282429536481 z. -/
def route854 : Chain :=
  ⟨⟨23147253100306, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23147253100306 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 2452951 (mod 8388608): B = 23148951793426 (mod 79164837199872), clock 43, endpoint 247759534019 + 847288609443 z. -/
def route855 : Chain :=
  ⟨⟨23148951793426, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23148951793426 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 2453087 (mod 8388608): B = 23150235250450 (mod 79164837199872), clock 43, endpoint 9176787803 + 31381059609 z. -/
def route856 : Chain :=
  ⟨⟨23150235250450, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23150235250450 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 2453127 (mod 8388608): B = 23150612737810 (mod 79164837199872), clock 43, endpoint 27530812316 + 94143178827 z. -/
def route857 : Chain :=
  ⟨⟨23150612737810, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23150612737810 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 2453199 (mod 8388608): B = 23151292215058 (mod 79164837199872), clock 43, endpoint 27531620354 + 94143178827 z. -/
def route858 : Chain :=
  ⟨⟨23151292215058, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23151292215058 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 2453568 (mod 8388608): B = 23154774535954 (mod 79164837199872), clock 43, endpoint 9178587182 + 31381059609 z. -/
def route859 : Chain :=
  ⟨⟨23154774535954, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23154774535954 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 2453745 (mod 8388608): B = 23156444917522 (mod 79164837199872), clock 43, endpoint 3059749775 + 10460353203 z. -/
def route860 : Chain :=
  ⟨⟨23156444917522, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23156444917522 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 2453896 (mod 8388608): B = 23157869932306 (mod 79164837199872), clock 43, endpoint 743564950301 + 2541865828329 z. -/
def route861 : Chain :=
  ⟨⟨23157869932306, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23157869932306 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 2454450 (mod 8388608): B = 23163098132242 (mod 79164837199872), clock 43, endpoint 27545660003 + 94143178827 z. -/
def route862 : Chain :=
  ⟨⟨23163098132242, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23163098132242 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 2454651 (mod 8388608): B = 23164995006226 (mod 79164837199872), clock 43, endpoint 82643747321 + 282429536481 z. -/
def route863 : Chain :=
  ⟨⟨23164995006226, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23164995006226 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 2454660 (mod 8388608): B = 23165079940882 (mod 79164837199872), clock 43, endpoint 247932151004 + 847288609443 z. -/
def route864 : Chain :=
  ⟨⟨23165079940882, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23165079940882 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 2454863 (mod 8388608): B = 23166995689234 (mod 79164837199872), clock 43, endpoint 9183431666 + 31381059609 z. -/
def route865 : Chain :=
  ⟨⟨23166995689234, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23166995689234 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 2454972 (mod 8388608): B = 23168024342290 (mod 79164837199872), clock 43, endpoint 27551518274 + 94143178827 z. -/
def route866 : Chain :=
  ⟨⟨23168024342290, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23168024342290 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 2455305 (mod 8388608): B = 23171166924562 (mod 79164837199872), clock 43, endpoint 82665766340 + 282429536481 z. -/
def route867 : Chain :=
  ⟨⟨23171166924562, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23171166924562 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 2455355 (mod 8388608): B = 23171638783762 (mod 79164837199872), clock 43, endpoint 27555816584 + 94143178827 z. -/
def route868 : Chain :=
  ⟨⟨23171638783762, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23171638783762 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 2455465 (mod 8388608): B = 23172676874002 (mod 79164837199872), clock 43, endpoint 27557051087 + 94143178827 z. -/
def route869 : Chain :=
  ⟨⟨23172676874002, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23172676874002 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 2455510 (mod 8388608): B = 23173101547282 (mod 79164837199872), clock 43, endpoint 82672668326 + 282429536481 z. -/
def route870 : Chain :=
  ⟨⟨23173101547282, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23173101547282 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 2455828 (mod 8388608): B = 23176102571794 (mod 79164837199872), clock 43, endpoint 248050124462 + 847288609443 z. -/
def route871 : Chain :=
  ⟨⟨23176102571794, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23176102571794 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 2455939 (mod 8388608): B = 23177150099218 (mod 79164837199872), clock 43, endpoint 82687111994 + 282429536481 z. -/
def route872 : Chain :=
  ⟨⟨23177150099218, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23177150099218 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 2456047 (mod 8388608): B = 23178169315090 (mod 79164837199872), clock 43, endpoint 9187860908 + 31381059609 z. -/
def route873 : Chain :=
  ⟨⟨23178169315090, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23178169315090 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 2456487 (mod 8388608): B = 23182321676050 (mod 79164837199872), clock 43, endpoint 82705562183 + 282429536481 z. -/
def route874 : Chain :=
  ⟨⟨23182321676050, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23182321676050 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 2457216 (mod 8388608): B = 23189201383186 (mod 79164837199872), clock 43, endpoint 82730106317 + 282429536481 z. -/
def route875 : Chain :=
  ⟨⟨23189201383186, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23189201383186 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 2457289 (mod 8388608): B = 23189890297618 (mod 79164837199872), clock 43, endpoint 82732564100 + 282429536481 z. -/
def route876 : Chain :=
  ⟨⟨23189890297618, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23189890297618 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 2457618 (mod 8388608): B = 23192995131154 (mod 79164837199872), clock 43, endpoint 27581213648 + 94143178827 z. -/
def route877 : Chain :=
  ⟨⟨23192995131154, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23192995131154 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 2457843 (mod 8388608): B = 23195118497554 (mod 79164837199872), clock 43, endpoint 82751216294 + 282429536481 z. -/
def route878 : Chain :=
  ⟨⟨23195118497554, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23195118497554 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 2458171 (mod 8388608): B = 23198213893906 (mod 79164837199872), clock 43, endpoint 82762259471 + 282429536481 z. -/
def route879 : Chain :=
  ⟨⟨23198213893906, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23198213893906 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 2458416 (mod 8388608): B = 23200526003986 (mod 79164837199872), clock 43, endpoint 2234803721015 + 7625597484987 z. -/
def route880 : Chain :=
  ⟨⟨23200526003986, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23200526003986 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 2458640 (mod 8388608): B = 23202639933202 (mod 79164837199872), clock 43, endpoint 248334149603 + 847288609443 z. -/
def route881 : Chain :=
  ⟨⟨23202639933202, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23202639933202 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 2459081 (mod 8388608): B = 23206801731346 (mod 79164837199872), clock 43, endpoint 27597632519 + 94143178827 z. -/
def route882 : Chain :=
  ⟨⟨23206801731346, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23206801731346 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 2459161 (mod 8388608): B = 23207556706066 (mod 79164837199872), clock 43, endpoint 27598530338 + 94143178827 z. -/
def route883 : Chain :=
  ⟨⟨23207556706066, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23207556706066 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 2459420 (mod 8388608): B = 23210000936722 (mod 79164837199872), clock 43, endpoint 82804311083 + 282429536481 z. -/
def route884 : Chain :=
  ⟨⟨23210000936722, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23210000936722 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 2459776 (mod 8388608): B = 23213360574226 (mod 79164837199872), clock 43, endpoint 27605432324 + 94143178827 z. -/
def route885 : Chain :=
  ⟨⟨23213360574226, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23213360574226 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 2459800 (mod 8388608): B = 23213587066642 (mod 79164837199872), clock 43, endpoint 9201900557 + 31381059609 z. -/
def route886 : Chain :=
  ⟨⟨23213587066642, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23213587066642 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 2460368 (mod 8388608): B = 23218947387154 (mod 79164837199872), clock 43, endpoint 27612076187 + 94143178827 z. -/
def route887 : Chain :=
  ⟨⟨23218947387154, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23218947387154 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 2460662 (mod 8388608): B = 23221721919250 (mod 79164837199872), clock 43, endpoint 82846127018 + 282429536481 z. -/
def route888 : Chain :=
  ⟨⟨23221721919250, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23221721919250 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 2461184 (mod 8388608): B = 23226648129298 (mod 79164837199872), clock 43, endpoint 82863701831 + 282429536481 z. -/
def route889 : Chain :=
  ⟨⟨23226648129298, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23226648129298 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 2461331 (mod 8388608): B = 23228035395346 (mod 79164837199872), clock 43, endpoint 9207627896 + 31381059609 z. -/
def route890 : Chain :=
  ⟨⟨23228035395346, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23228035395346 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 2461344 (mod 8388608): B = 23228158078738 (mod 79164837199872), clock 43, endpoint 27623029583 + 94143178827 z. -/
def route891 : Chain :=
  ⟨⟨23228158078738, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23228158078738 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 2461449 (mod 8388608): B = 23229148983058 (mod 79164837199872), clock 43, endpoint 27624207971 + 94143178827 z. -/
def route892 : Chain :=
  ⟨⟨23229148983058, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23229148983058 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 2461822 (mod 8388608): B = 23232669052690 (mod 79164837199872), clock 43, endpoint 82885182158 + 282429536481 z. -/
def route893 : Chain :=
  ⟨⟨23232669052690, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23232669052690 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 2461857 (mod 8388608): B = 23232999354130 (mod 79164837199872), clock 43, endpoint 82886360546 + 282429536481 z. -/
def route894 : Chain :=
  ⟨⟨23232999354130, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23232999354130 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 2462168 (mod 8388608): B = 23235934318354 (mod 79164837199872), clock 43, endpoint 9210759041 + 31381059609 z. -/
def route895 : Chain :=
  ⟨⟨23235934318354, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23235934318354 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 2462491 (mod 8388608): B = 23238982528786 (mod 79164837199872), clock 43, endpoint 27635902067 + 94143178827 z. -/
def route896 : Chain :=
  ⟨⟨23238982528786, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23238982528786 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 2462686 (mod 8388608): B = 23240822779666 (mod 79164837199872), clock 43, endpoint 248742814511 + 847288609443 z. -/
def route897 : Chain :=
  ⟨⟨23240822779666, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23240822779666 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 2462894 (mod 8388608): B = 23242785713938 (mod 79164837199872), clock 43, endpoint 82921274498 + 282429536481 z. -/
def route898 : Chain :=
  ⟨⟨23242785713938, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23242785713938 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 2463120 (mod 8388608): B = 23244918517522 (mod 79164837199872), clock 43, endpoint 27642961172 + 94143178827 z. -/
def route899 : Chain :=
  ⟨⟨23244918517522, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23244918517522 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 2463389 (mod 8388608): B = 23247457120018 (mod 79164837199872), clock 43, endpoint 3071775566 + 10460353203 z. -/
def route900 : Chain :=
  ⟨⟨23247457120018, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23247457120018 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 2463517 (mod 8388608): B = 23248665079570 (mod 79164837199872), clock 43, endpoint 82942249799 + 282429536481 z. -/
def route901 : Chain :=
  ⟨⟨23248665079570, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23248665079570 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 2463702 (mod 8388608): B = 23250410958610 (mod 79164837199872), clock 43, endpoint 82948478420 + 282429536481 z. -/
def route902 : Chain :=
  ⟨⟨23250410958610, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23250410958610 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 2463745 (mod 8388608): B = 23250816757522 (mod 79164837199872), clock 43, endpoint 27649975385 + 94143178827 z. -/
def route903 : Chain :=
  ⟨⟨23250816757522, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23250816757522 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 2463860 (mod 8388608): B = 23251902033682 (mod 79164837199872), clock 43, endpoint 746584181990 + 2541865828329 z. -/
def route904 : Chain :=
  ⟨⟨23251902033682, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23251902033682 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 2463876 (mod 8388608): B = 23252053028626 (mod 79164837199872), clock 43, endpoint 82954336691 + 282429536481 z. -/
def route905 : Chain :=
  ⟨⟨23252053028626, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23252053028626 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 2464179 (mod 8388608): B = 23254912495378 (mod 79164837199872), clock 43, endpoint 248893614488 + 847288609443 z. -/
def route906 : Chain :=
  ⟨⟨23254912495378, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23254912495378 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 2464302 (mod 8388608): B = 23256073269010 (mod 79164837199872), clock 43, endpoint 27656226452 + 94143178827 z. -/
def route907 : Chain :=
  ⟨⟨23256073269010, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23256073269010 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 2464723 (mod 8388608): B = 23260046323474 (mod 79164837199872), clock 43, endpoint 82982853677 + 282429536481 z. -/
def route908 : Chain :=
  ⟨⟨23260046323474, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23260046323474 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 2464816 (mod 8388608): B = 23260923981586 (mod 79164837199872), clock 43, endpoint 82985984822 + 282429536481 z. -/
def route909 : Chain :=
  ⟨⟨23260923981586, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23260923981586 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 2464964 (mod 8388608): B = 23262320684818 (mod 79164837199872), clock 43, endpoint 248972903156 + 847288609443 z. -/
def route910 : Chain :=
  ⟨⟨23262320684818, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23262320684818 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 2465265 (mod 8388608): B = 23265161277202 (mod 79164837199872), clock 43, endpoint 9222344651 + 31381059609 z. -/
def route911 : Chain :=
  ⟨⟨23265161277202, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23265161277202 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 2465512 (mod 8388608): B = 23267492261650 (mod 79164837199872), clock 43, endpoint 83009417906 + 282429536481 z. -/
def route912 : Chain :=
  ⟨⟨23267492261650, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23267492261650 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 2465555 (mod 8388608): B = 23267898060562 (mod 79164837199872), clock 43, endpoint 27670288547 + 94143178827 z. -/
def route913 : Chain :=
  ⟨⟨23267898060562, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23267898060562 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 2466247 (mod 8388608): B = 23274428591890 (mod 79164837199872), clock 43, endpoint 83034164051 + 282429536481 z. -/
def route914 : Chain :=
  ⟨⟨23274428591890, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23274428591890 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 2467054 (mod 8388608): B = 23282044399378 (mod 79164837199872), clock 43, endpoint 27687111437 + 94143178827 z. -/
def route915 : Chain :=
  ⟨⟨23282044399378, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23282044399378 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 2467533 (mod 8388608): B = 23286564810514 (mod 79164837199872), clock 43, endpoint 83077461389 + 282429536481 z. -/
def route916 : Chain :=
  ⟨⟨23286564810514, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23286564810514 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 2467891 (mod 8388608): B = 23289943322386 (mod 79164837199872), clock 43, endpoint 83089514612 + 282429536481 z. -/
def route917 : Chain :=
  ⟨⟨23289943322386, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23289943322386 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 2467972 (mod 8388608): B = 23290707734290 (mod 79164837199872), clock 43, endpoint 83092241738 + 282429536481 z. -/
def route918 : Chain :=
  ⟨⟨23290707734290, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23290707734290 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 2468291 (mod 8388608): B = 23293718195986 (mod 79164837199872), clock 43, endpoint 747926837111 + 2541865828329 z. -/
def route919 : Chain :=
  ⟨⟨23293718195986, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23293718195986 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 2468330 (mod 8388608): B = 23294086246162 (mod 79164837199872), clock 43, endpoint 9233810552 + 31381059609 z. -/
def route920 : Chain :=
  ⟨⟨23294086246162, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23294086246162 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 2468471 (mod 8388608): B = 23295416889106 (mod 79164837199872), clock 43, endpoint 83109042182 + 282429536481 z. -/
def route921 : Chain :=
  ⟨⟨23295416889106, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23295416889106 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 2469272 (mod 8388608): B = 23302976073490 (mod 79164837199872), clock 43, endpoint 9237334493 + 31381059609 z. -/
def route922 : Chain :=
  ⟨⟨23302976073490, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23302976073490 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 2469574 (mod 8388608): B = 23305826103058 (mod 79164837199872), clock 43, endpoint 83146178234 + 282429536481 z. -/
def route923 : Chain :=
  ⟨⟨23305826103058, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23305826103058 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 2469802 (mod 8388608): B = 23307977781010 (mod 79164837199872), clock 43, endpoint 27717951530 + 94143178827 z. -/
def route924 : Chain :=
  ⟨⟨23307977781010, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23307977781010 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 2470096 (mod 8388608): B = 23310752313106 (mod 79164837199872), clock 43, endpoint 83163753047 + 282429536481 z. -/
def route925 : Chain :=
  ⟨⟨23310752313106, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23310752313106 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 2470131 (mod 8388608): B = 23311082614546 (mod 79164837199872), clock 43, endpoint 83164931435 + 282429536481 z. -/
def route926 : Chain :=
  ⟨⟨23311082614546, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23311082614546 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 2470148 (mod 8388608): B = 23311243046674 (mod 79164837199872), clock 43, endpoint 249496511384 + 847288609443 z. -/
def route927 : Chain :=
  ⟨⟨23311243046674, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23311243046674 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 2470208 (mod 8388608): B = 23311809277714 (mod 79164837199872), clock 43, endpoint 9240835988 + 31381059609 z. -/
def route928 : Chain :=
  ⟨⟨23311809277714, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23311809277714 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 2470356 (mod 8388608): B = 23313205980946 (mod 79164837199872), clock 43, endpoint 249517520354 + 847288609443 z. -/
def route929 : Chain :=
  ⟨⟨23313205980946, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23313205980946 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 2471256 (mod 8388608): B = 23321699446546 (mod 79164837199872), clock 43, endpoint 83202808187 + 282429536481 z. -/
def route930 : Chain :=
  ⟨⟨23321699446546, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23321699446546 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 2471287 (mod 8388608): B = 23321991999250 (mod 79164837199872), clock 43, endpoint 9244872434 + 31381059609 z. -/
def route931 : Chain :=
  ⟨⟨23321991999250, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23321991999250 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 2471335 (mod 8388608): B = 23322444984082 (mod 79164837199872), clock 43, endpoint 27735155993 + 94143178827 z. -/
def route932 : Chain :=
  ⟨⟨23322444984082, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23322444984082 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 2471357 (mod 8388608): B = 23322652602130 (mod 79164837199872), clock 43, endpoint 9245134298 + 31381059609 z. -/
def route933 : Chain :=
  ⟨⟨23322652602130, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23322652602130 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 2471752 (mod 8388608): B = 23326380289810 (mod 79164837199872), clock 43, endpoint 27739835876 + 94143178827 z. -/
def route934 : Chain :=
  ⟨⟨23326380289810, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23326380289810 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 2471949 (mod 8388608): B = 23328239415058 (mod 79164837199872), clock 43, endpoint 9247348919 + 31381059609 z. -/
def route935 : Chain :=
  ⟨⟨23328239415058, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23328239415058 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 2472127 (mod 8388608): B = 23329919233810 (mod 79164837199872), clock 43, endpoint 9248014802 + 31381059609 z. -/
def route936 : Chain :=
  ⟨⟨23329919233810, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23329919233810 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 2472348 (mod 8388608): B = 23332004851474 (mod 79164837199872), clock 43, endpoint 249718721663 + 847288609443 z. -/
def route937 : Chain :=
  ⟨⟨23332004851474, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23332004851474 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 2472618 (mod 8388608): B = 23334552891154 (mod 79164837199872), clock 43, endpoint 83248664309 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨23334552891154, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23334552891154 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 2472622 (mod 8388608): B = 23334590639890 (mod 79164837199872), clock 43, endpoint 27749599661 + 94143178827 z. -/
def route939 : Chain :=
  ⟨⟨23334590639890, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23334590639890 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 2472834 (mod 8388608): B = 23336591322898 (mod 79164837199872), clock 43, endpoint 83255936645 + 282429536481 z. -/
def route940 : Chain :=
  ⟨⟨23336591322898, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23336591322898 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 2472987 (mod 8388608): B = 23338035212050 (mod 79164837199872), clock 43, endpoint 83261087885 + 282429536481 z. -/
def route941 : Chain :=
  ⟨⟨23338035212050, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23338035212050 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 2473311 (mod 8388608): B = 23341092859666 (mod 79164837199872), clock 43, endpoint 9252444044 + 31381059609 z. -/
def route942 : Chain :=
  ⟨⟨23341092859666, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23341092859666 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 2473319 (mod 8388608): B = 23341168357138 (mod 79164837199872), clock 43, endpoint 3084157991 + 10460353203 z. -/
def route943 : Chain :=
  ⟨⟨23341168357138, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23341168357138 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 2473438 (mod 8388608): B = 23342291382034 (mod 79164837199872), clock 43, endpoint 83276272253 + 282429536481 z. -/
def route944 : Chain :=
  ⟨⟨23342291382034, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23342291382034 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 2473655 (mod 8388608): B = 23344339250962 (mod 79164837199872), clock 43, endpoint 9253730918 + 31381059609 z. -/
def route945 : Chain :=
  ⟨⟨23344339250962, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23344339250962 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 2473725 (mod 8388608): B = 23344999853842 (mod 79164837199872), clock 43, endpoint 9253992782 + 31381059609 z. -/
def route946 : Chain :=
  ⟨⟨23344999853842, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23344999853842 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 2473770 (mod 8388608): B = 23345424527122 (mod 79164837199872), clock 43, endpoint 249862350314 + 847288609443 z. -/
def route947 : Chain :=
  ⟨⟨23345424527122, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23345424527122 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 2474006 (mod 8388608): B = 23347651702546 (mod 79164837199872), clock 43, endpoint 83295395804 + 282429536481 z. -/
def route948 : Chain :=
  ⟨⟨23347651702546, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23347651702546 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 2474820 (mod 8388608): B = 23355333570322 (mod 79164837199872), clock 43, endpoint 749905215644 + 2541865828329 z. -/
def route949 : Chain :=
  ⟨⟨23355333570322, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23355333570322 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 2475396 (mod 8388608): B = 23360769388306 (mod 79164837199872), clock 43, endpoint 9260243849 + 31381059609 z. -/
def route950 : Chain :=
  ⟨⟨23360769388306, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23360769388306 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 2475431 (mod 8388608): B = 23361099689746 (mod 79164837199872), clock 43, endpoint 9260374781 + 31381059609 z. -/
def route951 : Chain :=
  ⟨⟨23361099689746, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23361099689746 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 2475632 (mod 8388608): B = 23362996563730 (mod 79164837199872), clock 43, endpoint 83350140338 + 282429536481 z. -/
def route952 : Chain :=
  ⟨⟨23362996563730, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23362996563730 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 2475673 (mod 8388608): B = 23363383488274 (mod 79164837199872), clock 43, endpoint 9261280082 + 31381059609 z. -/
def route953 : Chain :=
  ⟨⟨23363383488274, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23363383488274 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 2475917 (mod 8388608): B = 23365686161170 (mod 79164837199872), clock 43, endpoint 3087397622 + 10460353203 z. -/
def route954 : Chain :=
  ⟨⟨23365686161170, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23365686161170 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 2476127 (mod 8388608): B = 23367667969810 (mod 79164837199872), clock 43, endpoint 3087659486 + 10460353203 z. -/
def route955 : Chain :=
  ⟨⟨23367667969810, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23367667969810 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 2476243 (mod 8388608): B = 23368762683154 (mod 79164837199872), clock 43, endpoint 27790237208 + 94143178827 z. -/
def route956 : Chain :=
  ⟨⟨23368762683154, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23368762683154 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 2476271 (mod 8388608): B = 23369026924306 (mod 79164837199872), clock 43, endpoint 9263517149 + 31381059609 z. -/
def route957 : Chain :=
  ⟨⟨23369026924306, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23369026924306 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 2476510 (mod 8388608): B = 23371282411282 (mod 79164837199872), clock 43, endpoint 250139103113 + 847288609443 z. -/
def route958 : Chain :=
  ⟨⟨23371282411282, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23371282411282 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 2476749 (mod 8388608): B = 23373537898258 (mod 79164837199872), clock 43, endpoint 83387747747 + 282429536481 z. -/
def route959 : Chain :=
  ⟨⟨23373537898258, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23373537898258 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 2476962 (mod 8388608): B = 23375548018450 (mod 79164837199872), clock 43, endpoint 9266102120 + 31381059609 z. -/
def route960 : Chain :=
  ⟨⟨23375548018450, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23375548018450 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 2477043 (mod 8388608): B = 23376312430354 (mod 79164837199872), clock 43, endpoint 27799215401 + 94143178827 z. -/
def route961 : Chain :=
  ⟨⟨23376312430354, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23376312430354 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 2477113 (mod 8388608): B = 23376973033234 (mod 79164837199872), clock 43, endpoint 27800000993 + 94143178827 z. -/
def route962 : Chain :=
  ⟨⟨23376973033234, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23376973033234 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 2477159 (mod 8388608): B = 23377407143698 (mod 79164837199872), clock 43, endpoint 27800517242 + 94143178827 z. -/
def route963 : Chain :=
  ⟨⟨23377407143698, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23377407143698 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 2477755 (mod 8388608): B = 23383031705362 (mod 79164837199872), clock 43, endpoint 83421617978 + 282429536481 z. -/
def route964 : Chain :=
  ⟨⟨23383031705362, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23383031705362 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 2478017 (mod 8388608): B = 23385504247570 (mod 79164837199872), clock 43, endpoint 27810146351 + 94143178827 z. -/
def route965 : Chain :=
  ⟨⟨23385504247570, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23385504247570 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 2478146 (mod 8388608): B = 23386721644306 (mod 79164837199872), clock 43, endpoint 9270531362 + 31381059609 z. -/
def route966 : Chain :=
  ⟨⟨23386721644306, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23386721644306 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 2478159 (mod 8388608): B = 23386844327698 (mod 79164837199872), clock 43, endpoint 27811739981 + 94143178827 z. -/
def route967 : Chain :=
  ⟨⟨23386844327698, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23386844327698 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 2478204 (mod 8388608): B = 23387269000978 (mod 79164837199872), clock 43, endpoint 250310205029 + 847288609443 z. -/
def route968 : Chain :=
  ⟨⟨23387269000978, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23387269000978 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 2478386 (mod 8388608): B = 23388986568466 (mod 79164837199872), clock 43, endpoint 250328587880 + 847288609443 z. -/
def route969 : Chain :=
  ⟨⟨23388986568466, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23388986568466 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 2478416 (mod 8388608): B = 23389269683986 (mod 79164837199872), clock 43, endpoint 83443872674 + 282429536481 z. -/
def route970 : Chain :=
  ⟨⟨23389269683986, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23389269683986 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 2478818 (mod 8388608): B = 23393063431954 (mod 79164837199872), clock 43, endpoint 27819135767 + 94143178827 z. -/
def route971 : Chain :=
  ⟨⟨23393063431954, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23393063431954 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 2479531 (mod 8388608): B = 23399792144146 (mod 79164837199872), clock 43, endpoint 83481412745 + 282429536481 z. -/
def route972 : Chain :=
  ⟨⟨23399792144146, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23399792144146 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 2479613 (mod 8388608): B = 23400565993234 (mod 79164837199872), clock 43, endpoint 9276019283 + 31381059609 z. -/
def route973 : Chain :=
  ⟨⟨23400565993234, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23400565993234 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 2479620 (mod 8388608): B = 23400632053522 (mod 79164837199872), clock 43, endpoint 27828136406 + 94143178827 z. -/
def route974 : Chain :=
  ⟨⟨23400632053522, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23400632053522 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 2479817 (mod 8388608): B = 23402491178770 (mod 79164837199872), clock 43, endpoint 9276782429 + 31381059609 z. -/
def route975 : Chain :=
  ⟨⟨23402491178770, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23402491178770 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 2479844 (mod 8388608): B = 23402745982738 (mod 79164837199872), clock 43, endpoint 250475852693 + 847288609443 z. -/
def route976 : Chain :=
  ⟨⟨23402745982738, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23402745982738 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 2480129 (mod 8388608): B = 23405435580178 (mod 79164837199872), clock 43, endpoint 9277949594 + 31381059609 z. -/
def route977 : Chain :=
  ⟨⟨23405435580178, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23405435580178 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 2480152 (mod 8388608): B = 23405652635410 (mod 79164837199872), clock 43, endpoint 27834106904 + 94143178827 z. -/
def route978 : Chain :=
  ⟨⟨23405652635410, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23405652635410 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 2480315 (mod 8388608): B = 23407190896402 (mod 79164837199872), clock 43, endpoint 27835936211 + 94143178827 z. -/
def route979 : Chain :=
  ⟨⟨23407190896402, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23407190896402 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 2480409 (mod 8388608): B = 23408077991698 (mod 79164837199872), clock 43, endpoint 9278997050 + 31381059609 z. -/
def route980 : Chain :=
  ⟨⟨23408077991698, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23408077991698 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 2480516 (mod 8388608): B = 23409087770386 (mod 79164837199872), clock 43, endpoint 83514575945 + 282429536481 z. -/
def route981 : Chain :=
  ⟨⟨23409087770386, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23409087770386 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 2480976 (mod 8388608): B = 23413428875026 (mod 79164837199872), clock 43, endpoint 27843354443 + 94143178827 z. -/
def route982 : Chain :=
  ⟨⟨23413428875026, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23413428875026 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 2481035 (mod 8388608): B = 23413985668882 (mod 79164837199872), clock 43, endpoint 3093779621 + 10460353203 z. -/
def route983 : Chain :=
  ⟨⟨23413985668882, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23413985668882 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 2481323 (mod 8388608): B = 23416703577874 (mod 79164837199872), clock 43, endpoint 250625238608 + 847288609443 z. -/
def route984 : Chain :=
  ⟨⟨23416703577874, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23416703577874 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 2481501 (mod 8388608): B = 23418383396626 (mod 79164837199872), clock 43, endpoint 27849246383 + 94143178827 z. -/
def route985 : Chain :=
  ⟨⟨23418383396626, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23418383396626 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 2481774 (mod 8388608): B = 23420959747858 (mod 79164837199872), clock 43, endpoint 2256037125410 + 7625597484987 z. -/
def route986 : Chain :=
  ⟨⟨23420959747858, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23420959747858 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 2481975 (mod 8388608): B = 23422856621842 (mod 79164837199872), clock 43, endpoint 9284855321 + 31381059609 z. -/
def route987 : Chain :=
  ⟨⟨23422856621842, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23422856621842 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 2482244 (mod 8388608): B = 23425395224338 (mod 79164837199872), clock 43, endpoint 752154791726 + 2541865828329 z. -/
def route988 : Chain :=
  ⟨⟨23425395224338, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23425395224338 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 2482819 (mod 8388608): B = 23430821605138 (mod 79164837199872), clock 43, endpoint 250776341597 + 847288609443 z. -/
def route989 : Chain :=
  ⟨⟨23430821605138, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23430821605138 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 2482995 (mod 8388608): B = 23432482549522 (mod 79164837199872), clock 43, endpoint 27866013158 + 94143178827 z. -/
def route990 : Chain :=
  ⟨⟨23432482549522, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23432482549522 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 2483170 (mod 8388608): B = 23434134056722 (mod 79164837199872), clock 43, endpoint 27867977138 + 94143178827 z. -/
def route991 : Chain :=
  ⟨⟨23434134056722, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23434134056722 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 2483184 (mod 8388608): B = 23434266177298 (mod 79164837199872), clock 43, endpoint 752439624905 + 2541865828329 z. -/
def route992 : Chain :=
  ⟨⟨23434266177298, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23434266177298 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 2483358 (mod 8388608): B = 23435908247314 (mod 79164837199872), clock 43, endpoint 752492349344 + 2541865828329 z. -/
def route993 : Chain :=
  ⟨⟨23435908247314, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23435908247314 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 2483369 (mod 8388608): B = 23436012056338 (mod 79164837199872), clock 43, endpoint 9290070155 + 31381059609 z. -/
def route994 : Chain :=
  ⟨⟨23436012056338, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23436012056338 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 2483952 (mod 8388608): B = 23441513934610 (mod 79164837199872), clock 43, endpoint 83630259965 + 282429536481 z. -/
def route995 : Chain :=
  ⟨⟨23441513934610, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23441513934610 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 2484318 (mod 8388608): B = 23444967943954 (mod 79164837199872), clock 43, endpoint 27880860845 + 94143178827 z. -/
def route996 : Chain :=
  ⟨⟨23444967943954, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23444967943954 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 2485031 (mod 8388608): B = 23451696656146 (mod 79164837199872), clock 43, endpoint 83666587979 + 282429536481 z. -/
def route997 : Chain :=
  ⟨⟨23451696656146, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23451696656146 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 2485705 (mod 8388608): B = 23458057318162 (mod 79164837199872), clock 43, endpoint 9298808930 + 31381059609 z. -/
def route998 : Chain :=
  ⟨⟨23458057318162, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23458057318162 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 2485922 (mod 8388608): B = 23460105187090 (mod 79164837199872), clock 43, endpoint 27898862123 + 94143178827 z. -/
def route999 : Chain :=
  ⟨⟨23460105187090, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23460105187090 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 2486086 (mod 8388608): B = 23461652885266 (mod 79164837199872), clock 43, endpoint 83702107955 + 282429536481 z. -/
def route1000 : Chain :=
  ⟨⟨23461652885266, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23461652885266 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 2486198 (mod 8388608): B = 23462709849874 (mod 79164837199872), clock 43, endpoint 27901959599 + 94143178827 z. -/
def route1001 : Chain :=
  ⟨⟨23462709849874, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23462709849874 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 2486203 (mod 8388608): B = 23462757035794 (mod 79164837199872), clock 43, endpoint 251118141410 + 847288609443 z. -/
def route1002 : Chain :=
  ⟨⟨23462757035794, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23462757035794 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 2486401 (mod 8388608): B = 23464625598226 (mod 79164837199872), clock 43, endpoint 3100470869 + 10460353203 z. -/
def route1003 : Chain :=
  ⟨⟨23464625598226, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23464625598226 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 2486745 (mod 8388608): B = 23467871989522 (mod 79164837199872), clock 43, endpoint 3100899827 + 10460353203 z. -/
def route1004 : Chain :=
  ⟨⟨23467871989522, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23467871989522 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 2486929 (mod 8388608): B = 23469608431378 (mod 79164837199872), clock 43, endpoint 27910163423 + 94143178827 z. -/
def route1005 : Chain :=
  ⟨⟨23469608431378, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23469608431378 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 2486968 (mod 8388608): B = 23469976481554 (mod 79164837199872), clock 43, endpoint 83731803329 + 282429536481 z. -/
def route1006 : Chain :=
  ⟨⟨23469976481554, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23469976481554 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 2487069 (mod 8388608): B = 23470929637138 (mod 79164837199872), clock 43, endpoint 27911734607 + 94143178827 z. -/
def route1007 : Chain :=
  ⟨⟨23470929637138, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23470929637138 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 2487228 (mod 8388608): B = 23472430149394 (mod 79164837199872), clock 43, endpoint 251221671200 + 847288609443 z. -/
def route1008 : Chain :=
  ⟨⟨23472430149394, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23472430149394 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 2487626 (mod 8388608): B = 23476186148626 (mod 79164837199872), clock 43, endpoint 27917985674 + 94143178827 z. -/
def route1009 : Chain :=
  ⟨⟨23476186148626, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23476186148626 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 2487978 (mod 8388608): B = 23479508037394 (mod 79164837199872), clock 43, endpoint 27921936080 + 94143178827 z. -/
def route1010 : Chain :=
  ⟨⟨23479508037394, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23479508037394 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 2488026 (mod 8388608): B = 23479961022226 (mod 79164837199872), clock 43, endpoint 83767424312 + 282429536481 z. -/
def route1011 : Chain :=
  ⟨⟨23479961022226, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23479961022226 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 2488257 (mod 8388608): B = 23482141011730 (mod 79164837199872), clock 43, endpoint 251325605009 + 847288609443 z. -/
def route1012 : Chain :=
  ⟨⟨23482141011730, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23482141011730 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 2488372 (mod 8388608): B = 23483226287890 (mod 79164837199872), clock 43, endpoint 83779073516 + 282429536481 z. -/
def route1013 : Chain :=
  ⟨⟨23483226287890, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23483226287890 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 2488452 (mod 8388608): B = 23483981262610 (mod 79164837199872), clock 43, endpoint 754035902759 + 2541865828329 z. -/
def route1014 : Chain :=
  ⟨⟨23483981262610, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23483981262610 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 2488455 (mod 8388608): B = 23484009574162 (mod 79164837199872), clock 43, endpoint 9309096443 + 31381059609 z. -/
def route1015 : Chain :=
  ⟨⟨23484009574162, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23484009574162 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 2488554 (mod 8388608): B = 23484943855378 (mod 79164837199872), clock 43, endpoint 9309466793 + 31381059609 z. -/
def route1016 : Chain :=
  ⟨⟨23484943855378, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23484943855378 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 2489401 (mod 8388608): B = 23492937150226 (mod 79164837199872), clock 43, endpoint 251441154362 + 847288609443 z. -/
def route1017 : Chain :=
  ⟨⟨23492937150226, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23492937150226 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 2489630 (mod 8388608): B = 23495098265362 (mod 79164837199872), clock 43, endpoint 251464284425 + 847288609443 z. -/
def route1018 : Chain :=
  ⟨⟨23495098265362, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23495098265362 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 2489996 (mod 8388608): B = 23498552274706 (mod 79164837199872), clock 43, endpoint 83833750712 + 282429536481 z. -/
def route1019 : Chain :=
  ⟨⟨23498552274706, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23498552274706 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 2490071 (mod 8388608): B = 23499260063506 (mod 79164837199872), clock 43, endpoint 251508827486 + 847288609443 z. -/
def route1020 : Chain :=
  ⟨⟨23499260063506, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23499260063506 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 2490543 (mod 8388608): B = 23503714414354 (mod 79164837199872), clock 43, endpoint 9316907471 + 31381059609 z. -/
def route1021 : Chain :=
  ⟨⟨23503714414354, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23503714414354 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 2490624 (mod 8388608): B = 23504478826258 (mod 79164837199872), clock 43, endpoint 251564683070 + 847288609443 z. -/
def route1022 : Chain :=
  ⟨⟨23504478826258, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23504478826258 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 2490795 (mod 8388608): B = 23506092584722 (mod 79164837199872), clock 43, endpoint 27953550542 + 94143178827 z. -/
def route1023 : Chain :=
  ⟨⟨23506092584722, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23506092584722 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 2491282 (mod 8388608): B = 23510688493330 (mod 79164837199872), clock 43, endpoint 27959016017 + 94143178827 z. -/
def route1024 : Chain :=
  ⟨⟨23510688493330, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23510688493330 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 2491409 (mod 8388608): B = 23511887015698 (mod 79164837199872), clock 43, endpoint 9320147102 + 31381059609 z. -/
def route1025 : Chain :=
  ⟨⟨23511887015698, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23511887015698 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 2491452 (mod 8388608): B = 23512292814610 (mod 79164837199872), clock 43, endpoint 251648314940 + 847288609443 z. -/
def route1026 : Chain :=
  ⟨⟨23512292814610, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23512292814610 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 2491644 (mod 8388608): B = 23514104753938 (mod 79164837199872), clock 43, endpoint 83889235946 + 282429536481 z. -/
def route1027 : Chain :=
  ⟨⟨23514104753938, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23514104753938 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 2492001 (mod 8388608): B = 23517473828626 (mod 79164837199872), clock 43, endpoint 9322361723 + 31381059609 z. -/
def route1028 : Chain :=
  ⟨⟨23517473828626, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23517473828626 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 2493187 (mod 8388608): B = 23528666328850 (mod 79164837199872), clock 43, endpoint 83941186016 + 282429536481 z. -/
def route1029 : Chain :=
  ⟨⟨23528666328850, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23528666328850 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 2493332 (mod 8388608): B = 23530034720530 (mod 79164837199872), clock 43, endpoint 251838203726 + 847288609443 z. -/
def route1030 : Chain :=
  ⟨⟨23530034720530, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23530034720530 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 2493431 (mod 8388608): B = 23530969001746 (mod 79164837199872), clock 43, endpoint 83949401063 + 282429536481 z. -/
def route1031 : Chain :=
  ⟨⟨23530969001746, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23530969001746 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 2493497 (mod 8388608): B = 23531591855890 (mod 79164837199872), clock 43, endpoint 9327958130 + 31381059609 z. -/
def route1032 : Chain :=
  ⟨⟨23531591855890, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23531591855890 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 2494054 (mod 8388608): B = 23536848367378 (mod 79164837199872), clock 43, endpoint 9330041819 + 31381059609 z. -/
def route1033 : Chain :=
  ⟨⟨23536848367378, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23536848367378 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 2494162 (mod 8388608): B = 23537867583250 (mod 79164837199872), clock 43, endpoint 83974012535 + 282429536481 z. -/
def route1034 : Chain :=
  ⟨⟨23537867583250, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23537867583250 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 2494464 (mod 8388608): B = 23540717612818 (mod 79164837199872), clock 43, endpoint 83984180339 + 282429536481 z. -/
def route1035 : Chain :=
  ⟨⟨23540717612818, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23540717612818 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 2494928 (mod 8388608): B = 23545096466194 (mod 79164837199872), clock 43, endpoint 83999802395 + 282429536481 z. -/
def route1036 : Chain :=
  ⟨⟨23545096466194, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23545096466194 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 2495802 (mod 8388608): B = 23553344565010 (mod 79164837199872), clock 43, endpoint 84029228423 + 282429536481 z. -/
def route1037 : Chain :=
  ⟨⟨23553344565010, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23553344565010 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 2495911 (mod 8388608): B = 23554373218066 (mod 79164837199872), clock 43, endpoint 28010966087 + 94143178827 z. -/
def route1038 : Chain :=
  ⟨⟨23554373218066, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23554373218066 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 2496328 (mod 8388608): B = 23558308523794 (mod 79164837199872), clock 43, endpoint 28015645970 + 94143178827 z. -/
def route1039 : Chain :=
  ⟨⟨23558308523794, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23558308523794 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 2496343 (mod 8388608): B = 23558450081554 (mod 79164837199872), clock 43, endpoint 756426986390 + 2541865828329 z. -/
def route1040 : Chain :=
  ⟨⟨23558450081554, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23558450081554 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 2496622 (mod 8388608): B = 23561083055890 (mod 79164837199872), clock 43, endpoint 84056836367 + 282429536481 z. -/
def route1041 : Chain :=
  ⟨⟨23561083055890, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23561083055890 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 2496755 (mod 8388608): B = 23562338201362 (mod 79164837199872), clock 43, endpoint 252183942722 + 847288609443 z. -/
def route1042 : Chain :=
  ⟨⟨23562338201362, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23562338201362 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 2497249 (mod 8388608): B = 23567000170258 (mod 79164837199872), clock 43, endpoint 84077946344 + 282429536481 z. -/
def route1043 : Chain :=
  ⟨⟨23567000170258, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23567000170258 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 2497407 (mod 8388608): B = 23568491245330 (mod 79164837199872), clock 43, endpoint 28027755308 + 94143178827 z. -/
def route1044 : Chain :=
  ⟨⟨23568491245330, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23568491245330 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 2497547 (mod 8388608): B = 23569812451090 (mod 79164837199872), clock 43, endpoint 28029326492 + 94143178827 z. -/
def route1045 : Chain :=
  ⟨⟨23569812451090, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23569812451090 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 2498014 (mod 8388608): B = 23574219616018 (mod 79164837199872), clock 43, endpoint 756933322817 + 2541865828329 z. -/
def route1046 : Chain :=
  ⟨⟨23574219616018, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23574219616018 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 2498374 (mod 8388608): B = 23577617002258 (mod 79164837199872), clock 43, endpoint 84115823096 + 282429536481 z. -/
def route1047 : Chain :=
  ⟨⟨23577617002258, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23577617002258 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 2498399 (mod 8388608): B = 23577852931858 (mod 79164837199872), clock 43, endpoint 84116664803 + 282429536481 z. -/
def route1048 : Chain :=
  ⟨⟨23577852931858, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23577852931858 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 2498488 (mod 8388608): B = 23578692841234 (mod 79164837199872), clock 43, endpoint 28039887092 + 94143178827 z. -/
def route1049 : Chain :=
  ⟨⟨23578692841234, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23578692841234 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 2498606 (mod 8388608): B = 23579806428946 (mod 79164837199872), clock 43, endpoint 757112707118 + 2541865828329 z. -/
def route1050 : Chain :=
  ⟨⟨23579806428946, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23579806428946 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 2498719 (mod 8388608): B = 23580872830738 (mod 79164837199872), clock 43, endpoint 3115831061 + 10460353203 z. -/
def route1051 : Chain :=
  ⟨⟨23580872830738, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23580872830738 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 2498775 (mod 8388608): B = 23581401313042 (mod 79164837199872), clock 43, endpoint 252387972161 + 847288609443 z. -/
def route1052 : Chain :=
  ⟨⟨23581401313042, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23581401313042 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 2498902 (mod 8388608): B = 23582599835410 (mod 79164837199872), clock 43, endpoint 252400799756 + 847288609443 z. -/
def route1053 : Chain :=
  ⟨⟨23582599835410, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23582599835410 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 2498927 (mod 8388608): B = 23582835765010 (mod 79164837199872), clock 43, endpoint 3116090432 + 10460353203 z. -/
def route1054 : Chain :=
  ⟨⟨23582835765010, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23582835765010 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 2499836 (mod 8388608): B = 23591414165266 (mod 79164837199872), clock 43, endpoint 84165046040 + 282429536481 z. -/
def route1055 : Chain :=
  ⟨⟨23591414165266, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23591414165266 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 2500146 (mod 8388608): B = 23594339692306 (mod 79164837199872), clock 43, endpoint 9352831466 + 31381059609 z. -/
def route1056 : Chain :=
  ⟨⟨23594339692306, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23594339692306 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 2501289 (mod 8388608): B = 23605126393618 (mod 79164837199872), clock 43, endpoint 84213965972 + 282429536481 z. -/
def route1057 : Chain :=
  ⟨⟨23605126393618, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23605126393618 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 2501436 (mod 8388608): B = 23606513659666 (mod 79164837199872), clock 43, endpoint 252656745596 + 847288609443 z. -/
def route1058 : Chain :=
  ⟨⟨23606513659666, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23606513659666 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 2501645 (mod 8388608): B = 23608486031122 (mod 79164837199872), clock 43, endpoint 9358439096 + 31381059609 z. -/
def route1059 : Chain :=
  ⟨⟨23608486031122, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23608486031122 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 2501727 (mod 8388608): B = 23609259880210 (mod 79164837199872), clock 43, endpoint 9358745852 + 31381059609 z. -/
def route1060 : Chain :=
  ⟨⟨23609259880210, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23609259880210 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 2502237 (mod 8388608): B = 23614072844050 (mod 79164837199872), clock 43, endpoint 9360653717 + 31381059609 z. -/
def route1061 : Chain :=
  ⟨⟨23614072844050, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23614072844050 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 2502304 (mod 8388608): B = 23614705135378 (mod 79164837199872), clock 43, endpoint 9360904358 + 31381059609 z. -/
def route1062 : Chain :=
  ⟨⟨23614705135378, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23614705135378 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 2502333 (mod 8388608): B = 23614978813714 (mod 79164837199872), clock 43, endpoint 84249115598 + 282429536481 z. -/
def route1063 : Chain :=
  ⟨⟨23614978813714, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23614978813714 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 2502400 (mod 8388608): B = 23615611105042 (mod 79164837199872), clock 43, endpoint 758262342305 + 2541865828329 z. -/
def route1064 : Chain :=
  ⟨⟨23615611105042, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23615611105042 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 2503107 (mod 8388608): B = 23622283194130 (mod 79164837199872), clock 43, endpoint 252825524405 + 847288609443 z. -/
def route1065 : Chain :=
  ⟨⟨23622283194130, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23622283194130 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 2503119 (mod 8388608): B = 23622396440338 (mod 79164837199872), clock 43, endpoint 28091859608 + 94143178827 z. -/
def route1066 : Chain :=
  ⟨⟨23622396440338, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23622396440338 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 2503975 (mod 8388608): B = 23630474669842 (mod 79164837199872), clock 43, endpoint 9367155425 + 31381059609 z. -/
def route1067 : Chain :=
  ⟨⟨23630474669842, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23630474669842 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 2504010 (mod 8388608): B = 23630804971282 (mod 79164837199872), clock 43, endpoint 9367286357 + 31381059609 z. -/
def route1068 : Chain :=
  ⟨⟨23630804971282, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23630804971282 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 2504093 (mod 8388608): B = 23631588257554 (mod 79164837199872), clock 43, endpoint 28102790558 + 94143178827 z. -/
def route1069 : Chain :=
  ⟨⟨23631588257554, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23631588257554 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 2504152 (mod 8388608): B = 23632145051410 (mod 79164837199872), clock 43, endpoint 3122605856 + 10460353203 z. -/
def route1070 : Chain :=
  ⟨⟨23632145051410, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23632145051410 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 2504669 (mod 8388608): B = 23637024075538 (mod 79164837199872), clock 43, endpoint 252983293706 + 847288609443 z. -/
def route1071 : Chain :=
  ⟨⟨23637024075538, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23637024075538 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 2504850 (mod 8388608): B = 23638732205842 (mod 79164837199872), clock 43, endpoint 9370428725 + 31381059609 z. -/
def route1072 : Chain :=
  ⟨⟨23638732205842, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23638732205842 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 2504882 (mod 8388608): B = 23639034195730 (mod 79164837199872), clock 43, endpoint 9370548434 + 31381059609 z. -/
def route1073 : Chain :=
  ⟨⟨23639034195730, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23639034195730 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 2504927 (mod 8388608): B = 23639458869010 (mod 79164837199872), clock 43, endpoint 28112150324 + 94143178827 z. -/
def route1074 : Chain :=
  ⟨⟨23639458869010, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23639458869010 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 2504988 (mod 8388608): B = 23640034537234 (mod 79164837199872), clock 43, endpoint 84338504732 + 282429536481 z. -/
def route1075 : Chain :=
  ⟨⟨23640034537234, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23640034537234 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 2505012 (mod 8388608): B = 23640261029650 (mod 79164837199872), clock 43, endpoint 84339312770 + 282429536481 z. -/
def route1076 : Chain :=
  ⟨⟨23640261029650, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23640261029650 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 2505710 (mod 8388608): B = 23646848184082 (mod 79164837199872), clock 43, endpoint 84362813192 + 282429536481 z. -/
def route1077 : Chain :=
  ⟨⟨23646848184082, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23646848184082 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 2505742 (mod 8388608): B = 23647150173970 (mod 79164837199872), clock 43, endpoint 759275015159 + 2541865828329 z. -/
def route1078 : Chain :=
  ⟨⟨23647150173970, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23647150173970 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 2505762 (mod 8388608): B = 23647338917650 (mod 79164837199872), clock 43, endpoint 28121521313 + 94143178827 z. -/
def route1079 : Chain :=
  ⟨⟨23647338917650, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23647338917650 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 2506770 (mod 8388608): B = 23656851599122 (mod 79164837199872), clock 43, endpoint 253195504526 + 847288609443 z. -/
def route1080 : Chain :=
  ⟨⟨23656851599122, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23656851599122 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 2506996 (mod 8388608): B = 23658984402706 (mod 79164837199872), clock 43, endpoint 84406110527 + 282429536481 z. -/
def route1081 : Chain :=
  ⟨⟨23658984402706, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23658984402706 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 2507433 (mod 8388608): B = 23663108452114 (mod 79164837199872), clock 43, endpoint 28140274514 + 94143178827 z. -/
def route1082 : Chain :=
  ⟨⟨23663108452114, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23663108452114 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 2507737 (mod 8388608): B = 23665977356050 (mod 79164837199872), clock 43, endpoint 9381228743 + 31381059609 z. -/
def route1083 : Chain :=
  ⟨⟨23665977356050, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23665977356050 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 2508129 (mod 8388608): B = 23669676732178 (mod 79164837199872), clock 43, endpoint 28148085542 + 94143178827 z. -/
def route1084 : Chain :=
  ⟨⟨23669676732178, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23669676732178 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 2508498 (mod 8388608): B = 23673159053074 (mod 79164837199872), clock 43, endpoint 253370040599 + 847288609443 z. -/
def route1085 : Chain :=
  ⟨⟨23673159053074, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23673159053074 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 2508578 (mod 8388608): B = 23673914027794 (mod 79164837199872), clock 43, endpoint 84459373658 + 282429536481 z. -/
def route1086 : Chain :=
  ⟨⟨23673914027794, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23673914027794 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 2508921 (mod 8388608): B = 23677150981906 (mod 79164837199872), clock 43, endpoint 9385657985 + 31381059609 z. -/
def route1087 : Chain :=
  ⟨⟨23677150981906, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23677150981906 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 2509488 (mod 8388608): B = 23682501865234 (mod 79164837199872), clock 43, endpoint 253470035225 + 847288609443 z. -/
def route1088 : Chain :=
  ⟨⟨23682501865234, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23682501865234 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 2509591 (mod 8388608): B = 23683473895186 (mod 79164837199872), clock 43, endpoint 28164493190 + 94143178827 z. -/
def route1089 : Chain :=
  ⟨⟨23683473895186, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23683473895186 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 2509846 (mod 8388608): B = 23685880377106 (mod 79164837199872), clock 43, endpoint 760518584693 + 2541865828329 z. -/
def route1090 : Chain :=
  ⟨⟨23685880377106, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23685880377106 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 2509886 (mod 8388608): B = 23686257864466 (mod 79164837199872), clock 43, endpoint 84503411696 + 282429536481 z. -/
def route1091 : Chain :=
  ⟨⟨23686257864466, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23686257864466 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 2509903 (mod 8388608): B = 23686418296594 (mod 79164837199872), clock 43, endpoint 253511952167 + 847288609443 z. -/
def route1092 : Chain :=
  ⟨⟨23686418296594, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23686418296594 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 2509997 (mod 8388608): B = 23687305391890 (mod 79164837199872), clock 43, endpoint 9389683208 + 31381059609 z. -/
def route1093 : Chain :=
  ⟨⟨23687305391890, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23687305391890 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 2510593 (mod 8388608): B = 23692929953554 (mod 79164837199872), clock 43, endpoint 84527215130 + 282429536481 z. -/
def route1094 : Chain :=
  ⟨⟨23692929953554, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23692929953554 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 2510775 (mod 8388608): B = 23694647521042 (mod 79164837199872), clock 43, endpoint 28177780916 + 94143178827 z. -/
def route1095 : Chain :=
  ⟨⟨23694647521042, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23694647521042 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 2511522 (mod 8388608): B = 23701697097490 (mod 79164837199872), clock 43, endpoint 84558492911 + 282429536481 z. -/
def route1096 : Chain :=
  ⟨⟨23701697097490, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23701697097490 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 2511716 (mod 8388608): B = 23703527911186 (mod 79164837199872), clock 43, endpoint 28188341516 + 94143178827 z. -/
def route1097 : Chain :=
  ⟨⟨23703527911186, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23703527911186 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 2511773 (mod 8388608): B = 23704065830674 (mod 79164837199872), clock 43, endpoint 9396327071 + 31381059609 z. -/
def route1098 : Chain :=
  ⟨⟨23704065830674, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23704065830674 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 2511854 (mod 8388608): B = 23704830242578 (mod 79164837199872), clock 43, endpoint 28189890254 + 94143178827 z. -/
def route1099 : Chain :=
  ⟨⟨23704830242578, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23704830242578 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 2512218 (mod 8388608): B = 23708265377554 (mod 79164837199872), clock 43, endpoint 84581925995 + 282429536481 z. -/
def route1100 : Chain :=
  ⟨⟨23708265377554, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23708265377554 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 2512225 (mod 8388608): B = 23708331437842 (mod 79164837199872), clock 43, endpoint 9398017964 + 31381059609 z. -/
def route1101 : Chain :=
  ⟨⟨23708331437842, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23708331437842 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 2512252 (mod 8388608): B = 23708586241810 (mod 79164837199872), clock 43, endpoint 84583070714 + 282429536481 z. -/
def route1102 : Chain :=
  ⟨⟨23708586241810, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23708586241810 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 2512297 (mod 8388608): B = 23709010915090 (mod 79164837199872), clock 43, endpoint 3132762437 + 10460353203 z. -/
def route1103 : Chain :=
  ⟨⟨23709010915090, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23709010915090 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 2512376 (mod 8388608): B = 23709756452626 (mod 79164837199872), clock 43, endpoint 28195748525 + 94143178827 z. -/
def route1104 : Chain :=
  ⟨⟨23709756452626, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23709756452626 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 2512810 (mod 8388608): B = 23713852190482 (mod 79164837199872), clock 43, endpoint 84601857584 + 282429536481 z. -/
def route1105 : Chain :=
  ⟨⟨23713852190482, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23713852190482 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 2512884 (mod 8388608): B = 23714550542098 (mod 79164837199872), clock 43, endpoint 253813047095 + 847288609443 z. -/
def route1106 : Chain :=
  ⟨⟨23714550542098, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23714550542098 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 2513003 (mod 8388608): B = 23715673566994 (mod 79164837199872), clock 43, endpoint 28202785184 + 94143178827 z. -/
def route1107 : Chain :=
  ⟨⟨23715673566994, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23715673566994 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 2513088 (mod 8388608): B = 23716475727634 (mod 79164837199872), clock 43, endpoint 84611217350 + 282429536481 z. -/
def route1108 : Chain :=
  ⟨⟨23716475727634, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23716475727634 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 2513387 (mod 8388608): B = 23719297445650 (mod 79164837199872), clock 43, endpoint 28207094717 + 94143178827 z. -/
def route1109 : Chain :=
  ⟨⟨23719297445650, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23719297445650 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 2513454 (mod 8388608): B = 23719929736978 (mod 79164837199872), clock 43, endpoint 253870619762 + 847288609443 z. -/
def route1110 : Chain :=
  ⟨⟨23719929736978, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23719929736978 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 2513819 (mod 8388608): B = 23723374309138 (mod 79164837199872), clock 43, endpoint 84635828822 + 282429536481 z. -/
def route1111 : Chain :=
  ⟨⟨23723374309138, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23723374309138 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 2514039 (mod 8388608): B = 23725450489618 (mod 79164837199872), clock 43, endpoint 84643235831 + 282429536481 z. -/
def route1112 : Chain :=
  ⟨⟨23725450489618, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23725450489618 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 2514435 (mod 8388608): B = 23729187614482 (mod 79164837199872), clock 43, endpoint 253969705343 + 847288609443 z. -/
def route1113 : Chain :=
  ⟨⟨23729187614482, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23729187614482 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 2514979 (mod 8388608): B = 23734321442578 (mod 79164837199872), clock 43, endpoint 84674883962 + 282429536481 z. -/
def route1114 : Chain :=
  ⟨⟨23734321442578, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23734321442578 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 2515039 (mod 8388608): B = 23734887673618 (mod 79164837199872), clock 43, endpoint 762092136515 + 2541865828329 z. -/
def route1115 : Chain :=
  ⟨⟨23734887673618, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23734887673618 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 2515266 (mod 8388608): B = 23737029914386 (mod 79164837199872), clock 43, endpoint 28228182248 + 94143178827 z. -/
def route1116 : Chain :=
  ⟨⟨23737029914386, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23737029914386 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 2515498 (mod 8388608): B = 23739219341074 (mod 79164837199872), clock 43, endpoint 9410261975 + 31381059609 z. -/
def route1117 : Chain :=
  ⟨⟨23739219341074, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23739219341074 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 2515534 (mod 8388608): B = 23739559079698 (mod 79164837199872), clock 43, endpoint 3136798883 + 10460353203 z. -/
def route1118 : Chain :=
  ⟨⟨23739559079698, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23739559079698 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 2515542 (mod 8388608): B = 23739634577170 (mod 79164837199872), clock 43, endpoint 254081517518 + 847288609443 z. -/
def route1119 : Chain :=
  ⟨⟨23739634577170, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23739634577170 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 2515677 (mod 8388608): B = 23740908597010 (mod 79164837199872), clock 43, endpoint 3136977200 + 10460353203 z. -/
def route1120 : Chain :=
  ⟨⟨23740908597010, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23740908597010 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 2515858 (mod 8388608): B = 23742616727314 (mod 79164837199872), clock 43, endpoint 28234826111 + 94143178827 z. -/
def route1121 : Chain :=
  ⟨⟨23742616727314, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23742616727314 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 2516159 (mod 8388608): B = 23745457319698 (mod 79164837199872), clock 43, endpoint 9412734719 + 31381059609 z. -/
def route1122 : Chain :=
  ⟨⟨23745457319698, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23745457319698 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 2516223 (mod 8388608): B = 23746061299474 (mod 79164837199872), clock 43, endpoint 84716767235 + 282429536481 z. -/
def route1123 : Chain :=
  ⟨⟨23746061299474, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23746061299474 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 2516961 (mod 8388608): B = 23753025941266 (mod 79164837199872), clock 43, endpoint 9415734932 + 31381059609 z. -/
def route1124 : Chain :=
  ⟨⟨23753025941266, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23753025941266 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 2517207 (mod 8388608): B = 23755347488530 (mod 79164837199872), clock 43, endpoint 84749896766 + 282429536481 z. -/
def route1125 : Chain :=
  ⟨⟨23755347488530, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23755347488530 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 2517521 (mod 8388608): B = 23758310764306 (mod 79164837199872), clock 43, endpoint 9417829844 + 31381059609 z. -/
def route1126 : Chain :=
  ⟨⟨23758310764306, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23758310764306 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 2518113 (mod 8388608): B = 23763897577234 (mod 79164837199872), clock 43, endpoint 9420044465 + 31381059609 z. -/
def route1127 : Chain :=
  ⟨⟨23763897577234, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23763897577234 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 2518346 (mod 8388608): B = 23766096441106 (mod 79164837199872), clock 43, endpoint 84788244875 + 282429536481 z. -/
def route1128 : Chain :=
  ⟨⟨23766096441106, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23766096441106 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 2518704 (mod 8388608): B = 23769474952978 (mod 79164837199872), clock 43, endpoint 84800298098 + 282429536481 z. -/
def route1129 : Chain :=
  ⟨⟨23769474952978, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23769474952978 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 2518781 (mod 8388608): B = 23770201616146 (mod 79164837199872), clock 43, endpoint 9422543396 + 31381059609 z. -/
def route1130 : Chain :=
  ⟨⟨23770201616146, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23770201616146 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 2519119 (mod 8388608): B = 23773391384338 (mod 79164837199872), clock 43, endpoint 9423807824 + 31381059609 z. -/
def route1131 : Chain :=
  ⟨⟨23773391384338, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23773391384338 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 2519135 (mod 8388608): B = 23773542379282 (mod 79164837199872), clock 43, endpoint 28271603036 + 94143178827 z. -/
def route1132 : Chain :=
  ⟨⟨23773542379282, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23773542379282 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 2519180 (mod 8388608): B = 23773967052562 (mod 79164837199872), clock 43, endpoint 84816324173 + 282429536481 z. -/
def route1133 : Chain :=
  ⟨⟨23773967052562, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23773967052562 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 2519250 (mod 8388608): B = 23774627655442 (mod 79164837199872), clock 43, endpoint 84818680949 + 282429536481 z. -/
def route1134 : Chain :=
  ⟨⟨23774627655442, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23774627655442 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 2519373 (mod 8388608): B = 23775788429074 (mod 79164837199872), clock 43, endpoint 9424758017 + 31381059609 z. -/
def route1135 : Chain :=
  ⟨⟨23775788429074, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23775788429074 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 2519963 (mod 8388608): B = 23781356367634 (mod 79164837199872), clock 43, endpoint 254528059178 + 847288609443 z. -/
def route1136 : Chain :=
  ⟨⟨23781356367634, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23781356367634 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 2520174 (mod 8388608): B = 23783347613458 (mod 79164837199872), clock 43, endpoint 28283263463 + 94143178827 z. -/
def route1137 : Chain :=
  ⟨⟨23783347613458, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23783347613458 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 2520260 (mod 8388608): B = 23784159211282 (mod 79164837199872), clock 43, endpoint 254558057564 + 847288609443 z. -/
def route1138 : Chain :=
  ⟨⟨23784159211282, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23784159211282 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 2520303 (mod 8388608): B = 23784565010194 (mod 79164837199872), clock 43, endpoint 9428237066 + 31381059609 z. -/
def route1139 : Chain :=
  ⟨⟨23784565010194, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23784565010194 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 2520503 (mod 8388608): B = 23786452446994 (mod 79164837199872), clock 43, endpoint 84860867234 + 282429536481 z. -/
def route1140 : Chain :=
  ⟨⟨23786452446994, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23786452446994 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 2520531 (mod 8388608): B = 23786716688146 (mod 79164837199872), clock 43, endpoint 254585429831 + 847288609443 z. -/
def route1141 : Chain :=
  ⟨⟨23786716688146, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23786716688146 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 2520580 (mod 8388608): B = 23787179110162 (mod 79164837199872), clock 43, endpoint 9429273299 + 31381059609 z. -/
def route1142 : Chain :=
  ⟨⟨23787179110162, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23787179110162 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 2520766 (mod 8388608): B = 23788934426386 (mod 79164837199872), clock 43, endpoint 28289907326 + 94143178827 z. -/
def route1143 : Chain :=
  ⟨⟨23788934426386, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23788934426386 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 2520851 (mod 8388608): B = 23789736587026 (mod 79164837199872), clock 43, endpoint 84872583776 + 282429536481 z. -/
def route1144 : Chain :=
  ⟨⟨23789736587026, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23789736587026 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 2520884 (mod 8388608): B = 23790048014098 (mod 79164837199872), clock 43, endpoint 254621084480 + 847288609443 z. -/
def route1145 : Chain :=
  ⟨⟨23790048014098, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23790048014098 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 2521075 (mod 8388608): B = 23791850516242 (mod 79164837199872), clock 43, endpoint 84880125458 + 282429536481 z. -/
def route1146 : Chain :=
  ⟨⟨23791850516242, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23791850516242 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 2521076 (mod 8388608): B = 23791859953426 (mod 79164837199872), clock 43, endpoint 2291764296395 + 7625597484987 z. -/
def route1147 : Chain :=
  ⟨⟨23791859953426, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23791859953426 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 2521102 (mod 8388608): B = 23792105320210 (mod 79164837199872), clock 43, endpoint 9431226056 + 31381059609 z. -/
def route1148 : Chain :=
  ⟨⟨23792105320210, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23792105320210 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 2521280 (mod 8388608): B = 23793785138962 (mod 79164837199872), clock 43, endpoint 84887027444 + 282429536481 z. -/
def route1149 : Chain :=
  ⟨⟨23793785138962, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23793785138962 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 2521570 (mod 8388608): B = 23796521922322 (mod 79164837199872), clock 43, endpoint 28298930411 + 94143178827 z. -/
def route1150 : Chain :=
  ⟨⟨23796521922322, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23796521922322 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 2521622 (mod 8388608): B = 23797012655890 (mod 79164837199872), clock 43, endpoint 254695625930 + 847288609443 z. -/
def route1151 : Chain :=
  ⟨⟨23797012655890, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23797012655890 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 2521826 (mod 8388608): B = 23798937841426 (mod 79164837199872), clock 43, endpoint 84905410295 + 282429536481 z. -/
def route1152 : Chain :=
  ⟨⟨23798937841426, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23798937841426 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 2522081 (mod 8388608): B = 23801344323346 (mod 79164837199872), clock 43, endpoint 84913995692 + 282429536481 z. -/
def route1153 : Chain :=
  ⟨⟨23801344323346, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23801344323346 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 2522649 (mod 8388608): B = 23806704643858 (mod 79164837199872), clock 43, endpoint 28311039749 + 94143178827 z. -/
def route1154 : Chain :=
  ⟨⟨23806704643858, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23806704643858 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 2522670 (mod 8388608): B = 23806902824722 (mod 79164837199872), clock 43, endpoint 254801478827 + 847288609443 z. -/
def route1155 : Chain :=
  ⟨⟨23806902824722, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23806902824722 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 2522800 (mod 8388608): B = 23808129658642 (mod 79164837199872), clock 43, endpoint 84938203145 + 282429536481 z. -/
def route1156 : Chain :=
  ⟨⟨23808129658642, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23808129658642 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 2523446 (mod 8388608): B = 23814226079506 (mod 79164837199872), clock 43, endpoint 28319984273 + 94143178827 z. -/
def route1157 : Chain :=
  ⟨⟨23814226079506, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23814226079506 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 2523481 (mod 8388608): B = 23814556380946 (mod 79164837199872), clock 43, endpoint 28320377069 + 94143178827 z. -/
def route1158 : Chain :=
  ⟨⟨23814556380946, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23814556380946 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 2523485 (mod 8388608): B = 23814594129682 (mod 79164837199872), clock 43, endpoint 84961265879 + 282429536481 z. -/
def route1159 : Chain :=
  ⟨⟨23814594129682, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23814594129682 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 2523792 (mod 8388608): B = 23817491345170 (mod 79164837199872), clock 43, endpoint 254914806071 + 847288609443 z. -/
def route1160 : Chain :=
  ⟨⟨23817491345170, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23817491345170 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 2523891 (mod 8388608): B = 23818425626386 (mod 79164837199872), clock 43, endpoint 84974935178 + 282429536481 z. -/
def route1161 : Chain :=
  ⟨⟨23818425626386, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23818425626386 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 2524034 (mod 8388608): B = 23819775143698 (mod 79164837199872), clock 43, endpoint 84979749734 + 282429536481 z. -/
def route1162 : Chain :=
  ⟨⟨23819775143698, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23819775143698 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 2524109 (mod 8388608): B = 23820482932498 (mod 79164837199872), clock 43, endpoint 9442474985 + 31381059609 z. -/
def route1163 : Chain :=
  ⟨⟨23820482932498, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23820482932498 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 2524592 (mod 8388608): B = 23825041092370 (mod 79164837199872), clock 43, endpoint 2294960488274 + 7625597484987 z. -/
def route1164 : Chain :=
  ⟨⟨23825041092370, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23825041092370 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 2524630 (mod 8388608): B = 23825399705362 (mod 79164837199872), clock 43, endpoint 28333271999 + 94143178827 z. -/
def route1165 : Chain :=
  ⟨⟨23825399705362, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23825399705362 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 2524924 (mod 8388608): B = 23828174237458 (mod 79164837199872), clock 43, endpoint 85009714454 + 282429536481 z. -/
def route1166 : Chain :=
  ⟨⟨23828174237458, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23828174237458 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 2525492 (mod 8388608): B = 23833534557970 (mod 79164837199872), clock 43, endpoint 85028838005 + 282429536481 z. -/
def route1167 : Chain :=
  ⟨⟨23833534557970, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23833534557970 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 2525494 (mod 8388608): B = 23833553432338 (mod 79164837199872), clock 43, endpoint 9447656150 + 31381059609 z. -/
def route1168 : Chain :=
  ⟨⟨23833553432338, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23833553432338 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 2525639 (mod 8388608): B = 23834921824018 (mod 79164837199872), clock 43, endpoint 28344595745 + 94143178827 z. -/
def route1169 : Chain :=
  ⟨⟨23834921824018, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23834921824018 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 2526354 (mod 8388608): B = 23841669410578 (mod 79164837199872), clock 43, endpoint 85057860017 + 282429536481 z. -/
def route1170 : Chain :=
  ⟨⟨23841669410578, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23841669410578 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 2526478 (mod 8388608): B = 23842839621394 (mod 79164837199872), clock 43, endpoint 28354011626 + 94143178827 z. -/
def route1171 : Chain :=
  ⟨⟨23842839621394, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23842839621394 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 2526606 (mod 8388608): B = 23844047580946 (mod 79164837199872), clock 43, endpoint 85066344407 + 282429536481 z. -/
def route1172 : Chain :=
  ⟨⟨23844047580946, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23844047580946 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 2526889 (mod 8388608): B = 23846718304018 (mod 79164837199872), clock 43, endpoint 85075872515 + 282429536481 z. -/
def route1173 : Chain :=
  ⟨⟨23846718304018, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23846718304018 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 2526987 (mod 8388608): B = 23847643148050 (mod 79164837199872), clock 43, endpoint 9453241334 + 31381059609 z. -/
def route1174 : Chain :=
  ⟨⟨23847643148050, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23847643148050 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 2527024 (mod 8388608): B = 23847992323858 (mod 79164837199872), clock 43, endpoint 85080417725 + 282429536481 z. -/
def route1175 : Chain :=
  ⟨⟨23847992323858, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23847992323858 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 2527187 (mod 8388608): B = 23849530584850 (mod 79164837199872), clock 43, endpoint 85085905646 + 282429536481 z. -/
def route1176 : Chain :=
  ⟨⟨23849530584850, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23849530584850 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 2527314 (mod 8388608): B = 23850729107218 (mod 79164837199872), clock 43, endpoint 85090181510 + 282429536481 z. -/
def route1177 : Chain :=
  ⟨⟨23850729107218, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23850729107218 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 2527372 (mod 8388608): B = 23851276463890 (mod 79164837199872), clock 43, endpoint 85092134267 + 282429536481 z. -/
def route1178 : Chain :=
  ⟨⟨23851276463890, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23851276463890 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 2527474 (mod 8388608): B = 23852239056658 (mod 79164837199872), clock 43, endpoint 255286705277 + 847288609443 z. -/
def route1179 : Chain :=
  ⟨⟨23852239056658, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23852239056658 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 2527675 (mod 8388608): B = 23854135930642 (mod 79164837199872), clock 43, endpoint 85102335740 + 282429536481 z. -/
def route1180 : Chain :=
  ⟨⟨23854135930642, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23854135930642 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 2527760 (mod 8388608): B = 23854938091282 (mod 79164837199872), clock 43, endpoint 255315592613 + 847288609443 z. -/
def route1181 : Chain :=
  ⟨⟨23854938091282, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23854938091282 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 2527867 (mod 8388608): B = 23855947869970 (mod 79164837199872), clock 43, endpoint 28369600013 + 94143178827 z. -/
def route1182 : Chain :=
  ⟨⟨23855947869970, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23855947869970 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 2527987 (mod 8388608): B = 23857080332050 (mod 79164837199872), clock 43, endpoint 766015562027 + 2541865828329 z. -/
def route1183 : Chain :=
  ⟨⟨23857080332050, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23857080332050 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 2528004 (mod 8388608): B = 23857240764178 (mod 79164837199872), clock 43, endpoint 255340237754 + 847288609443 z. -/
def route1184 : Chain :=
  ⟨⟨23857240764178, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23857240764178 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 2528007 (mod 8388608): B = 23857269075730 (mod 79164837199872), clock 43, endpoint 28371171197 + 94143178827 z. -/
def route1185 : Chain :=
  ⟨⟨23857269075730, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23857269075730 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 2528162 (mod 8388608): B = 23858731839250 (mod 79164837199872), clock 43, endpoint 85118732165 + 282429536481 z. -/
def route1186 : Chain :=
  ⟨⟨23858731839250, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23858731839250 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 2528461 (mod 8388608): B = 23861553557266 (mod 79164837199872), clock 43, endpoint 28376266322 + 94143178827 z. -/
def route1187 : Chain :=
  ⟨⟨23861553557266, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23861553557266 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 2528553 (mod 8388608): B = 23862421778194 (mod 79164837199872), clock 43, endpoint 9459099605 + 31381059609 z. -/
def route1188 : Chain :=
  ⟨⟨23862421778194, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23862421778194 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 2529019 (mod 8388608): B = 23866819505938 (mod 79164837199872), clock 43, endpoint 766328272490 + 2541865828329 z. -/
def route1189 : Chain :=
  ⟨⟨23866819505938, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23866819505938 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 2529043 (mod 8388608): B = 23867045998354 (mod 79164837199872), clock 43, endpoint 85148393870 + 282429536481 z. -/
def route1190 : Chain :=
  ⟨⟨23867045998354, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23867045998354 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 2529074 (mod 8388608): B = 23867338551058 (mod 79164837199872), clock 43, endpoint 3153682874 + 10460353203 z. -/
def route1191 : Chain :=
  ⟨⟨23867338551058, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23867338551058 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 2529276 (mod 8388608): B = 23869244862226 (mod 79164837199872), clock 43, endpoint 85156238567 + 282429536481 z. -/
def route1192 : Chain :=
  ⟨⟨23869244862226, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23869244862226 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 2529380 (mod 8388608): B = 23870226329362 (mod 79164837199872), clock 43, endpoint 85159740062 + 282429536481 z. -/
def route1193 : Chain :=
  ⟨⟨23870226329362, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23870226329362 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 2529422 (mod 8388608): B = 23870622691090 (mod 79164837199872), clock 43, endpoint 9462350459 + 31381059609 z. -/
def route1194 : Chain :=
  ⟨⟨23870622691090, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23870622691090 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 2529467 (mod 8388608): B = 23871047364370 (mod 79164837199872), clock 43, endpoint 255488007593 + 847288609443 z. -/
def route1195 : Chain :=
  ⟨⟨23871047364370, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23871047364370 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 2529643 (mod 8388608): B = 23872708308754 (mod 79164837199872), clock 43, endpoint 28389531602 + 94143178827 z. -/
def route1196 : Chain :=
  ⟨⟨23872708308754, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23872708308754 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 2530130 (mod 8388608): B = 23877304217362 (mod 79164837199872), clock 43, endpoint 28394997077 + 94143178827 z. -/
def route1197 : Chain :=
  ⟨⟨23877304217362, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23877304217362 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 2530494 (mod 8388608): B = 23880739352338 (mod 79164837199872), clock 43, endpoint 85197246464 + 282429536481 z. -/
def route1198 : Chain :=
  ⟨⟨23880739352338, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23880739352338 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 2530650 (mod 8388608): B = 23882211553042 (mod 79164837199872), clock 43, endpoint 255607496120 + 847288609443 z. -/
def route1199 : Chain :=
  ⟨⟨23882211553042, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23882211553042 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 2530683 (mod 8388608): B = 23882522980114 (mod 79164837199872), clock 43, endpoint 85203609758 + 282429536481 z. -/
def route1200 : Chain :=
  ⟨⟨23882522980114, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23882522980114 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 2530722 (mod 8388608): B = 23882891030290 (mod 79164837199872), clock 43, endpoint 28401640940 + 94143178827 z. -/
def route1201 : Chain :=
  ⟨⟨23882891030290, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23882891030290 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 2531027 (mod 8388608): B = 23885769371410 (mod 79164837199872), clock 43, endpoint 85215191627 + 282429536481 z. -/
def route1202 : Chain :=
  ⟨⟨23885769371410, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23885769371410 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 2531051 (mod 8388608): B = 23885995863826 (mod 79164837199872), clock 43, endpoint 85215999665 + 282429536481 z. -/
def route1203 : Chain :=
  ⟨⟨23885995863826, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23885995863826 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 2531289 (mod 8388608): B = 23888241913618 (mod 79164837199872), clock 43, endpoint 9469334747 + 31381059609 z. -/
def route1204 : Chain :=
  ⟨⟨23888241913618, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23888241913618 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 2531538 (mod 8388608): B = 23890591772434 (mod 79164837199872), clock 43, endpoint 85232396090 + 282429536481 z. -/
def route1205 : Chain :=
  ⟨⟨23890591772434, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23890591772434 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 2531584 (mod 8388608): B = 23891025882898 (mod 79164837199872), clock 43, endpoint 85233944828 + 282429536481 z. -/
def route1206 : Chain :=
  ⟨⟨23891025882898, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23891025882898 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 2531735 (mod 8388608): B = 23892450897682 (mod 79164837199872), clock 43, endpoint 85239028730 + 282429536481 z. -/
def route1207 : Chain :=
  ⟨⟨23892450897682, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23892450897682 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 2532112 (mod 8388608): B = 23896008716050 (mod 79164837199872), clock 43, endpoint 255755164952 + 847288609443 z. -/
def route1208 : Chain :=
  ⟨⟨23896008716050, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23896008716050 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 2532176 (mod 8388608): B = 23896612695826 (mod 79164837199872), clock 43, endpoint 85253876417 + 282429536481 z. -/
def route1209 : Chain :=
  ⟨⟨23896612695826, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23896612695826 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 2532416 (mod 8388608): B = 23898877619986 (mod 79164837199872), clock 43, endpoint 3157850252 + 10460353203 z. -/
def route1210 : Chain :=
  ⟨⟨23898877619986, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23898877619986 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 2532500 (mod 8388608): B = 23899670343442 (mod 79164837199872), clock 43, endpoint 767383064291 + 2541865828329 z. -/
def route1211 : Chain :=
  ⟨⟨23899670343442, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23899670343442 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 2532594 (mod 8388608): B = 23900557438738 (mod 79164837199872), clock 43, endpoint 85267949735 + 282429536481 z. -/
def route1212 : Chain :=
  ⟨⟨23900557438738, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23900557438738 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 2532826 (mod 8388608): B = 23902746865426 (mod 79164837199872), clock 43, endpoint 85275760763 + 282429536481 z. -/
def route1213 : Chain :=
  ⟨⟨23902746865426, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23902746865426 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 2533289 (mod 8388608): B = 23907116281618 (mod 79164837199872), clock 43, endpoint 9476816573 + 31381059609 z. -/
def route1214 : Chain :=
  ⟨⟨23907116281618, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23907116281618 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 2533576 (mod 8388608): B = 23909824753426 (mod 79164837199872), clock 43, endpoint 28433670644 + 94143178827 z. -/
def route1215 : Chain :=
  ⟨⟨23909824753426, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23909824753426 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 2533577 (mod 8388608): B = 23909834190610 (mod 79164837199872), clock 43, endpoint 28433681867 + 94143178827 z. -/
def route1216 : Chain :=
  ⟨⟨23909834190610, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23909834190610 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 2534926 (mod 8388608): B = 23922564951826 (mod 79164837199872), clock 43, endpoint 85346464034 + 282429536481 z. -/
def route1217 : Chain :=
  ⟨⟨23922564951826, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23922564951826 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 2535790 (mod 8388608): B = 23930718678802 (mod 79164837199872), clock 43, endpoint 256126660139 + 847288609443 z. -/
def route1218 : Chain :=
  ⟨⟨23930718678802, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23930718678802 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 2536014 (mod 8388608): B = 23932832608018 (mod 79164837199872), clock 43, endpoint 28461031688 + 94143178827 z. -/
def route1219 : Chain :=
  ⟨⟨23932832608018, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23932832608018 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 2536292 (mod 8388608): B = 23935456145170 (mod 79164837199872), clock 43, endpoint 28464151610 + 94143178827 z. -/
def route1220 : Chain :=
  ⟨⟨23935456145170, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23935456145170 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 2536388 (mod 8388608): B = 23936362114834 (mod 79164837199872), clock 43, endpoint 85395686978 + 282429536481 z. -/
def route1221 : Chain :=
  ⟨⟨23936362114834, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23936362114834 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 2536918 (mod 8388608): B = 23941363822354 (mod 79164837199872), clock 43, endpoint 28471177046 + 94143178827 z. -/
def route1222 : Chain :=
  ⟨⟨23941363822354, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23941363822354 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 2537438 (mod 8388608): B = 23946271158034 (mod 79164837199872), clock 43, endpoint 768879347519 + 2541865828329 z. -/
def route1223 : Chain :=
  ⟨⟨23946271158034, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23946271158034 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 2537665 (mod 8388608): B = 23948413398802 (mod 79164837199872), clock 43, endpoint 85438681301 + 282429536481 z. -/
def route1224 : Chain :=
  ⟨⟨23948413398802, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23948413398802 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 2537677 (mod 8388608): B = 23948526645010 (mod 79164837199872), clock 43, endpoint 3164410568 + 10460353203 z. -/
def route1225 : Chain :=
  ⟨⟨23948526645010, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23948526645010 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 2537707 (mod 8388608): B = 23948809760530 (mod 79164837199872), clock 43, endpoint 9493343930 + 31381059609 z. -/
def route1226 : Chain :=
  ⟨⟨23948809760530, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23948809760530 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 2537789 (mod 8388608): B = 23949583609618 (mod 79164837199872), clock 43, endpoint 28480952054 + 94143178827 z. -/
def route1227 : Chain :=
  ⟨⟨23949583609618, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23949583609618 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 2539008 (mod 8388608): B = 23961087536914 (mod 79164837199872), clock 43, endpoint 256451693177 + 847288609443 z. -/
def route1228 : Chain :=
  ⟨⟨23961087536914, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23961087536914 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 2539617 (mod 8388608): B = 23966834781970 (mod 79164837199872), clock 43, endpoint 85504401677 + 282429536481 z. -/
def route1229 : Chain :=
  ⟨⟨23966834781970, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23966834781970 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 2539730 (mod 8388608): B = 23967901183762 (mod 79164837199872), clock 43, endpoint 85508206184 + 282429536481 z. -/
def route1230 : Chain :=
  ⟨⟨23967901183762, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23967901183762 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 2540250 (mod 8388608): B = 23972808519442 (mod 79164837199872), clock 43, endpoint 9502857074 + 31381059609 z. -/
def route1231 : Chain :=
  ⟨⟨23972808519442, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23972808519442 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 2540670 (mod 8388608): B = 23976772136722 (mod 79164837199872), clock 43, endpoint 85539854315 + 282429536481 z. -/
def route1232 : Chain :=
  ⟨⟨23976772136722, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23976772136722 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 2540783 (mod 8388608): B = 23977838538514 (mod 79164837199872), clock 43, endpoint 28514552942 + 94143178827 z. -/
def route1233 : Chain :=
  ⟨⟨23977838538514, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23977838538514 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 2540842 (mod 8388608): B = 23978395332370 (mod 79164837199872), clock 43, endpoint 9505071695 + 31381059609 z. -/
def route1234 : Chain :=
  ⟨⟨23978395332370, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23978395332370 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 2540925 (mod 8388608): B = 23979178618642 (mod 79164837199872), clock 43, endpoint 28516146572 + 94143178827 z. -/
def route1235 : Chain :=
  ⟨⟨23979178618642, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23979178618642 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 2541089 (mod 8388608): B = 23980726316818 (mod 79164837199872), clock 43, endpoint 256661883902 + 847288609443 z. -/
def route1236 : Chain :=
  ⟨⟨23980726316818, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23980726316818 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 2541700 (mod 8388608): B = 23986492436242 (mod 79164837199872), clock 43, endpoint 256723597757 + 847288609443 z. -/
def route1237 : Chain :=
  ⟨⟨23986492436242, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23986492436242 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 2541994 (mod 8388608): B = 23989266968338 (mod 79164837199872), clock 43, endpoint 9509381228 + 31381059609 z. -/
def route1238 : Chain :=
  ⟨⟨23989266968338, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23989266968338 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 2542443 (mod 8388608): B = 23993504263954 (mod 79164837199872), clock 43, endpoint 256798644230 + 847288609443 z. -/
def route1239 : Chain :=
  ⟨⟨23993504263954, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23993504263954 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 2542488 (mod 8388608): B = 23993928937234 (mod 79164837199872), clock 43, endpoint 28533687716 + 94143178827 z. -/
def route1240 : Chain :=
  ⟨⟨23993928937234, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23993928937234 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 2542750 (mod 8388608): B = 23996401479442 (mod 79164837199872), clock 43, endpoint 770488957991 + 2541865828329 z. -/
def route1241 : Chain :=
  ⟨⟨23996401479442, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23996401479442 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 2542801 (mod 8388608): B = 23996882775826 (mod 79164837199872), clock 43, endpoint 28537200434 + 94143178827 z. -/
def route1242 : Chain :=
  ⟨⟨23996882775826, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23996882775826 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 2543026 (mod 8388608): B = 23999006142226 (mod 79164837199872), clock 43, endpoint 770572589870 + 2541865828329 z. -/
def route1243 : Chain :=
  ⟨⟨23999006142226, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23999006142226 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 2543201 (mod 8388608): B = 24000657649426 (mod 79164837199872), clock 43, endpoint 85625068592 + 282429536481 z. -/
def route1244 : Chain :=
  ⟨⟨24000657649426, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24000657649426 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 2543280 (mod 8388608): B = 24001403186962 (mod 79164837199872), clock 43, endpoint 770649555422 + 2541865828329 z. -/
def route1245 : Chain :=
  ⟨⟨24001403186962, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24001403186962 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 2543408 (mod 8388608): B = 24002611146514 (mod 79164837199872), clock 43, endpoint 770688341219 + 2541865828329 z. -/
def route1246 : Chain :=
  ⟨⟨24002611146514, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24002611146514 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 2543432 (mod 8388608): B = 24002837638930 (mod 79164837199872), clock 43, endpoint 85632845951 + 282429536481 z. -/
def route1247 : Chain :=
  ⟨⟨24002837638930, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24002837638930 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 2543548 (mod 8388608): B = 24003932352274 (mod 79164837199872), clock 43, endpoint 85636751465 + 282429536481 z. -/
def route1248 : Chain :=
  ⟨⟨24003932352274, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24003932352274 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 2543915 (mod 8388608): B = 24007395798802 (mod 79164837199872), clock 43, endpoint 28549702568 + 94143178827 z. -/
def route1249 : Chain :=
  ⟨⟨24007395798802, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24007395798802 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 2544079 (mod 8388608): B = 24008943496978 (mod 79164837199872), clock 43, endpoint 9517181033 + 31381059609 z. -/
def route1250 : Chain :=
  ⟨⟨24008943496978, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24008943496978 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 2544391 (mod 8388608): B = 24011887898386 (mod 79164837199872), clock 43, endpoint 9518348198 + 31381059609 z. -/
def route1251 : Chain :=
  ⟨⟨24011887898386, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24011887898386 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 2544452 (mod 8388608): B = 24012463566610 (mod 79164837199872), clock 43, endpoint 771004687853 + 2541865828329 z. -/
def route1252 : Chain :=
  ⟨⟨24012463566610, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24012463566610 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 2544662 (mod 8388608): B = 24014445375250 (mod 79164837199872), clock 43, endpoint 85674257867 + 282429536481 z. -/
def route1253 : Chain :=
  ⟨⟨24014445375250, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24014445375250 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 2544743 (mod 8388608): B = 24015209787154 (mod 79164837199872), clock 43, endpoint 3173221667 + 10460353203 z. -/
def route1254 : Chain :=
  ⟨⟨24015209787154, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24015209787154 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 2545515 (mod 8388608): B = 24022495293202 (mod 79164837199872), clock 43, endpoint 257108930588 + 847288609443 z. -/
def route1255 : Chain :=
  ⟨⟨24022495293202, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24022495293202 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 2545661 (mod 8388608): B = 24023873122066 (mod 79164837199872), clock 43, endpoint 28569297476 + 94143178827 z. -/
def route1256 : Chain :=
  ⟨⟨24023873122066, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24023873122066 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 2545938 (mod 8388608): B = 24026487222034 (mod 79164837199872), clock 43, endpoint 28572406175 + 94143178827 z. -/
def route1257 : Chain :=
  ⟨⟨24026487222034, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24026487222034 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 2546178 (mod 8388608): B = 24028752146194 (mod 79164837199872), clock 43, endpoint 28575099632 + 94143178827 z. -/
def route1258 : Chain :=
  ⟨⟨24028752146194, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24028752146194 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 2546415 (mod 8388608): B = 24030988758802 (mod 79164837199872), clock 43, endpoint 9525919808 + 31381059609 z. -/
def route1259 : Chain :=
  ⟨⟨24030988758802, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24030988758802 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 2546969 (mod 8388608): B = 24036216958738 (mod 79164837199872), clock 43, endpoint 85751930468 + 282429536481 z. -/
def route1260 : Chain :=
  ⟨⟨24036216958738, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24036216958738 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 2547039 (mod 8388608): B = 24036877561618 (mod 79164837199872), clock 43, endpoint 9528254138 + 31381059609 z. -/
def route1261 : Chain :=
  ⟨⟨24036877561618, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24036877561618 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 2547421 (mod 8388608): B = 24040482565906 (mod 79164837199872), clock 43, endpoint 9529683167 + 31381059609 z. -/
def route1262 : Chain :=
  ⟨⟨24040482565906, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24040482565906 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 2548096 (mod 8388608): B = 24046852665106 (mod 79164837199872), clock 43, endpoint 28596624851 + 94143178827 z. -/
def route1263 : Chain :=
  ⟨⟨24046852665106, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24046852665106 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 2548510 (mod 8388608): B = 24050759659282 (mod 79164837199872), clock 43, endpoint 28601271065 + 94143178827 z. -/
def route1264 : Chain :=
  ⟨⟨24050759659282, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24050759659282 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 2548669 (mod 8388608): B = 24052260171538 (mod 79164837199872), clock 43, endpoint 85809166445 + 282429536481 z. -/
def route1265 : Chain :=
  ⟨⟨24052260171538, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24052260171538 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 2548895 (mod 8388608): B = 24054392975122 (mod 79164837199872), clock 43, endpoint 28605591821 + 94143178827 z. -/
def route1266 : Chain :=
  ⟨⟨24054392975122, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24054392975122 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 2548978 (mod 8388608): B = 24055176261394 (mod 79164837199872), clock 43, endpoint 772376129309 + 2541865828329 z. -/
def route1267 : Chain :=
  ⟨⟨24055176261394, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24055176261394 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 2549436 (mod 8388608): B = 24059498491666 (mod 79164837199872), clock 43, endpoint 257504969909 + 847288609443 z. -/
def route1268 : Chain :=
  ⟨⟨24059498491666, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24059498491666 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 2550372 (mod 8388608): B = 24068331695890 (mod 79164837199872), clock 43, endpoint 85866503429 + 282429536481 z. -/
def route1269 : Chain :=
  ⟨⟨24068331695890, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24068331695890 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 2550660 (mod 8388608): B = 24071049604882 (mod 79164837199872), clock 43, endpoint 772885798886 + 2541865828329 z. -/
def route1270 : Chain :=
  ⟨⟨24071049604882, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24071049604882 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 2551009 (mod 8388608): B = 24074343182098 (mod 79164837199872), clock 43, endpoint 85887950087 + 282429536481 z. -/
def route1271 : Chain :=
  ⟨⟨24074343182098, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24074343182098 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 2551533 (mod 8388608): B = 24079288266514 (mod 79164837199872), clock 43, endpoint 9545065805 + 31381059609 z. -/
def route1272 : Chain :=
  ⟨⟨24079288266514, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24079288266514 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 2551566 (mod 8388608): B = 24079599693586 (mod 79164837199872), clock 43, endpoint 85906703288 + 282429536481 z. -/
def route1273 : Chain :=
  ⟨⟨24079599693586, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24079599693586 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 2551927 (mod 8388608): B = 24083006517010 (mod 79164837199872), clock 43, endpoint 257756572550 + 847288609443 z. -/
def route1274 : Chain :=
  ⟨⟨24083006517010, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24083006517010 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 2552026 (mod 8388608): B = 24083940798226 (mod 79164837199872), clock 43, endpoint 28640730224 + 94143178827 z. -/
def route1275 : Chain :=
  ⟨⟨24083940798226, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24083940798226 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 2552043 (mod 8388608): B = 24084101230354 (mod 79164837199872), clock 43, endpoint 85922763032 + 282429536481 z. -/
def route1276 : Chain :=
  ⟨⟨24084101230354, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24084101230354 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 2552599 (mod 8388608): B = 24089348304658 (mod 79164837199872), clock 43, endpoint 85941482564 + 282429536481 z. -/
def route1277 : Chain :=
  ⟨⟨24089348304658, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24089348304658 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 2552669 (mod 8388608): B = 24090008907538 (mod 79164837199872), clock 43, endpoint 85943839340 + 282429536481 z. -/
def route1278 : Chain :=
  ⟨⟨24090008907538, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24090008907538 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 2552746 (mod 8388608): B = 24090735570706 (mod 79164837199872), clock 43, endpoint 9549603533 + 31381059609 z. -/
def route1279 : Chain :=
  ⟨⟨24090735570706, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24090735570706 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 2552854 (mod 8388608): B = 24091754786578 (mod 79164837199872), clock 43, endpoint 85950067961 + 282429536481 z. -/
def route1280 : Chain :=
  ⟨⟨24091754786578, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24091754786578 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 2553291 (mod 8388608): B = 24095878835986 (mod 79164837199872), clock 43, endpoint 28654926992 + 94143178827 z. -/
def route1281 : Chain :=
  ⟨⟨24095878835986, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24095878835986 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 2553513 (mod 8388608): B = 24097973890834 (mod 79164837199872), clock 43, endpoint 9552472814 + 31381059609 z. -/
def route1282 : Chain :=
  ⟨⟨24097973890834, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24097973890834 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 2553558 (mod 8388608): B = 24098398564114 (mod 79164837199872), clock 43, endpoint 28657923464 + 94143178827 z. -/
def route1283 : Chain :=
  ⟨⟨24098398564114, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24098398564114 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 2553790 (mod 8388608): B = 24100587990802 (mod 79164837199872), clock 43, endpoint 9553509047 + 31381059609 z. -/
def route1284 : Chain :=
  ⟨⟨24100587990802, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24100587990802 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 2554432 (mod 8388608): B = 24106646662930 (mod 79164837199872), clock 43, endpoint 86003196419 + 282429536481 z. -/
def route1285 : Chain :=
  ⟨⟨24106646662930, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24106646662930 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 2554619 (mod 8388608): B = 24108411416338 (mod 79164837199872), clock 43, endpoint 258028477130 + 847288609443 z. -/
def route1286 : Chain :=
  ⟨⟨24108411416338, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24108411416338 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 2554770 (mod 8388608): B = 24109836431122 (mod 79164837199872), clock 43, endpoint 9557175143 + 31381059609 z. -/
def route1287 : Chain :=
  ⟨⟨24109836431122, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24109836431122 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 2554832 (mod 8388608): B = 24110421536530 (mod 79164837199872), clock 43, endpoint 258049991126 + 847288609443 z. -/
def route1288 : Chain :=
  ⟨⟨24110421536530, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24110421536530 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 2555923 (mod 8388608): B = 24120717504274 (mod 79164837199872), clock 43, endpoint 258160187225 + 847288609443 z. -/
def route1289 : Chain :=
  ⟨⟨24120717504274, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24120717504274 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 2556011 (mod 8388608): B = 24121547976466 (mod 79164837199872), clock 43, endpoint 86056358546 + 282429536481 z. -/
def route1290 : Chain :=
  ⟨⟨24121547976466, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24121547976466 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 2556297 (mod 8388608): B = 24124247011090 (mod 79164837199872), clock 43, endpoint 3187629173 + 10460353203 z. -/
def route1291 : Chain :=
  ⟨⟨24124247011090, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24124247011090 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 2556656 (mod 8388608): B = 24127634960146 (mod 79164837199872), clock 43, endpoint 28692691517 + 94143178827 z. -/
def route1292 : Chain :=
  ⟨⟨24127634960146, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24127634960146 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 2556718 (mod 8388608): B = 24128220065554 (mod 79164837199872), clock 43, endpoint 86080161980 + 282429536481 z. -/
def route1293 : Chain :=
  ⟨⟨24128220065554, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24128220065554 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 2556750 (mod 8388608): B = 24128522055442 (mod 79164837199872), clock 43, endpoint 9564582152 + 31381059609 z. -/
def route1294 : Chain :=
  ⟨⟨24128522055442, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24128522055442 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 2557250 (mod 8388608): B = 24133240647442 (mod 79164837199872), clock 43, endpoint 28699357826 + 94143178827 z. -/
def route1295 : Chain :=
  ⟨⟨24133240647442, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24133240647442 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 2557422 (mod 8388608): B = 24134863843090 (mod 79164837199872), clock 43, endpoint 28701288137 + 94143178827 z. -/
def route1296 : Chain :=
  ⟨⟨24134863843090, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24134863843090 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 2557628 (mod 8388608): B = 24136807902994 (mod 79164837199872), clock 43, endpoint 2324991601721 + 7625597484987 z. -/
def route1297 : Chain :=
  ⟨⟨24136807902994, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24136807902994 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 2557748 (mod 8388608): B = 24137940365074 (mod 79164837199872), clock 43, endpoint 258344520752 + 847288609443 z. -/
def route1298 : Chain :=
  ⟨⟨24137940365074, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24137940365074 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 2558046 (mod 8388608): B = 24140752645906 (mod 79164837199872), clock 43, endpoint 2325371581307 + 7625597484987 z. -/
def route1299 : Chain :=
  ⟨⟨24140752645906, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24140752645906 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 2558073 (mod 8388608): B = 24141007449874 (mod 79164837199872), clock 43, endpoint 3189843794 + 10460353203 z. -/
def route1300 : Chain :=
  ⟨⟨24141007449874, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24141007449874 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 2558274 (mod 8388608): B = 24142904323858 (mod 79164837199872), clock 43, endpoint 86132549738 + 282429536481 z. -/
def route1301 : Chain :=
  ⟨⟨24142904323858, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24142904323858 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 2558294 (mod 8388608): B = 24143093067538 (mod 79164837199872), clock 43, endpoint 28711074368 + 94143178827 z. -/
def route1302 : Chain :=
  ⟨⟨24143093067538, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24143093067538 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 2558434 (mod 8388608): B = 24144414273298 (mod 79164837199872), clock 43, endpoint 28712645552 + 94143178827 z. -/
def route1303 : Chain :=
  ⟨⟨24144414273298, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24144414273298 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 2558464 (mod 8388608): B = 24144697388818 (mod 79164837199872), clock 43, endpoint 258416840099 + 847288609443 z. -/
def route1304 : Chain :=
  ⟨⟨24144697388818, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24144697388818 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 2558816 (mod 8388608): B = 24148019277586 (mod 79164837199872), clock 43, endpoint 28716932639 + 94143178827 z. -/
def route1305 : Chain :=
  ⟨⟨24148019277586, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24148019277586 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 2559137 (mod 8388608): B = 24151048613650 (mod 79164837199872), clock 43, endpoint 258484816244 + 847288609443 z. -/
def route1306 : Chain :=
  ⟨⟨24151048613650, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24151048613650 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 2559257 (mod 8388608): B = 24152181075730 (mod 79164837199872), clock 43, endpoint 3191320208 + 10460353203 z. -/
def route1307 : Chain :=
  ⟨⟨24152181075730, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24152181075730 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 2559444 (mod 8388608): B = 24153945829138 (mod 79164837199872), clock 43, endpoint 775547474033 + 2541865828329 z. -/
def route1308 : Chain :=
  ⟨⟨24153945829138, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24153945829138 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 2560365 (mod 8388608): B = 24162637475602 (mod 79164837199872), clock 43, endpoint 28734316670 + 94143178827 z. -/
def route1309 : Chain :=
  ⟨⟨24162637475602, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24162637475602 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 2560483 (mod 8388608): B = 24163751063314 (mod 79164837199872), clock 43, endpoint 258620768534 + 847288609443 z. -/
def route1310 : Chain :=
  ⟨⟨24163751063314, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24163751063314 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 2560756 (mod 8388608): B = 24166327414546 (mod 79164837199872), clock 43, endpoint 86216114270 + 282429536481 z. -/
def route1311 : Chain :=
  ⟨⟨24166327414546, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24166327414546 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 2561476 (mod 8388608): B = 24173122187026 (mod 79164837199872), clock 43, endpoint 86240355392 + 282429536481 z. -/
def route1312 : Chain :=
  ⟨⟨24173122187026, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24173122187026 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 2561522 (mod 8388608): B = 24173556297490 (mod 79164837199872), clock 43, endpoint 86241904130 + 282429536481 z. -/
def route1313 : Chain :=
  ⟨⟨24173556297490, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24173556297490 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 2561769 (mod 8388608): B = 24175887281938 (mod 79164837199872), clock 43, endpoint 9583357799 + 31381059609 z. -/
def route1314 : Chain :=
  ⟨⟨24175887281938, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24175887281938 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 2562250 (mod 8388608): B = 24180426567442 (mod 79164837199872), clock 43, endpoint 9585157178 + 31381059609 z. -/
def route1315 : Chain :=
  ⟨⟨24180426567442, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24180426567442 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 2562372 (mod 8388608): B = 24181577903890 (mod 79164837199872), clock 43, endpoint 776434699082 + 2541865828329 z. -/
def route1316 : Chain :=
  ⟨⟨24181577903890, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24181577903890 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 2562440 (mod 8388608): B = 24182219632402 (mod 79164837199872), clock 43, endpoint 258818434679 + 847288609443 z. -/
def route1317 : Chain :=
  ⟨⟨24182219632402, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24182219632402 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 2562625 (mod 8388608): B = 24183965511442 (mod 79164837199872), clock 43, endpoint 86279040182 + 282429536481 z. -/
def route1318 : Chain :=
  ⟨⟨24183965511442, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24183965511442 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 2562638 (mod 8388608): B = 24184088194834 (mod 79164837199872), clock 43, endpoint 9586608653 + 31381059609 z. -/
def route1319 : Chain :=
  ⟨⟨24184088194834, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24184088194834 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 2562923 (mod 8388608): B = 24186777792274 (mod 79164837199872), clock 43, endpoint 28763024438 + 94143178827 z. -/
def route1320 : Chain :=
  ⟨⟨24186777792274, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24186777792274 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 2563326 (mod 8388608): B = 24190580977426 (mod 79164837199872), clock 43, endpoint 258907924820 + 847288609443 z. -/
def route1321 : Chain :=
  ⟨⟨24190580977426, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24190580977426 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 2563670 (mod 8388608): B = 24193827368722 (mod 79164837199872), clock 43, endpoint 86314223477 + 282429536481 z. -/
def route1322 : Chain :=
  ⟨⟨24193827368722, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24193827368722 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 2564539 (mod 8388608): B = 24202028281618 (mod 79164837199872), clock 43, endpoint 777091330469 + 2541865828329 z. -/
def route1323 : Chain :=
  ⟨⟨24202028281618, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24202028281618 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 2564959 (mod 8388608): B = 24205991898898 (mod 79164837199872), clock 43, endpoint 86357621819 + 282429536481 z. -/
def route1324 : Chain :=
  ⟨⟨24205991898898, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24205991898898 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 2565011 (mod 8388608): B = 24206482632466 (mod 79164837199872), clock 43, endpoint 28786457522 + 94143178827 z. -/
def route1325 : Chain :=
  ⟨⟨24206482632466, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24206482632466 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 2565034 (mod 8388608): B = 24206699687698 (mod 79164837199872), clock 43, endpoint 3198523961 + 10460353203 z. -/
def route1326 : Chain :=
  ⟨⟨24206699687698, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24206699687698 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 2565166 (mod 8388608): B = 24207945395986 (mod 79164837199872), clock 43, endpoint 86364591140 + 282429536481 z. -/
def route1327 : Chain :=
  ⟨⟨24207945395986, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24207945395986 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 2566315 (mod 8388608): B = 24218788720402 (mod 79164837199872), clock 43, endpoint 777629483372 + 2541865828329 z. -/
def route1328 : Chain :=
  ⟨⟨24218788720402, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24218788720402 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 2566369 (mod 8388608): B = 24219298328338 (mod 79164837199872), clock 43, endpoint 28801698005 + 94143178827 z. -/
def route1329 : Chain :=
  ⟨⟨24219298328338, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24219298328338 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 2566471 (mod 8388608): B = 24220260921106 (mod 79164837199872), clock 43, endpoint 259225584518 + 847288609443 z. -/
def route1330 : Chain :=
  ⟨⟨24220260921106, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24220260921106 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 2566544 (mod 8388608): B = 24220949835538 (mod 79164837199872), clock 43, endpoint 28803661985 + 94143178827 z. -/
def route1331 : Chain :=
  ⟨⟨24220949835538, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24220949835538 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 2566610 (mod 8388608): B = 24221572689682 (mod 79164837199872), clock 43, endpoint 259239624167 + 847288609443 z. -/
def route1332 : Chain :=
  ⟨⟨24221572689682, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24221572689682 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 2566682 (mod 8388608): B = 24222252166930 (mod 79164837199872), clock 43, endpoint 28805210723 + 94143178827 z. -/
def route1333 : Chain :=
  ⟨⟨24222252166930, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24222252166930 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 2566803 (mod 8388608): B = 24223394066194 (mod 79164837199872), clock 43, endpoint 259259118068 + 847288609443 z. -/
def route1334 : Chain :=
  ⟨⟨24223394066194, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24223394066194 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 2567579 (mod 8388608): B = 24230717320978 (mod 79164837199872), clock 43, endpoint 86445832565 + 282429536481 z. -/
def route1335 : Chain :=
  ⟨⟨24230717320978, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24230717320978 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 2567594 (mod 8388608): B = 24230858878738 (mod 79164837199872), clock 43, endpoint 28815445865 + 94143178827 z. -/
def route1336 : Chain :=
  ⟨⟨24230858878738, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24230858878738 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 2567831 (mod 8388608): B = 24233095491346 (mod 79164837199872), clock 43, endpoint 28818105653 + 94143178827 z. -/
def route1337 : Chain :=
  ⟨⟨24233095491346, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24233095491346 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 2568110 (mod 8388608): B = 24235728465682 (mod 79164837199872), clock 43, endpoint 259391131184 + 847288609443 z. -/
def route1338 : Chain :=
  ⟨⟨24235728465682, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24235728465682 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 2568170 (mod 8388608): B = 24236294696722 (mod 79164837199872), clock 43, endpoint 9607303388 + 31381059609 z. -/
def route1339 : Chain :=
  ⟨⟨24236294696722, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24236294696722 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 2568342 (mod 8388608): B = 24237917892370 (mod 79164837199872), clock 43, endpoint 9607946825 + 31381059609 z. -/
def route1340 : Chain :=
  ⟨⟨24237917892370, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24237917892370 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 2568353 (mod 8388608): B = 24238021701394 (mod 79164837199872), clock 43, endpoint 28823963924 + 94143178827 z. -/
def route1341 : Chain :=
  ⟨⟨24238021701394, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24238021701394 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 2568705 (mod 8388608): B = 24241343590162 (mod 79164837199872), clock 43, endpoint 86483742986 + 282429536481 z. -/
def route1342 : Chain :=
  ⟨⟨24241343590162, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24241343590162 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 2568874 (mod 8388608): B = 24242938474258 (mod 79164837199872), clock 43, endpoint 259468298750 + 847288609443 z. -/
def route1343 : Chain :=
  ⟨⟨24242938474258, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24242938474258 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 2569014 (mod 8388608): B = 24244259680018 (mod 79164837199872), clock 43, endpoint 28831382156 + 94143178827 z. -/
def route1344 : Chain :=
  ⟨⟨24244259680018, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24244259680018 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 2569432 (mod 8388608): B = 24248204422930 (mod 79164837199872), clock 43, endpoint 28836073262 + 94143178827 z. -/
def route1345 : Chain :=
  ⟨⟨24248204422930, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24248204422930 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 2569620 (mod 8388608): B = 24249978613522 (mod 79164837199872), clock 43, endpoint 259543648232 + 847288609443 z. -/
def route1346 : Chain :=
  ⟨⟨24249978613522, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24249978613522 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 2569921 (mod 8388608): B = 24252819205906 (mod 79164837199872), clock 43, endpoint 28841561183 + 94143178827 z. -/
def route1347 : Chain :=
  ⟨⟨24252819205906, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24252819205906 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 2570411 (mod 8388608): B = 24257443426066 (mod 79164837199872), clock 43, endpoint 28847060327 + 94143178827 z. -/
def route1348 : Chain :=
  ⟨⟨24257443426066, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24257443426066 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 2571103 (mod 8388608): B = 24263973957394 (mod 79164837199872), clock 43, endpoint 28854826463 + 94143178827 z. -/
def route1349 : Chain :=
  ⟨⟨24263973957394, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24263973957394 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 2571223 (mod 8388608): B = 24265106419474 (mod 79164837199872), clock 43, endpoint 86568519575 + 282429536481 z. -/
def route1350 : Chain :=
  ⟨⟨24265106419474, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24265106419474 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 2571478 (mod 8388608): B = 24267512901394 (mod 79164837199872), clock 43, endpoint 86577104972 + 282429536481 z. -/
def route1351 : Chain :=
  ⟨⟨24267512901394, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24267512901394 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 2571977 (mod 8388608): B = 24272222056210 (mod 79164837199872), clock 43, endpoint 28864635140 + 94143178827 z. -/
def route1352 : Chain :=
  ⟨⟨24272222056210, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24272222056210 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 2572248 (mod 8388608): B = 24274779533074 (mod 79164837199872), clock 43, endpoint 86603029505 + 282429536481 z. -/
def route1353 : Chain :=
  ⟨⟨24274779533074, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24274779533074 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 2572763 (mod 8388608): B = 24279639682834 (mod 79164837199872), clock 43, endpoint 9624485405 + 31381059609 z. -/
def route1354 : Chain :=
  ⟨⟨24279639682834, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24279639682834 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 2573661 (mod 8388608): B = 24288114274066 (mod 79164837199872), clock 43, endpoint 86650602707 + 282429536481 z. -/
def route1355 : Chain :=
  ⟨⟨24288114274066, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24288114274066 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 2573800 (mod 8388608): B = 24289426042642 (mod 79164837199872), clock 43, endpoint 259965847766 + 847288609443 z. -/
def route1356 : Chain :=
  ⟨⟨24289426042642, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24289426042642 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 2574434 (mod 8388608): B = 24295409217298 (mod 79164837199872), clock 43, endpoint 9630736472 + 31381059609 z. -/
def route1357 : Chain :=
  ⟨⟨24295409217298, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24295409217298 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 2574663 (mod 8388608): B = 24297570332434 (mod 79164837199872), clock 43, endpoint 260053014800 + 847288609443 z. -/
def route1358 : Chain :=
  ⟨⟨24297570332434, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24297570332434 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 2575870 (mod 8388608): B = 24308961013522 (mod 79164837199872), clock 43, endpoint 260174927441 + 847288609443 z. -/
def route1359 : Chain :=
  ⟨⟨24308961013522, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24308961013522 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 2575967 (mod 8388608): B = 24309876420370 (mod 79164837199872), clock 43, endpoint 3212157098 + 10460353203 z. -/
def route1360 : Chain :=
  ⟨⟨24309876420370, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24309876420370 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 2576220 (mod 8388608): B = 24312264027922 (mod 79164837199872), clock 43, endpoint 28912253231 + 94143178827 z. -/
def route1361 : Chain :=
  ⟨⟨24312264027922, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24312264027922 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 2576221 (mod 8388608): B = 24312273465106 (mod 79164837199872), clock 43, endpoint 28912264454 + 94143178827 z. -/
def route1362 : Chain :=
  ⟨⟨24312273465106, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24312273465106 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 2576260 (mod 8388608): B = 24312641515282 (mod 79164837199872), clock 43, endpoint 260214319262 + 847288609443 z. -/
def route1363 : Chain :=
  ⟨⟨24312641515282, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24312641515282 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 2576491 (mod 8388608): B = 24314821504786 (mod 79164837199872), clock 43, endpoint 86745883781 + 282429536481 z. -/
def route1364 : Chain :=
  ⟨⟨24314821504786, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24314821504786 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 2576531 (mod 8388608): B = 24315198992146 (mod 79164837199872), clock 43, endpoint 260241691529 + 847288609443 z. -/
def route1365 : Chain :=
  ⟨⟨24315198992146, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24315198992146 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 2576673 (mod 8388608): B = 24316539072274 (mod 79164837199872), clock 43, endpoint 28917337133 + 94143178827 z. -/
def route1366 : Chain :=
  ⟨⟨24316539072274, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24316539072274 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 2576770 (mod 8388608): B = 24317454479122 (mod 79164837199872), clock 43, endpoint 9639475247 + 31381059609 z. -/
def route1367 : Chain :=
  ⟨⟨24317454479122, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24317454479122 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 2577071 (mod 8388608): B = 24320295071506 (mod 79164837199872), clock 43, endpoint 3213533756 + 10460353203 z. -/
def route1368 : Chain :=
  ⟨⟨24320295071506, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24320295071506 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 2577079 (mod 8388608): B = 24320370568978 (mod 79164837199872), clock 43, endpoint 9640631189 + 31381059609 z. -/
def route1369 : Chain :=
  ⟨⟨24320370568978, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24320370568978 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 2577187 (mod 8388608): B = 24321389784850 (mod 79164837199872), clock 43, endpoint 86769316865 + 282429536481 z. -/
def route1370 : Chain :=
  ⟨⟨24321389784850, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24321389784850 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 2577810 (mod 8388608): B = 24327269150482 (mod 79164837199872), clock 43, endpoint 3214455266 + 10460353203 z. -/
def route1371 : Chain :=
  ⟨⟨24327269150482, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24327269150482 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 2577918 (mod 8388608): B = 24328288366354 (mod 79164837199872), clock 43, endpoint 86793928337 + 282429536481 z. -/
def route1372 : Chain :=
  ⟨⟨24328288366354, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24328288366354 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 2578066 (mod 8388608): B = 24329685069586 (mod 79164837199872), clock 43, endpoint 28932970412 + 94143178827 z. -/
def route1373 : Chain :=
  ⟨⟨24329685069586, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24329685069586 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 2578543 (mod 8388608): B = 24334186606354 (mod 79164837199872), clock 43, endpoint 3215369297 + 10460353203 z. -/
def route1374 : Chain :=
  ⟨⟨24334186606354, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24334186606354 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 2578674 (mod 8388608): B = 24335422877458 (mod 79164837199872), clock 43, endpoint 86819381516 + 282429536481 z. -/
def route1375 : Chain :=
  ⟨⟨24335422877458, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24335422877458 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 2579527 (mod 8388608): B = 24343472795410 (mod 79164837199872), clock 43, endpoint 28949366837 + 94143178827 z. -/
def route1376 : Chain :=
  ⟨⟨24343472795410, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24343472795410 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 2579542 (mod 8388608): B = 24343614353170 (mod 79164837199872), clock 43, endpoint 781637449799 + 2541865828329 z. -/
def route1377 : Chain :=
  ⟨⟨24343614353170, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24343614353170 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 2579632 (mod 8388608): B = 24344463699730 (mod 79164837199872), clock 43, endpoint 28950545225 + 94143178827 z. -/
def route1378 : Chain :=
  ⟨⟨24344463699730, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24344463699730 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 2579734 (mod 8388608): B = 24345426292498 (mod 79164837199872), clock 43, endpoint 260565209498 + 847288609443 z. -/
def route1379 : Chain :=
  ⟨⟨24345426292498, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24345426292498 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 2579874 (mod 8388608): B = 24346747498258 (mod 79164837199872), clock 43, endpoint 260579350154 + 847288609443 z. -/
def route1380 : Chain :=
  ⟨⟨24346747498258, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24346747498258 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 2580244 (mod 8388608): B = 24350239256338 (mod 79164837199872), clock 43, endpoint 260616721880 + 847288609443 z. -/
def route1381 : Chain :=
  ⟨⟨24350239256338, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24350239256338 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 2580316 (mod 8388608): B = 24350918733586 (mod 79164837199872), clock 43, endpoint 9652740527 + 31381059609 z. -/
def route1382 : Chain :=
  ⟨⟨24350918733586, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24350918733586 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 2580322 (mod 8388608): B = 24350975356690 (mod 79164837199872), clock 43, endpoint 9652762973 + 31381059609 z. -/
def route1383 : Chain :=
  ⟨⟨24350975356690, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24350975356690 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 2580604 (mod 8388608): B = 24353636642578 (mod 79164837199872), clock 43, endpoint 260653083563 + 847288609443 z. -/
def route1384 : Chain :=
  ⟨⟨24353636642578, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24353636642578 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 2581026 (mod 8388608): B = 24357619134226 (mod 79164837199872), clock 43, endpoint 28966189727 + 94143178827 z. -/
def route1385 : Chain :=
  ⟨⟨24357619134226, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24357619134226 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 2581545 (mod 8388608): B = 24362517032722 (mod 79164837199872), clock 43, endpoint 260748128963 + 847288609443 z. -/
def route1386 : Chain :=
  ⟨⟨24362517032722, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24362517032722 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 2581616 (mod 8388608): B = 24363187072786 (mod 79164837199872), clock 43, endpoint 28972811144 + 94143178827 z. -/
def route1387 : Chain :=
  ⟨⟨24363187072786, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24363187072786 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 2581718 (mod 8388608): B = 24364149665554 (mod 79164837199872), clock 43, endpoint 260765602769 + 847288609443 z. -/
def route1388 : Chain :=
  ⟨⟨24364149665554, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24364149665554 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 2582525 (mod 8388608): B = 24371765473042 (mod 79164837199872), clock 43, endpoint 28983012617 + 94143178827 z. -/
def route1389 : Chain :=
  ⟨⟨24371765473042, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24371765473042 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 2582561 (mod 8388608): B = 24372105211666 (mod 79164837199872), clock 43, endpoint 260850749708 + 847288609443 z. -/
def route1390 : Chain :=
  ⟨⟨24372105211666, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24372105211666 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 2582592 (mod 8388608): B = 24372397764370 (mod 79164837199872), clock 43, endpoint 28983764540 + 94143178827 z. -/
def route1391 : Chain :=
  ⟨⟨24372397764370, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24372397764370 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 2582633 (mod 8388608): B = 24372784688914 (mod 79164837199872), clock 43, endpoint 28984224674 + 94143178827 z. -/
def route1392 : Chain :=
  ⟨⟨24372784688914, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24372784688914 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 2583024 (mod 8388608): B = 24376474627858 (mod 79164837199872), clock 43, endpoint 86965838291 + 282429536481 z. -/
def route1393 : Chain :=
  ⟨⟨24376474627858, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24376474627858 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 2583809 (mod 8388608): B = 24383882817298 (mod 79164837199872), clock 43, endpoint 28997422616 + 94143178827 z. -/
def route1394 : Chain :=
  ⟨⟨24383882817298, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24383882817298 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 2584776 (mod 8388608): B = 24393008574226 (mod 79164837199872), clock 43, endpoint 87024825020 + 282429536481 z. -/
def route1395 : Chain :=
  ⟨⟨24393008574226, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24393008574226 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 2584960 (mod 8388608): B = 24394745016082 (mod 79164837199872), clock 43, endpoint 29010339992 + 94143178827 z. -/
def route1396 : Chain :=
  ⟨⟨24394745016082, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24394745016082 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 2585278 (mod 8388608): B = 24397746040594 (mod 79164837199872), clock 43, endpoint 29013908825 + 94143178827 z. -/
def route1397 : Chain :=
  ⟨⟨24397746040594, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24397746040594 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 2585496 (mod 8388608): B = 24399803346706 (mod 79164837199872), clock 43, endpoint 87049066142 + 282429536481 z. -/
def route1398 : Chain :=
  ⟨⟨24399803346706, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24399803346706 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 2585552 (mod 8388608): B = 24400331829010 (mod 79164837199872), clock 43, endpoint 29016983855 + 94143178827 z. -/
def route1399 : Chain :=
  ⟨⟨24400331829010, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24400331829010 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 2585635 (mod 8388608): B = 24401115115282 (mod 79164837199872), clock 43, endpoint 87053746025 + 282429536481 z. -/
def route1400 : Chain :=
  ⟨⟨24401115115282, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24401115115282 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 2585751 (mod 8388608): B = 24402209828626 (mod 79164837199872), clock 43, endpoint 87057651539 + 282429536481 z. -/
def route1401 : Chain :=
  ⟨⟨24402209828626, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24402209828626 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 2585998 (mod 8388608): B = 24404540813074 (mod 79164837199872), clock 43, endpoint 87065967590 + 282429536481 z. -/
def route1402 : Chain :=
  ⟨⟨24404540813074, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24404540813074 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 2586026 (mod 8388608): B = 24404805054226 (mod 79164837199872), clock 43, endpoint 9674101145 + 31381059609 z. -/
def route1403 : Chain :=
  ⟨⟨24404805054226, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24404805054226 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 2586052 (mod 8388608): B = 24405050421010 (mod 79164837199872), clock 43, endpoint 783610071068 + 2541865828329 z. -/
def route1404 : Chain :=
  ⟨⟨24405050421010, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24405050421010 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 2586740 (mod 8388608): B = 24411543203602 (mod 79164837199872), clock 43, endpoint 783818544710 + 2541865828329 z. -/
def route1405 : Chain :=
  ⟨⟨24411543203602, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24411543203602 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 2587236 (mod 8388608): B = 24416224046866 (mod 79164837199872), clock 43, endpoint 783968839670 + 2541865828329 z. -/
def route1406 : Chain :=
  ⟨⟨24416224046866, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24416224046866 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 2588095 (mod 8388608): B = 24424330587922 (mod 79164837199872), clock 43, endpoint 29045523287 + 94143178827 z. -/
def route1407 : Chain :=
  ⟨⟨24424330587922, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24424330587922 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 2588118 (mod 8388608): B = 24424547643154 (mod 79164837199872), clock 43, endpoint 87137344226 + 282429536481 z. -/
def route1408 : Chain :=
  ⟨⟨24424547643154, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24424547643154 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 2588230 (mod 8388608): B = 24425604607762 (mod 79164837199872), clock 43, endpoint 29047038356 + 94143178827 z. -/
def route1409 : Chain :=
  ⟨⟨24425604607762, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24425604607762 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 2588444 (mod 8388608): B = 24427624165138 (mod 79164837199872), clock 43, endpoint 261444960200 + 847288609443 z. -/
def route1410 : Chain :=
  ⟨⟨24427624165138, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24427624165138 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 2588754 (mod 8388608): B = 24430549692178 (mod 79164837199872), clock 43, endpoint 29052919073 + 94143178827 z. -/
def route1411 : Chain :=
  ⟨⟨24430549692178, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24430549692178 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 2588947 (mod 8388608): B = 24432371068690 (mod 79164837199872), clock 43, endpoint 261495765551 + 847288609443 z. -/
def route1412 : Chain :=
  ⟨⟨24432371068690, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24432371068690 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 2589082 (mod 8388608): B = 24433645088530 (mod 79164837199872), clock 43, endpoint 87169800395 + 282429536481 z. -/
def route1413 : Chain :=
  ⟨⟨24433645088530, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24433645088530 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 2589394 (mod 8388608): B = 24436589489938 (mod 79164837199872), clock 43, endpoint 784622743922 + 2541865828329 z. -/
def route1414 : Chain :=
  ⟨⟨24436589489938, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24436589489938 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 2590559 (mod 8388608): B = 24447583809298 (mod 79164837199872), clock 43, endpoint 87219528362 + 282429536481 z. -/
def route1415 : Chain :=
  ⟨⟨24447583809298, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24447583809298 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 2590810 (mod 8388608): B = 24449952542482 (mod 79164837199872), clock 43, endpoint 87227979086 + 282429536481 z. -/
def route1416 : Chain :=
  ⟨⟨24449952542482, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24449952542482 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 2590857 (mod 8388608): B = 24450396090130 (mod 79164837199872), clock 43, endpoint 87229561493 + 282429536481 z. -/
def route1417 : Chain :=
  ⟨⟨24450396090130, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24450396090130 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 2591120 (mod 8388608): B = 24452878069522 (mod 79164837199872), clock 43, endpoint 29079472079 + 94143178827 z. -/
def route1418 : Chain :=
  ⟨⟨24452878069522, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24452878069522 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 2591140 (mod 8388608): B = 24453066813202 (mod 79164837199872), clock 43, endpoint 261717268799 + 847288609443 z. -/
def route1419 : Chain :=
  ⟨⟨24453066813202, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24453066813202 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 2591251 (mod 8388608): B = 24454114340626 (mod 79164837199872), clock 43, endpoint 87242826773 + 282429536481 z. -/
def route1420 : Chain :=
  ⟨⟨24454114340626, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24454114340626 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 2591437 (mod 8388608): B = 24455869656850 (mod 79164837199872), clock 43, endpoint 29083029689 + 94143178827 z. -/
def route1421 : Chain :=
  ⟨⟨24455869656850, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24455869656850 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 2591867 (mod 8388608): B = 24459927645970 (mod 79164837199872), clock 43, endpoint 87263566400 + 282429536481 z. -/
def route1422 : Chain :=
  ⟨⟨24459927645970, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24459927645970 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 2591914 (mod 8388608): B = 24460371193618 (mod 79164837199872), clock 43, endpoint 9696127646 + 31381059609 z. -/
def route1423 : Chain :=
  ⟨⟨24460371193618, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24460371193618 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 2592223 (mod 8388608): B = 24463287283474 (mod 79164837199872), clock 43, endpoint 9697283588 + 31381059609 z. -/
def route1424 : Chain :=
  ⟨⟨24463287283474, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24463287283474 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 2592289 (mod 8388608): B = 24463910137618 (mod 79164837199872), clock 43, endpoint 261833323169 + 847288609443 z. -/
def route1425 : Chain :=
  ⟨⟨24463910137618, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24463910137618 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 2592861 (mod 8388608): B = 24469308206866 (mod 79164837199872), clock 43, endpoint 29099010872 + 94143178827 z. -/
def route1426 : Chain :=
  ⟨⟨24469308206866, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24469308206866 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 2592892 (mod 8388608): B = 24469600759570 (mod 79164837199872), clock 43, endpoint 2357048060876 + 7625597484987 z. -/
def route1427 : Chain :=
  ⟨⟨24469600759570, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24469600759570 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 2592930 (mod 8388608): B = 24469959372562 (mod 79164837199872), clock 43, endpoint 29099785241 + 94143178827 z. -/
def route1428 : Chain :=
  ⟨⟨24469959372562, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24469959372562 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 2593175 (mod 8388608): B = 24472271482642 (mod 79164837199872), clock 43, endpoint 29102534813 + 94143178827 z. -/
def route1429 : Chain :=
  ⟨⟨24472271482642, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24472271482642 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 2593183 (mod 8388608): B = 24472346980114 (mod 79164837199872), clock 43, endpoint 9700874867 + 31381059609 z. -/
def route1430 : Chain :=
  ⟨⟨24472346980114, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24472346980114 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 2593278 (mod 8388608): B = 24473243512594 (mod 79164837199872), clock 43, endpoint 29103690755 + 94143178827 z. -/
def route1431 : Chain :=
  ⟨⟨24473243512594, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24473243512594 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 2593313 (mod 8388608): B = 24473573814034 (mod 79164837199872), clock 43, endpoint 29104083551 + 94143178827 z. -/
def route1432 : Chain :=
  ⟨⟨24473573814034, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24473573814034 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 2593571 (mod 8388608): B = 24476008607506 (mod 79164837199872), clock 43, endpoint 785888433479 + 2541865828329 z. -/
def route1433 : Chain :=
  ⟨⟨24476008607506, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24476008607506 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 2593734 (mod 8388608): B = 24477546868498 (mod 79164837199872), clock 43, endpoint 87326424974 + 282429536481 z. -/
def route1434 : Chain :=
  ⟨⟨24477546868498, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24477546868498 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 2593789 (mod 8388608): B = 24478065913618 (mod 79164837199872), clock 43, endpoint 9703141859 + 31381059609 z. -/
def route1435 : Chain :=
  ⟨⟨24478065913618, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24478065913618 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 2593827 (mod 8388608): B = 24478424526610 (mod 79164837199872), clock 43, endpoint 87329556119 + 282429536481 z. -/
def route1436 : Chain :=
  ⟨⟨24478424526610, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24478424526610 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 2593902 (mod 8388608): B = 24479132315410 (mod 79164837199872), clock 43, endpoint 261996243707 + 847288609443 z. -/
def route1437 : Chain :=
  ⟨⟨24479132315410, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24479132315410 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 2594337 (mod 8388608): B = 24483237490450 (mod 79164837199872), clock 43, endpoint 786120542219 + 2541865828329 z. -/
def route1438 : Chain :=
  ⟨⟨24483237490450, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24483237490450 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 2594602 (mod 8388608): B = 24485738344210 (mod 79164837199872), clock 43, endpoint 29118549665 + 94143178827 z. -/
def route1439 : Chain :=
  ⟨⟨24485738344210, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24485738344210 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 2594884 (mod 8388608): B = 24488399630098 (mod 79164837199872), clock 43, endpoint 262095430295 + 847288609443 z. -/
def route1440 : Chain :=
  ⟨⟨24488399630098, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24488399630098 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 2595343 (mod 8388608): B = 24492731297554 (mod 79164837199872), clock 43, endpoint 29126865716 + 94143178827 z. -/
def route1441 : Chain :=
  ⟨⟨24492731297554, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24492731297554 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 2595811 (mod 8388608): B = 24497147899666 (mod 79164837199872), clock 43, endpoint 87396353876 + 282429536481 z. -/
def route1442 : Chain :=
  ⟨⟨24497147899666, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24497147899666 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 2595858 (mod 8388608): B = 24497591447314 (mod 79164837199872), clock 43, endpoint 29132645429 + 94143178827 z. -/
def route1443 : Chain :=
  ⟨⟨24497591447314, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24497591447314 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 2596078 (mod 8388608): B = 24499667627794 (mod 79164837199872), clock 43, endpoint 786648089630 + 2541865828329 z. -/
def route1444 : Chain :=
  ⟨⟨24499667627794, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24499667627794 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 2596335 (mod 8388608): B = 24502092984082 (mod 79164837199872), clock 43, endpoint 9712666226 + 31381059609 z. -/
def route1445 : Chain :=
  ⟨⟨24502092984082, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24502092984082 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 2596368 (mod 8388608): B = 24502404411154 (mod 79164837199872), clock 43, endpoint 87415107077 + 282429536481 z. -/
def route1446 : Chain :=
  ⟨⟨24502404411154, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24502404411154 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 2596528 (mod 8388608): B = 24503914360594 (mod 79164837199872), clock 43, endpoint 262261481978 + 847288609443 z. -/
def route1447 : Chain :=
  ⟨⟨24503914360594, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24503914360594 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 2596539 (mod 8388608): B = 24504018169618 (mod 79164837199872), clock 43, endpoint 9713429372 + 31381059609 z. -/
def route1448 : Chain :=
  ⟨⟨24504018169618, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24504018169618 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 2596740 (mod 8388608): B = 24505915043602 (mod 79164837199872), clock 43, endpoint 87427631657 + 282429536481 z. -/
def route1449 : Chain :=
  ⟨⟨24505915043602, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24505915043602 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 2596768 (mod 8388608): B = 24506179284754 (mod 79164837199872), clock 43, endpoint 262285723100 + 847288609443 z. -/
def route1450 : Chain :=
  ⟨⟨24506179284754, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24506179284754 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 2596829 (mod 8388608): B = 24506754952978 (mod 79164837199872), clock 43, endpoint 29143542710 + 94143178827 z. -/
def route1451 : Chain :=
  ⟨⟨24506754952978, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24506754952978 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 2596959 (mod 8388608): B = 24507981786898 (mod 79164837199872), clock 43, endpoint 9715000556 + 31381059609 z. -/
def route1452 : Chain :=
  ⟨⟨24507981786898, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24507981786898 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 2596993 (mod 8388608): B = 24508302651154 (mod 79164837199872), clock 43, endpoint 3238375916 + 10460353203 z. -/
def route1453 : Chain :=
  ⟨⟨24508302651154, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24508302651154 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 2597166 (mod 8388608): B = 24509935283986 (mod 79164837199872), clock 43, endpoint 9715774925 + 31381059609 z. -/
def route1454 : Chain :=
  ⟨⟨24509935283986, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24509935283986 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 2597878 (mod 8388608): B = 24516654558994 (mod 79164837199872), clock 43, endpoint 262397838287 + 847288609443 z. -/
def route1455 : Chain :=
  ⟨⟨24516654558994, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24516654558994 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 2598121 (mod 8388608): B = 24518947794706 (mod 79164837199872), clock 43, endpoint 29158042493 + 94143178827 z. -/
def route1456 : Chain :=
  ⟨⟨24518947794706, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24518947794706 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 2598202 (mod 8388608): B = 24519712206610 (mod 79164837199872), clock 43, endpoint 87476854601 + 282429536481 z. -/
def route1457 : Chain :=
  ⟨⟨24519712206610, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24519712206610 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 2598291 (mod 8388608): B = 24520552115986 (mod 79164837199872), clock 43, endpoint 29159950358 + 94143178827 z. -/
def route1458 : Chain :=
  ⟨⟨24520552115986, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24520552115986 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 2598358 (mod 8388608): B = 24521184407314 (mod 79164837199872), clock 43, endpoint 262446320531 + 847288609443 z. -/
def route1459 : Chain :=
  ⟨⟨24521184407314, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24521184407314 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 2598433 (mod 8388608): B = 24521892196114 (mod 79164837199872), clock 43, endpoint 787361687642 + 2541865828329 z. -/
def route1460 : Chain :=
  ⟨⟨24521892196114, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24521892196114 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 2598467 (mod 8388608): B = 24522213060370 (mod 79164837199872), clock 43, endpoint 262457330039 + 847288609443 z. -/
def route1461 : Chain :=
  ⟨⟨24522213060370, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24522213060370 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 2598592 (mod 8388608): B = 24523392708370 (mod 79164837199872), clock 43, endpoint 9721109468 + 31381059609 z. -/
def route1462 : Chain :=
  ⟨⟨24523392708370, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24523392708370 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 2598951 (mod 8388608): B = 24526780657426 (mod 79164837199872), clock 43, endpoint 9722452457 + 31381059609 z. -/
def route1463 : Chain :=
  ⟨⟨24526780657426, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24526780657426 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 2598969 (mod 8388608): B = 24526950526738 (mod 79164837199872), clock 43, endpoint 87502678130 + 282429536481 z. -/
def route1464 : Chain :=
  ⟨⟨24526950526738, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24526950526738 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 2599289 (mod 8388608): B = 24529970425618 (mod 79164837199872), clock 43, endpoint 9723716885 + 31381059609 z. -/
def route1465 : Chain :=
  ⟨⟨24529970425618, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24529970425618 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 2599351 (mod 8388608): B = 24530555531026 (mod 79164837199872), clock 43, endpoint 87515539391 + 282429536481 z. -/
def route1466 : Chain :=
  ⟨⟨24530555531026, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24530555531026 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 2599595 (mod 8388608): B = 24532858203922 (mod 79164837199872), clock 43, endpoint 87523754438 + 282429536481 z. -/
def route1467 : Chain :=
  ⟨⟨24532858203922, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24532858203922 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 2599745 (mod 8388608): B = 24534273781522 (mod 79164837199872), clock 43, endpoint 87528804671 + 282429536481 z. -/
def route1468 : Chain :=
  ⟨⟨24534273781522, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24534273781522 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 2599776 (mod 8388608): B = 24534566334226 (mod 79164837199872), clock 43, endpoint 9725538710 + 31381059609 z. -/
def route1469 : Chain :=
  ⟨⟨24534566334226, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24534566334226 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 2599894 (mod 8388608): B = 24535679921938 (mod 79164837199872), clock 43, endpoint 29177940413 + 94143178827 z. -/
def route1470 : Chain :=
  ⟨⟨24535679921938, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24535679921938 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 2600410 (mod 8388608): B = 24540549508882 (mod 79164837199872), clock 43, endpoint 87551194040 + 282429536481 z. -/
def route1471 : Chain :=
  ⟨⟨24540549508882, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24540549508882 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 2600418 (mod 8388608): B = 24540625006354 (mod 79164837199872), clock 43, endpoint 87551463386 + 282429536481 z. -/
def route1472 : Chain :=
  ⟨⟨24540625006354, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24540625006354 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 2600473 (mod 8388608): B = 24541144051474 (mod 79164837199872), clock 43, endpoint 9728146127 + 31381059609 z. -/
def route1473 : Chain :=
  ⟨⟨24541144051474, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24541144051474 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 2600609 (mod 8388608): B = 24542427508498 (mod 79164837199872), clock 43, endpoint 262673682050 + 847288609443 z. -/
def route1474 : Chain :=
  ⟨⟨24542427508498, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24542427508498 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 2600658 (mod 8388608): B = 24542889930514 (mod 79164837199872), clock 43, endpoint 29186514587 + 94143178827 z. -/
def route1475 : Chain :=
  ⟨⟨24542889930514, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24542889930514 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 2600690 (mod 8388608): B = 24543191920402 (mod 79164837199872), clock 43, endpoint 2364136770854 + 7625597484987 z. -/
def route1476 : Chain :=
  ⟨⟨24543191920402, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24543191920402 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 2601065 (mod 8388608): B = 24546730864402 (mod 79164837199872), clock 43, endpoint 9730360748 + 31381059609 z. -/
def route1477 : Chain :=
  ⟨⟨24546730864402, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24546730864402 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 2601335 (mod 8388608): B = 24549278904082 (mod 79164837199872), clock 43, endpoint 87582337148 + 282429536481 z. -/
def route1478 : Chain :=
  ⟨⟨24549278904082, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24549278904082 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 2601377 (mod 8388608): B = 24549675265810 (mod 79164837199872), clock 43, endpoint 9731527913 + 31381059609 z. -/
def route1479 : Chain :=
  ⟨⟨24549675265810, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24549675265810 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 2601703 (mod 8388608): B = 24552751787794 (mod 79164837199872), clock 43, endpoint 29198242352 + 94143178827 z. -/
def route1480 : Chain :=
  ⟨⟨24552751787794, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24552751787794 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 2601920 (mod 8388608): B = 24554799656722 (mod 79164837199872), clock 43, endpoint 262806099176 + 847288609443 z. -/
def route1481 : Chain :=
  ⟨⟨24554799656722, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24554799656722 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 2601927 (mod 8388608): B = 24554865717010 (mod 79164837199872), clock 43, endpoint 87602268737 + 282429536481 z. -/
def route1482 : Chain :=
  ⟨⟨24554865717010, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24554865717010 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 2602692 (mod 8388608): B = 24562085162770 (mod 79164837199872), clock 43, endpoint 87628024928 + 282429536481 z. -/
def route1483 : Chain :=
  ⟨⟨24562085162770, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24562085162770 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 2603042 (mod 8388608): B = 24565388177170 (mod 79164837199872), clock 43, endpoint 87639808808 + 282429536481 z. -/
def route1484 : Chain :=
  ⟨⟨24565388177170, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24565388177170 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 2603058 (mod 8388608): B = 24565539172114 (mod 79164837199872), clock 43, endpoint 262921042496 + 847288609443 z. -/
def route1485 : Chain :=
  ⟨⟨24565539172114, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24565539172114 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 2603182 (mod 8388608): B = 24566709382930 (mod 79164837199872), clock 43, endpoint 87644522360 + 282429536481 z. -/
def route1486 : Chain :=
  ⟨⟨24566709382930, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24566709382930 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 2603362 (mod 8388608): B = 24568408076050 (mod 79164837199872), clock 43, endpoint 3246317876 + 10460353203 z. -/
def route1487 : Chain :=
  ⟨⟨24568408076050, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24568408076050 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 2603467 (mod 8388608): B = 24569398980370 (mod 79164837199872), clock 43, endpoint 3246448808 + 10460353203 z. -/
def route1488 : Chain :=
  ⟨⟨24569398980370, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24569398980370 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 2603512 (mod 8388608): B = 24569823653650 (mod 79164837199872), clock 43, endpoint 29218544291 + 94143178827 z. -/
def route1489 : Chain :=
  ⟨⟨24569823653650, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24569823653650 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 2603710 (mod 8388608): B = 24571692216082 (mod 79164837199872), clock 43, endpoint 9740255465 + 31381059609 z. -/
def route1490 : Chain :=
  ⟨⟨24571692216082, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24571692216082 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 2604089 (mod 8388608): B = 24575268908818 (mod 79164837199872), clock 43, endpoint 87675059441 + 282429536481 z. -/
def route1491 : Chain :=
  ⟨⟨24575268908818, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24575268908818 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 2604608 (mod 8388608): B = 24580166807314 (mod 79164837199872), clock 43, endpoint 87692533247 + 282429536481 z. -/
def route1492 : Chain :=
  ⟨⟨24580166807314, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24580166807314 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 2604612 (mod 8388608): B = 24580204556050 (mod 79164837199872), clock 43, endpoint 263078003756 + 847288609443 z. -/
def route1493 : Chain :=
  ⟨⟨24580204556050, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24580204556050 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 2604688 (mod 8388608): B = 24580921782034 (mod 79164837199872), clock 43, endpoint 87695226704 + 282429536481 z. -/
def route1494 : Chain :=
  ⟨⟨24580921782034, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24580921782034 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 2604713 (mod 8388608): B = 24581157711634 (mod 79164837199872), clock 43, endpoint 87696068411 + 282429536481 z. -/
def route1495 : Chain :=
  ⟨⟨24581157711634, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24581157711634 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 2604759 (mod 8388608): B = 24581591822098 (mod 79164837199872), clock 43, endpoint 263092851443 + 847288609443 z. -/
def route1496 : Chain :=
  ⟨⟨24581591822098, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24581591822098 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 2605801 (mod 8388608): B = 24591425367826 (mod 79164837199872), clock 43, endpoint 9748077716 + 31381059609 z. -/
def route1497 : Chain :=
  ⟨⟨24591425367826, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24591425367826 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 2606113 (mod 8388608): B = 24594369769234 (mod 79164837199872), clock 43, endpoint 263229611771 + 847288609443 z. -/
def route1498 : Chain :=
  ⟨⟨24594369769234, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24594369769234 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 2606158 (mod 8388608): B = 24594794442514 (mod 79164837199872), clock 43, endpoint 29248239665 + 94143178827 z. -/
def route1499 : Chain :=
  ⟨⟨24594794442514, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24594794442514 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 2606678 (mod 8388608): B = 24599701778194 (mod 79164837199872), clock 43, endpoint 263286679412 + 847288609443 z. -/
def route1500 : Chain :=
  ⟨⟨24599701778194, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24599701778194 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 2606953 (mod 8388608): B = 24602297003794 (mod 79164837199872), clock 43, endpoint 9752387249 + 31381059609 z. -/
def route1501 : Chain :=
  ⟨⟨24602297003794, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24602297003794 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 2607063 (mod 8388608): B = 24603335094034 (mod 79164837199872), clock 43, endpoint 29258396246 + 94143178827 z. -/
def route1502 : Chain :=
  ⟨⟨24603335094034, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24603335094034 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 2607345 (mod 8388608): B = 24605996379922 (mod 79164837199872), clock 43, endpoint 29261561060 + 94143178827 z. -/
def route1503 : Chain :=
  ⟨⟨24605996379922, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24605996379922 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 2608177 (mod 8388608): B = 24613848117010 (mod 79164837199872), clock 43, endpoint 29270898380 + 94143178827 z. -/
def route1504 : Chain :=
  ⟨⟨24613848117010, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24613848117010 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 2608841 (mod 8388608): B = 24620114407186 (mod 79164837199872), clock 43, endpoint 29278350281 + 94143178827 z. -/
def route1505 : Chain :=
  ⟨⟨24620114407186, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24620114407186 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 2609245 (mod 8388608): B = 24623927029522 (mod 79164837199872), clock 43, endpoint 9760961423 + 31381059609 z. -/
def route1506 : Chain :=
  ⟨⟨24623927029522, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24623927029522 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 2609848 (mod 8388608): B = 24629617651474 (mod 79164837199872), clock 43, endpoint 29289651581 + 94143178827 z. -/
def route1507 : Chain :=
  ⟨⟨24629617651474, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24629617651474 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 2609883 (mod 8388608): B = 24629947952914 (mod 79164837199872), clock 43, endpoint 29290044377 + 94143178827 z. -/
def route1508 : Chain :=
  ⟨⟨24629947952914, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24629947952914 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 2609918 (mod 8388608): B = 24630278254354 (mod 79164837199872), clock 43, endpoint 29290437173 + 94143178827 z. -/
def route1509 : Chain :=
  ⟨⟨24630278254354, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24630278254354 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 2610036 (mod 8388608): B = 24631391842066 (mod 79164837199872), clock 43, endpoint 263625853103 + 847288609443 z. -/
def route1510 : Chain :=
  ⟨⟨24631391842066, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24631391842066 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 2610560 (mod 8388608): B = 24636336926482 (mod 79164837199872), clock 43, endpoint 87892926518 + 282429536481 z. -/
def route1511 : Chain :=
  ⟨⟨24636336926482, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24636336926482 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 2610601 (mod 8388608): B = 24636723851026 (mod 79164837199872), clock 43, endpoint 87894306920 + 282429536481 z. -/
def route1512 : Chain :=
  ⟨⟨24636723851026, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24636723851026 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 2610776 (mod 8388608): B = 24638375358226 (mod 79164837199872), clock 43, endpoint 9766688762 + 31381059609 z. -/
def route1513 : Chain :=
  ⟨⟨24638375358226, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24638375358226 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 2610781 (mod 8388608): B = 24638422544146 (mod 79164837199872), clock 43, endpoint 87900367196 + 282429536481 z. -/
def route1514 : Chain :=
  ⟨⟨24638422544146, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24638422544146 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 2610977 (mod 8388608): B = 24640272232210 (mod 79164837199872), clock 43, endpoint 791162695505 + 2541865828329 z. -/
def route1515 : Chain :=
  ⟨⟨24640272232210, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24640272232210 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 2611275 (mod 8388608): B = 24643084513042 (mod 79164837199872), clock 43, endpoint 29305666433 + 94143178827 z. -/
def route1516 : Chain :=
  ⟨⟨24643084513042, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24643084513042 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 2611335 (mod 8388608): B = 24643650744082 (mod 79164837199872), clock 43, endpoint 3256259978 + 10460353203 z. -/
def route1517 : Chain :=
  ⟨⟨24643650744082, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24643650744082 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 2611644 (mod 8388608): B = 24646566833938 (mod 79164837199872), clock 43, endpoint 263788268618 + 847288609443 z. -/
def route1518 : Chain :=
  ⟨⟨24646566833938, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24646566833938 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 2611938 (mod 8388608): B = 24649341366034 (mod 79164837199872), clock 43, endpoint 29313107111 + 94143178827 z. -/
def route1519 : Chain :=
  ⟨⟨24649341366034, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24649341366034 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 2612196 (mod 8388608): B = 24651776159506 (mod 79164837199872), clock 43, endpoint 87948007733 + 282429536481 z. -/
def route1520 : Chain :=
  ⟨⟨24651776159506, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24651776159506 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 2612371 (mod 8388608): B = 24653427666706 (mod 79164837199872), clock 43, endpoint 263861699015 + 847288609443 z. -/
def route1521 : Chain :=
  ⟨⟨24653427666706, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24653427666706 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 2612422 (mod 8388608): B = 24653908963090 (mod 79164837199872), clock 43, endpoint 263866850255 + 847288609443 z. -/
def route1522 : Chain :=
  ⟨⟨24653908963090, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24653908963090 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 2612587 (mod 8388608): B = 24655466098450 (mod 79164837199872), clock 43, endpoint 9773463557 + 31381059609 z. -/
def route1523 : Chain :=
  ⟨⟨24655466098450, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24655466098450 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 2613149 (mod 8388608): B = 24660769795858 (mod 79164837199872), clock 43, endpoint 3258521984 + 10460353203 z. -/
def route1524 : Chain :=
  ⟨⟨24660769795858, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24660769795858 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 2613310 (mod 8388608): B = 24662289182482 (mod 79164837199872), clock 43, endpoint 87985514135 + 282429536481 z. -/
def route1525 : Chain :=
  ⟨⟨24662289182482, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24662289182482 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 2613362 (mod 8388608): B = 24662779916050 (mod 79164837199872), clock 43, endpoint 263961794648 + 847288609443 z. -/
def route1526 : Chain :=
  ⟨⟨24662779916050, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24662779916050 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 2614409 (mod 8388608): B = 24672660647698 (mod 79164837199872), clock 43, endpoint 29340838505 + 94143178827 z. -/
def route1527 : Chain :=
  ⟨⟨24672660647698, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24672660647698 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 2614443 (mod 8388608): B = 24672981511954 (mod 79164837199872), clock 43, endpoint 29341220078 + 94143178827 z. -/
def route1528 : Chain :=
  ⟨⟨24672981511954, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24672981511954 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 2614621 (mod 8388608): B = 24674661330706 (mod 79164837199872), clock 43, endpoint 29343217727 + 94143178827 z. -/
def route1529 : Chain :=
  ⟨⟨24674661330706, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24674661330706 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 2614887 (mod 8388608): B = 24677171621650 (mod 79164837199872), clock 43, endpoint 3260689220 + 10460353203 z. -/
def route1530 : Chain :=
  ⟨⟨24677171621650, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24677171621650 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 2614928 (mod 8388608): B = 24677558546194 (mod 79164837199872), clock 43, endpoint 264119967965 + 847288609443 z. -/
def route1531 : Chain :=
  ⟨⟨24677558546194, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24677558546194 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 2615210 (mod 8388608): B = 24680219832082 (mod 79164837199872), clock 43, endpoint 29349827921 + 94143178827 z. -/
def route1532 : Chain :=
  ⟨⟨24680219832082, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24680219832082 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 2615546 (mod 8388608): B = 24683390725906 (mod 79164837199872), clock 43, endpoint 3261510974 + 10460353203 z. -/
def route1533 : Chain :=
  ⟨⟨24683390725906, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24683390725906 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 2616304 (mod 8388608): B = 24690544111378 (mod 79164837199872), clock 43, endpoint 88086316799 + 282429536481 z. -/
def route1534 : Chain :=
  ⟨⟨24690544111378, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24690544111378 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 2617028 (mod 8388608): B = 24697376632594 (mod 79164837199872), clock 43, endpoint 264332077778 + 847288609443 z. -/
def route1535 : Chain :=
  ⟨⟨24697376632594, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24697376632594 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 2617183 (mod 8388608): B = 24698839396114 (mod 79164837199872), clock 43, endpoint 9790656797 + 31381059609 z. -/
def route1536 : Chain :=
  ⟨⟨24698839396114, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24698839396114 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 2617200 (mod 8388608): B = 24698999828242 (mod 79164837199872), clock 43, endpoint 793048351745 + 2541865828329 z. -/
def route1537 : Chain :=
  ⟨⟨24698999828242, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24698999828242 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 2617255 (mod 8388608): B = 24699518873362 (mod 79164837199872), clock 43, endpoint 3263642048 + 10460353203 z. -/
def route1538 : Chain :=
  ⟨⟨24699518873362, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24699518873362 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 2617322 (mod 8388608): B = 24700151164690 (mod 79164837199872), clock 43, endpoint 3263725595 + 10460353203 z. -/
def route1539 : Chain :=
  ⟨⟨24700151164690, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24700151164690 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 2617505 (mod 8388608): B = 24701878169362 (mod 79164837199872), clock 43, endpoint 264380257010 + 847288609443 z. -/
def route1540 : Chain :=
  ⟨⟨24701878169362, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24701878169362 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 2617673 (mod 8388608): B = 24703463616274 (mod 79164837199872), clock 43, endpoint 88132408598 + 282429536481 z. -/
def route1541 : Chain :=
  ⟨⟨24703463616274, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24703463616274 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 2618087 (mod 8388608): B = 24707370610450 (mod 79164837199872), clock 43, endpoint 9794038583 + 31381059609 z. -/
def route1542 : Chain :=
  ⟨⟨24707370610450, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24707370610450 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 2618381 (mod 8388608): B = 24710145142546 (mod 79164837199872), clock 43, endpoint 3265046138 + 10460353203 z. -/
def route1543 : Chain :=
  ⟨⟨24710145142546, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24710145142546 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 2618436 (mod 8388608): B = 24710664187666 (mod 79164837199872), clock 43, endpoint 264474292358 + 847288609443 z. -/
def route1544 : Chain :=
  ⟨⟨24710664187666, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24710664187666 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 2618749 (mod 8388608): B = 24713618026258 (mod 79164837199872), clock 43, endpoint 9796515068 + 31381059609 z. -/
def route1545 : Chain :=
  ⟨⟨24713618026258, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24713618026258 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 2618752 (mod 8388608): B = 24713646337810 (mod 79164837199872), clock 43, endpoint 88168736612 + 282429536481 z. -/
def route1546 : Chain :=
  ⟨⟨24713646337810, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24713646337810 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 2618760 (mod 8388608): B = 24713721835282 (mod 79164837199872), clock 43, endpoint 29389668653 + 94143178827 z. -/
def route1547 : Chain :=
  ⟨⟨24713721835282, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24713721835282 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 2618794 (mod 8388608): B = 24714042699538 (mod 79164837199872), clock 43, endpoint 264510452036 + 847288609443 z. -/
def route1548 : Chain :=
  ⟨⟨24714042699538, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24714042699538 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 2618910 (mod 8388608): B = 24715137412882 (mod 79164837199872), clock 43, endpoint 793566505718 + 2541865828329 z. -/
def route1549 : Chain :=
  ⟨⟨24715137412882, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24715137412882 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 2618927 (mod 8388608): B = 24715297845010 (mod 79164837199872), clock 43, endpoint 9797180951 + 31381059609 z. -/
def route1550 : Chain :=
  ⟨⟨24715297845010, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24715297845010 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 2619646 (mod 8388608): B = 24722083180306 (mod 79164837199872), clock 43, endpoint 88198836005 + 282429536481 z. -/
def route1551 : Chain :=
  ⟨⟨24722083180306, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24722083180306 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 2619681 (mod 8388608): B = 24722413481746 (mod 79164837199872), clock 43, endpoint 88200014393 + 282429536481 z. -/
def route1552 : Chain :=
  ⟨⟨24722413481746, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24722413481746 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 2620226 (mod 8388608): B = 24727556747026 (mod 79164837199872), clock 43, endpoint 29406121193 + 94143178827 z. -/
def route1553 : Chain :=
  ⟨⟨24727556747026, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24727556747026 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 2620388 (mod 8388608): B = 24729085570834 (mod 79164837199872), clock 43, endpoint 88223817827 + 282429536481 z. -/
def route1554 : Chain :=
  ⟨⟨24729085570834, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24729085570834 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 2620726 (mod 8388608): B = 24732275339026 (mod 79164837199872), clock 43, endpoint 88235197688 + 282429536481 z. -/
def route1555 : Chain :=
  ⟨⟨24732275339026, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24732275339026 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 2620818 (mod 8388608): B = 24733143559954 (mod 79164837199872), clock 43, endpoint 29412765056 + 94143178827 z. -/
def route1556 : Chain :=
  ⟨⟨24733143559954, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24733143559954 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 2620971 (mod 8388608): B = 24734587449106 (mod 79164837199872), clock 43, endpoint 88243446404 + 282429536481 z. -/
def route1557 : Chain :=
  ⟨⟨24734587449106, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24734587449106 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 2621133 (mod 8388608): B = 24736116272914 (mod 79164837199872), clock 43, endpoint 29416300220 + 94143178827 z. -/
def route1558 : Chain :=
  ⟨⟨24736116272914, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24736116272914 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 2621930 (mod 8388608): B = 24743637708562 (mod 79164837199872), clock 43, endpoint 29425244744 + 94143178827 z. -/
def route1559 : Chain :=
  ⟨⟨24743637708562, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24743637708562 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 2621986 (mod 8388608): B = 24744166190866 (mod 79164837199872), clock 43, endpoint 9808624406 + 31381059609 z. -/
def route1560 : Chain :=
  ⟨⟨24744166190866, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24744166190866 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 2622473 (mod 8388608): B = 24748762099474 (mod 79164837199872), clock 43, endpoint 9810446231 + 31381059609 z. -/
def route1561 : Chain :=
  ⟨⟨24748762099474, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24748762099474 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 2622535 (mod 8388608): B = 24749347204882 (mod 79164837199872), clock 43, endpoint 88296103505 + 282429536481 z. -/
def route1562 : Chain :=
  ⟨⟨24749347204882, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24749347204882 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 2622918 (mod 8388608): B = 24752961646354 (mod 79164837199872), clock 43, endpoint 88308998435 + 282429536481 z. -/
def route1563 : Chain :=
  ⟨⟨24752961646354, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24752961646354 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 2623360 (mod 8388608): B = 24757132881682 (mod 79164837199872), clock 43, endpoint 264971639369 + 847288609443 z. -/
def route1564 : Chain :=
  ⟨⟨24757132881682, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24757132881682 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 2623485 (mod 8388608): B = 24758312529682 (mod 79164837199872), clock 43, endpoint 9814232036 + 31381059609 z. -/
def route1565 : Chain :=
  ⟨⟨24758312529682, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24758312529682 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 2623508 (mod 8388608): B = 24758529584914 (mod 79164837199872), clock 43, endpoint 264986588060 + 847288609443 z. -/
def route1566 : Chain :=
  ⟨⟨24758529584914, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24758529584914 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 2624208 (mod 8388608): B = 24765135613714 (mod 79164837199872), clock 43, endpoint 88352430446 + 282429536481 z. -/
def route1567 : Chain :=
  ⟨⟨24765135613714, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24765135613714 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 2624647 (mod 8388608): B = 24769278537490 (mod 79164837199872), clock 43, endpoint 29455736933 + 94143178827 z. -/
def route1568 : Chain :=
  ⟨⟨24769278537490, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24769278537490 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 2625793 (mod 8388608): B = 24780093550354 (mod 79164837199872), clock 43, endpoint 29468598194 + 94143178827 z. -/
def route1569 : Chain :=
  ⟨⟨24780093550354, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24780093550354 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 2625927 (mod 8388608): B = 24781358133010 (mod 79164837199872), clock 43, endpoint 88410306122 + 282429536481 z. -/
def route1570 : Chain :=
  ⟨⟨24781358133010, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24781358133010 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 2627072 (mod 8388608): B = 24792163708690 (mod 79164837199872), clock 43, endpoint 88448856239 + 282429536481 z. -/
def route1571 : Chain :=
  ⟨⟨24792163708690, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24792163708690 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 2627356 (mod 8388608): B = 24794843868946 (mod 79164837199872), clock 43, endpoint 265375254044 + 847288609443 z. -/
def route1572 : Chain :=
  ⟨⟨24794843868946, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24794843868946 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 2627801 (mod 8388608): B = 24799043415826 (mod 79164837199872), clock 43, endpoint 9830377820 + 31381059609 z. -/
def route1573 : Chain :=
  ⟨⟨24799043415826, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24799043415826 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 2628128 (mod 8388608): B = 24802129374994 (mod 79164837199872), clock 43, endpoint 88484409884 + 282429536481 z. -/
def route1574 : Chain :=
  ⟨⟨24802129374994, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24802129374994 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 2628301 (mod 8388608): B = 24803762007826 (mod 79164837199872), clock 43, endpoint 29496744830 + 94143178827 z. -/
def route1575 : Chain :=
  ⟨⟨24803762007826, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24803762007826 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 2628384 (mod 8388608): B = 24804545294098 (mod 79164837199872), clock 43, endpoint 88493028950 + 282429536481 z. -/
def route1576 : Chain :=
  ⟨⟨24804545294098, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24804545294098 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 2628463 (mod 8388608): B = 24805290831634 (mod 79164837199872), clock 43, endpoint 9832854305 + 31381059609 z. -/
def route1577 : Chain :=
  ⟨⟨24805290831634, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24805290831634 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 2628681 (mod 8388608): B = 24807348137746 (mod 79164837199872), clock 43, endpoint 29501009471 + 94143178827 z. -/
def route1578 : Chain :=
  ⟨⟨24807348137746, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24807348137746 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 2628839 (mod 8388608): B = 24808839212818 (mod 79164837199872), clock 43, endpoint 88508347994 + 282429536481 z. -/
def route1579 : Chain :=
  ⟨⟨24808839212818, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24808839212818 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 2628847 (mod 8388608): B = 24808914710290 (mod 79164837199872), clock 43, endpoint 3278096939 + 10460353203 z. -/
def route1580 : Chain :=
  ⟨⟨24808914710290, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24808914710290 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 2629170 (mod 8388608): B = 24811962920722 (mod 79164837199872), clock 43, endpoint 29506497392 + 94143178827 z. -/
def route1581 : Chain :=
  ⟨⟨24811962920722, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24811962920722 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 2629377 (mod 8388608): B = 24813916417810 (mod 79164837199872), clock 43, endpoint 29508820499 + 94143178827 z. -/
def route1582 : Chain :=
  ⟨⟨24813916417810, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24813916417810 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 2629404 (mod 8388608): B = 24814171221778 (mod 79164837199872), clock 43, endpoint 88527370538 + 282429536481 z. -/
def route1583 : Chain :=
  ⟨⟨24814171221778, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24814171221778 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 2629545 (mod 8388608): B = 24815501864722 (mod 79164837199872), clock 43, endpoint 9836901974 + 31381059609 z. -/
def route1584 : Chain :=
  ⟨⟨24815501864722, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24815501864722 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 2629577 (mod 8388608): B = 24815803854610 (mod 79164837199872), clock 43, endpoint 9837021683 + 31381059609 z. -/
def route1585 : Chain :=
  ⟨⟨24815803854610, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24815803854610 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 2629602 (mod 8388608): B = 24816039784210 (mod 79164837199872), clock 43, endpoint 88534036847 + 282429536481 z. -/
def route1586 : Chain :=
  ⟨⟨24816039784210, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24816039784210 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 2629611 (mod 8388608): B = 24816124718866 (mod 79164837199872), clock 43, endpoint 3279049625 + 10460353203 z. -/
def route1587 : Chain :=
  ⟨⟨24816124718866, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24816124718866 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 2630352 (mod 8388608): B = 24823117672210 (mod 79164837199872), clock 43, endpoint 29519762672 + 94143178827 z. -/
def route1588 : Chain :=
  ⟨⟨24823117672210, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24823117672210 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 2630729 (mod 8388608): B = 24826675490578 (mod 79164837199872), clock 43, endpoint 9841331216 + 31381059609 z. -/
def route1589 : Chain :=
  ⟨⟨24826675490578, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24826675490578 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 2630874 (mod 8388608): B = 24828043882258 (mod 79164837199872), clock 43, endpoint 29525620943 + 94143178827 z. -/
def route1590 : Chain :=
  ⟨⟨24828043882258, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24828043882258 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 2631075 (mod 8388608): B = 24829940756242 (mod 79164837199872), clock 43, endpoint 88583630141 + 282429536481 z. -/
def route1591 : Chain :=
  ⟨⟨24829940756242, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24829940756242 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 2631150 (mod 8388608): B = 24830648545042 (mod 79164837199872), clock 43, endpoint 2391826191959 + 7625597484987 z. -/
def route1592 : Chain :=
  ⟨⟨24830648545042, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24830648545042 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 2631433 (mod 8388608): B = 24833319268114 (mod 79164837199872), clock 43, endpoint 29531894456 + 94143178827 z. -/
def route1593 : Chain :=
  ⟨⟨24833319268114, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24833319268114 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 2631527 (mod 8388608): B = 24834206363410 (mod 79164837199872), clock 43, endpoint 1093812941 + 3486784401 z. -/
def route1594 : Chain :=
  ⟨⟨24834206363410, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24834206363410 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 2631538 (mod 8388608): B = 24834310172434 (mod 79164837199872), clock 43, endpoint 29533072844 + 94143178827 z. -/
def route1595 : Chain :=
  ⟨⟨24834310172434, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24834310172434 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 2631568 (mod 8388608): B = 24834593287954 (mod 79164837199872), clock 43, endpoint 265800685727 + 847288609443 z. -/
def route1596 : Chain :=
  ⟨⟨24834593287954, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24834593287954 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 2632423 (mod 8388608): B = 24842662080274 (mod 79164837199872), clock 43, endpoint 88629014909 + 282429536481 z. -/
def route1597 : Chain :=
  ⟨⟨24842662080274, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24842662080274 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 2632439 (mod 8388608): B = 24842813075218 (mod 79164837199872), clock 43, endpoint 265888660799 + 847288609443 z. -/
def route1598 : Chain :=
  ⟨⟨24842813075218, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24842813075218 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 2632477 (mod 8388608): B = 24843171688210 (mod 79164837199872), clock 43, endpoint 29543610998 + 94143178827 z. -/
def route1599 : Chain :=
  ⟨⟨24843171688210, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24843171688210 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 2633163 (mod 8388608): B = 24849645596434 (mod 79164837199872), clock 43, endpoint 3283478867 + 10460353203 z. -/
def route1600 : Chain :=
  ⟨⟨24849645596434, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24849645596434 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 2633501 (mod 8388608): B = 24852835364626 (mod 79164837199872), clock 43, endpoint 88665309254 + 282429536481 z. -/
def route1601 : Chain :=
  ⟨⟨24852835364626, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24852835364626 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 2633642 (mod 8388608): B = 24854166007570 (mod 79164837199872), clock 43, endpoint 88670056475 + 282429536481 z. -/
def route1602 : Chain :=
  ⟨⟨24854166007570, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24854166007570 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 2633729 (mod 8388608): B = 24854987042578 (mod 79164837199872), clock 43, endpoint 29557661870 + 94143178827 z. -/
def route1603 : Chain :=
  ⟨⟨24854987042578, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24854987042578 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 2634663 (mod 8388608): B = 24863801372434 (mod 79164837199872), clock 43, endpoint 9856047971 + 31381059609 z. -/
def route1604 : Chain :=
  ⟨⟨24863801372434, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24863801372434 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 2634928 (mod 8388608): B = 24866302226194 (mod 79164837199872), clock 43, endpoint 88713353810 + 282429536481 z. -/
def route1605 : Chain :=
  ⟨⟨24866302226194, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24866302226194 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 2635496 (mod 8388608): B = 24871662546706 (mod 79164837199872), clock 43, endpoint 88732477361 + 282429536481 z. -/
def route1606 : Chain :=
  ⟨⟨24871662546706, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24871662546706 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 2635590 (mod 8388608): B = 24872549642002 (mod 79164837199872), clock 43, endpoint 88735642175 + 282429536481 z. -/
def route1607 : Chain :=
  ⟨⟨24872549642002, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24872549642002 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 2635854 (mod 8388608): B = 24875041058578 (mod 79164837199872), clock 43, endpoint 29581510196 + 94143178827 z. -/
def route1608 : Chain :=
  ⟨⟨24875041058578, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24875041058578 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 2635918 (mod 8388608): B = 24875645038354 (mod 79164837199872), clock 43, endpoint 88746685352 + 282429536481 z. -/
def route1609 : Chain :=
  ⟨⟨24875645038354, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24875645038354 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 2636436 (mod 8388608): B = 24880533499666 (mod 79164837199872), clock 43, endpoint 88764125492 + 282429536481 z. -/
def route1610 : Chain :=
  ⟨⟨24880533499666, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24880533499666 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 2636514 (mod 8388608): B = 24881269600018 (mod 79164837199872), clock 43, endpoint 29588917205 + 94143178827 z. -/
def route1611 : Chain :=
  ⟨⟨24881269600018, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24881269600018 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 2636790 (mod 8388608): B = 24883874262802 (mod 79164837199872), clock 43, endpoint 266328132131 + 847288609443 z. -/
def route1612 : Chain :=
  ⟨⟨24883874262802, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24883874262802 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 2636827 (mod 8388608): B = 24884223438610 (mod 79164837199872), clock 43, endpoint 29592429923 + 94143178827 z. -/
def route1613 : Chain :=
  ⟨⟨24884223438610, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24884223438610 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 2636879 (mod 8388608): B = 24884714172178 (mod 79164837199872), clock 43, endpoint 88779040517 + 282429536481 z. -/
def route1614 : Chain :=
  ⟨⟨24884714172178, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24884714172178 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 2637031 (mod 8388608): B = 24886148624146 (mod 79164837199872), clock 43, endpoint 9864906455 + 31381059609 z. -/
def route1615 : Chain :=
  ⟨⟨24886148624146, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24886148624146 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 2638104 (mod 8388608): B = 24896274722578 (mod 79164837199872), clock 43, endpoint 9868920455 + 31381059609 z. -/
def route1616 : Chain :=
  ⟨⟨24896274722578, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24896274722578 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 2638177 (mod 8388608): B = 24896963637010 (mod 79164837199872), clock 43, endpoint 9869193542 + 31381059609 z. -/
def route1617 : Chain :=
  ⟨⟨24896963637010, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24896963637010 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 2638865 (mod 8388608): B = 24903456419602 (mod 79164837199872), clock 43, endpoint 88845905612 + 282429536481 z. -/
def route1618 : Chain :=
  ⟨⟨24903456419602, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24903456419602 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 2638950 (mod 8388608): B = 24904258580242 (mod 79164837199872), clock 43, endpoint 29616255803 + 94143178827 z. -/
def route1619 : Chain :=
  ⟨⟨24904258580242, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24904258580242 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 2639113 (mod 8388608): B = 24905796841234 (mod 79164837199872), clock 43, endpoint 9872695037 + 31381059609 z. -/
def route1620 : Chain :=
  ⟨⟨24905796841234, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24905796841234 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 2639155 (mod 8388608): B = 24906193202962 (mod 79164837199872), clock 43, endpoint 88855669394 + 282429536481 z. -/
def route1621 : Chain :=
  ⟨⟨24906193202962, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24906193202962 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 2639194 (mod 8388608): B = 24906561253138 (mod 79164837199872), clock 43, endpoint 29618994152 + 94143178827 z. -/
def route1622 : Chain :=
  ⟨⟨24906561253138, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24906561253138 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 2639371 (mod 8388608): B = 24908231634706 (mod 79164837199872), clock 43, endpoint 29620980578 + 94143178827 z. -/
def route1623 : Chain :=
  ⟨⟨24908231634706, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24908231634706 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 2639457 (mod 8388608): B = 24909043232530 (mod 79164837199872), clock 43, endpoint 88865837201 + 282429536481 z. -/
def route1624 : Chain :=
  ⟨⟨24909043232530, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24909043232530 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 2639488 (mod 8388608): B = 24909335785234 (mod 79164837199872), clock 43, endpoint 88866880913 + 282429536481 z. -/
def route1625 : Chain :=
  ⟨⟨24909335785234, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24909335785234 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 2639600 (mod 8388608): B = 24910392749842 (mod 79164837199872), clock 43, endpoint 9874516862 + 31381059609 z. -/
def route1626 : Chain :=
  ⟨⟨24910392749842, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24910392749842 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 2639786 (mod 8388608): B = 24912148066066 (mod 79164837199872), clock 43, endpoint 29625638015 + 94143178827 z. -/
def route1627 : Chain :=
  ⟨⟨24912148066066, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24912148066066 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 2640106 (mod 8388608): B = 24915167964946 (mod 79164837199872), clock 43, endpoint 29629229294 + 94143178827 z. -/
def route1628 : Chain :=
  ⟨⟨24915167964946, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24915167964946 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 2640115 (mod 8388608): B = 24915252899602 (mod 79164837199872), clock 43, endpoint 88887990890 + 282429536481 z. -/
def route1629 : Chain :=
  ⟨⟨24915252899602, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24915252899602 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 2640161 (mod 8388608): B = 24915687010066 (mod 79164837199872), clock 43, endpoint 88889539628 + 282429536481 z. -/
def route1630 : Chain :=
  ⟨⟨24915687010066, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24915687010066 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 2640367 (mod 8388608): B = 24917631069970 (mod 79164837199872), clock 43, endpoint 9877386143 + 31381059609 z. -/
def route1631 : Chain :=
  ⟨⟨24917631069970, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24917631069970 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 2640880 (mod 8388608): B = 24922472345362 (mod 79164837199872), clock 43, endpoint 800223723731 + 2541865828329 z. -/
def route1632 : Chain :=
  ⟨⟨24922472345362, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24922472345362 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 2641217 (mod 8388608): B = 24925652676370 (mod 79164837199872), clock 43, endpoint 88925093273 + 282429536481 z. -/
def route1633 : Chain :=
  ⟨⟨24925652676370, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24925652676370 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 2641248 (mod 8388608): B = 24925945229074 (mod 79164837199872), clock 43, endpoint 29642045663 + 94143178827 z. -/
def route1634 : Chain :=
  ⟨⟨24925945229074, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24925945229074 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 2641319 (mod 8388608): B = 24926615269138 (mod 79164837199872), clock 43, endpoint 29642842478 + 94143178827 z. -/
def route1635 : Chain :=
  ⟨⟨24926615269138, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24926615269138 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 2641341 (mod 8388608): B = 24926822887186 (mod 79164837199872), clock 43, endpoint 9881029793 + 31381059609 z. -/
def route1636 : Chain :=
  ⟨⟨24926822887186, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24926822887186 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 2642118 (mod 8388608): B = 24934155579154 (mod 79164837199872), clock 43, endpoint 29651809448 + 94143178827 z. -/
def route1637 : Chain :=
  ⟨⟨24934155579154, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24934155579154 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 2642551 (mod 8388608): B = 24938241879826 (mod 79164837199872), clock 43, endpoint 800730060158 + 2541865828329 z. -/
def route1638 : Chain :=
  ⟨⟨24938241879826, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24938241879826 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 2642866 (mod 8388608): B = 24941214592786 (mod 79164837199872), clock 43, endpoint 88980612176 + 282429536481 z. -/
def route1639 : Chain :=
  ⟨⟨24941214592786, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24941214592786 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 2643188 (mod 8388608): B = 24944253366034 (mod 79164837199872), clock 43, endpoint 266974360028 + 847288609443 z. -/
def route1640 : Chain :=
  ⟨⟨24944253366034, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24944253366034 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 2643422 (mod 8388608): B = 24946461667090 (mod 79164837199872), clock 43, endpoint 88999331708 + 282429536481 z. -/
def route1641 : Chain :=
  ⟨⟨24946461667090, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24946461667090 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 2644097 (mod 8388608): B = 24952831766290 (mod 79164837199872), clock 43, endpoint 9891339752 + 31381059609 z. -/
def route1642 : Chain :=
  ⟨⟨24952831766290, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24952831766290 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 2644206 (mod 8388608): B = 24953860419346 (mod 79164837199872), clock 43, endpoint 801231548357 + 2541865828329 z. -/
def route1643 : Chain :=
  ⟨⟨24953860419346, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24953860419346 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 2644209 (mod 8388608): B = 24953888730898 (mod 79164837199872), clock 43, endpoint 29675276201 + 94143178827 z. -/
def route1644 : Chain :=
  ⟨⟨24953888730898, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24953888730898 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 2644696 (mod 8388608): B = 24958484639506 (mod 79164837199872), clock 43, endpoint 29680741676 + 94143178827 z. -/
def route1645 : Chain :=
  ⟨⟨24958484639506, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24958484639506 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 2644975 (mod 8388608): B = 24961117613842 (mod 79164837199872), clock 43, endpoint 9894624275 + 31381059609 z. -/
def route1646 : Chain :=
  ⟨⟨24961117613842, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24961117613842 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 2645215 (mod 8388608): B = 24963382538002 (mod 79164837199872), clock 43, endpoint 267179096504 + 847288609443 z. -/
def route1647 : Chain :=
  ⟨⟨24963382538002, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24963382538002 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 2645251 (mod 8388608): B = 24963722276626 (mod 79164837199872), clock 43, endpoint 29686970297 + 94143178827 z. -/
def route1648 : Chain :=
  ⟨⟨24963722276626, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24963722276626 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 2645568 (mod 8388608): B = 24966713863954 (mod 79164837199872), clock 43, endpoint 29690527907 + 94143178827 z. -/
def route1649 : Chain :=
  ⟨⟨24966713863954, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24966713863954 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 2645834 (mod 8388608): B = 24969224154898 (mod 79164837199872), clock 43, endpoint 3299279240 + 10460353203 z. -/
def route1650 : Chain :=
  ⟨⟨24969224154898, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24969224154898 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 2645844 (mod 8388608): B = 24969318526738 (mod 79164837199872), clock 43, endpoint 267242628440 + 847288609443 z. -/
def route1651 : Chain :=
  ⟨⟨24969318526738, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24969318526738 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 2645867 (mod 8388608): B = 24969535581970 (mod 79164837199872), clock 43, endpoint 9897961169 + 31381059609 z. -/
def route1652 : Chain :=
  ⟨⟨24969535581970, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24969535581970 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 2646121 (mod 8388608): B = 24971932626706 (mod 79164837199872), clock 43, endpoint 9898911362 + 31381059609 z. -/
def route1653 : Chain :=
  ⟨⟨24971932626706, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24971932626706 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 2646820 (mod 8388608): B = 24978529218322 (mod 79164837199872), clock 43, endpoint 267341209001 + 847288609443 z. -/
def route1654 : Chain :=
  ⟨⟨24978529218322, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24978529218322 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 2646900 (mod 8388608): B = 24979284193042 (mod 79164837199872), clock 43, endpoint 267349289375 + 847288609443 z. -/
def route1655 : Chain :=
  ⟨⟨24979284193042, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24979284193042 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 2646923 (mod 8388608): B = 24979501248274 (mod 79164837199872), clock 43, endpoint 29705734721 + 94143178827 z. -/
def route1656 : Chain :=
  ⟨⟨24979501248274, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24979501248274 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 2646946 (mod 8388608): B = 24979718303506 (mod 79164837199872), clock 43, endpoint 9901997615 + 31381059609 z. -/
def route1657 : Chain :=
  ⟨⟨24979718303506, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24979718303506 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 2647051 (mod 8388608): B = 24980709207826 (mod 79164837199872), clock 43, endpoint 9902390411 + 31381059609 z. -/
def route1658 : Chain :=
  ⟨⟨24980709207826, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24980709207826 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 2647059 (mod 8388608): B = 24980784705298 (mod 79164837199872), clock 43, endpoint 267365349119 + 847288609443 z. -/
def route1659 : Chain :=
  ⟨⟨24980784705298, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24980784705298 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 2647367 (mod 8388608): B = 24983691357970 (mod 79164837199872), clock 43, endpoint 89132152853 + 282429536481 z. -/
def route1660 : Chain :=
  ⟨⟨24983691357970, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24983691357970 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 2647878 (mod 8388608): B = 24988513758994 (mod 79164837199872), clock 43, endpoint 89149357316 + 282429536481 z. -/
def route1661 : Chain :=
  ⟨⟨24988513758994, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24988513758994 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 2648235 (mod 8388608): B = 24991882833682 (mod 79164837199872), clock 43, endpoint 9906819653 + 31381059609 z. -/
def route1662 : Chain :=
  ⟨⟨24991882833682, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24991882833682 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 2648400 (mod 8388608): B = 24993439969042 (mod 79164837199872), clock 43, endpoint 89166932129 + 282429536481 z. -/
def route1663 : Chain :=
  ⟨⟨24993439969042, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24993439969042 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 2648452 (mod 8388608): B = 24993930702610 (mod 79164837199872), clock 43, endpoint 267506048630 + 847288609443 z. -/
def route1664 : Chain :=
  ⟨⟨24993930702610, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24993930702610 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 2648479 (mod 8388608): B = 24994185506578 (mod 79164837199872), clock 43, endpoint 3302577479 + 10460353203 z. -/
def route1665 : Chain :=
  ⟨⟨24994185506578, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24994185506578 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 2648665 (mod 8388608): B = 24995940822802 (mod 79164837199872), clock 43, endpoint 29725284737 + 94143178827 z. -/
def route1666 : Chain :=
  ⟨⟨24995940822802, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24995940822802 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 2649117 (mod 8388608): B = 25000206429970 (mod 79164837199872), clock 43, endpoint 29730357416 + 94143178827 z. -/
def route1667 : Chain :=
  ⟨⟨25000206429970, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25000206429970 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 2649166 (mod 8388608): B = 25000668851986 (mod 79164837199872), clock 43, endpoint 89192721989 + 282429536481 z. -/
def route1668 : Chain :=
  ⟨⟨25000668851986, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25000668851986 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 2649282 (mod 8388608): B = 25001763565330 (mod 79164837199872), clock 43, endpoint 9910736390 + 31381059609 z. -/
def route1669 : Chain :=
  ⟨⟨25001763565330, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25001763565330 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 2649453 (mod 8388608): B = 25003377323794 (mod 79164837199872), clock 43, endpoint 3303792029 + 10460353203 z. -/
def route1670 : Chain :=
  ⟨⟨25003377323794, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25003377323794 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 2649554 (mod 8388608): B = 25004330479378 (mod 79164837199872), clock 43, endpoint 267617355779 + 847288609443 z. -/
def route1671 : Chain :=
  ⟨⟨25004330479378, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25004330479378 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 2649710 (mod 8388608): B = 25005802680082 (mod 79164837199872), clock 43, endpoint 802899337520 + 2541865828329 z. -/
def route1672 : Chain :=
  ⟨⟨25005802680082, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25005802680082 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 2650045 (mod 8388608): B = 25008964136722 (mod 79164837199872), clock 43, endpoint 3304530236 + 10460353203 z. -/
def route1673 : Chain :=
  ⟨⟨25008964136722, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25008964136722 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 2650091 (mod 8388608): B = 25009398247186 (mod 79164837199872), clock 43, endpoint 29741288366 + 94143178827 z. -/
def route1674 : Chain :=
  ⟨⟨25009398247186, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25009398247186 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 2650299 (mod 8388608): B = 25011361181458 (mod 79164837199872), clock 43, endpoint 29743622696 + 94143178827 z. -/
def route1675 : Chain :=
  ⟨⟨25011361181458, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25011361181458 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 2650301 (mod 8388608): B = 25011380055826 (mod 79164837199872), clock 43, endpoint 29743645142 + 94143178827 z. -/
def route1676 : Chain :=
  ⟨⟨25011380055826, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25011380055826 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 2650369 (mod 8388608): B = 25012021784338 (mod 79164837199872), clock 43, endpoint 29744408288 + 94143178827 z. -/
def route1677 : Chain :=
  ⟨⟨25012021784338, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25012021784338 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 2650594 (mod 8388608): B = 25014145150738 (mod 79164837199872), clock 43, endpoint 89240800214 + 282429536481 z. -/
def route1678 : Chain :=
  ⟨⟨25014145150738, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25014145150738 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 2650825 (mod 8388608): B = 25016325140242 (mod 79164837199872), clock 43, endpoint 89248577573 + 282429536481 z. -/
def route1679 : Chain :=
  ⟨⟨25016325140242, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25016325140242 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 2651186 (mod 8388608): B = 25019731963666 (mod 79164837199872), clock 43, endpoint 89260731803 + 282429536481 z. -/
def route1680 : Chain :=
  ⟨⟨25019731963666, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25019731963666 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 2651568 (mod 8388608): B = 25023336967954 (mod 79164837199872), clock 43, endpoint 89273593064 + 282429536481 z. -/
def route1681 : Chain :=
  ⟨⟨25023336967954, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25023336967954 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 2651648 (mod 8388608): B = 25024091942674 (mod 79164837199872), clock 43, endpoint 803486578691 + 2541865828329 z. -/
def route1682 : Chain :=
  ⟨⟨25024091942674, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25024091942674 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 2651788 (mod 8388608): B = 25025413148434 (mod 79164837199872), clock 43, endpoint 89281000073 + 282429536481 z. -/
def route1683 : Chain :=
  ⟨⟨25025413148434, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25025413148434 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 2652444 (mod 8388608): B = 25031603941138 (mod 79164837199872), clock 43, endpoint 267909259283 + 847288609443 z. -/
def route1684 : Chain :=
  ⟨⟨25031603941138, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25031603941138 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 2652793 (mod 8388608): B = 25034897518354 (mod 79164837199872), clock 43, endpoint 3307956914 + 10460353203 z. -/
def route1685 : Chain :=
  ⟨⟨25034897518354, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25034897518354 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 2652877 (mod 8388608): B = 25035690241810 (mod 79164837199872), clock 43, endpoint 29772554924 + 94143178827 z. -/
def route1686 : Chain :=
  ⟨⟨25035690241810, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25035690241810 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 2653076 (mod 8388608): B = 25037568241426 (mod 79164837199872), clock 43, endpoint 89324364746 + 282429536481 z. -/
def route1687 : Chain :=
  ⟨⟨25037568241426, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25037568241426 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 2653154 (mod 8388608): B = 25038304341778 (mod 79164837199872), clock 43, endpoint 29775663623 + 94143178827 z. -/
def route1688 : Chain :=
  ⟨⟨25038304341778, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25038304341778 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 2653380 (mod 8388608): B = 25040437145362 (mod 79164837199872), clock 43, endpoint 268003799657 + 847288609443 z. -/
def route1689 : Chain :=
  ⟨⟨25040437145362, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25040437145362 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 2653807 (mod 8388608): B = 25044466822930 (mod 79164837199872), clock 43, endpoint 3309221342 + 10460353203 z. -/
def route1690 : Chain :=
  ⟨⟨25044466822930, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25044466822930 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 2653866 (mod 8388608): B = 25045023616786 (mod 79164837199872), clock 43, endpoint 804158663798 + 2541865828329 z. -/
def route1691 : Chain :=
  ⟨⟨25045023616786, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25045023616786 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 2653874 (mod 8388608): B = 25045099114258 (mod 79164837199872), clock 43, endpoint 3309304889 + 10460353203 z. -/
def route1692 : Chain :=
  ⟨⟨25045099114258, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25045099114258 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 2653968 (mod 8388608): B = 25045986209554 (mod 79164837199872), clock 43, endpoint 268063190405 + 847288609443 z. -/
def route1693 : Chain :=
  ⟨⟨25045986209554, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25045986209554 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 2654754 (mod 8388608): B = 25053403836178 (mod 79164837199872), clock 43, endpoint 268142580083 + 847288609443 z. -/
def route1694 : Chain :=
  ⟨⟨25053403836178, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25053403836178 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 2655015 (mod 8388608): B = 25055866941202 (mod 79164837199872), clock 43, endpoint 89389647434 + 282429536481 z. -/
def route1695 : Chain :=
  ⟨⟨25055866941202, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25055866941202 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 2655066 (mod 8388608): B = 25056348237586 (mod 79164837199872), clock 43, endpoint 268174093538 + 847288609443 z. -/
def route1696 : Chain :=
  ⟨⟨25056348237586, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25056348237586 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 2656790 (mod 8388608): B = 25072617942802 (mod 79164837199872), clock 43, endpoint 89449408532 + 282429536481 z. -/
def route1697 : Chain :=
  ⟨⟨25072617942802, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25072617942802 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 2657278 (mod 8388608): B = 25077223288594 (mod 79164837199872), clock 43, endpoint 89465838626 + 282429536481 z. -/
def route1698 : Chain :=
  ⟨⟨25077223288594, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25077223288594 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 2657470 (mod 8388608): B = 25079035227922 (mod 79164837199872), clock 43, endpoint 29824100975 + 94143178827 z. -/
def route1699 : Chain :=
  ⟨⟨25079035227922, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25079035227922 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 2657572 (mod 8388608): B = 25079997820690 (mod 79164837199872), clock 43, endpoint 268427211248 + 847288609443 z. -/
def route1700 : Chain :=
  ⟨⟨25079997820690, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25079997820690 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 2657607 (mod 8388608): B = 25080328122130 (mod 79164837199872), clock 43, endpoint 268430746412 + 847288609443 z. -/
def route1701 : Chain :=
  ⟨⟨25080328122130, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25080328122130 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 2657851 (mod 8388608): B = 25082630795026 (mod 79164837199872), clock 43, endpoint 268455391553 + 847288609443 z. -/
def route1702 : Chain :=
  ⟨⟨25082630795026, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25082630795026 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 2657962 (mod 8388608): B = 25083678322450 (mod 79164837199872), clock 43, endpoint 29829622565 + 94143178827 z. -/
def route1703 : Chain :=
  ⟨⟨25083678322450, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25083678322450 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 2658063 (mod 8388608): B = 25084631478034 (mod 79164837199872), clock 43, endpoint 29830756061 + 94143178827 z. -/
def route1704 : Chain :=
  ⟨⟨25084631478034, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25084631478034 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 2658269 (mod 8388608): B = 25086575537938 (mod 79164837199872), clock 43, endpoint 268497611507 + 847288609443 z. -/
def route1705 : Chain :=
  ⟨⟨25086575537938, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25086575537938 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 2658686 (mod 8388608): B = 25090510843666 (mod 79164837199872), clock 43, endpoint 268539730454 + 847288609443 z. -/
def route1706 : Chain :=
  ⟨⟨25090510843666, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25090510843666 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 2658831 (mod 8388608): B = 25091879235346 (mod 79164837199872), clock 43, endpoint 29839375127 + 94143178827 z. -/
def route1707 : Chain :=
  ⟨⟨25091879235346, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25091879235346 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 2659075 (mod 8388608): B = 25094181908242 (mod 79164837199872), clock 43, endpoint 89526340424 + 282429536481 z. -/
def route1708 : Chain :=
  ⟨⟨25094181908242, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25094181908242 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 2659260 (mod 8388608): B = 25095927787282 (mod 79164837199872), clock 43, endpoint 805793121407 + 2541865828329 z. -/
def route1709 : Chain :=
  ⟨⟨25095927787282, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25095927787282 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 2659631 (mod 8388608): B = 25099428982546 (mod 79164837199872), clock 43, endpoint 3316483703 + 10460353203 z. -/
def route1710 : Chain :=
  ⟨⟨25099428982546, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25099428982546 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 2659875 (mod 8388608): B = 25101731655442 (mod 79164837199872), clock 43, endpoint 805979475029 + 2541865828329 z. -/
def route1711 : Chain :=
  ⟨⟨25101731655442, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25101731655442 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 2660168 (mod 8388608): B = 25104496750354 (mod 79164837199872), clock 43, endpoint 89563139795 + 282429536481 z. -/
def route1712 : Chain :=
  ⟨⟨25104496750354, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25104496750354 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 2660804 (mod 8388608): B = 25110498799378 (mod 79164837199872), clock 43, endpoint 89584552784 + 282429536481 z. -/
def route1713 : Chain :=
  ⟨⟨25110498799378, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25110498799378 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 2661299 (mod 8388608): B = 25115170205458 (mod 79164837199872), clock 43, endpoint 29867072852 + 94143178827 z. -/
def route1714 : Chain :=
  ⟨⟨25115170205458, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25115170205458 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 2661364 (mod 8388608): B = 25115783622418 (mod 79164837199872), clock 43, endpoint 806430662903 + 2541865828329 z. -/
def route1715 : Chain :=
  ⟨⟨25115783622418, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25115783622418 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 2661488 (mod 8388608): B = 25116953833234 (mod 79164837199872), clock 43, endpoint 806468236643 + 2541865828329 z. -/
def route1716 : Chain :=
  ⟨⟨25116953833234, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25116953833234 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 2661562 (mod 8388608): B = 25117652184850 (mod 79164837199872), clock 43, endpoint 89610073301 + 282429536481 z. -/
def route1717 : Chain :=
  ⟨⟨25117652184850, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25117652184850 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 2661791 (mod 8388608): B = 25119813299986 (mod 79164837199872), clock 43, endpoint 29872594442 + 94143178827 z. -/
def route1718 : Chain :=
  ⟨⟨25119813299986, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25119813299986 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 2661985 (mod 8388608): B = 25121644113682 (mod 79164837199872), clock 43, endpoint 9958257218 + 31381059609 z. -/
def route1719 : Chain :=
  ⟨⟨25121644113682, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25121644113682 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 2662103 (mod 8388608): B = 25122757701394 (mod 79164837199872), clock 43, endpoint 806654590265 + 2541865828329 z. -/
def route1720 : Chain :=
  ⟨⟨25122757701394, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25122757701394 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 2662639 (mod 8388608): B = 25127816032018 (mod 79164837199872), clock 43, endpoint 89646333977 + 282429536481 z. -/
def route1721 : Chain :=
  ⟨⟨25127816032018, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25127816032018 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 2663144 (mod 8388608): B = 25132581809938 (mod 79164837199872), clock 43, endpoint 29887778810 + 94143178827 z. -/
def route1722 : Chain :=
  ⟨⟨25132581809938, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25132581809938 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 2663214 (mod 8388608): B = 25133242412818 (mod 79164837199872), clock 43, endpoint 29888564402 + 94143178827 z. -/
def route1723 : Chain :=
  ⟨⟨25133242412818, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25133242412818 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 2663258 (mod 8388608): B = 25133657648914 (mod 79164837199872), clock 43, endpoint 269001523820 + 847288609443 z. -/
def route1724 : Chain :=
  ⟨⟨25133657648914, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25133657648914 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 2663265 (mod 8388608): B = 25133723709202 (mod 79164837199872), clock 43, endpoint 89667410285 + 282429536481 z. -/
def route1725 : Chain :=
  ⟨⟨25133723709202, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25133723709202 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 2663354 (mod 8388608): B = 25134563618578 (mod 79164837199872), clock 43, endpoint 29890135586 + 94143178827 z. -/
def route1726 : Chain :=
  ⟨⟨25134563618578, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25134563618578 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 2663357 (mod 8388608): B = 25134591930130 (mod 79164837199872), clock 43, endpoint 29890169255 + 94143178827 z. -/
def route1727 : Chain :=
  ⟨⟨25134591930130, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25134591930130 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 2663664 (mod 8388608): B = 25137489145618 (mod 79164837199872), clock 43, endpoint 269042531717 + 847288609443 z. -/
def route1728 : Chain :=
  ⟨⟨25137489145618, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25137489145618 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 2663891 (mod 8388608): B = 25139631386386 (mod 79164837199872), clock 43, endpoint 89688486593 + 282429536481 z. -/
def route1729 : Chain :=
  ⟨⟨25139631386386, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25139631386386 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 2663950 (mod 8388608): B = 25140188180242 (mod 79164837199872), clock 43, endpoint 269071419053 + 847288609443 z. -/
def route1730 : Chain :=
  ⟨⟨25140188180242, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25140188180242 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 2664143 (mod 8388608): B = 25142009556754 (mod 79164837199872), clock 43, endpoint 9966330110 + 31381059609 z. -/
def route1731 : Chain :=
  ⟨⟨25142009556754, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25142009556754 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 2664321 (mod 8388608): B = 25143689375506 (mod 79164837199872), clock 43, endpoint 9966995993 + 31381059609 z. -/
def route1732 : Chain :=
  ⟨⟨25143689375506, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25143689375506 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 2664691 (mod 8388608): B = 25147181133586 (mod 79164837199872), clock 43, endpoint 807438790550 + 2541865828329 z. -/
def route1733 : Chain :=
  ⟨⟨25147181133586, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25147181133586 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 2664735 (mod 8388608): B = 25147596369682 (mod 79164837199872), clock 43, endpoint 9968544731 + 31381059609 z. -/
def route1734 : Chain :=
  ⟨⟨25147596369682, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25147596369682 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 2665129 (mod 8388608): B = 25151314620178 (mod 79164837199872), clock 43, endpoint 29910055952 + 94143178827 z. -/
def route1735 : Chain :=
  ⟨⟨25151314620178, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25151314620178 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 2665373 (mod 8388608): B = 25153617293074 (mod 79164837199872), clock 43, endpoint 29912794301 + 94143178827 z. -/
def route1736 : Chain :=
  ⟨⟨25153617293074, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25153617293074 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 2665643 (mod 8388608): B = 25156165332754 (mod 79164837199872), clock 43, endpoint 89747473322 + 282429536481 z. -/
def route1737 : Chain :=
  ⟨⟨25156165332754, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25156165332754 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 2665773 (mod 8388608): B = 25157392166674 (mod 79164837199872), clock 43, endpoint 89751850193 + 282429536481 z. -/
def route1738 : Chain :=
  ⟨⟨25157392166674, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25157392166674 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 2665892 (mod 8388608): B = 25158515191570 (mod 79164837199872), clock 43, endpoint 269267570129 + 847288609443 z. -/
def route1739 : Chain :=
  ⟨⟨25158515191570, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25158515191570 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 2665895 (mod 8388608): B = 25158543503122 (mod 79164837199872), clock 43, endpoint 29918652572 + 94143178827 z. -/
def route1740 : Chain :=
  ⟨⟨25158543503122, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25158543503122 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 2665953 (mod 8388608): B = 25159090859794 (mod 79164837199872), clock 43, endpoint 3324367055 + 10460353203 z. -/
def route1741 : Chain :=
  ⟨⟨25159090859794, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25159090859794 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 2666043 (mod 8388608): B = 25159940206354 (mod 79164837199872), clock 43, endpoint 269282821835 + 847288609443 z. -/
def route1742 : Chain :=
  ⟨⟨25159940206354, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25159940206354 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 2666202 (mod 8388608): B = 25161440718610 (mod 79164837199872), clock 43, endpoint 9974032652 + 31381059609 z. -/
def route1743 : Chain :=
  ⟨⟨25161440718610, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25161440718610 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 2666301 (mod 8388608): B = 25162374999826 (mod 79164837199872), clock 43, endpoint 9974403002 + 31381059609 z. -/
def route1744 : Chain :=
  ⟨⟨25162374999826, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25162374999826 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 2666312 (mod 8388608): B = 25162478808850 (mod 79164837199872), clock 43, endpoint 29923332455 + 94143178827 z. -/
def route1745 : Chain :=
  ⟨⟨25162478808850, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25162478808850 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 2666472 (mod 8388608): B = 25163988758290 (mod 79164837199872), clock 43, endpoint 269326152839 + 847288609443 z. -/
def route1746 : Chain :=
  ⟨⟨25163988758290, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25163988758290 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 2666676 (mod 8388608): B = 25165913943826 (mod 79164837199872), clock 43, endpoint 89782252598 + 282429536481 z. -/
def route1747 : Chain :=
  ⟨⟨25165913943826, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25165913943826 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 2666712 (mod 8388608): B = 25166253682450 (mod 79164837199872), clock 43, endpoint 89783464655 + 282429536481 z. -/
def route1748 : Chain :=
  ⟨⟨25166253682450, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25166253682450 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 2666801 (mod 8388608): B = 25167093591826 (mod 79164837199872), clock 43, endpoint 29928820376 + 94143178827 z. -/
def route1749 : Chain :=
  ⟨⟨25167093591826, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25167093591826 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 2666820 (mod 8388608): B = 25167272898322 (mod 79164837199872), clock 43, endpoint 269361302465 + 847288609443 z. -/
def route1750 : Chain :=
  ⟨⟨25167272898322, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25167272898322 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 2666927 (mod 8388608): B = 25168282677010 (mod 79164837199872), clock 43, endpoint 3325581605 + 10460353203 z. -/
def route1751 : Chain :=
  ⟨⟨25168282677010, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25168282677010 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 2667032 (mod 8388608): B = 25169273581330 (mod 79164837199872), clock 43, endpoint 3325712537 + 10460353203 z. -/
def route1752 : Chain :=
  ⟨⟨25169273581330, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25169273581330 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 2667070 (mod 8388608): B = 25169632194322 (mod 79164837199872), clock 43, endpoint 89795517878 + 282429536481 z. -/
def route1753 : Chain :=
  ⟨⟨25169632194322, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25169632194322 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 2667759 (mod 8388608): B = 25176134414098 (mod 79164837199872), clock 43, endpoint 89818715288 + 282429536481 z. -/
def route1754 : Chain :=
  ⟨⟨25176134414098, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25176134414098 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 2667790 (mod 8388608): B = 25176426966802 (mod 79164837199872), clock 43, endpoint 89819759000 + 282429536481 z. -/
def route1755 : Chain :=
  ⟨⟨25176426966802, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25176426966802 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 2668347 (mod 8388608): B = 25181683478290 (mod 79164837199872), clock 43, endpoint 89838512201 + 282429536481 z. -/
def route1756 : Chain :=
  ⟨⟨25181683478290, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25181683478290 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 2668383 (mod 8388608): B = 25182023216914 (mod 79164837199872), clock 43, endpoint 89839724258 + 282429536481 z. -/
def route1757 : Chain :=
  ⟨⟨25182023216914, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25182023216914 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 2668520 (mod 8388608): B = 25183316111122 (mod 79164837199872), clock 43, endpoint 808599031229 + 2541865828329 z. -/
def route1758 : Chain :=
  ⟨⟨25183316111122, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25183316111122 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 2668542 (mod 8388608): B = 25183523729170 (mod 79164837199872), clock 43, endpoint 29948359169 + 94143178827 z. -/
def route1759 : Chain :=
  ⟨⟨25183523729170, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25183523729170 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 2668974 (mod 8388608): B = 25187600592658 (mod 79164837199872), clock 43, endpoint 89859622178 + 282429536481 z. -/
def route1760 : Chain :=
  ⟨⟨25187600592658, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25187600592658 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 2669392 (mod 8388608): B = 25191545335570 (mod 79164837199872), clock 43, endpoint 89873695496 + 282429536481 z. -/
def route1761 : Chain :=
  ⟨⟨25191545335570, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25191545335570 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 2669794 (mod 8388608): B = 25195339083538 (mod 79164837199872), clock 43, endpoint 29962410041 + 94143178827 z. -/
def route1762 : Chain :=
  ⟨⟨25195339083538, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25195339083538 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 2670447 (mod 8388608): B = 25201501564690 (mod 79164837199872), clock 43, endpoint 1109990315 + 3486784401 z. -/
def route1763 : Chain :=
  ⟨⟨25201501564690, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25201501564690 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 2670827 (mod 8388608): B = 25205087694610 (mod 79164837199872), clock 43, endpoint 9991334378 + 31381059609 z. -/
def route1764 : Chain :=
  ⟨⟨25205087694610, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25205087694610 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 2671378 (mod 8388608): B = 25210287582994 (mod 79164837199872), clock 43, endpoint 89940560591 + 282429536481 z. -/
def route1765 : Chain :=
  ⟨⟨25210287582994, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25210287582994 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 2671629 (mod 8388608): B = 25212656316178 (mod 79164837199872), clock 43, endpoint 9994334591 + 31381059609 z. -/
def route1766 : Chain :=
  ⟨⟨25212656316178, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25212656316178 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 2671731 (mod 8388608): B = 25213618908946 (mod 79164837199872), clock 43, endpoint 9994716164 + 31381059609 z. -/
def route1767 : Chain :=
  ⟨⟨25213618908946, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25213618908946 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 2672288 (mod 8388608): B = 25218875420434 (mod 79164837199872), clock 43, endpoint 9996799853 + 31381059609 z. -/
def route1768 : Chain :=
  ⟨⟨25218875420434, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25218875420434 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 2672327 (mod 8388608): B = 25219243470610 (mod 79164837199872), clock 43, endpoint 89972511734 + 282429536481 z. -/
def route1769 : Chain :=
  ⟨⟨25219243470610, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25219243470610 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 2672616 (mod 8388608): B = 25221970816786 (mod 79164837199872), clock 43, endpoint 809840176652 + 2541865828329 z. -/
def route1770 : Chain :=
  ⟨⟨25221970816786, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25221970816786 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 2672925 (mod 8388608): B = 25224886906642 (mod 79164837199872), clock 43, endpoint 269977935998 + 847288609443 z. -/
def route1771 : Chain :=
  ⟨⟨25224886906642, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25224886906642 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 2672964 (mod 8388608): B = 25225254956818 (mod 79164837199872), clock 43, endpoint 809945625530 + 2541865828329 z. -/
def route1772 : Chain :=
  ⟨⟨25225254956818, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25225254956818 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 2672985 (mod 8388608): B = 25225453137682 (mod 79164837199872), clock 43, endpoint 9999407270 + 31381059609 z. -/
def route1773 : Chain :=
  ⟨⟨25225453137682, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25225453137682 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 2673001 (mod 8388608): B = 25225604132626 (mod 79164837199872), clock 43, endpoint 29998401374 + 94143178827 z. -/
def route1774 : Chain :=
  ⟨⟨25225604132626, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25225604132626 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 2673450 (mod 8388608): B = 25229841428242 (mod 79164837199872), clock 43, endpoint 30003440384 + 94143178827 z. -/
def route1775 : Chain :=
  ⟨⟨25229841428242, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25229841428242 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 2673821 (mod 8388608): B = 25233342623506 (mod 79164837199872), clock 43, endpoint 3334178225 + 10460353203 z. -/
def route1776 : Chain :=
  ⟨⟨25233342623506, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25233342623506 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 2674271 (mod 8388608): B = 25237589356306 (mod 79164837199872), clock 43, endpoint 90037962767 + 282429536481 z. -/
def route1777 : Chain :=
  ⟨⟨25237589356306, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25237589356306 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 2674502 (mod 8388608): B = 25239769345810 (mod 79164837199872), clock 43, endpoint 270137220365 + 847288609443 z. -/
def route1778 : Chain :=
  ⟨⟨25239769345810, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25239769345810 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 2674537 (mod 8388608): B = 25240099647250 (mod 79164837199872), clock 43, endpoint 10005213170 + 31381059609 z. -/
def route1779 : Chain :=
  ⟨⟨25240099647250, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25240099647250 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 2674615 (mod 8388608): B = 25240835747602 (mod 79164837199872), clock 43, endpoint 90049544633 + 282429536481 z. -/
def route1780 : Chain :=
  ⟨⟨25240835747602, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25240835747602 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 2674619 (mod 8388608): B = 25240873496338 (mod 79164837199872), clock 43, endpoint 270149037911 + 847288609443 z. -/
def route1781 : Chain :=
  ⟨⟨25240873496338, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25240873496338 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 2674926 (mod 8388608): B = 25243770711826 (mod 79164837199872), clock 43, endpoint 90060015449 + 282429536481 z. -/
def route1782 : Chain :=
  ⟨⟨25243770711826, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25243770711826 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 2675553 (mod 8388608): B = 25249687826194 (mod 79164837199872), clock 43, endpoint 90081125426 + 282429536481 z. -/
def route1783 : Chain :=
  ⟨⟨25249687826194, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25249687826194 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 2675588 (mod 8388608): B = 25250018127634 (mod 79164837199872), clock 43, endpoint 90082303814 + 282429536481 z. -/
def route1784 : Chain :=
  ⟨⟨25250018127634, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25250018127634 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 2675608 (mod 8388608): B = 25250206871314 (mod 79164837199872), clock 43, endpoint 30027659060 + 94143178827 z. -/
def route1785 : Chain :=
  ⟨⟨25250206871314, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25250206871314 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 2675694 (mod 8388608): B = 25251018469138 (mod 79164837199872), clock 43, endpoint 90085872647 + 282429536481 z. -/
def route1786 : Chain :=
  ⟨⟨25251018469138, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25251018469138 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 2675920 (mod 8388608): B = 25253151272722 (mod 79164837199872), clock 43, endpoint 30031160555 + 94143178827 z. -/
def route1787 : Chain :=
  ⟨⟨25253151272722, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25253151272722 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 2676009 (mod 8388608): B = 25253991182098 (mod 79164837199872), clock 43, endpoint 90096478139 + 282429536481 z. -/
def route1788 : Chain :=
  ⟨⟨25253991182098, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25253991182098 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 2676235 (mod 8388608): B = 25256123985682 (mod 79164837199872), clock 43, endpoint 30034695719 + 94143178827 z. -/
def route1789 : Chain :=
  ⟨⟨25256123985682, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25256123985682 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 2676381 (mod 8388608): B = 25257501814546 (mod 79164837199872), clock 43, endpoint 30036334241 + 94143178827 z. -/
def route1790 : Chain :=
  ⟨⟨25257501814546, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25257501814546 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 2676667 (mod 8388608): B = 25260200849170 (mod 79164837199872), clock 43, endpoint 90118631828 + 282429536481 z. -/
def route1791 : Chain :=
  ⟨⟨25260200849170, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25260200849170 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 2676715 (mod 8388608): B = 25260653834002 (mod 79164837199872), clock 43, endpoint 10013360879 + 31381059609 z. -/
def route1792 : Chain :=
  ⟨⟨25260653834002, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25260653834002 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 2676814 (mod 8388608): B = 25261588115218 (mod 79164837199872), clock 43, endpoint 10013731229 + 31381059609 z. -/
def route1793 : Chain :=
  ⟨⟨25261588115218, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25261588115218 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 2677650 (mod 8388608): B = 25269477601042 (mod 79164837199872), clock 43, endpoint 3338952878 + 10460353203 z. -/
def route1794 : Chain :=
  ⟨⟨25269477601042, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25269477601042 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 2677938 (mod 8388608): B = 25272195510034 (mod 79164837199872), clock 43, endpoint 270484272425 + 847288609443 z. -/
def route1795 : Chain :=
  ⟨⟨25272195510034, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25272195510034 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 2678635 (mod 8388608): B = 25278773227282 (mod 79164837199872), clock 43, endpoint 270554672684 + 847288609443 z. -/
def route1796 : Chain :=
  ⟨⟨25278773227282, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25278773227282 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 2679040 (mod 8388608): B = 25282595286802 (mod 79164837199872), clock 43, endpoint 270595579571 + 847288609443 z. -/
def route1797 : Chain :=
  ⟨⟨25282595286802, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25282595286802 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 2679680 (mod 8388608): B = 25288635084562 (mod 79164837199872), clock 43, endpoint 30073358063 + 94143178827 z. -/
def route1798 : Chain :=
  ⟨⟨25288635084562, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25288635084562 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 2679740 (mod 8388608): B = 25289201315602 (mod 79164837199872), clock 43, endpoint 270666282842 + 847288609443 z. -/
def route1799 : Chain :=
  ⟨⟨25289201315602, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25289201315602 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 2679811 (mod 8388608): B = 25289871355666 (mod 79164837199872), clock 43, endpoint 90224484725 + 282429536481 z. -/
def route1800 : Chain :=
  ⟨⟨25289871355666, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25289871355666 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 2680009 (mod 8388608): B = 25291739918098 (mod 79164837199872), clock 43, endpoint 90231151034 + 282429536481 z. -/
def route1801 : Chain :=
  ⟨⟨25291739918098, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25291739918098 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 2680339 (mod 8388608): B = 25294854188818 (mod 79164837199872), clock 43, endpoint 270726784643 + 847288609443 z. -/
def route1802 : Chain :=
  ⟨⟨25294854188818, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25294854188818 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 2680487 (mod 8388608): B = 25296250892050 (mod 79164837199872), clock 43, endpoint 30082414817 + 94143178827 z. -/
def route1803 : Chain :=
  ⟨⟨25296250892050, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25296250892050 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 2680542 (mod 8388608): B = 25296769937170 (mod 79164837199872), clock 43, endpoint 90249096197 + 282429536481 z. -/
def route1804 : Chain :=
  ⟨⟨25296769937170, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25296769937170 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 2680759 (mod 8388608): B = 25298817806098 (mod 79164837199872), clock 43, endpoint 30085467401 + 94143178827 z. -/
def route1805 : Chain :=
  ⟨⟨25298817806098, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25298817806098 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 2681312 (mod 8388608): B = 25304036568850 (mod 79164837199872), clock 43, endpoint 90275020730 + 282429536481 z. -/
def route1806 : Chain :=
  ⟨⟨25304036568850, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25304036568850 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 2681343 (mod 8388608): B = 25304329121554 (mod 79164837199872), clock 43, endpoint 90276064445 + 282429536481 z. -/
def route1807 : Chain :=
  ⟨⟨25304329121554, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25304329121554 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 2681433 (mod 8388608): B = 25305178468114 (mod 79164837199872), clock 43, endpoint 30093031529 + 94143178827 z. -/
def route1808 : Chain :=
  ⟨⟨25305178468114, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25305178468114 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 2681650 (mod 8388608): B = 25307226337042 (mod 79164837199872), clock 43, endpoint 270859201769 + 847288609443 z. -/
def route1809 : Chain :=
  ⟨⟨25307226337042, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25307226337042 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 2681757 (mod 8388608): B = 25308236115730 (mod 79164837199872), clock 43, endpoint 10032222566 + 31381059609 z. -/
def route1810 : Chain :=
  ⟨⟨25308236115730, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25308236115730 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 2681772 (mod 8388608): B = 25308377673490 (mod 79164837199872), clock 43, endpoint 90290508113 + 282429536481 z. -/
def route1811 : Chain :=
  ⟨⟨25308377673490, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25308377673490 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 2682798 (mod 8388608): B = 25318060224274 (mod 79164837199872), clock 43, endpoint 90325051715 + 282429536481 z. -/
def route1812 : Chain :=
  ⟨⟨25318060224274, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25318060224274 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 2682814 (mod 8388608): B = 25318211219218 (mod 79164837199872), clock 43, endpoint 30108530135 + 94143178827 z. -/
def route1813 : Chain :=
  ⟨⟨25318211219218, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25318211219218 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 2683246 (mod 8388608): B = 25322288082706 (mod 79164837199872), clock 43, endpoint 90340135076 + 282429536481 z. -/
def route1814 : Chain :=
  ⟨⟨25322288082706, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25322288082706 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 2683452 (mod 8388608): B = 25324232142610 (mod 79164837199872), clock 43, endpoint 271041212189 + 847288609443 z. -/
def route1815 : Chain :=
  ⟨⟨25324232142610, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25324232142610 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 2683920 (mod 8388608): B = 25328648744722 (mod 79164837199872), clock 43, endpoint 271088482376 + 847288609443 z. -/
def route1816 : Chain :=
  ⟨⟨25328648744722, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25328648744722 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 2684590 (mod 8388608): B = 25334971658002 (mod 79164837199872), clock 43, endpoint 30128461724 + 94143178827 z. -/
def route1817 : Chain :=
  ⟨⟨25334971658002, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25334971658002 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 2684641 (mod 8388608): B = 25335452954386 (mod 79164837199872), clock 43, endpoint 90387102251 + 282429536481 z. -/
def route1818 : Chain :=
  ⟨⟨25335452954386, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25335452954386 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 2684658 (mod 8388608): B = 25335613386514 (mod 79164837199872), clock 43, endpoint 30129224870 + 94143178827 z. -/
def route1819 : Chain :=
  ⟨⟨25335613386514, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25335613386514 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 2685099 (mod 8388608): B = 25339775184658 (mod 79164837199872), clock 43, endpoint 10044724700 + 31381059609 z. -/
def route1820 : Chain :=
  ⟨⟨25339775184658, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25339775184658 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 2685656 (mod 8388608): B = 25345031696146 (mod 79164837199872), clock 43, endpoint 10046808389 + 31381059609 z. -/
def route1821 : Chain :=
  ⟨⟨25345031696146, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25345031696146 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 2685682 (mod 8388608): B = 25345277062930 (mod 79164837199872), clock 43, endpoint 7324194220490 + 22876792454961 z. -/
def route1822 : Chain :=
  ⟨⟨25345277062930, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25345277062930 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 2686099 (mod 8388608): B = 25349212368658 (mod 79164837199872), clock 43, endpoint 271308571559 + 847288609443 z. -/
def route1823 : Chain :=
  ⟨⟨25349212368658, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25349212368658 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 2686104 (mod 8388608): B = 25349259554578 (mod 79164837199872), clock 43, endpoint 90436358861 + 282429536481 z. -/
def route1824 : Chain :=
  ⟨⟨25349259554578, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25349259554578 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 2686143 (mod 8388608): B = 25349627604754 (mod 79164837199872), clock 43, endpoint 10048630214 + 31381059609 z. -/
def route1825 : Chain :=
  ⟨⟨25349627604754, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25349627604754 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 2686178 (mod 8388608): B = 25349957906194 (mod 79164837199872), clock 43, endpoint 10048761146 + 31381059609 z. -/
def route1826 : Chain :=
  ⟨⟨25349957906194, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25349957906194 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 2686317 (mod 8388608): B = 25351269674770 (mod 79164837199872), clock 43, endpoint 1116586793 + 3486784401 z. -/
def route1827 : Chain :=
  ⟨⟨25351269674770, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25351269674770 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 2686785 (mod 8388608): B = 25355686276882 (mod 79164837199872), clock 43, endpoint 90459286922 + 282429536481 z. -/
def route1828 : Chain :=
  ⟨⟨25355686276882, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25355686276882 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 2686852 (mod 8388608): B = 25356318568210 (mod 79164837199872), clock 43, endpoint 271384628078 + 847288609443 z. -/
def route1829 : Chain :=
  ⟨⟨25356318568210, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25356318568210 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 2687146 (mod 8388608): B = 25359093100306 (mod 79164837199872), clock 43, endpoint 90471441152 + 282429536481 z. -/
def route1830 : Chain :=
  ⟨⟨25359093100306, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25359093100306 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 2687235 (mod 8388608): B = 25359933009682 (mod 79164837199872), clock 43, endpoint 30158145875 + 94143178827 z. -/
def route1831 : Chain :=
  ⟨⟨25359933009682, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25359933009682 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 2687341 (mod 8388608): B = 25360933351186 (mod 79164837199872), clock 43, endpoint 3351037277 + 10460353203 z. -/
def route1832 : Chain :=
  ⟨⟨25360933351186, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25360933351186 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 2687510 (mod 8388608): B = 25362528235282 (mod 79164837199872), clock 43, endpoint 271451089154 + 847288609443 z. -/
def route1833 : Chain :=
  ⟨⟨25362528235282, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25362528235282 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 2687547 (mod 8388608): B = 25362877411090 (mod 79164837199872), clock 43, endpoint 30161647370 + 94143178827 z. -/
def route1834 : Chain :=
  ⟨⟨25362877411090, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25362877411090 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 2687556 (mod 8388608): B = 25362962345746 (mod 79164837199872), clock 43, endpoint 271455735368 + 847288609443 z. -/
def route1835 : Chain :=
  ⟨⟨25362962345746, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25362962345746 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 2687574 (mod 8388608): B = 25363132215058 (mod 79164837199872), clock 43, endpoint 90485851151 + 282429536481 z. -/
def route1836 : Chain :=
  ⟨⟨25363132215058, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25363132215058 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 2687714 (mod 8388608): B = 25364453420818 (mod 79164837199872), clock 43, endpoint 90490564703 + 282429536481 z. -/
def route1837 : Chain :=
  ⟨⟨25364453420818, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25364453420818 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 2688259 (mod 8388608): B = 25369596686098 (mod 79164837199872), clock 43, endpoint 90508913885 + 282429536481 z. -/
def route1838 : Chain :=
  ⟨⟨25369596686098, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25369596686098 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 2688317 (mod 8388608): B = 25370144042770 (mod 79164837199872), clock 43, endpoint 30170288882 + 94143178827 z. -/
def route1839 : Chain :=
  ⟨⟨25370144042770, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25370144042770 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 2688688 (mod 8388608): B = 25373645238034 (mod 79164837199872), clock 43, endpoint 90523357553 + 282429536481 z. -/
def route1840 : Chain :=
  ⟨⟨25373645238034, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25373645238034 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 2689384 (mod 8388608): B = 25380213518098 (mod 79164837199872), clock 43, endpoint 90546790637 + 282429536481 z. -/
def route1841 : Chain :=
  ⟨⟨25380213518098, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25380213518098 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 2689463 (mod 8388608): B = 25380959055634 (mod 79164837199872), clock 43, endpoint 30183150143 + 94143178827 z. -/
def route1842 : Chain :=
  ⟨⟨25380959055634, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25380959055634 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 2689601 (mod 8388608): B = 25382261387026 (mod 79164837199872), clock 43, endpoint 30184698881 + 94143178827 z. -/
def route1843 : Chain :=
  ⟨⟨25382261387026, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25382261387026 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 2689842 (mod 8388608): B = 25384535748370 (mod 79164837199872), clock 43, endpoint 2445179688461 + 7625597484987 z. -/
def route1844 : Chain :=
  ⟨⟨25384535748370, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25384535748370 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 2689860 (mod 8388608): B = 25384705617682 (mod 79164837199872), clock 43, endpoint 90562816712 + 282429536481 z. -/
def route1845 : Chain :=
  ⟨⟨25384705617682, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25384705617682 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 2690017 (mod 8388608): B = 25386187255570 (mod 79164837199872), clock 43, endpoint 271704307871 + 847288609443 z. -/
def route1846 : Chain :=
  ⟨⟨25386187255570, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25386187255570 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 2690123 (mod 8388608): B = 25387187597074 (mod 79164837199872), clock 43, endpoint 30190557152 + 94143178827 z. -/
def route1847 : Chain :=
  ⟨⟨25387187597074, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25387187597074 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 2690322 (mod 8388608): B = 25389065596690 (mod 79164837199872), clock 43, endpoint 10064263493 + 31381059609 z. -/
def route1848 : Chain :=
  ⟨⟨25389065596690, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25389065596690 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 2691182 (mod 8388608): B = 25397181574930 (mod 79164837199872), clock 43, endpoint 7339193414444 + 22876792454961 z. -/
def route1849 : Chain :=
  ⟨⟨25397181574930, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25397181574930 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 2691261 (mod 8388608): B = 25397927112466 (mod 79164837199872), clock 43, endpoint 10067776211 + 31381059609 z. -/
def route1850 : Chain :=
  ⟨⟨25397927112466, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25397927112466 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 2691438 (mod 8388608): B = 25399597494034 (mod 79164837199872), clock 43, endpoint 90615945170 + 282429536481 z. -/
def route1851 : Chain :=
  ⟨⟨25399597494034, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25399597494034 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 2691471 (mod 8388608): B = 25399908921106 (mod 79164837199872), clock 43, endpoint 10068561803 + 31381059609 z. -/
def route1852 : Chain :=
  ⟨⟨25399908921106, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25399908921106 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 2691554 (mod 8388608): B = 25400692207378 (mod 79164837199872), clock 43, endpoint 30206616896 + 94143178827 z. -/
def route1853 : Chain :=
  ⟨⟨25400692207378, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25400692207378 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 2691995 (mod 8388608): B = 25404854005522 (mod 79164837199872), clock 43, endpoint 90634698371 + 282429536481 z. -/
def route1854 : Chain :=
  ⟨⟨25404854005522, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25404854005522 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 2692065 (mod 8388608): B = 25405514608402 (mod 79164837199872), clock 43, endpoint 90637055147 + 282429536481 z. -/
def route1855 : Chain :=
  ⟨⟨25405514608402, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25405514608402 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 2692351 (mod 8388608): B = 25408213643026 (mod 79164837199872), clock 43, endpoint 30215561420 + 94143178827 z. -/
def route1856 : Chain :=
  ⟨⟨25408213643026, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25408213643026 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 2692471 (mod 8388608): B = 25409346105106 (mod 79164837199872), clock 43, endpoint 815856520016 + 2541865828329 z. -/
def route1857 : Chain :=
  ⟨⟨25409346105106, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25409346105106 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 2692476 (mod 8388608): B = 25409393291026 (mod 79164837199872), clock 43, endpoint 271952678360 + 847288609443 z. -/
def route1858 : Chain :=
  ⟨⟨25409393291026, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25409393291026 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 2692488 (mod 8388608): B = 25409506537234 (mod 79164837199872), clock 43, endpoint 271953890417 + 847288609443 z. -/
def route1859 : Chain :=
  ⟨⟨25409506537234, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25409506537234 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 2692563 (mod 8388608): B = 25410214326034 (mod 79164837199872), clock 43, endpoint 815884397300 + 2541865828329 z. -/
def route1860 : Chain :=
  ⟨⟨25410214326034, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25410214326034 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 2692786 (mod 8388608): B = 25412318818066 (mod 79164837199872), clock 43, endpoint 815951969444 + 2541865828329 z. -/
def route1861 : Chain :=
  ⟨⟨25412318818066, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25412318818066 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 2692859 (mod 8388608): B = 25413007732498 (mod 79164837199872), clock 43, endpoint 271991363150 + 847288609443 z. -/
def route1862 : Chain :=
  ⟨⟨25413007732498, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25413007732498 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 2693215 (mod 8388608): B = 25416367370002 (mod 79164837199872), clock 43, endpoint 10075085957 + 31381059609 z. -/
def route1863 : Chain :=
  ⟨⟨25416367370002, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25416367370002 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 2693483 (mod 8388608): B = 25418896535314 (mod 79164837199872), clock 43, endpoint 90684796691 + 282429536481 z. -/
def route1864 : Chain :=
  ⟨⟨25418896535314, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25418896535314 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 2693648 (mod 8388608): B = 25420453670674 (mod 79164837199872), clock 43, endpoint 272071055837 + 847288609443 z. -/
def route1865 : Chain :=
  ⟨⟨25420453670674, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25420453670674 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 2693970 (mod 8388608): B = 25423492443922 (mod 79164837199872), clock 43, endpoint 90701193116 + 282429536481 z. -/
def route1866 : Chain :=
  ⟨⟨25423492443922, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25423492443922 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 2694022 (mod 8388608): B = 25423983177490 (mod 79164837199872), clock 43, endpoint 30234314621 + 94143178827 z. -/
def route1867 : Chain :=
  ⟨⟨25423983177490, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25423983177490 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 2694399 (mod 8388608): B = 25427540995858 (mod 79164837199872), clock 43, endpoint 10079515199 + 31381059609 z. -/
def route1868 : Chain :=
  ⟨⟨25427540995858, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25427540995858 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 2694401 (mod 8388608): B = 25427559870226 (mod 79164837199872), clock 43, endpoint 90715704119 + 282429536481 z. -/
def route1869 : Chain :=
  ⟨⟨25427559870226, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25427559870226 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 2694406 (mod 8388608): B = 25427607056146 (mod 79164837199872), clock 43, endpoint 30238624154 + 94143178827 z. -/
def route1870 : Chain :=
  ⟨⟨25427607056146, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25427607056146 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 2694907 (mod 8388608): B = 25432335085330 (mod 79164837199872), clock 43, endpoint 816594662162 + 2541865828329 z. -/
def route1871 : Chain :=
  ⟨⟨25432335085330, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25432335085330 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 2694960 (mod 8388608): B = 25432835256082 (mod 79164837199872), clock 43, endpoint 272203573970 + 847288609443 z. -/
def route1872 : Chain :=
  ⟨⟨25432835256082, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25432835256082 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 2695291 (mod 8388608): B = 25435958963986 (mod 79164837199872), clock 43, endpoint 90745668839 + 282429536481 z. -/
def route1873 : Chain :=
  ⟨⟨25435958963986, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25435958963986 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 2695812 (mod 8388608): B = 25440875736850 (mod 79164837199872), clock 43, endpoint 816868889849 + 2541865828329 z. -/
def route1874 : Chain :=
  ⟨⟨25440875736850, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25440875736850 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 2695975 (mod 8388608): B = 25442413997842 (mod 79164837199872), clock 43, endpoint 30256232636 + 94143178827 z. -/
def route1875 : Chain :=
  ⟨⟨25442413997842, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25442413997842 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 2696093 (mod 8388608): B = 25443527585554 (mod 79164837199872), clock 43, endpoint 90772670756 + 282429536481 z. -/
def route1876 : Chain :=
  ⟨⟨25443527585554, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25443527585554 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 2696250 (mod 8388608): B = 25445009223442 (mod 79164837199872), clock 43, endpoint 30259318889 + 94143178827 z. -/
def route1877 : Chain :=
  ⟨⟨25445009223442, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25445009223442 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 2696340 (mod 8388608): B = 25445858570002 (mod 79164837199872), clock 43, endpoint 272342960417 + 847288609443 z. -/
def route1878 : Chain :=
  ⟨⟨25445858570002, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25445858570002 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 2696379 (mod 8388608): B = 25446226620178 (mod 79164837199872), clock 43, endpoint 272346899600 + 847288609443 z. -/
def route1879 : Chain :=
  ⟨⟨25446226620178, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25446226620178 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 2696631 (mod 8388608): B = 25448604790546 (mod 79164837199872), clock 43, endpoint 272372352779 + 847288609443 z. -/
def route1880 : Chain :=
  ⟨⟨25448604790546, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25448604790546 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 2696866 (mod 8388608): B = 25450822528786 (mod 79164837199872), clock 43, endpoint 10088744033 + 31381059609 z. -/
def route1881 : Chain :=
  ⟨⟨25450822528786, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25450822528786 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 2696882 (mod 8388608): B = 25450973523730 (mod 79164837199872), clock 43, endpoint 30266411663 + 94143178827 z. -/
def route1882 : Chain :=
  ⟨⟨25450973523730, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25450973523730 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 2697008 (mod 8388608): B = 25452162608914 (mod 79164837199872), clock 43, endpoint 90803477180 + 282429536481 z. -/
def route1883 : Chain :=
  ⟨⟨25452162608914, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25452162608914 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 2697149 (mod 8388608): B = 25453493251858 (mod 79164837199872), clock 43, endpoint 10089802712 + 31381059609 z. -/
def route1884 : Chain :=
  ⟨⟨25453493251858, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25453493251858 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 2697298 (mod 8388608): B = 25454899392274 (mod 79164837199872), clock 43, endpoint 90813240965 + 282429536481 z. -/
def route1885 : Chain :=
  ⟨⟨25454899392274, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25454899392274 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 2697332 (mod 8388608): B = 25455220256530 (mod 79164837199872), clock 43, endpoint 817329471158 + 2541865828329 z. -/
def route1886 : Chain :=
  ⟨⟨25455220256530, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25455220256530 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 2697741 (mod 8388608): B = 25459080064786 (mod 79164837199872), clock 43, endpoint 10092017333 + 31381059609 z. -/
def route1887 : Chain :=
  ⟨⟨25459080064786, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25459080064786 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 2698026 (mod 8388608): B = 25461769662226 (mod 79164837199872), clock 43, endpoint 30279250478 + 94143178827 z. -/
def route1888 : Chain :=
  ⟨⟨25461769662226, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25461769662226 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 2698371 (mod 8388608): B = 25465025490706 (mod 79164837199872), clock 43, endpoint 272548100909 + 847288609443 z. -/
def route1889 : Chain :=
  ⟨⟨25465025490706, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25465025490706 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 2698513 (mod 8388608): B = 25466365570834 (mod 79164837199872), clock 43, endpoint 30284715953 + 94143178827 z. -/
def route1890 : Chain :=
  ⟨⟨25466365570834, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25466365570834 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 2698822 (mod 8388608): B = 25469281660690 (mod 79164837199872), clock 43, endpoint 90864551339 + 282429536481 z. -/
def route1891 : Chain :=
  ⟨⟨25469281660690, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25469281660690 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 2699027 (mod 8388608): B = 25471216283410 (mod 79164837199872), clock 43, endpoint 90871453325 + 282429536481 z. -/
def route1892 : Chain :=
  ⟨⟨25471216283410, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25471216283410 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 2699364 (mod 8388608): B = 25474396614418 (mod 79164837199872), clock 43, endpoint 90882799517 + 282429536481 z. -/
def route1893 : Chain :=
  ⟨⟨25474396614418, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25474396614418 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 2699470 (mod 8388608): B = 25475396955922 (mod 79164837199872), clock 43, endpoint 90886368350 + 282429536481 z. -/
def route1894 : Chain :=
  ⟨⟨25475396955922, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25475396955922 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 2699627 (mod 8388608): B = 25476878593810 (mod 79164837199872), clock 43, endpoint 30297218087 + 94143178827 z. -/
def route1895 : Chain :=
  ⟨⟨25476878593810, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25476878593810 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 2699678 (mod 8388608): B = 25477359890194 (mod 79164837199872), clock 43, endpoint 272680114016 + 847288609443 z. -/
def route1896 : Chain :=
  ⟨⟨25477359890194, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25477359890194 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 2700184 (mod 8388608): B = 25482135105298 (mod 79164837199872), clock 43, endpoint 30303469154 + 94143178827 z. -/
def route1897 : Chain :=
  ⟨⟨25482135105298, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25482135105298 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 2700313 (mod 8388608): B = 25483352502034 (mod 79164837199872), clock 43, endpoint 10101638963 + 31381059609 z. -/
def route1898 : Chain :=
  ⟨⟨25483352502034, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25483352502034 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 2700443 (mod 8388608): B = 25484579335954 (mod 79164837199872), clock 43, endpoint 90919127531 + 282429536481 z. -/
def route1899 : Chain :=
  ⟨⟨25484579335954, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25484579335954 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 2700502 (mod 8388608): B = 25485136129810 (mod 79164837199872), clock 43, endpoint 272763341867 + 847288609443 z. -/
def route1900 : Chain :=
  ⟨⟨25485136129810, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25485136129810 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 2700706 (mod 8388608): B = 25487061315346 (mod 79164837199872), clock 43, endpoint 30309327425 + 94143178827 z. -/
def route1901 : Chain :=
  ⟨⟨25487061315346, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25487061315346 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 2701001 (mod 8388608): B = 25489845284626 (mod 79164837199872), clock 43, endpoint 90937914401 + 282429536481 z. -/
def route1902 : Chain :=
  ⟨⟨25489845284626, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25489845284626 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 2701191 (mod 8388608): B = 25491638349586 (mod 79164837199872), clock 43, endpoint 272832934088 + 847288609443 z. -/
def route1903 : Chain :=
  ⟨⟨25491638349586, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25491638349586 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 2701719 (mod 8388608): B = 25496621182738 (mod 79164837199872), clock 43, endpoint 90962088185 + 282429536481 z. -/
def route1904 : Chain :=
  ⟨⟨25496621182738, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25496621182738 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 2701910 (mod 8388608): B = 25498423684882 (mod 79164837199872), clock 43, endpoint 272905556447 + 847288609443 z. -/
def route1905 : Chain :=
  ⟨⟨25498423684882, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25498423684882 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 2701994 (mod 8388608): B = 25499216408338 (mod 79164837199872), clock 43, endpoint 30323782316 + 94143178827 z. -/
def route1906 : Chain :=
  ⟨⟨25499216408338, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25499216408338 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 2702713 (mod 8388608): B = 25506001743634 (mod 79164837199872), clock 43, endpoint 10110617156 + 31381059609 z. -/
def route1907 : Chain :=
  ⟨⟨25506001743634, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25506001743634 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 2702783 (mod 8388608): B = 25506662346514 (mod 79164837199872), clock 43, endpoint 10110879020 + 31381059609 z. -/
def route1908 : Chain :=
  ⟨⟨25506662346514, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25506662346514 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 2703318 (mod 8388608): B = 25511711239954 (mod 79164837199872), clock 43, endpoint 30338641226 + 94143178827 z. -/
def route1909 : Chain :=
  ⟨⟨25511711239954, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25511711239954 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 2703386 (mod 8388608): B = 25512352968466 (mod 79164837199872), clock 43, endpoint 30339404372 + 94143178827 z. -/
def route1910 : Chain :=
  ⟨⟨25512352968466, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25512352968466 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 2703483 (mod 8388608): B = 25513268375314 (mod 79164837199872), clock 43, endpoint 91021478933 + 282429536481 z. -/
def route1911 : Chain :=
  ⟨⟨25513268375314, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25513268375314 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 2703561 (mod 8388608): B = 25514004475666 (mod 79164837199872), clock 43, endpoint 30341368352 + 94143178827 z. -/
def route1912 : Chain :=
  ⟨⟨25514004475666, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25514004475666 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 2703751 (mod 8388608): B = 25515797540626 (mod 79164837199872), clock 43, endpoint 91030502018 + 282429536481 z. -/
def route1913 : Chain :=
  ⟨⟨25515797540626, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25515797540626 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 2703945 (mod 8388608): B = 25517628354322 (mod 79164837199872), clock 43, endpoint 30345677885 + 94143178827 z. -/
def route1914 : Chain :=
  ⟨⟨25517628354322, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25517628354322 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 2704311 (mod 8388608): B = 25521082363666 (mod 79164837199872), clock 43, endpoint 91049356226 + 282429536481 z. -/
def route1915 : Chain :=
  ⟨⟨25521082363666, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25521082363666 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 2704464 (mod 8388608): B = 25522526252818 (mod 79164837199872), clock 43, endpoint 273163522385 + 847288609443 z. -/
def route1916 : Chain :=
  ⟨⟨25522526252818, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25522526252818 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 2704500 (mod 8388608): B = 25522865991442 (mod 79164837199872), clock 43, endpoint 30351906506 + 94143178827 z. -/
def route1917 : Chain :=
  ⟨⟨25522865991442, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25522865991442 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 2705006 (mod 8388608): B = 25527641206546 (mod 79164837199872), clock 43, endpoint 819654800744 + 2541865828329 z. -/
def route1918 : Chain :=
  ⟨⟨25527641206546, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25527641206546 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 2705328 (mod 8388608): B = 25530679979794 (mod 79164837199872), clock 43, endpoint 91083596807 + 282429536481 z. -/
def route1919 : Chain :=
  ⟨⟨25530679979794, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25530679979794 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 2705422 (mod 8388608): B = 25531567075090 (mod 79164837199872), clock 43, endpoint 91086761621 + 282429536481 z. -/
def route1920 : Chain :=
  ⟨⟨25531567075090, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25531567075090 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 2705753 (mod 8388608): B = 25534690782994 (mod 79164837199872), clock 43, endpoint 273293717411 + 847288609443 z. -/
def route1921 : Chain :=
  ⟨⟨25534690782994, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25534690782994 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 2706140 (mod 8388608): B = 25538342973202 (mod 79164837199872), clock 43, endpoint 91110935405 + 282429536481 z. -/
def route1922 : Chain :=
  ⟨⟨25538342973202, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25538342973202 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 2706268 (mod 8388608): B = 25539550932754 (mod 79164837199872), clock 43, endpoint 10123916105 + 31381059609 z. -/
def route1923 : Chain :=
  ⟨⟨25539550932754, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25539550932754 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 2706606 (mod 8388608): B = 25542740700946 (mod 79164837199872), clock 43, endpoint 91126624799 + 282429536481 z. -/
def route1924 : Chain :=
  ⟨⟨25542740700946, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25542740700946 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 2707649 (mod 8388608): B = 25552583683858 (mod 79164837199872), clock 43, endpoint 91161740756 + 282429536481 z. -/
def route1925 : Chain :=
  ⟨⟨25552583683858, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25552583683858 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 2708258 (mod 8388608): B = 25558330928914 (mod 79164837199872), clock 43, endpoint 273546734114 + 847288609443 z. -/
def route1926 : Chain :=
  ⟨⟨25558330928914, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25558330928914 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 2708283 (mod 8388608): B = 25558566858514 (mod 79164837199872), clock 43, endpoint 10131454046 + 31381059609 z. -/
def route1927 : Chain :=
  ⟨⟨25558566858514, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25558566858514 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 2708923 (mod 8388608): B = 25564606656274 (mod 79164837199872), clock 43, endpoint 30401544692 + 94143178827 z. -/
def route1928 : Chain :=
  ⟨⟨25564606656274, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25564606656274 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 2709550 (mod 8388608): B = 25570523770642 (mod 79164837199872), clock 43, endpoint 30408581351 + 94143178827 z. -/
def route1929 : Chain :=
  ⟨⟨25570523770642, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25570523770642 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 2709582 (mod 8388608): B = 25570825760530 (mod 79164837199872), clock 43, endpoint 273680464304 + 847288609443 z. -/
def route1930 : Chain :=
  ⟨⟨25570825760530, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25570825760530 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 2709639 (mod 8388608): B = 25571363680018 (mod 79164837199872), clock 43, endpoint 91228740527 + 282429536481 z. -/
def route1931 : Chain :=
  ⟨⟨25571363680018, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25571363680018 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 2710651 (mod 8388608): B = 25580914110226 (mod 79164837199872), clock 43, endpoint 10140312530 + 31381059609 z. -/
def route1932 : Chain :=
  ⟨⟨25580914110226, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25580914110226 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 2711759 (mod 8388608): B = 25591370510098 (mod 79164837199872), clock 43, endpoint 91300117160 + 282429536481 z. -/
def route1933 : Chain :=
  ⟨⟨25591370510098, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25591370510098 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 2712259 (mod 8388608): B = 25596089102098 (mod 79164837199872), clock 43, endpoint 91316951270 + 282429536481 z. -/
def route1934 : Chain :=
  ⟨⟨25596089102098, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25596089102098 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 2712368 (mod 8388608): B = 25597117755154 (mod 79164837199872), clock 43, endpoint 30440207036 + 94143178827 z. -/
def route1935 : Chain :=
  ⟨⟨25597117755154, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25597117755154 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 2712452 (mod 8388608): B = 25597910478610 (mod 79164837199872), clock 43, endpoint 821911043135 + 2541865828329 z. -/
def route1936 : Chain :=
  ⟨⟨25597910478610, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25597910478610 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 2712787 (mod 8388608): B = 25601071935250 (mod 79164837199872), clock 43, endpoint 30444909365 + 94143178827 z. -/
def route1937 : Chain :=
  ⟨⟨25601071935250, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25601071935250 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 2712905 (mod 8388608): B = 25602185522962 (mod 79164837199872), clock 43, endpoint 822048308489 + 2541865828329 z. -/
def route1938 : Chain :=
  ⟨⟨25602185522962, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25602185522962 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 2713161 (mod 8388608): B = 25604601442066 (mod 79164837199872), clock 43, endpoint 91347320009 + 282429536481 z. -/
def route1939 : Chain :=
  ⟨⟨25604601442066, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25604601442066 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 2713226 (mod 8388608): B = 25605214859026 (mod 79164837199872), clock 43, endpoint 10149945383 + 31381059609 z. -/
def route1940 : Chain :=
  ⟨⟨25605214859026, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25605214859026 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 2713586 (mod 8388608): B = 25608612245266 (mod 79164837199872), clock 43, endpoint 30453876335 + 94143178827 z. -/
def route1941 : Chain :=
  ⟨⟨25608612245266, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25608612245266 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 2714039 (mod 8388608): B = 25612887289618 (mod 79164837199872), clock 43, endpoint 30458960237 + 94143178827 z. -/
def route1942 : Chain :=
  ⟨⟨25612887289618, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25612887289618 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 2714576 (mod 8388608): B = 25617955057426 (mod 79164837199872), clock 43, endpoint 822554644916 + 2541865828329 z. -/
def route1943 : Chain :=
  ⟨⟨25617955057426, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25617955057426 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 2715632 (mod 8388608): B = 25627920723730 (mod 79164837199872), clock 43, endpoint 91430514191 + 282429536481 z. -/
def route1944 : Chain :=
  ⟨⟨25627920723730, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25627920723730 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 2715642 (mod 8388608): B = 25628015095570 (mod 79164837199872), clock 43, endpoint 30476950292 + 94143178827 z. -/
def route1945 : Chain :=
  ⟨⟨25628015095570, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25628015095570 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 2715667 (mod 8388608): B = 25628251025170 (mod 79164837199872), clock 43, endpoint 91431692579 + 282429536481 z. -/
def route1946 : Chain :=
  ⟨⟨25628251025170, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25628251025170 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 2716292 (mod 8388608): B = 25634149265170 (mod 79164837199872), clock 43, endpoint 274358205656 + 847288609443 z. -/
def route1947 : Chain :=
  ⟨⟨25634149265170, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25634149265170 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 2716450 (mod 8388608): B = 25635640340242 (mod 79164837199872), clock 43, endpoint 274374164396 + 847288609443 z. -/
def route1948 : Chain :=
  ⟨⟨25635640340242, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25635640340242 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 2716526 (mod 8388608): B = 25636357566226 (mod 79164837199872), clock 43, endpoint 91460613584 + 282429536481 z. -/
def route1949 : Chain :=
  ⟨⟨25636357566226, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25636357566226 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 2717313 (mod 8388608): B = 25643784630034 (mod 79164837199872), clock 43, endpoint 30495703493 + 94143178827 z. -/
def route1950 : Chain :=
  ⟨⟨25643784630034, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25643784630034 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 2717406 (mod 8388608): B = 25644662288146 (mod 79164837199872), clock 43, endpoint 274470724862 + 847288609443 z. -/
def route1951 : Chain :=
  ⟨⟨25644662288146, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25644662288146 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 2718324 (mod 8388608): B = 25653325623058 (mod 79164837199872), clock 43, endpoint 91521149051 + 282429536481 z. -/
def route1952 : Chain :=
  ⟨⟨25653325623058, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25653325623058 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 2718379 (mod 8388608): B = 25653844668178 (mod 79164837199872), clock 43, endpoint 10169222312 + 31381059609 z. -/
def route1953 : Chain :=
  ⟨⟨25653844668178, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25653844668178 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 2718424 (mod 8388608): B = 25654269341458 (mod 79164837199872), clock 43, endpoint 274573547624 + 847288609443 z. -/
def route1954 : Chain :=
  ⟨⟨25654269341458, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25654269341458 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 2718754 (mod 8388608): B = 25657383612178 (mod 79164837199872), clock 43, endpoint 91535626388 + 282429536481 z. -/
def route1955 : Chain :=
  ⟨⟨25657383612178, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25657383612178 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 2719421 (mod 8388608): B = 25663678213906 (mod 79164837199872), clock 43, endpoint 274674249281 + 847288609443 z. -/
def route1956 : Chain :=
  ⟨⟨25663678213906, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25663678213906 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 2719574 (mod 8388608): B = 25665122103058 (mod 79164837199872), clock 43, endpoint 30521078111 + 94143178827 z. -/
def route1957 : Chain :=
  ⟨⟨25665122103058, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25665122103058 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 2719741 (mod 8388608): B = 25666698112786 (mod 79164837199872), clock 43, endpoint 10174317437 + 31381059609 z. -/
def route1958 : Chain :=
  ⟨⟨25666698112786, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25666698112786 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 2720122 (mod 8388608): B = 25670293679890 (mod 79164837199872), clock 43, endpoint 3391914242 + 10460353203 z. -/
def route1959 : Chain :=
  ⟨⟨25670293679890, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25670293679890 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 2720201 (mod 8388608): B = 25671039217426 (mod 79164837199872), clock 43, endpoint 30528114770 + 94143178827 z. -/
def route1960 : Chain :=
  ⟨⟨25671039217426, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25671039217426 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 2720235 (mod 8388608): B = 25671360081682 (mod 79164837199872), clock 43, endpoint 30528496343 + 94143178827 z. -/
def route1961 : Chain :=
  ⟨⟨25671360081682, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25671360081682 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 2720781 (mod 8388608): B = 25676512784146 (mod 79164837199872), clock 43, endpoint 3392735996 + 10460353203 z. -/
def route1962 : Chain :=
  ⟨⟨25676512784146, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25676512784146 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 2721001 (mod 8388608): B = 25678588964626 (mod 79164837199872), clock 43, endpoint 10179030989 + 31381059609 z. -/
def route1963 : Chain :=
  ⟨⟨25678588964626, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25678588964626 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 2721648 (mod 8388608): B = 25684694822674 (mod 79164837199872), clock 43, endpoint 274899186686 + 847288609443 z. -/
def route1964 : Chain :=
  ⟨⟨25684694822674, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25684694822674 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 2721712 (mod 8388608): B = 25685298802450 (mod 79164837199872), clock 43, endpoint 824716952957 + 2541865828329 z. -/
def route1965 : Chain :=
  ⟨⟨25685298802450, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25685298802450 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 2721724 (mod 8388608): B = 25685412048658 (mod 79164837199872), clock 43, endpoint 91635621014 + 282429536481 z. -/
def route1966 : Chain :=
  ⟨⟨25685412048658, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25685412048658 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 2721747 (mod 8388608): B = 25685629103890 (mod 79164837199872), clock 43, endpoint 824727558449 + 2541865828329 z. -/
def route1967 : Chain :=
  ⟨⟨25685629103890, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25685629103890 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 2722418 (mod 8388608): B = 25691961454354 (mod 79164837199872), clock 43, endpoint 10184331863 + 31381059609 z. -/
def route1968 : Chain :=
  ⟨⟨25691961454354, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25691961454354 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 2722455 (mod 8388608): B = 25692310630162 (mod 79164837199872), clock 43, endpoint 91660232486 + 282429536481 z. -/
def route1969 : Chain :=
  ⟨⟨25692310630162, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25692310630162 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 2723010 (mod 8388608): B = 25697548267282 (mod 79164837199872), clock 43, endpoint 10186546484 + 31381059609 z. -/
def route1970 : Chain :=
  ⟨⟨25697548267282, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25697548267282 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 2723284 (mod 8388608): B = 25700134055698 (mod 79164837199872), clock 43, endpoint 275064430331 + 847288609443 z. -/
def route1971 : Chain :=
  ⟨⟨25700134055698, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25700134055698 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 2723556 (mod 8388608): B = 25702700969746 (mod 79164837199872), clock 43, endpoint 275091903602 + 847288609443 z. -/
def route1972 : Chain :=
  ⟨⟨25702700969746, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25702700969746 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 2724029 (mod 8388608): B = 25707164757778 (mod 79164837199872), clock 43, endpoint 275139678818 + 847288609443 z. -/
def route1973 : Chain :=
  ⟨⟨25707164757778, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25707164757778 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 2724169 (mod 8388608): B = 25708485963538 (mod 79164837199872), clock 43, endpoint 30572646608 + 94143178827 z. -/
def route1974 : Chain :=
  ⟨⟨25708485963538, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25708485963538 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 2724462 (mod 8388608): B = 25711251058450 (mod 79164837199872), clock 43, endpoint 825550241510 + 2541865828329 z. -/
def route1975 : Chain :=
  ⟨⟨25711251058450, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25711251058450 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 2725178 (mod 8388608): B = 25718008082194 (mod 79164837199872), clock 43, endpoint 30583970354 + 94143178827 z. -/
def route1976 : Chain :=
  ⟨⟨25718008082194, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25718008082194 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 2725728 (mod 8388608): B = 25723198533394 (mod 79164837199872), clock 43, endpoint 10196714288 + 31381059609 z. -/
def route1977 : Chain :=
  ⟨⟨25723198533394, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25723198533394 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 2725961 (mod 8388608): B = 25725397397266 (mod 79164837199872), clock 43, endpoint 91778273282 + 282429536481 z. -/
def route1978 : Chain :=
  ⟨⟨25725397397266, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25725397397266 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 2726673 (mod 8388608): B = 25732116672274 (mod 79164837199872), clock 43, endpoint 275406735170 + 847288609443 z. -/
def route1979 : Chain :=
  ⟨⟨25732116672274, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25732116672274 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 2726710 (mod 8388608): B = 25732465848082 (mod 79164837199872), clock 43, endpoint 30601163594 + 94143178827 z. -/
def route1980 : Chain :=
  ⟨⟨25732465848082, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25732465848082 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 2727418 (mod 8388608): B = 25739147374354 (mod 79164837199872), clock 43, endpoint 30609109298 + 94143178827 z. -/
def route1981 : Chain :=
  ⟨⟨25739147374354, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25739147374354 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 2727457 (mod 8388608): B = 25739515424530 (mod 79164837199872), clock 43, endpoint 91828640945 + 282429536481 z. -/
def route1982 : Chain :=
  ⟨⟨25739515424530, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25739515424530 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 2727758 (mod 8388608): B = 25742356016914 (mod 79164837199872), clock 43, endpoint 91838775080 + 282429536481 z. -/
def route1983 : Chain :=
  ⟨⟨25742356016914, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25742356016914 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 2727792 (mod 8388608): B = 25742676881170 (mod 79164837199872), clock 43, endpoint 826559278193 + 2541865828329 z. -/
def route1984 : Chain :=
  ⟨⟨25742676881170, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25742676881170 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 2727885 (mod 8388608): B = 25743554539282 (mod 79164837199872), clock 43, endpoint 3401594480 + 10460353203 z. -/
def route1985 : Chain :=
  ⟨⟨25743554539282, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25743554539282 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 2727894 (mod 8388608): B = 25743639473938 (mod 79164837199872), clock 43, endpoint 30614451320 + 94143178827 z. -/
def route1986 : Chain :=
  ⟨⟨25743639473938, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25743639473938 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 2728048 (mod 8388608): B = 25745092800274 (mod 79164837199872), clock 43, endpoint 91848538865 + 282429536481 z. -/
def route1987 : Chain :=
  ⟨⟨25745092800274, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25745092800274 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 2728799 (mod 8388608): B = 25752180125458 (mod 79164837199872), clock 43, endpoint 30624607901 + 94143178827 z. -/
def route1988 : Chain :=
  ⟨⟨25752180125458, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25752180125458 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 2729028 (mod 8388608): B = 25754341240594 (mod 79164837199872), clock 43, endpoint 275644601174 + 847288609443 z. -/
def route1989 : Chain :=
  ⟨⟨25754341240594, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25754341240594 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 2729313 (mod 8388608): B = 25757030838034 (mod 79164837199872), clock 43, endpoint 91891129169 + 282429536481 z. -/
def route1990 : Chain :=
  ⟨⟨25757030838034, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25757030838034 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 2730388 (mod 8388608): B = 25767175810834 (mod 79164837199872), clock 43, endpoint 10214146946 + 31381059609 z. -/
def route1991 : Chain :=
  ⟨⟨25767175810834, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25767175810834 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 2730416 (mod 8388608): B = 25767440051986 (mod 79164837199872), clock 43, endpoint 91928265221 + 282429536481 z. -/
def route1992 : Chain :=
  ⟨⟨25767440051986, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25767440051986 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 2730474 (mod 8388608): B = 25767987408658 (mod 79164837199872), clock 43, endpoint 30643405994 + 94143178827 z. -/
def route1993 : Chain :=
  ⟨⟨25767987408658, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25767987408658 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 2730679 (mod 8388608): B = 25769922031378 (mod 79164837199872), clock 43, endpoint 30645706655 + 94143178827 z. -/
def route1994 : Chain :=
  ⟨⟨25769922031378, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25769922031378 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 2730703 (mod 8388608): B = 25770148523794 (mod 79164837199872), clock 43, endpoint 10215325334 + 31381059609 z. -/
def route1995 : Chain :=
  ⟨⟨25770148523794, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25770148523794 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 2731316 (mod 8388608): B = 25775933517586 (mod 79164837199872), clock 43, endpoint 827627099597 + 2541865828329 z. -/
def route1996 : Chain :=
  ⟨⟨25775933517586, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25775933517586 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 2731460 (mod 8388608): B = 25777292472082 (mod 79164837199872), clock 43, endpoint 91963414847 + 282429536481 z. -/
def route1997 : Chain :=
  ⟨⟨25777292472082, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25777292472082 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 2731620 (mod 8388608): B = 25778802421522 (mod 79164837199872), clock 43, endpoint 30656267255 + 94143178827 z. -/
def route1998 : Chain :=
  ⟨⟨25778802421522, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25778802421522 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 2731719 (mod 8388608): B = 25779736702738 (mod 79164837199872), clock 43, endpoint 91972134917 + 282429536481 z. -/
def route1999 : Chain :=
  ⟨⟨25779736702738, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25779736702738 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 2731825 (mod 8388608): B = 25780737044242 (mod 79164837199872), clock 43, endpoint 1135502516 + 3486784401 z. -/
def route2000 : Chain :=
  ⟨⟨25780737044242, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25780737044242 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 2731836 (mod 8388608): B = 25780840853266 (mod 79164837199872), clock 43, endpoint 275928222296 + 847288609443 z. -/
def route2001 : Chain :=
  ⟨⟨25780840853266, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25780840853266 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 2732306 (mod 8388608): B = 25785276329746 (mod 79164837199872), clock 43, endpoint 3407107340 + 10460353203 z. -/
def route2002 : Chain :=
  ⟨⟨25785276329746, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25785276329746 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 2732435 (mod 8388608): B = 25786493726482 (mod 79164837199872), clock 43, endpoint 91996241366 + 282429536481 z. -/
def route2003 : Chain :=
  ⟨⟨25786493726482, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25786493726482 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 2732609 (mod 8388608): B = 25788135796498 (mod 79164837199872), clock 43, endpoint 92002099637 + 282429536481 z. -/
def route2004 : Chain :=
  ⟨⟨25788135796498, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25788135796498 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 2732968 (mod 8388608): B = 25791523745554 (mod 79164837199872), clock 43, endpoint 92014186529 + 282429536481 z. -/
def route2005 : Chain :=
  ⟨⟨25791523745554, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25791523745554 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 2733166 (mod 8388608): B = 25793392307986 (mod 79164837199872), clock 43, endpoint 92020852838 + 282429536481 z. -/
def route2006 : Chain :=
  ⟨⟨25793392307986, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25793392307986 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 2733213 (mod 8388608): B = 25793835855634 (mod 79164837199872), clock 43, endpoint 3408238343 + 10460353203 z. -/
def route2007 : Chain :=
  ⟨⟨25793835855634, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25793835855634 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 2733464 (mod 8388608): B = 25796204588818 (mod 79164837199872), clock 43, endpoint 30676961990 + 94143178827 z. -/
def route2008 : Chain :=
  ⟨⟨25796204588818, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25796204588818 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 2733544 (mod 8388608): B = 25796959563538 (mod 79164837199872), clock 43, endpoint 828302214833 + 2541865828329 z. -/
def route2009 : Chain :=
  ⟨⟨25796959563538, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25796959563538 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 2733905 (mod 8388608): B = 25800366386962 (mod 79164837199872), clock 43, endpoint 10227303740 + 31381059609 z. -/
def route2010 : Chain :=
  ⟨⟨25800366386962, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25800366386962 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 2734666 (mod 8388608): B = 25807548083986 (mod 79164837199872), clock 43, endpoint 92071355177 + 282429536481 z. -/
def route2011 : Chain :=
  ⟨⟨25807548083986, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25807548083986 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 2734802 (mod 8388608): B = 25808831541010 (mod 79164837199872), clock 43, endpoint 92075934053 + 282429536481 z. -/
def route2012 : Chain :=
  ⟨⟨25808831541010, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25808831541010 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 2734960 (mod 8388608): B = 25810322616082 (mod 79164837199872), clock 43, endpoint 30693751211 + 94143178827 z. -/
def route2013 : Chain :=
  ⟨⟨25810322616082, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25810322616082 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 2734995 (mod 8388608): B = 25810652917522 (mod 79164837199872), clock 43, endpoint 30694144007 + 94143178827 z. -/
def route2014 : Chain :=
  ⟨⟨25810652917522, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25810652917522 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 2735116 (mod 8388608): B = 25811794816786 (mod 79164837199872), clock 43, endpoint 276259517624 + 847288609443 z. -/
def route2015 : Chain :=
  ⟨⟨25811794816786, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25811794816786 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 2735120 (mod 8388608): B = 25811832565522 (mod 79164837199872), clock 43, endpoint 276259921643 + 847288609443 z. -/
def route2016 : Chain :=
  ⟨⟨25811832565522, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25811832565522 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 2735266 (mod 8388608): B = 25813210394386 (mod 79164837199872), clock 43, endpoint 92091556109 + 282429536481 z. -/
def route2017 : Chain :=
  ⟨⟨25813210394386, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25813210394386 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 2735506 (mod 8388608): B = 25815475318546 (mod 79164837199872), clock 43, endpoint 10233292943 + 31381059609 z. -/
def route2018 : Chain :=
  ⟨⟨25815475318546, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25815475318546 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 2735552 (mod 8388608): B = 25815909429010 (mod 79164837199872), clock 43, endpoint 30700395074 + 94143178827 z. -/
def route2019 : Chain :=
  ⟨⟨25815909429010, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25815909429010 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 2735602 (mod 8388608): B = 25816381288210 (mod 79164837199872), clock 43, endpoint 828925817690 + 2541865828329 z. -/
def route2020 : Chain :=
  ⟨⟨25816381288210, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25816381288210 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 2735786 (mod 8388608): B = 25818117730066 (mod 79164837199872), clock 43, endpoint 10234340399 + 31381059609 z. -/
def route2021 : Chain :=
  ⟨⟨25818117730066, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25818117730066 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 2736275 (mod 8388608): B = 25822732513042 (mod 79164837199872), clock 43, endpoint 92125527347 + 282429536481 z. -/
def route2022 : Chain :=
  ⟨⟨25822732513042, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25822732513042 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 2736353 (mod 8388608): B = 25823468613394 (mod 79164837199872), clock 43, endpoint 30709384490 + 94143178827 z. -/
def route2023 : Chain :=
  ⟨⟨25823468613394, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25823468613394 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 2736585 (mod 8388608): B = 25825658040082 (mod 79164837199872), clock 43, endpoint 10237329389 + 31381059609 z. -/
def route2024 : Chain :=
  ⟨⟨25825658040082, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25825658040082 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 2736938 (mod 8388608): B = 25828989366034 (mod 79164837199872), clock 43, endpoint 10238649932 + 31381059609 z. -/
def route2025 : Chain :=
  ⟨⟨25828989366034, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25828989366034 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 2737540 (mod 8388608): B = 25834670550802 (mod 79164837199872), clock 43, endpoint 30722705885 + 94143178827 z. -/
def route2026 : Chain :=
  ⟨⟨25834670550802, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25834670550802 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 2737598 (mod 8388608): B = 25835217907474 (mod 79164837199872), clock 43, endpoint 92170070408 + 282429536481 z. -/
def route2027 : Chain :=
  ⟨⟨25835217907474, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25835217907474 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 2737954 (mod 8388608): B = 25838577544978 (mod 79164837199872), clock 43, endpoint 30727352099 + 94143178827 z. -/
def route2028 : Chain :=
  ⟨⟨25838577544978, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25838577544978 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 2738049 (mod 8388608): B = 25839474077458 (mod 79164837199872), clock 43, endpoint 10242806087 + 31381059609 z. -/
def route2029 : Chain :=
  ⟨⟨25839474077458, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25839474077458 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 2738121 (mod 8388608): B = 25840153554706 (mod 79164837199872), clock 43, endpoint 92187678890 + 282429536481 z. -/
def route2030 : Chain :=
  ⟨⟨25840153554706, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25840153554706 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 2738337 (mod 8388608): B = 25842191986450 (mod 79164837199872), clock 43, endpoint 30731650409 + 94143178827 z. -/
def route2031 : Chain :=
  ⟨⟨25842191986450, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25842191986450 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 2739335 (mod 8388608): B = 25851610296082 (mod 79164837199872), clock 43, endpoint 10247616902 + 31381059609 z. -/
def route2032 : Chain :=
  ⟨⟨25851610296082, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25851610296082 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 2739516 (mod 8388608): B = 25853318426386 (mod 79164837199872), clock 43, endpoint 830111814557 + 2541865828329 z. -/
def route2033 : Chain :=
  ⟨⟨25853318426386, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25853318426386 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 2739679 (mod 8388608): B = 25854856687378 (mod 79164837199872), clock 43, endpoint 92240133986 + 282429536481 z. -/
def route2034 : Chain :=
  ⟨⟨25854856687378, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25854856687378 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 2739745 (mod 8388608): B = 25855479541522 (mod 79164837199872), clock 43, endpoint 92242356086 + 282429536481 z. -/
def route2035 : Chain :=
  ⟨⟨25855479541522, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25855479541522 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 2740010 (mod 8388608): B = 25857980395282 (mod 79164837199872), clock 43, endpoint 30750426056 + 94143178827 z. -/
def route2036 : Chain :=
  ⟨⟨25857980395282, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25857980395282 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 2740061 (mod 8388608): B = 25858461691666 (mod 79164837199872), clock 43, endpoint 92252995247 + 282429536481 z. -/
def route2037 : Chain :=
  ⟨⟨25858461691666, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25858461691666 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 2740241 (mod 8388608): B = 25860160384786 (mod 79164837199872), clock 43, endpoint 3417002057 + 10460353203 z. -/
def route2038 : Chain :=
  ⟨⟨25860160384786, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25860160384786 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 2740489 (mod 8388608): B = 25862500806418 (mod 79164837199872), clock 43, endpoint 3417311306 + 10460353203 z. -/
def route2039 : Chain :=
  ⟨⟨25862500806418, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25862500806418 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 2741462 (mod 8388608): B = 25871683186450 (mod 79164837199872), clock 43, endpoint 92300164427 + 282429536481 z. -/
def route2040 : Chain :=
  ⟨⟨25871683186450, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25871683186450 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 2741486 (mod 8388608): B = 25871909678866 (mod 79164837199872), clock 43, endpoint 92300972465 + 282429536481 z. -/
def route2041 : Chain :=
  ⟨⟨25871909678866, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25871909678866 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 2741961 (mod 8388608): B = 25876392341266 (mod 79164837199872), clock 43, endpoint 30772321625 + 94143178827 z. -/
def route2042 : Chain :=
  ⟨⟨25876392341266, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25876392341266 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 2742190 (mod 8388608): B = 25878553456402 (mod 79164837199872), clock 43, endpoint 10258297211 + 31381059609 z. -/
def route2043 : Chain :=
  ⟨⟨25878553456402, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25878553456402 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 2742286 (mod 8388608): B = 25879459426066 (mod 79164837199872), clock 43, endpoint 830951163398 + 2541865828329 z. -/
def route2044 : Chain :=
  ⟨⟨25879459426066, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25879459426066 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 2742553 (mod 8388608): B = 25881979154194 (mod 79164837199872), clock 43, endpoint 30778965488 + 94143178827 z. -/
def route2045 : Chain :=
  ⟨⟨25881979154194, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25881979154194 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 2742781 (mod 8388608): B = 25884130832146 (mod 79164837199872), clock 43, endpoint 3420169364 + 10460353203 z. -/
def route2046 : Chain :=
  ⟨⟨25884130832146, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25884130832146 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 2743315 (mod 8388608): B = 25889170288402 (mod 79164837199872), clock 43, endpoint 30787517216 + 94143178827 z. -/
def route2047 : Chain :=
  ⟨⟨25889170288402, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25889170288402 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 2743318 (mod 8388608): B = 25889198599954 (mod 79164837199872), clock 43, endpoint 831263873861 + 2541865828329 z. -/
def route2048 : Chain :=
  ⟨⟨25889198599954, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25889198599954 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 2743329 (mod 8388608): B = 25889302408978 (mod 79164837199872), clock 43, endpoint 277089069005 + 847288609443 z. -/
def route2049 : Chain :=
  ⟨⟨25889302408978, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25889302408978 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 2743342 (mod 8388608): B = 25889425092370 (mod 79164837199872), clock 43, endpoint 92363460689 + 282429536481 z. -/
def route2050 : Chain :=
  ⟨⟨25889425092370, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25889425092370 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 2743524 (mod 8388608): B = 25891142659858 (mod 79164837199872), clock 43, endpoint 30789862769 + 94143178827 z. -/
def route2051 : Chain :=
  ⟨⟨25891142659858, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25891142659858 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 2744138 (mod 8388608): B = 25896937090834 (mod 79164837199872), clock 43, endpoint 92390260601 + 282429536481 z. -/
def route2052 : Chain :=
  ⟨⟨25896937090834, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25896937090834 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 2744350 (mod 8388608): B = 25898937773842 (mod 79164837199872), clock 43, endpoint 277192194776 + 847288609443 z. -/
def route2053 : Chain :=
  ⟨⟨25898937773842, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25898937773842 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 2744482 (mod 8388608): B = 25900183482130 (mod 79164837199872), clock 43, endpoint 92401842467 + 282429536481 z. -/
def route2054 : Chain :=
  ⟨⟨25900183482130, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25900183482130 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 2744595 (mod 8388608): B = 25901249883922 (mod 79164837199872), clock 43, endpoint 92405646974 + 282429536481 z. -/
def route2055 : Chain :=
  ⟨⟨25901249883922, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25901249883922 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 2744688 (mod 8388608): B = 25902127542034 (mod 79164837199872), clock 43, endpoint 92408778119 + 282429536481 z. -/
def route2056 : Chain :=
  ⟨⟨25902127542034, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25902127542034 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 2744723 (mod 8388608): B = 25902457843474 (mod 79164837199872), clock 43, endpoint 92409956507 + 282429536481 z. -/
def route2057 : Chain :=
  ⟨⟨25902457843474, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25902457843474 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 2744905 (mod 8388608): B = 25904175410962 (mod 79164837199872), clock 43, endpoint 10268453792 + 31381059609 z. -/
def route2058 : Chain :=
  ⟨⟨25904175410962, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25904175410962 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 2745103 (mod 8388608): B = 25906043973394 (mod 79164837199872), clock 43, endpoint 30807583478 + 94143178827 z. -/
def route2059 : Chain :=
  ⟨⟨25906043973394, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25906043973394 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 2745152 (mod 8388608): B = 25906506395410 (mod 79164837199872), clock 43, endpoint 92424400175 + 282429536481 z. -/
def route2060 : Chain :=
  ⟨⟨25906506395410, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25906506395410 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 2745341 (mod 8388608): B = 25908290023186 (mod 79164837199872), clock 43, endpoint 30810254492 + 94143178827 z. -/
def route2061 : Chain :=
  ⟨⟨25908290023186, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25908290023186 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 2745348 (mod 8388608): B = 25908356083474 (mod 79164837199872), clock 43, endpoint 277292997440 + 847288609443 z. -/
def route2062 : Chain :=
  ⟨⟨25908356083474, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25908356083474 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 2745385 (mod 8388608): B = 25908705259282 (mod 79164837199872), clock 43, endpoint 92432244872 + 282429536481 z. -/
def route2063 : Chain :=
  ⟨⟨25908705259282, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25908705259282 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 2745402 (mod 8388608): B = 25908865691410 (mod 79164837199872), clock 43, endpoint 277298451695 + 847288609443 z. -/
def route2064 : Chain :=
  ⟨⟨25908865691410, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25908865691410 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 2745513 (mod 8388608): B = 25909913218834 (mod 79164837199872), clock 43, endpoint 30812184803 + 94143178827 z. -/
def route2065 : Chain :=
  ⟨⟨25909913218834, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25909913218834 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 2746786 (mod 8388608): B = 25921926754066 (mod 79164837199872), clock 43, endpoint 277438242161 + 847288609443 z. -/
def route2066 : Chain :=
  ⟨⟨25921926754066, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25921926754066 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 2746993 (mod 8388608): B = 25923880251154 (mod 79164837199872), clock 43, endpoint 10276264820 + 31381059609 z. -/
def route2067 : Chain :=
  ⟨⟨25923880251154, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25923880251154 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 2747202 (mod 8388608): B = 25925852622610 (mod 79164837199872), clock 43, endpoint 3425682224 + 10460353203 z. -/
def route2068 : Chain :=
  ⟨⟨25925852622610, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25925852622610 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 2747709 (mod 8388608): B = 25930637274898 (mod 79164837199872), clock 43, endpoint 30836829944 + 94143178827 z. -/
def route2069 : Chain :=
  ⟨⟨25930637274898, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25930637274898 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 2747937 (mod 8388608): B = 25932788952850 (mod 79164837199872), clock 43, endpoint 92518166180 + 282429536481 z. -/
def route2070 : Chain :=
  ⟨⟨25932788952850, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25932788952850 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 2749040 (mod 8388608): B = 25943198166802 (mod 79164837199872), clock 43, endpoint 92555302232 + 282429536481 z. -/
def route2071 : Chain :=
  ⟨⟨25943198166802, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25943198166802 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 2749184 (mod 8388608): B = 25944557121298 (mod 79164837199872), clock 43, endpoint 277680451367 + 847288609443 z. -/
def route2072 : Chain :=
  ⟨⟨25944557121298, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25944557121298 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 2749524 (mod 8388608): B = 25947765763858 (mod 79164837199872), clock 43, endpoint 277714792955 + 847288609443 z. -/
def route2073 : Chain :=
  ⟨⟨25947765763858, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25947765763858 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 2749609 (mod 8388608): B = 25948567924498 (mod 79164837199872), clock 43, endpoint 10286051051 + 31381059609 z. -/
def route2074 : Chain :=
  ⟨⟨25948567924498, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25948567924498 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 2749648 (mod 8388608): B = 25948935974674 (mod 79164837199872), clock 43, endpoint 2499545857817 + 7625597484987 z. -/
def route2075 : Chain :=
  ⟨⟨25948935974674, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25948935974674 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 2749762 (mod 8388608): B = 25950011813650 (mod 79164837199872), clock 43, endpoint 30859870232 + 94143178827 z. -/
def route2076 : Chain :=
  ⟨⟨25950011813650, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25950011813650 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 2749848 (mod 8388608): B = 25950823411474 (mod 79164837199872), clock 43, endpoint 10286945129 + 31381059609 z. -/
def route2077 : Chain :=
  ⟨⟨25950823411474, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25950823411474 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 2749931 (mod 8388608): B = 25951606697746 (mod 79164837199872), clock 43, endpoint 30861766874 + 94143178827 z. -/
def route2078 : Chain :=
  ⟨⟨25951606697746, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25951606697746 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 2750063 (mod 8388608): B = 25952852406034 (mod 79164837199872), clock 43, endpoint 1143083270 + 3486784401 z. -/
def route2079 : Chain :=
  ⟨⟨25952852406034, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25952852406034 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 2750103 (mod 8388608): B = 25953229893394 (mod 79164837199872), clock 43, endpoint 30863697185 + 94143178827 z. -/
def route2080 : Chain :=
  ⟨⟨25953229893394, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25953229893394 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 2750354 (mod 8388608): B = 25955598626578 (mod 79164837199872), clock 43, endpoint 30866514095 + 94143178827 z. -/
def route2081 : Chain :=
  ⟨⟨25955598626578, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25955598626578 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 2750450 (mod 8388608): B = 25956504596242 (mod 79164837199872), clock 43, endpoint 277808323286 + 847288609443 z. -/
def route2082 : Chain :=
  ⟨⟨25956504596242, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25956504596242 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 2750455 (mod 8388608): B = 25956551782162 (mod 79164837199872), clock 43, endpoint 92602942769 + 282429536481 z. -/
def route2083 : Chain :=
  ⟨⟨25956551782162, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25956551782162 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 2750464 (mod 8388608): B = 25956636716818 (mod 79164837199872), clock 43, endpoint 277809737348 + 847288609443 z. -/
def route2084 : Chain :=
  ⟨⟨25956636716818, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25956636716818 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 2750640 (mod 8388608): B = 25958297661202 (mod 79164837199872), clock 43, endpoint 833482542512 + 2541865828329 z. -/
def route2085 : Chain :=
  ⟨⟨25958297661202, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25958297661202 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 2750669 (mod 8388608): B = 25958571339538 (mod 79164837199872), clock 43, endpoint 30870049259 + 94143178827 z. -/
def route2086 : Chain :=
  ⟨⟨25958571339538, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25958571339538 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 2750816 (mod 8388608): B = 25959958605586 (mod 79164837199872), clock 43, endpoint 92615096999 + 282429536481 z. -/
def route2087 : Chain :=
  ⟨⟨25959958605586, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25959958605586 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 2750867 (mod 8388608): B = 25960439901970 (mod 79164837199872), clock 43, endpoint 277850442233 + 847288609443 z. -/
def route2088 : Chain :=
  ⟨⟨25960439901970, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25960439901970 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 2751069 (mod 8388608): B = 25962346213138 (mod 79164837199872), clock 43, endpoint 3430504262 + 10460353203 z. -/
def route2089 : Chain :=
  ⟨⟨25962346213138, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25962346213138 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 2751079 (mod 8388608): B = 25962440584978 (mod 79164837199872), clock 43, endpoint 10291550195 + 31381059609 z. -/
def route2090 : Chain :=
  ⟨⟨25962440584978, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25962440584978 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 2751198 (mod 8388608): B = 25963563609874 (mod 79164837199872), clock 43, endpoint 92627958260 + 282429536481 z. -/
def route2091 : Chain :=
  ⟨⟨25963563609874, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25963563609874 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 2751372 (mod 8388608): B = 25965205679890 (mod 79164837199872), clock 43, endpoint 92633816531 + 282429536481 z. -/
def route2092 : Chain :=
  ⟨⟨25965205679890, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25965205679890 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 2751384 (mod 8388608): B = 25965318926098 (mod 79164837199872), clock 43, endpoint 92634220550 + 282429536481 z. -/
def route2093 : Chain :=
  ⟨⟨25965318926098, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25965318926098 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 2751623 (mod 8388608): B = 25967574413074 (mod 79164837199872), clock 43, endpoint 3431195084 + 10460353203 z. -/
def route2094 : Chain :=
  ⟨⟨25967574413074, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25967574413074 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 2752111 (mod 8388608): B = 25972179758866 (mod 79164837199872), clock 43, endpoint 92658697355 + 282429536481 z. -/
def route2095 : Chain :=
  ⟨⟨25972179758866, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25972179758866 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 2752845 (mod 8388608): B = 25979106651922 (mod 79164837199872), clock 43, endpoint 3432718883 + 10460353203 z. -/
def route2096 : Chain :=
  ⟨⟨25979106651922, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25979106651922 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 2752985 (mod 8388608): B = 25980427857682 (mod 79164837199872), clock 43, endpoint 1144297820 + 3486784401 z. -/
def route2097 : Chain :=
  ⟨⟨25980427857682, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25980427857682 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 2753200 (mod 8388608): B = 25982456852242 (mod 79164837199872), clock 43, endpoint 278086086137 + 847288609443 z. -/
def route2098 : Chain :=
  ⟨⟨25982456852242, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25982456852242 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 2753217 (mod 8388608): B = 25982617284370 (mod 79164837199872), clock 43, endpoint 92695934405 + 282429536481 z. -/
def route2099 : Chain :=
  ⟨⟨25982617284370, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25982617284370 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 2753410 (mod 8388608): B = 25984438660882 (mod 79164837199872), clock 43, endpoint 30900810791 + 94143178827 z. -/
def route2100 : Chain :=
  ⟨⟨25984438660882, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25984438660882 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 2753553 (mod 8388608): B = 25985788178194 (mod 79164837199872), clock 43, endpoint 30902415644 + 94143178827 z. -/
def route2101 : Chain :=
  ⟨⟨25985788178194, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25985788178194 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 2753642 (mod 8388608): B = 25986628087570 (mod 79164837199872), clock 43, endpoint 10301138156 + 31381059609 z. -/
def route2102 : Chain :=
  ⟨⟨25986628087570, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25986628087570 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 2753646 (mod 8388608): B = 25986665836306 (mod 79164837199872), clock 43, endpoint 92710378073 + 282429536481 z. -/
def route2103 : Chain :=
  ⟨⟨25986665836306, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25986665836306 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 2753681 (mod 8388608): B = 25986996137746 (mod 79164837199872), clock 43, endpoint 92711556461 + 282429536481 z. -/
def route2104 : Chain :=
  ⟨⟨25986996137746, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25986996137746 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 2753687 (mod 8388608): B = 25987052760850 (mod 79164837199872), clock 43, endpoint 278135275412 + 847288609443 z. -/
def route2105 : Chain :=
  ⟨⟨25987052760850, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25987052760850 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 2753753 (mod 8388608): B = 25987675614994 (mod 79164837199872), clock 43, endpoint 10301553398 + 31381059609 z. -/
def route2106 : Chain :=
  ⟨⟨25987675614994, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25987675614994 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 2753811 (mod 8388608): B = 25988222971666 (mod 79164837199872), clock 43, endpoint 92715933332 + 282429536481 z. -/
def route2107 : Chain :=
  ⟨⟨25988222971666, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25988222971666 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 2754145 (mod 8388608): B = 25991374991122 (mod 79164837199872), clock 43, endpoint 30909059507 + 94143178827 z. -/
def route2108 : Chain :=
  ⟨⟨25991374991122, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25991374991122 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 2754298 (mod 8388608): B = 25992818880274 (mod 79164837199872), clock 43, endpoint 92732329757 + 282429536481 z. -/
def route2109 : Chain :=
  ⟨⟨25992818880274, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25992818880274 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 2754364 (mod 8388608): B = 25993441734418 (mod 79164837199872), clock 43, endpoint 278203655573 + 847288609443 z. -/
def route2110 : Chain :=
  ⟨⟨25993441734418, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25993441734418 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 2754944 (mod 8388608): B = 25998915301138 (mod 79164837199872), clock 43, endpoint 30918026477 + 94143178827 z. -/
def route2111 : Chain :=
  ⟨⟨25998915301138, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25998915301138 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 2755700 (mod 8388608): B = 26006049812242 (mod 79164837199872), clock 43, endpoint 92779532606 + 282429536481 z. -/
def route2112 : Chain :=
  ⟨⟨26006049812242, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26006049812242 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 2755735 (mod 8388608): B = 26006380113682 (mod 79164837199872), clock 43, endpoint 92780710994 + 282429536481 z. -/
def route2113 : Chain :=
  ⟨⟨26006380113682, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26006380113682 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 2755918 (mod 8388608): B = 26008107118354 (mod 79164837199872), clock 43, endpoint 30928957427 + 94143178827 z. -/
def route2114 : Chain :=
  ⟨⟨26008107118354, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26008107118354 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 2756350 (mod 8388608): B = 26012183981842 (mod 79164837199872), clock 43, endpoint 92801416952 + 282429536481 z. -/
def route2115 : Chain :=
  ⟨⟨26012183981842, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26012183981842 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 2756713 (mod 8388608): B = 26015609679634 (mod 79164837199872), clock 43, endpoint 10312626503 + 31381059609 z. -/
def route2116 : Chain :=
  ⟨⟨26015609679634, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26015609679634 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 2756942 (mod 8388608): B = 26017770794770 (mod 79164837199872), clock 43, endpoint 92821348541 + 282429536481 z. -/
def route2117 : Chain :=
  ⟨⟨26017770794770, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26017770794770 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 2757499 (mod 8388608): B = 26023027306258 (mod 79164837199872), clock 43, endpoint 92840101742 + 282429536481 z. -/
def route2118 : Chain :=
  ⟨⟨26023027306258, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26023027306258 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 2757735 (mod 8388608): B = 26025254481682 (mod 79164837199872), clock 43, endpoint 30949349150 + 94143178827 z. -/
def route2119 : Chain :=
  ⟨⟨26025254481682, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26025254481682 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 2758071 (mod 8388608): B = 26028425375506 (mod 79164837199872), clock 43, endpoint 92859359966 + 282429536481 z. -/
def route2120 : Chain :=
  ⟨⟨26028425375506, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26028425375506 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 2758102 (mod 8388608): B = 26028717928210 (mod 79164837199872), clock 43, endpoint 92860403681 + 282429536481 z. -/
def route2121 : Chain :=
  ⟨⟨26028717928210, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26028717928210 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 2758354 (mod 8388608): B = 26031096098578 (mod 79164837199872), clock 43, endpoint 30956296025 + 94143178827 z. -/
def route2122 : Chain :=
  ⟨⟨26031096098578, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26031096098578 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 2758386 (mod 8388608): B = 26031398088466 (mod 79164837199872), clock 43, endpoint 278609896370 + 847288609443 z. -/
def route2123 : Chain :=
  ⟨⟨26031398088466, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26031398088466 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 2758595 (mod 8388608): B = 26033370459922 (mod 79164837199872), clock 43, endpoint 278631006347 + 847288609443 z. -/
def route2124 : Chain :=
  ⟨⟨26033370459922, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26033370459922 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 2758690 (mod 8388608): B = 26034266992402 (mod 79164837199872), clock 43, endpoint 10320022289 + 31381059609 z. -/
def route2125 : Chain :=
  ⟨⟨26034266992402, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26034266992402 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 2758908 (mod 8388608): B = 26036324298514 (mod 79164837199872), clock 43, endpoint 278662620809 + 847288609443 z. -/
def route2126 : Chain :=
  ⟨⟨26036324298514, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26036324298514 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 2759330 (mod 8388608): B = 26040306790162 (mod 79164837199872), clock 43, endpoint 30967249421 + 94143178827 z. -/
def route2127 : Chain :=
  ⟨⟨26040306790162, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26040306790162 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 2759352 (mod 8388608): B = 26040514408210 (mod 79164837199872), clock 43, endpoint 10322498774 + 31381059609 z. -/
def route2128 : Chain :=
  ⟨⟨26040514408210, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26040514408210 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 2759390 (mod 8388608): B = 26040873021202 (mod 79164837199872), clock 43, endpoint 92903768354 + 282429536481 z. -/
def route2129 : Chain :=
  ⟨⟨26040873021202, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26040873021202 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 2759639 (mod 8388608): B = 26043222880018 (mod 79164837199872), clock 43, endpoint 278736455225 + 847288609443 z. -/
def route2130 : Chain :=
  ⟨⟨26043222880018, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26043222880018 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 2759817 (mod 8388608): B = 26044902698770 (mod 79164837199872), clock 43, endpoint 30972714896 + 94143178827 z. -/
def route2131 : Chain :=
  ⟨⟨26044902698770, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26044902698770 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 2760059 (mod 8388608): B = 26047186497298 (mod 79164837199872), clock 43, endpoint 30975430799 + 94143178827 z. -/
def route2132 : Chain :=
  ⟨⟨26047186497298, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26047186497298 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 2760134 (mod 8388608): B = 26047894286098 (mod 79164837199872), clock 43, endpoint 278786452538 + 847288609443 z. -/
def route2133 : Chain :=
  ⟨⟨26047894286098, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26047894286098 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 2760339 (mod 8388608): B = 26049828908818 (mod 79164837199872), clock 43, endpoint 30978573167 + 94143178827 z. -/
def route2134 : Chain :=
  ⟨⟨26049828908818, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26049828908818 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 2760841 (mod 8388608): B = 26054566375186 (mod 79164837199872), clock 43, endpoint 92952620948 + 282429536481 z. -/
def route2135 : Chain :=
  ⟨⟨26054566375186, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26054566375186 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 2761851 (mod 8388608): B = 26064097931026 (mod 79164837199872), clock 43, endpoint 92986625855 + 282429536481 z. -/
def route2136 : Chain :=
  ⟨⟨26064097931026, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26064097931026 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 2761948 (mod 8388608): B = 26065013337874 (mod 79164837199872), clock 43, endpoint 278969675015 + 847288609443 z. -/
def route2137 : Chain :=
  ⟨⟨26065013337874, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26065013337874 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 2762704 (mod 8388608): B = 26072147848978 (mod 79164837199872), clock 43, endpoint 837138103643 + 2541865828329 z. -/
def route2138 : Chain :=
  ⟨⟨26072147848978, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26072147848978 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 2763181 (mod 8388608): B = 26076649385746 (mod 79164837199872), clock 43, endpoint 10336822733 + 31381059609 z. -/
def route2139 : Chain :=
  ⟨⟨26076649385746, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26076649385746 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 2763194 (mod 8388608): B = 26076772069138 (mod 79164837199872), clock 43, endpoint 31010614094 + 94143178827 z. -/
def route2140 : Chain :=
  ⟨⟨26076772069138, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26076772069138 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 2763243 (mod 8388608): B = 26077234491154 (mod 79164837199872), clock 43, endpoint 93033492023 + 282429536481 z. -/
def route2141 : Chain :=
  ⟨⟨26077234491154, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26077234491154 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 2763789 (mod 8388608): B = 26082387193618 (mod 79164837199872), clock 43, endpoint 31017291626 + 94143178827 z. -/
def route2142 : Chain :=
  ⟨⟨26082387193618, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26082387193618 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 2763983 (mod 8388608): B = 26084218007314 (mod 79164837199872), clock 43, endpoint 10339822946 + 31381059609 z. -/
def route2143 : Chain :=
  ⟨⟨26084218007314, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26084218007314 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 2764310 (mod 8388608): B = 26087303966482 (mod 79164837199872), clock 43, endpoint 93069416018 + 282429536481 z. -/
def route2144 : Chain :=
  ⟨⟨26087303966482, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26087303966482 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 2764381 (mod 8388608): B = 26087974006546 (mod 79164837199872), clock 43, endpoint 31023935489 + 94143178827 z. -/
def route2145 : Chain :=
  ⟨⟨26087974006546, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26087974006546 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 2764671 (mod 8388608): B = 26090710789906 (mod 79164837199872), clock 43, endpoint 93081570248 + 282429536481 z. -/
def route2146 : Chain :=
  ⟨⟨26090710789906, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26090710789906 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 2765086 (mod 8388608): B = 26094627221266 (mod 79164837199872), clock 43, endpoint 279286627679 + 847288609443 z. -/
def route2147 : Chain :=
  ⟨⟨26094627221266, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26094627221266 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 2765135 (mod 8388608): B = 26095089643282 (mod 79164837199872), clock 43, endpoint 10344132479 + 31381059609 z. -/
def route2148 : Chain :=
  ⟨⟨26095089643282, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26095089643282 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 2765435 (mod 8388608): B = 26097920798482 (mod 79164837199872), clock 43, endpoint 837965634932 + 2541865828329 z. -/
def route2149 : Chain :=
  ⟨⟨26097920798482, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26097920798482 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 2765514 (mod 8388608): B = 26098666336018 (mod 79164837199872), clock 43, endpoint 10345550285 + 31381059609 z. -/
def route2150 : Chain :=
  ⟨⟨26098666336018, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26098666336018 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 2765826 (mod 8388608): B = 26101610737426 (mod 79164837199872), clock 43, endpoint 10346717450 + 31381059609 z. -/
def route2151 : Chain :=
  ⟨⟨26101610737426, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26101610737426 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 2766151 (mod 8388608): B = 26104677822226 (mod 79164837199872), clock 43, endpoint 31043799740 + 94143178827 z. -/
def route2152 : Chain :=
  ⟨⟨26104677822226, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26104677822226 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 2766449 (mod 8388608): B = 26107490103058 (mod 79164837199872), clock 43, endpoint 93141432350 + 282429536481 z. -/
def route2153 : Chain :=
  ⟨⟨26107490103058, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26107490103058 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 2766724 (mod 8388608): B = 26110085328658 (mod 79164837199872), clock 43, endpoint 93150691112 + 282429536481 z. -/
def route2154 : Chain :=
  ⟨⟨26110085328658, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26110085328658 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 2766977 (mod 8388608): B = 26112472936210 (mod 79164837199872), clock 43, endpoint 3450341081 + 10460353203 z. -/
def route2155 : Chain :=
  ⟨⟨26112472936210, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26112472936210 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 2766988 (mod 8388608): B = 26112576745234 (mod 79164837199872), clock 43, endpoint 31053193175 + 94143178827 z. -/
def route2156 : Chain :=
  ⟨⟨26112576745234, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26112576745234 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 2767026 (mod 8388608): B = 26112935358226 (mod 79164837199872), clock 43, endpoint 31053619640 + 94143178827 z. -/
def route2157 : Chain :=
  ⟨⟨26112935358226, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26112935358226 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 2767292 (mod 8388608): B = 26115445649170 (mod 79164837199872), clock 43, endpoint 93169814663 + 282429536481 z. -/
def route2158 : Chain :=
  ⟨⟨26115445649170, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26115445649170 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 2767293 (mod 8388608): B = 26115455086354 (mod 79164837199872), clock 43, endpoint 10352205371 + 31381059609 z. -/
def route2159 : Chain :=
  ⟨⟨26115455086354, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26115455086354 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 2767615 (mod 8388608): B = 26118493859602 (mod 79164837199872), clock 43, endpoint 31060229834 + 94143178827 z. -/
def route2160 : Chain :=
  ⟨⟨26118493859602, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26118493859602 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 2767885 (mod 8388608): B = 26121041899282 (mod 79164837199872), clock 43, endpoint 10354419992 + 31381059609 z. -/
def route2161 : Chain :=
  ⟨⟨26121041899282, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26121041899282 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 2768194 (mod 8388608): B = 26123957989138 (mod 79164837199872), clock 43, endpoint 10355575934 + 31381059609 z. -/
def route2162 : Chain :=
  ⟨⟨26123957989138, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26123957989138 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 2768360 (mod 8388608): B = 26125524561682 (mod 79164837199872), clock 43, endpoint 93205772327 + 282429536481 z. -/
def route2163 : Chain :=
  ⟨⟨26125524561682, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26125524561682 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 2768681 (mod 8388608): B = 26128553897746 (mod 79164837199872), clock 43, endpoint 10357397759 + 31381059609 z. -/
def route2164 : Chain :=
  ⟨⟨26128553897746, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26128553897746 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 2768918 (mod 8388608): B = 26130790510354 (mod 79164837199872), clock 43, endpoint 279673677587 + 847288609443 z. -/
def route2165 : Chain :=
  ⟨⟨26130790510354, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26130790510354 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 2769579 (mod 8388608): B = 26137028488978 (mod 79164837199872), clock 43, endpoint 93246813893 + 282429536481 z. -/
def route2166 : Chain :=
  ⟨⟨26137028488978, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26137028488978 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 2769881 (mod 8388608): B = 26139878518546 (mod 79164837199872), clock 43, endpoint 31085660567 + 94143178827 z. -/
def route2167 : Chain :=
  ⟨⟨26139878518546, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26139878518546 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 2770178 (mod 8388608): B = 26142681362194 (mod 79164837199872), clock 43, endpoint 10362997907 + 31381059609 z. -/
def route2168 : Chain :=
  ⟨⟨26142681362194, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26142681362194 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 2770333 (mod 8388608): B = 26144144125714 (mod 79164837199872), clock 43, endpoint 93272199734 + 282429536481 z. -/
def route2169 : Chain :=
  ⟨⟨26144144125714, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26144144125714 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 2770558 (mod 8388608): B = 26146267492114 (mod 79164837199872), clock 43, endpoint 279839325251 + 847288609443 z. -/
def route2170 : Chain :=
  ⟨⟨26146267492114, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26146267492114 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 2770647 (mod 8388608): B = 26147107401490 (mod 79164837199872), clock 43, endpoint 279848314667 + 847288609443 z. -/
def route2171 : Chain :=
  ⟨⟨26147107401490, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26147107401490 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 2770874 (mod 8388608): B = 26149249642258 (mod 79164837199872), clock 43, endpoint 10365601583 + 31381059609 z. -/
def route2172 : Chain :=
  ⟨⟨26149249642258, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26149249642258 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 2771120 (mod 8388608): B = 26151571189522 (mod 79164837199872), clock 43, endpoint 279896089877 + 847288609443 z. -/
def route2173 : Chain :=
  ⟨⟨26151571189522, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26151571189522 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 2771714 (mod 8388608): B = 26157176876818 (mod 79164837199872), clock 43, endpoint 10368743951 + 31381059609 z. -/
def route2174 : Chain :=
  ⟨⟨26157176876818, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26157176876818 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 2771928 (mod 8388608): B = 26159196434194 (mod 79164837199872), clock 43, endpoint 279977701655 + 847288609443 z. -/
def route2175 : Chain :=
  ⟨⟨26159196434194, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26159196434194 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 2771931 (mod 8388608): B = 26159224745746 (mod 79164837199872), clock 43, endpoint 31108667186 + 94143178827 z. -/
def route2176 : Chain :=
  ⟨⟨26159224745746, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26159224745746 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 2772139 (mod 8388608): B = 26161187680018 (mod 79164837199872), clock 43, endpoint 31111001516 + 94143178827 z. -/
def route2177 : Chain :=
  ⟨⟨26161187680018, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26161187680018 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 2772444 (mod 8388608): B = 26164066021138 (mod 79164837199872), clock 43, endpoint 93343273355 + 282429536481 z. -/
def route2178 : Chain :=
  ⟨⟨26164066021138, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26164066021138 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 2772515 (mod 8388608): B = 26164736061202 (mod 79164837199872), clock 43, endpoint 280036991396 + 847288609443 z. -/
def route2179 : Chain :=
  ⟨⟨26164736061202, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26164736061202 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 2772650 (mod 8388608): B = 26166010081042 (mod 79164837199872), clock 43, endpoint 10372245446 + 31381059609 z. -/
def route2180 : Chain :=
  ⟨⟨26166010081042, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26166010081042 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 2772800 (mod 8388608): B = 26167425658642 (mod 79164837199872), clock 43, endpoint 31118419748 + 94143178827 z. -/
def route2181 : Chain :=
  ⟨⟨26167425658642, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26167425658642 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 2772816 (mod 8388608): B = 26167576653586 (mod 79164837199872), clock 43, endpoint 93355797935 + 282429536481 z. -/
def route2182 : Chain :=
  ⟨⟨26167576653586, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26167576653586 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 2773090 (mod 8388608): B = 26170162442002 (mod 79164837199872), clock 43, endpoint 31121674343 + 94143178827 z. -/
def route2183 : Chain :=
  ⟨⟨26170162442002, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26170162442002 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 2773571 (mod 8388608): B = 26174701727506 (mod 79164837199872), clock 43, endpoint 280143652331 + 847288609443 z. -/
def route2184 : Chain :=
  ⟨⟨26174701727506, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26174701727506 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 2773602 (mod 8388608): B = 26174994280210 (mod 79164837199872), clock 43, endpoint 31127420387 + 94143178827 z. -/
def route2185 : Chain :=
  ⟨⟨26174994280210, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26174994280210 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 2773729 (mod 8388608): B = 26176192802578 (mod 79164837199872), clock 43, endpoint 10376281892 + 31381059609 z. -/
def route2186 : Chain :=
  ⟨⟨26176192802578, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26176192802578 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 2774139 (mod 8388608): B = 26180062048018 (mod 79164837199872), clock 43, endpoint 93400340996 + 282429536481 z. -/
def route2187 : Chain :=
  ⟨⟨26180062048018, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26180062048018 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 2774577 (mod 8388608): B = 26184195534610 (mod 79164837199872), clock 43, endpoint 3459818063 + 10460353203 z. -/
def route2188 : Chain :=
  ⟨⟨26184195534610, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26184195534610 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 2774601 (mod 8388608): B = 26184422027026 (mod 79164837199872), clock 43, endpoint 10379543969 + 31381059609 z. -/
def route2189 : Chain :=
  ⟨⟨26184422027026, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26184422027026 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 2774706 (mod 8388608): B = 26185412931346 (mod 79164837199872), clock 43, endpoint 10379936765 + 31381059609 z. -/
def route2190 : Chain :=
  ⟨⟨26185412931346, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26185412931346 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 2774916 (mod 8388608): B = 26187394739986 (mod 79164837199872), clock 43, endpoint 93426501206 + 282429536481 z. -/
def route2191 : Chain :=
  ⟨⟨26187394739986, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26187394739986 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 2774994 (mod 8388608): B = 26188130840338 (mod 79164837199872), clock 43, endpoint 31143042443 + 94143178827 z. -/
def route2192 : Chain :=
  ⟨⟨26188130840338, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26188130840338 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 2775803 (mod 8388608): B = 26195765522194 (mod 79164837199872), clock 43, endpoint 280369094762 + 847288609443 z. -/
def route2193 : Chain :=
  ⟨⟨26195765522194, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26195765522194 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 2775896 (mod 8388608): B = 26196643180306 (mod 79164837199872), clock 43, endpoint 280378488197 + 847288609443 z. -/
def route2194 : Chain :=
  ⟨⟨26196643180306, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26196643180306 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 2776508 (mod 8388608): B = 26202418736914 (mod 79164837199872), clock 43, endpoint 93480101021 + 282429536481 z. -/
def route2195 : Chain :=
  ⟨⟨26202418736914, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26202418736914 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 2776552 (mod 8388608): B = 26202833973010 (mod 79164837199872), clock 43, endpoint 93481582421 + 282429536481 z. -/
def route2196 : Chain :=
  ⟨⟨26202833973010, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26202833973010 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 2776575 (mod 8388608): B = 26203051028242 (mod 79164837199872), clock 43, endpoint 841341211112 + 2541865828329 z. -/
def route2197 : Chain :=
  ⟨⟨26203051028242, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26203051028242 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 2776831 (mod 8388608): B = 26205466947346 (mod 79164837199872), clock 43, endpoint 93490975856 + 282429536481 z. -/
def route2198 : Chain :=
  ⟨⟨26205466947346, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26205466947346 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 2777619 (mod 8388608): B = 26212903448338 (mod 79164837199872), clock 43, endpoint 841657557746 + 2541865828329 z. -/
def route2199 : Chain :=
  ⟨⟨26212903448338, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26212903448338 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 2777641 (mod 8388608): B = 26213111066386 (mod 79164837199872), clock 43, endpoint 31172749040 + 94143178827 z. -/
def route2200 : Chain :=
  ⟨⟨26213111066386, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26213111066386 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 2777910 (mod 8388608): B = 26215649668882 (mod 79164837199872), clock 43, endpoint 93527303870 + 282429536481 z. -/
def route2201 : Chain :=
  ⟨⟨26215649668882, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26215649668882 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 2777934 (mod 8388608): B = 26215876161298 (mod 79164837199872), clock 43, endpoint 93528111908 + 282429536481 z. -/
def route2202 : Chain :=
  ⟨⟨26215876161298, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26215876161298 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 2777991 (mod 8388608): B = 26216414080786 (mod 79164837199872), clock 43, endpoint 93530030996 + 282429536481 z. -/
def route2203 : Chain :=
  ⟨⟨26216414080786, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26216414080786 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 2778536 (mod 8388608): B = 26221557346066 (mod 79164837199872), clock 43, endpoint 93548380178 + 282429536481 z. -/
def route2204 : Chain :=
  ⟨⟨26221557346066, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26221557346066 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 2779105 (mod 8388608): B = 26226927103762 (mod 79164837199872), clock 43, endpoint 31189179134 + 94143178827 z. -/
def route2205 : Chain :=
  ⟨⟨26226927103762, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26226927103762 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 2779305 (mod 8388608): B = 26228814540562 (mod 79164837199872), clock 43, endpoint 10397141228 + 31381059609 z. -/
def route2206 : Chain :=
  ⟨⟨26228814540562, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26228814540562 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 2779334 (mod 8388608): B = 26229088218898 (mod 79164837199872), clock 43, endpoint 10397249714 + 31381059609 z. -/
def route2207 : Chain :=
  ⟨⟨26229088218898, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26229088218898 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 2779708 (mod 8388608): B = 26232617725714 (mod 79164837199872), clock 43, endpoint 93587839337 + 282429536481 z. -/
def route2208 : Chain :=
  ⟨⟨26232617725714, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26232617725714 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 2779867 (mod 8388608): B = 26234118237970 (mod 79164837199872), clock 43, endpoint 31197730862 + 94143178827 z. -/
def route2209 : Chain :=
  ⟨⟨26234118237970, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26234118237970 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 2780120 (mod 8388608): B = 26236505845522 (mod 79164837199872), clock 43, endpoint 280805131937 + 847288609443 z. -/
def route2210 : Chain :=
  ⟨⟨26236505845522, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26236505845522 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 2780126 (mod 8388608): B = 26236562468626 (mod 79164837199872), clock 43, endpoint 93601912655 + 282429536481 z. -/
def route2211 : Chain :=
  ⟨⟨26236562468626, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26236562468626 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 2780860 (mod 8388608): B = 26243489361682 (mod 79164837199872), clock 43, endpoint 842639626181 + 2541865828329 z. -/
def route2212 : Chain :=
  ⟨⟨26243489361682, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26243489361682 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 2780983 (mod 8388608): B = 26244650135314 (mod 79164837199872), clock 43, endpoint 31210255442 + 94143178827 z. -/
def route2213 : Chain :=
  ⟨⟨26244650135314, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26244650135314 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 2781008 (mod 8388608): B = 26244886064914 (mod 79164837199872), clock 43, endpoint 93631608029 + 282429536481 z. -/
def route2214 : Chain :=
  ⟨⟨26244886064914, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26244886064914 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 2781076 (mod 8388608): B = 26245527793426 (mod 79164837199872), clock 43, endpoint 280901692403 + 847288609443 z. -/
def route2215 : Chain :=
  ⟨⟨26245527793426, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26245527793426 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 2781083 (mod 8388608): B = 26245593853714 (mod 79164837199872), clock 43, endpoint 280902399437 + 847288609443 z. -/
def route2216 : Chain :=
  ⟨⟨26245593853714, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26245593853714 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 2781153 (mod 8388608): B = 26246254456594 (mod 79164837199872), clock 43, endpoint 280909469765 + 847288609443 z. -/
def route2217 : Chain :=
  ⟨⟨26246254456594, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26246254456594 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 2781569 (mod 8388608): B = 26250180325138 (mod 79164837199872), clock 43, endpoint 93650495903 + 282429536481 z. -/
def route2218 : Chain :=
  ⟨⟨26250180325138, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26250180325138 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 2781867 (mod 8388608): B = 26252992605970 (mod 79164837199872), clock 43, endpoint 93660529034 + 282429536481 z. -/
def route2219 : Chain :=
  ⟨⟨26252992605970, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26252992605970 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 2782038 (mod 8388608): B = 26254606364434 (mod 79164837199872), clock 43, endpoint 280998858899 + 847288609443 z. -/
def route2220 : Chain :=
  ⟨⟨26254606364434, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26254606364434 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 2782424 (mod 8388608): B = 26258249117458 (mod 79164837199872), clock 43, endpoint 93679282235 + 282429536481 z. -/
def route2221 : Chain :=
  ⟨⟨26258249117458, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26258249117458 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 2782447 (mod 8388608): B = 26258466172690 (mod 79164837199872), clock 43, endpoint 31226685536 + 94143178827 z. -/
def route2222 : Chain :=
  ⟨⟨26258466172690, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26258466172690 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 2782448 (mod 8388608): B = 26258475609874 (mod 79164837199872), clock 43, endpoint 281040270815 + 847288609443 z. -/
def route2223 : Chain :=
  ⟨⟨26258475609874, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26258475609874 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 2782652 (mod 8388608): B = 26260400795410 (mod 79164837199872), clock 43, endpoint 31228986197 + 94143178827 z. -/
def route2224 : Chain :=
  ⟨⟨26260400795410, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26260400795410 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 2782916 (mod 8388608): B = 26262892211986 (mod 79164837199872), clock 43, endpoint 281087541002 + 847288609443 z. -/
def route2225 : Chain :=
  ⟨⟨26262892211986, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26262892211986 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 2783233 (mod 8388608): B = 26265883799314 (mod 79164837199872), clock 43, endpoint 10411835537 + 31381059609 z. -/
def route2226 : Chain :=
  ⟨⟨26265883799314, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26265883799314 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 2783383 (mod 8388608): B = 26267299376914 (mod 79164837199872), clock 43, endpoint 31237190021 + 94143178827 z. -/
def route2227 : Chain :=
  ⟨⟨26267299376914, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26267299376914 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 2783871 (mod 8388608): B = 26271904722706 (mod 79164837199872), clock 43, endpoint 31242666719 + 94143178827 z. -/
def route2228 : Chain :=
  ⟨⟨26271904722706, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26271904722706 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 2783906 (mod 8388608): B = 26272235024146 (mod 79164837199872), clock 43, endpoint 31243059515 + 94143178827 z. -/
def route2229 : Chain :=
  ⟨⟨26272235024146, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26272235024146 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 2784115 (mod 8388608): B = 26274207395602 (mod 79164837199872), clock 43, endpoint 31245405068 + 94143178827 z. -/
def route2230 : Chain :=
  ⟨⟨26274207395602, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26274207395602 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 2784628 (mod 8388608): B = 26279048670994 (mod 79164837199872), clock 43, endpoint 93753487001 + 282429536481 z. -/
def route2231 : Chain :=
  ⟨⟨26279048670994, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26279048670994 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 2784722 (mod 8388608): B = 26279935766290 (mod 79164837199872), clock 43, endpoint 93756651815 + 282429536481 z. -/
def route2232 : Chain :=
  ⟨⟨26279935766290, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26279935766290 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 2785130 (mod 8388608): B = 26283786137362 (mod 79164837199872), clock 43, endpoint 31256796152 + 94143178827 z. -/
def route2233 : Chain :=
  ⟨⟨26283786137362, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26283786137362 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 2786122 (mod 8388608): B = 26293147823890 (mod 79164837199872), clock 43, endpoint 3474214346 + 10460353203 z. -/
def route2234 : Chain :=
  ⟨⟨26293147823890, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26293147823890 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 2786288 (mod 8388608): B = 26294714396434 (mod 79164837199872), clock 43, endpoint 93809376254 + 282429536481 z. -/
def route2235 : Chain :=
  ⟨⟨26294714396434, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26294714396434 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 2787839 (mod 8388608): B = 26309351468818 (mod 79164837199872), clock 43, endpoint 31287198557 + 94143178827 z. -/
def route2236 : Chain :=
  ⟨⟨26309351468818, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26309351468818 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 2787987 (mod 8388608): B = 26310748172050 (mod 79164837199872), clock 43, endpoint 281599735700 + 847288609443 z. -/
def route2237 : Chain :=
  ⟨⟨26310748172050, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26310748172050 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 2788176 (mod 8388608): B = 26312531799826 (mod 79164837199872), clock 43, endpoint 10430326874 + 31381059609 z. -/
def route2238 : Chain :=
  ⟨⟨26312531799826, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26312531799826 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 2788307 (mod 8388608): B = 26313768070930 (mod 79164837199872), clock 43, endpoint 93877352399 + 282429536481 z. -/
def route2239 : Chain :=
  ⟨⟨26313768070930, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26313768070930 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 2789082 (mod 8388608): B = 26321081888530 (mod 79164837199872), clock 43, endpoint 3477905381 + 10460353203 z. -/
def route2240 : Chain :=
  ⟨⟨26321081888530, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26321081888530 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 2789131 (mod 8388608): B = 26321544310546 (mod 79164837199872), clock 43, endpoint 31301698340 + 94143178827 z. -/
def route2241 : Chain :=
  ⟨⟨26321544310546, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26321544310546 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 2789595 (mod 8388608): B = 26325923163922 (mod 79164837199872), clock 43, endpoint 93920717072 + 282429536481 z. -/
def route2242 : Chain :=
  ⟨⟨26325923163922, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26325923163922 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 2789631 (mod 8388608): B = 26326262902546 (mod 79164837199872), clock 43, endpoint 93921929129 + 282429536481 z. -/
def route2243 : Chain :=
  ⟨⟨26326262902546, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26326262902546 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 2789751 (mod 8388608): B = 26327395364626 (mod 79164837199872), clock 43, endpoint 281777907944 + 847288609443 z. -/
def route2244 : Chain :=
  ⟨⟨26327395364626, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26327395364626 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 2790198 (mod 8388608): B = 26331613785874 (mod 79164837199872), clock 43, endpoint 93941019011 + 282429536481 z. -/
def route2245 : Chain :=
  ⟨⟨26331613785874, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26331613785874 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 2790223 (mod 8388608): B = 26331849715474 (mod 79164837199872), clock 43, endpoint 93941860718 + 282429536481 z. -/
def route2246 : Chain :=
  ⟨⟨26331849715474, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26331849715474 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 2790543 (mod 8388608): B = 26334869614354 (mod 79164837199872), clock 43, endpoint 3479727206 + 10460353203 z. -/
def route2247 : Chain :=
  ⟨⟨26334869614354, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26334869614354 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 2790598 (mod 8388608): B = 26335388659474 (mod 79164837199872), clock 43, endpoint 281863458902 + 847288609443 z. -/
def route2248 : Chain :=
  ⟨⟨26335388659474, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26335388659474 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 2790697 (mod 8388608): B = 26336322940690 (mod 79164837199872), clock 43, endpoint 31319273153 + 94143178827 z. -/
def route2249 : Chain :=
  ⟨⟨26336322940690, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26336322940690 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 2790744 (mod 8388608): B = 26336766488338 (mod 79164837199872), clock 43, endpoint 93959401862 + 282429536481 z. -/
def route2250 : Chain :=
  ⟨⟨26336766488338, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26336766488338 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 2790871 (mod 8388608): B = 26337965010706 (mod 79164837199872), clock 43, endpoint 93963677726 + 282429536481 z. -/
def route2251 : Chain :=
  ⟨⟨26337965010706, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26337965010706 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 2790891 (mod 8388608): B = 26338153754386 (mod 79164837199872), clock 43, endpoint 10440483455 + 31381059609 z. -/
def route2252 : Chain :=
  ⟨⟨26338153754386, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26338153754386 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 2791009 (mod 8388608): B = 26339267342098 (mod 79164837199872), clock 43, endpoint 31322774648 + 94143178827 z. -/
def route2253 : Chain :=
  ⟨⟨26339267342098, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26339267342098 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 2791486 (mod 8388608): B = 26343768878866 (mod 79164837199872), clock 43, endpoint 93984383684 + 282429536481 z. -/
def route2254 : Chain :=
  ⟨⟨26343768878866, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26343768878866 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 2791564 (mod 8388608): B = 26344504979218 (mod 79164837199872), clock 43, endpoint 31329003269 + 94143178827 z. -/
def route2255 : Chain :=
  ⟨⟨26344504979218, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26344504979218 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 2791684 (mod 8388608): B = 26345637441298 (mod 79164837199872), clock 43, endpoint 93991049993 + 282429536481 z. -/
def route2256 : Chain :=
  ⟨⟨26345637441298, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26345637441298 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 2791727 (mod 8388608): B = 26346043240210 (mod 79164837199872), clock 43, endpoint 3481203620 + 10460353203 z. -/
def route2257 : Chain :=
  ⟨⟨26346043240210, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26346043240210 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 2791919 (mod 8388608): B = 26347855179538 (mod 79164837199872), clock 43, endpoint 31332987344 + 94143178827 z. -/
def route2258 : Chain :=
  ⟨⟨26347855179538, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26347855179538 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 2792120 (mod 8388608): B = 26349752053522 (mod 79164837199872), clock 43, endpoint 282017188019 + 847288609443 z. -/
def route2259 : Chain :=
  ⟨⟨26349752053522, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26349752053522 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 2792311 (mod 8388608): B = 26351554555666 (mod 79164837199872), clock 43, endpoint 94012159970 + 282429536481 z. -/
def route2260 : Chain :=
  ⟨⟨26351554555666, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26351554555666 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 2792702 (mod 8388608): B = 26355244494610 (mod 79164837199872), clock 43, endpoint 282075972734 + 847288609443 z. -/
def route2261 : Chain :=
  ⟨⟨26355244494610, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26355244494610 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 2792713 (mod 8388608): B = 26355348303634 (mod 79164837199872), clock 43, endpoint 31341898199 + 94143178827 z. -/
def route2262 : Chain :=
  ⟨⟨26355348303634, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26355348303634 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 2793424 (mod 8388608): B = 26362058141458 (mod 79164837199872), clock 43, endpoint 94049632703 + 282429536481 z. -/
def route2263 : Chain :=
  ⟨⟨26362058141458, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26362058141458 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 2794192 (mod 8388608): B = 26369305898770 (mod 79164837199872), clock 43, endpoint 94075489901 + 282429536481 z. -/
def route2264 : Chain :=
  ⟨⟨26369305898770, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26369305898770 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 2794507 (mod 8388608): B = 26372278611730 (mod 79164837199872), clock 43, endpoint 94086095393 + 282429536481 z. -/
def route2265 : Chain :=
  ⟨⟨26372278611730, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26372278611730 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 2794590 (mod 8388608): B = 26373061898002 (mod 79164837199872), clock 43, endpoint 282266669558 + 847288609443 z. -/
def route2266 : Chain :=
  ⟨⟨26373061898002, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26373061898002 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 2794930 (mod 8388608): B = 26376270540562 (mod 79164837199872), clock 43, endpoint 10455593006 + 31381059609 z. -/
def route2267 : Chain :=
  ⟨⟨26376270540562, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26376270540562 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 2795002 (mod 8388608): B = 26376950017810 (mod 79164837199872), clock 43, endpoint 3485287451 + 10460353203 z. -/
def route2268 : Chain :=
  ⟨⟨26376950017810, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26376950017810 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 2795115 (mod 8388608): B = 26378016419602 (mod 79164837199872), clock 43, endpoint 31368855224 + 94143178827 z. -/
def route2269 : Chain :=
  ⟨⟨26378016419602, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26378016419602 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 2795522 (mod 8388608): B = 26381857353490 (mod 79164837199872), clock 43, endpoint 10457807627 + 31381059609 z. -/
def route2270 : Chain :=
  ⟨⟨26381857353490, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26381857353490 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 2795774 (mod 8388608): B = 26384235523858 (mod 79164837199872), clock 43, endpoint 282386259092 + 847288609443 z. -/
def route2271 : Chain :=
  ⟨⟨26384235523858, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26384235523858 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 2796082 (mod 8388608): B = 26387142176530 (mod 79164837199872), clock 43, endpoint 10459902539 + 31381059609 z. -/
def route2272 : Chain :=
  ⟨⟨26387142176530, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26387142176530 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 2796279 (mod 8388608): B = 26389001301778 (mod 79164837199872), clock 43, endpoint 94145755484 + 282429536481 z. -/
def route2273 : Chain :=
  ⟨⟨26389001301778, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26389001301778 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 2796499 (mod 8388608): B = 26391077482258 (mod 79164837199872), clock 43, endpoint 94153162493 + 282429536481 z. -/
def route2274 : Chain :=
  ⟨⟨26391077482258, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26391077482258 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 2796574 (mod 8388608): B = 26391785271058 (mod 79164837199872), clock 43, endpoint 282467062829 + 847288609443 z. -/
def route2275 : Chain :=
  ⟨⟨26391785271058, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26391785271058 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 2796638 (mod 8388608): B = 26392389250834 (mod 79164837199872), clock 43, endpoint 94157842376 + 282429536481 z. -/
def route2276 : Chain :=
  ⟨⟨26392389250834, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26392389250834 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 2797134 (mod 8388608): B = 26397070094098 (mod 79164837199872), clock 43, endpoint 31391513939 + 94143178827 z. -/
def route2277 : Chain :=
  ⟨⟨26397070094098, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26397070094098 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23E
