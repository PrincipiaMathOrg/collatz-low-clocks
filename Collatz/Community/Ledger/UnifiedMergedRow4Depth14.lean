import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 14: eighty-six merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately
(UnifiedMergedRow4, UnifiedMergedRow4Depth12, UnifiedMergedRow4Depth13);
these are the minimal equal-clock merged classes at depth 14:
n = 31, 167, 224, 498, 542, 634, 677, 802, 1411, 1680, 1728, 1793, 1839, 1851, 1922, 2090, 2118, 2132, 2138, 2345, 2869, 2910, 2944, 3354, 3365, 3375, 3433, 3538, 4367, 4382, 4493, 4541, 4805, 5597, 5893, 6109, 6153, 6393, 6713, 6997, 7278, 7533, 7773, 7977, 8367, 8776, 8960, 9305, 9370, 9441, 9609, 9909, 9922, 10091, 10430, 10437, 10515, 10517, 10600, 10729, 10897, 10911, 10945, 10981, 10989, 11005, 11010, 11549, 12157, 12161, 12345, 12500, 12669, 12779, 13189, 13357, 13470, 13730, 13964, 13970, 14290, 14293, 14829, 15554, 15909, 16021 (mod 16384).
Arms `B` and `9B-1` meet at equal clock 24, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 86/16384 of row parameter,
pairwise disjoint, disjoint from depth <= 13 classes and from mali's
largest paid row-4 class `n = 239 (mod 256)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 31 (mod 16384): B = 292114 (mod 150994944), clock 24, endpoint 9254 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨292114, 150994944⟩, 24, [], 24⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292114 150994944 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 167 (mod 16384): B = 1545490 (mod 150994944), clock 24, endpoint 16319 + 1594323 z. -/
def route1 : Chain :=
  ⟨⟨1545490, 150994944⟩, 24, [], 24⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1545490 150994944 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 224 (mod 16384): B = 2070802 (mod 150994944), clock 24, endpoint 196787 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨2070802, 150994944⟩, 24, [], 24⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070802 150994944 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 498 (mod 16384): B = 4595986 (mod 150994944), clock 24, endpoint 1310258 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨4595986, 150994944⟩, 24, [], 24⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595986 150994944 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 542 (mod 16384): B = 5001490 (mod 150994944), clock 24, endpoint 1425863 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨5001490, 150994944⟩, 24, [], 24⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5001490 150994944 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 634 (mod 16384): B = 5849362 (mod 150994944), clock 24, endpoint 555860 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨5849362, 150994944⟩, 24, [], 24⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849362 150994944 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 677 (mod 16384): B = 6245650 (mod 150994944), clock 24, endpoint 197840 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨6245650, 150994944⟩, 24, [], 24⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6245650 150994944 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 802 (mod 16384): B = 7397650 (mod 150994944), clock 24, endpoint 6326930 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨7397650, 150994944⟩, 24, [], 24⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7397650 150994944 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1411 (mod 16384): B = 13010194 (mod 150994944), clock 24, endpoint 1236347 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨13010194, 150994944⟩, 24, [], 24⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13010194 150994944 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1680 (mod 16384): B = 15489298 (mod 150994944), clock 24, endpoint 1471934 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨15489298, 150994944⟩, 24, [], 24⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15489298 150994944 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1728 (mod 16384): B = 15931666 (mod 150994944), clock 24, endpoint 4541915 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨15931666, 150994944⟩, 24, [], 24⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15931666 150994944 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1793 (mod 16384): B = 16530706 (mod 150994944), clock 24, endpoint 1570898 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨16530706, 150994944⟩, 24, [], 24⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16530706 150994944 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1839 (mod 16384): B = 16954642 (mod 150994944), clock 24, endpoint 179021 + 1594323 z. -/
def route12 : Chain :=
  ⟨⟨16954642, 150994944⟩, 24, [], 24⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16954642 150994944 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1851 (mod 16384): B = 17065234 (mod 150994944), clock 24, endpoint 1621694 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨17065234, 150994944⟩, 24, [], 24⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17065234 150994944 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1922 (mod 16384): B = 17719570 (mod 150994944), clock 24, endpoint 1683875 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨17719570, 150994944⟩, 24, [], 24⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17719570 150994944 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2090 (mod 16384): B = 19267858 (mod 150994944), clock 24, endpoint 1831007 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨19267858, 150994944⟩, 24, [], 24⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19267858 150994944 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2118 (mod 16384): B = 19525906 (mod 150994944), clock 24, endpoint 1855529 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨19525906, 150994944⟩, 24, [], 24⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19525906 150994944 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2132 (mod 16384): B = 19654930 (mod 150994944), clock 24, endpoint 1867790 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨19654930, 150994944⟩, 24, [], 24⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19654930 150994944 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2138 (mod 16384): B = 19710226 (mod 150994944), clock 24, endpoint 5619134 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨19710226, 150994944⟩, 24, [], 24⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19710226 150994944 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2345 (mod 16384): B = 21617938 (mod 150994944), clock 24, endpoint 2054333 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨21617938, 150994944⟩, 24, [], 24⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21617938 150994944 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2869 (mod 16384): B = 26447122 (mod 150994944), clock 24, endpoint 837749 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨26447122, 150994944⟩, 24, [], 24⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26447122 150994944 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2910 (mod 16384): B = 26824978 (mod 150994944), clock 24, endpoint 2549153 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨26824978, 150994944⟩, 24, [], 24⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26824978 150994944 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2944 (mod 16384): B = 27138322 (mod 150994944), clock 24, endpoint 7736789 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨27138322, 150994944⟩, 24, [], 24⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27138322 150994944 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 3354 (mod 16384): B = 30916882 (mod 150994944), clock 24, endpoint 8814008 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨30916882, 150994944⟩, 24, [], 24⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30916882 150994944 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 3365 (mod 16384): B = 31018258 (mod 150994944), clock 24, endpoint 2947637 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨31018258, 150994944⟩, 24, [], 24⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31018258 150994944 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3375 (mod 16384): B = 31110418 (mod 150994944), clock 24, endpoint 985466 + 4782969 z. -/
def route25 : Chain :=
  ⟨⟨31110418, 150994944⟩, 24, [], 24⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31110418 150994944 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3433 (mod 16384): B = 31644946 (mod 150994944), clock 24, endpoint 3007190 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨31644946, 150994944⟩, 24, [], 24⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31644946 150994944 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3538 (mod 16384): B = 32612626 (mod 150994944), clock 24, endpoint 9297443 + 43046721 z. -/
def route27 : Chain :=
  ⟨⟨32612626, 150994944⟩, 24, [], 24⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32612626 150994944 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4367 (mod 16384): B = 40252690 (mod 150994944), clock 24, endpoint 1275059 + 4782969 z. -/
def route28 : Chain :=
  ⟨⟨40252690, 150994944⟩, 24, [], 24⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40252690 150994944 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4382 (mod 16384): B = 40390930 (mod 150994944), clock 24, endpoint 3838313 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨40390930, 150994944⟩, 24, [], 24⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40390930 150994944 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4493 (mod 16384): B = 41413906 (mod 150994944), clock 24, endpoint 1311842 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨41413906, 150994944⟩, 24, [], 24⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41413906 150994944 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4541 (mod 16384): B = 41856274 (mod 150994944), clock 24, endpoint 1325855 + 4782969 z. -/
def route31 : Chain :=
  ⟨⟨41856274, 150994944⟩, 24, [], 24⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41856274 150994944 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4805 (mod 16384): B = 44289298 (mod 150994944), clock 24, endpoint 4208771 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨44289298, 150994944⟩, 24, [], 24⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44289298 150994944 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5597 (mod 16384): B = 51588370 (mod 150994944), clock 24, endpoint 1634132 + 4782969 z. -/
def route33 : Chain :=
  ⟨⟨51588370, 150994944⟩, 24, [], 24⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51588370 150994944 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5893 (mod 16384): B = 54316306 (mod 150994944), clock 24, endpoint 5161628 + 14348907 z. -/
def route34 : Chain :=
  ⟨⟨54316306, 150994944⟩, 24, [], 24⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54316306 150994944 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6109 (mod 16384): B = 56306962 (mod 150994944), clock 24, endpoint 5350799 + 14348907 z. -/
def route35 : Chain :=
  ⟨⟨56306962, 150994944⟩, 24, [], 24⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56306962 150994944 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6153 (mod 16384): B = 56712466 (mod 150994944), clock 24, endpoint 16167998 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨56712466, 150994944⟩, 24, [], 24⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56712466 150994944 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6393 (mod 16384): B = 58924306 (mod 150994944), clock 24, endpoint 16798565 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨58924306, 150994944⟩, 24, [], 24⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58924306 150994944 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6713 (mod 16384): B = 61873426 (mod 150994944), clock 24, endpoint 5879774 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨61873426, 150994944⟩, 24, [], 24⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61873426 150994944 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6997 (mod 16384): B = 64490770 (mod 150994944), clock 24, endpoint 6128498 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨64490770, 150994944⟩, 24, [], 24⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64490770 150994944 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7278 (mod 16384): B = 67080466 (mod 150994944), clock 24, endpoint 6374594 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨67080466, 150994944⟩, 24, [], 24⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67080466 150994944 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7533 (mod 16384): B = 69430546 (mod 150994944), clock 24, endpoint 6597920 + 14348907 z. -/
def route41 : Chain :=
  ⟨⟨69430546, 150994944⟩, 24, [], 24⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69430546 150994944 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7773 (mod 16384): B = 71642386 (mod 150994944), clock 24, endpoint 2269370 + 4782969 z. -/
def route42 : Chain :=
  ⟨⟨71642386, 150994944⟩, 24, [], 24⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71642386 150994944 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7977 (mod 16384): B = 73522450 (mod 150994944), clock 24, endpoint 20960309 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨73522450, 150994944⟩, 24, [], 24⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73522450 150994944 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 8367 (mod 16384): B = 77116690 (mod 150994944), clock 24, endpoint 814259 + 1594323 z. -/
def route44 : Chain :=
  ⟨⟨77116690, 150994944⟩, 24, [], 24⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77116690 150994944 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 8776 (mod 16384): B = 80886034 (mod 150994944), clock 24, endpoint 7686524 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨80886034, 150994944⟩, 24, [], 24⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80886034 150994944 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 8960 (mod 16384): B = 82581778 (mod 150994944), clock 24, endpoint 7847669 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨82581778, 150994944⟩, 24, [], 24⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82581778 150994944 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 9305 (mod 16384): B = 85761298 (mod 150994944), clock 24, endpoint 24449447 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨85761298, 150994944⟩, 24, [], 24⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85761298 150994944 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 9370 (mod 16384): B = 86360338 (mod 150994944), clock 24, endpoint 8206742 + 14348907 z. -/
def route48 : Chain :=
  ⟨⟨86360338, 150994944⟩, 24, [], 24⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86360338 150994944 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 9441 (mod 16384): B = 87014674 (mod 150994944), clock 24, endpoint 8268923 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨87014674, 150994944⟩, 24, [], 24⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87014674 150994944 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 9609 (mod 16384): B = 88562962 (mod 150994944), clock 24, endpoint 75744497 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨88562962, 150994944⟩, 24, [], 24⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88562962 150994944 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 9909 (mod 16384): B = 91327762 (mod 150994944), clock 24, endpoint 8678792 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨91327762, 150994944⟩, 24, [], 24⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91327762 150994944 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 9922 (mod 16384): B = 91447570 (mod 150994944), clock 24, endpoint 8690177 + 14348907 z. -/
def route52 : Chain :=
  ⟨⟨91447570, 150994944⟩, 24, [], 24⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91447570 150994944 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 10091 (mod 16384): B = 93005074 (mod 150994944), clock 24, endpoint 2946062 + 4782969 z. -/
def route53 : Chain :=
  ⟨⟨93005074, 150994944⟩, 24, [], 24⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93005074 150994944 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 10430 (mod 16384): B = 96129298 (mod 150994944), clock 24, endpoint 3045026 + 4782969 z. -/
def route54 : Chain :=
  ⟨⟨96129298, 150994944⟩, 24, [], 24⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96129298 150994944 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 10437 (mod 16384): B = 96193810 (mod 150994944), clock 24, endpoint 27423623 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨96193810, 150994944⟩, 24, [], 24⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96193810 150994944 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 10515 (mod 16384): B = 96912658 (mod 150994944), clock 24, endpoint 9209519 + 14348907 z. -/
def route56 : Chain :=
  ⟨⟨96912658, 150994944⟩, 24, [], 24⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96912658 150994944 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 10517 (mod 16384): B = 96931090 (mod 150994944), clock 24, endpoint 3070424 + 4782969 z. -/
def route57 : Chain :=
  ⟨⟨96931090, 150994944⟩, 24, [], 24⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96931090 150994944 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 10600 (mod 16384): B = 97696018 (mod 150994944), clock 24, endpoint 9283961 + 14348907 z. -/
def route58 : Chain :=
  ⟨⟨97696018, 150994944⟩, 24, [], 24⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97696018 150994944 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 10729 (mod 16384): B = 98884882 (mod 150994944), clock 24, endpoint 9396938 + 14348907 z. -/
def route59 : Chain :=
  ⟨⟨98884882, 150994944⟩, 24, [], 24⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98884882 150994944 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 10897 (mod 16384): B = 100433170 (mod 150994944), clock 24, endpoint 9544070 + 14348907 z. -/
def route60 : Chain :=
  ⟨⟨100433170, 150994944⟩, 24, [], 24⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100433170 150994944 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 10911 (mod 16384): B = 100562194 (mod 150994944), clock 24, endpoint 3185444 + 4782969 z. -/
def route61 : Chain :=
  ⟨⟨100562194, 150994944⟩, 24, [], 24⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100562194 150994944 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 10945 (mod 16384): B = 100875538 (mod 150994944), clock 24, endpoint 28758323 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨100875538, 150994944⟩, 24, [], 24⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100875538 150994944 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 10981 (mod 16384): B = 101207314 (mod 150994944), clock 24, endpoint 86558726 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨101207314, 150994944⟩, 24, [], 24⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101207314 150994944 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 10989 (mod 16384): B = 101281042 (mod 150994944), clock 24, endpoint 28873928 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨101281042, 150994944⟩, 24, [], 24⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101281042 150994944 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 11005 (mod 16384): B = 101428498 (mod 150994944), clock 24, endpoint 28915967 + 43046721 z. -/
def route65 : Chain :=
  ⟨⟨101428498, 150994944⟩, 24, [], 24⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101428498 150994944 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 11010 (mod 16384): B = 101474578 (mod 150994944), clock 24, endpoint 9643034 + 14348907 z. -/
def route66 : Chain :=
  ⟨⟨101474578, 150994944⟩, 24, [], 24⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101474578 150994944 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 11549 (mod 16384): B = 106442002 (mod 150994944), clock 24, endpoint 10115084 + 14348907 z. -/
def route67 : Chain :=
  ⟨⟨106442002, 150994944⟩, 24, [], 24⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106442002 150994944 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 12157 (mod 16384): B = 112045330 (mod 150994944), clock 24, endpoint 3549188 + 4782969 z. -/
def route68 : Chain :=
  ⟨⟨112045330, 150994944⟩, 24, [], 24⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112045330 150994944 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 12161 (mod 16384): B = 112082194 (mod 150994944), clock 24, endpoint 31953197 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨112082194, 150994944⟩, 24, [], 24⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112082194 150994944 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 12345 (mod 16384): B = 113777938 (mod 150994944), clock 24, endpoint 32436632 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨113777938, 150994944⟩, 24, [], 24⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113777938 150994944 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 12500 (mod 16384): B = 115206418 (mod 150994944), clock 24, endpoint 32843873 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨115206418, 150994944⟩, 24, [], 24⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115206418 150994944 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 12669 (mod 16384): B = 116763922 (mod 150994944), clock 24, endpoint 11095967 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨116763922, 150994944⟩, 24, [], 24⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116763922 150994944 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 12779 (mod 16384): B = 117777682 (mod 150994944), clock 24, endpoint 11192303 + 14348907 z. -/
def route73 : Chain :=
  ⟨⟨117777682, 150994944⟩, 24, [], 24⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117777682 150994944 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 13189 (mod 16384): B = 121556242 (mod 150994944), clock 24, endpoint 11551376 + 14348907 z. -/
def route74 : Chain :=
  ⟨⟨121556242, 150994944⟩, 24, [], 24⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121556242 150994944 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 13357 (mod 16384): B = 123104530 (mod 150994944), clock 24, endpoint 11698508 + 14348907 z. -/
def route75 : Chain :=
  ⟨⟨123104530, 150994944⟩, 24, [], 24⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123104530 150994944 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 13470 (mod 16384): B = 124145938 (mod 150994944), clock 24, endpoint 11797472 + 14348907 z. -/
def route76 : Chain :=
  ⟨⟨124145938, 150994944⟩, 24, [], 24⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124145938 150994944 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 13730 (mod 16384): B = 126542098 (mod 150994944), clock 24, endpoint 36075530 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨126542098, 150994944⟩, 24, [], 24⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126542098 150994944 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 13964 (mod 16384): B = 128698642 (mod 150994944), clock 24, endpoint 12230111 + 14348907 z. -/
def route78 : Chain :=
  ⟨⟨128698642, 150994944⟩, 24, [], 24⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128698642 150994944 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 13970 (mod 16384): B = 128753938 (mod 150994944), clock 24, endpoint 36706097 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨128753938, 150994944⟩, 24, [], 24⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128753938 150994944 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 14290 (mod 16384): B = 131703058 (mod 150994944), clock 24, endpoint 12515618 + 14348907 z. -/
def route80 : Chain :=
  ⟨⟨131703058, 150994944⟩, 24, [], 24⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131703058 150994944 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 14293 (mod 16384): B = 131730706 (mod 150994944), clock 24, endpoint 12518246 + 14348907 z. -/
def route81 : Chain :=
  ⟨⟨131730706, 150994944⟩, 24, [], 24⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131730706 150994944 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 14829 (mod 16384): B = 136670482 (mod 150994944), clock 24, endpoint 12987668 + 14348907 z. -/
def route82 : Chain :=
  ⟨⟨136670482, 150994944⟩, 24, [], 24⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136670482 150994944 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 15554 (mod 16384): B = 143352082 (mod 150994944), clock 24, endpoint 40867841 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨143352082, 150994944⟩, 24, [], 24⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143352082 150994944 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 15909 (mod 16384): B = 146623762 (mod 150994944), clock 24, endpoint 41800556 + 43046721 z. -/
def route84 : Chain :=
  ⟨⟨146623762, 150994944⟩, 24, [], 24⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146623762 150994944 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 16021 (mod 16384): B = 147655954 (mod 150994944), clock 24, endpoint 4677203 + 4782969 z. -/
def route85 : Chain :=
  ⟨⟨147655954, 150994944⟩, 24, [], 24⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147655954 150994944 :=
  path (face J) hinv route85 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth14
