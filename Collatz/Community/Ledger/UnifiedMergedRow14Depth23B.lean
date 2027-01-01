import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 B: 2278 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23B
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 576688 (mod 8388608): B = 5442312630034 (mod 79164837199872), clock 43, endpoint 6472022546 + 94143178827 z. -/
def route0 : Chain :=
  ⟨⟨5442312630034, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5442312630034 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 576750 (mod 8388608): B = 5442897735442 (mod 79164837199872), clock 43, endpoint 19418155067 + 282429536481 z. -/
def route1 : Chain :=
  ⟨⟨5442897735442, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5442897735442 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 577181 (mod 8388608): B = 5446965161746 (mod 79164837199872), clock 43, endpoint 6477555359 + 94143178827 z. -/
def route2 : Chain :=
  ⟨⟨5446965161746, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5446965161746 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 577643 (mod 8388608): B = 5451325140754 (mod 79164837199872), clock 43, endpoint 175033987121 + 2541865828329 z. -/
def route3 : Chain :=
  ⟨⟨5451325140754, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5451325140754 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 577655 (mod 8388608): B = 5451438386962 (mod 79164837199872), clock 43, endpoint 19448624810 + 282429536481 z. -/
def route4 : Chain :=
  ⟨⟨5451438386962, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5451438386962 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 577757 (mod 8388608): B = 5452400979730 (mod 79164837199872), clock 43, endpoint 2161339886 + 31381059609 z. -/
def route5 : Chain :=
  ⟨⟨5452400979730, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5452400979730 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 577899 (mod 8388608): B = 5453741059858 (mod 79164837199872), clock 43, endpoint 19456839857 + 282429536481 z. -/
def route6 : Chain :=
  ⟨⟨5453741059858, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5453741059858 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 578003 (mod 8388608): B = 5454722526994 (mod 79164837199872), clock 43, endpoint 19460341352 + 282429536481 z. -/
def route7 : Chain :=
  ⟨⟨5454722526994, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5454722526994 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 578027 (mod 8388608): B = 5454949019410 (mod 79164837199872), clock 43, endpoint 19461149390 + 282429536481 z. -/
def route8 : Chain :=
  ⟨⟨5454949019410, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5454949019410 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 578255 (mod 8388608): B = 5457100697362 (mod 79164837199872), clock 43, endpoint 6489608582 + 94143178827 z. -/
def route9 : Chain :=
  ⟨⟨5457100697362, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5457100697362 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 579264 (mod 8388608): B = 5466622816018 (mod 79164837199872), clock 43, endpoint 6500932328 + 94143178827 z. -/
def route10 : Chain :=
  ⟨⟨5466622816018, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5466622816018 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 579282 (mod 8388608): B = 5466792685330 (mod 79164837199872), clock 43, endpoint 19503403013 + 282429536481 z. -/
def route11 : Chain :=
  ⟨⟨5466792685330, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5466792685330 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 579361 (mod 8388608): B = 5467538222866 (mod 79164837199872), clock 43, endpoint 19506062801 + 282429536481 z. -/
def route12 : Chain :=
  ⟨⟨5467538222866, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5467538222866 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 579823 (mod 8388608): B = 5471898201874 (mod 79164837199872), clock 43, endpoint 6507205841 + 94143178827 z. -/
def route13 : Chain :=
  ⟨⟨5471898201874, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5471898201874 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 579976 (mod 8388608): B = 5473342091026 (mod 79164837199872), clock 43, endpoint 19526768759 + 282429536481 z. -/
def route14 : Chain :=
  ⟨⟨5473342091026, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5473342091026 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 579995 (mod 8388608): B = 5473521397522 (mod 79164837199872), clock 43, endpoint 6509136152 + 94143178827 z. -/
def route15 : Chain :=
  ⟨⟨5473521397522, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5473521397522 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 580297 (mod 8388608): B = 5476371427090 (mod 79164837199872), clock 43, endpoint 2170841807 + 31381059609 z. -/
def route16 : Chain :=
  ⟨⟨5476371427090, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5476371427090 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 580708 (mod 8388608): B = 5480250109714 (mod 79164837199872), clock 43, endpoint 19551413900 + 282429536481 z. -/
def route17 : Chain :=
  ⟨⟨5480250109714, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5480250109714 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 580759 (mod 8388608): B = 5480731406098 (mod 79164837199872), clock 43, endpoint 58659392936 + 847288609443 z. -/
def route18 : Chain :=
  ⟨⟨5480731406098, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5480731406098 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 580797 (mod 8388608): B = 5481090019090 (mod 79164837199872), clock 43, endpoint 6518136791 + 94143178827 z. -/
def route19 : Chain :=
  ⟨⟨5481090019090, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5481090019090 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 581072 (mod 8388608): B = 5483685244690 (mod 79164837199872), clock 43, endpoint 58691007398 + 847288609443 z. -/
def route20 : Chain :=
  ⟨⟨5483685244690, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5483685244690 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 581136 (mod 8388608): B = 5484289224466 (mod 79164837199872), clock 43, endpoint 19565823899 + 282429536481 z. -/
def route21 : Chain :=
  ⟨⟨5484289224466, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5484289224466 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 581597 (mod 8388608): B = 5488639766290 (mod 79164837199872), clock 43, endpoint 6527114984 + 94143178827 z. -/
def route22 : Chain :=
  ⟨⟨5488639766290, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5488639766290 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 581666 (mod 8388608): B = 5489290931986 (mod 79164837199872), clock 43, endpoint 6527889353 + 94143178827 z. -/
def route23 : Chain :=
  ⟨⟨5489290931986, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5489290931986 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 582052 (mod 8388608): B = 5492933685010 (mod 79164837199872), clock 43, endpoint 176369975930 + 2541865828329 z. -/
def route24 : Chain :=
  ⟨⟨5492933685010, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5492933685010 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 582076 (mod 8388608): B = 5493160177426 (mod 79164837199872), clock 43, endpoint 19597472030 + 282429536481 z. -/
def route25 : Chain :=
  ⟨⟨5493160177426, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5493160177426 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 582223 (mod 8388608): B = 5494547443474 (mod 79164837199872), clock 43, endpoint 58807263782 + 847288609443 z. -/
def route26 : Chain :=
  ⟨⟨5494547443474, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5494547443474 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 582401 (mod 8388608): B = 5496227262226 (mod 79164837199872), clock 43, endpoint 19608414203 + 282429536481 z. -/
def route27 : Chain :=
  ⟨⟨5496227262226, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5496227262226 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 582656 (mod 8388608): B = 5498633744146 (mod 79164837199872), clock 43, endpoint 19616999600 + 282429536481 z. -/
def route28 : Chain :=
  ⟨⟨5498633744146, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5498633744146 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 582708 (mod 8388608): B = 5499124477714 (mod 79164837199872), clock 43, endpoint 58856251043 + 847288609443 z. -/
def route29 : Chain :=
  ⟨⟨5499124477714, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5499124477714 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 583047 (mod 8388608): B = 5502323683090 (mod 79164837199872), clock 43, endpoint 2181129320 + 31381059609 z. -/
def route30 : Chain :=
  ⟨⟨5502323683090, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5502323683090 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 583082 (mod 8388608): B = 5502653984530 (mod 79164837199872), clock 43, endpoint 2181260252 + 31381059609 z. -/
def route31 : Chain :=
  ⟨⟨5502653984530, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5502653984530 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 583233 (mod 8388608): B = 5504078999314 (mod 79164837199872), clock 43, endpoint 6545475389 + 94143178827 z. -/
def route32 : Chain :=
  ⟨⟨5504078999314, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5504078999314 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 583257 (mod 8388608): B = 5504305491730 (mod 79164837199872), clock 43, endpoint 2181914912 + 31381059609 z. -/
def route33 : Chain :=
  ⟨⟨5504305491730, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5504305491730 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 583271 (mod 8388608): B = 5504437612306 (mod 79164837199872), clock 43, endpoint 727322429 + 10460353203 z. -/
def route34 : Chain :=
  ⟨⟨5504437612306, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5504437612306 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 583284 (mod 8388608): B = 5504560295698 (mod 79164837199872), clock 43, endpoint 58914429734 + 847288609443 z. -/
def route35 : Chain :=
  ⟨⟨5504560295698, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5504560295698 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 583534 (mod 8388608): B = 5506919591698 (mod 79164837199872), clock 43, endpoint 2182951145 + 31381059609 z. -/
def route36 : Chain :=
  ⟨⟨5506919591698, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5506919591698 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 583579 (mod 8388608): B = 5507344264978 (mod 79164837199872), clock 43, endpoint 58944226115 + 847288609443 z. -/
def route37 : Chain :=
  ⟨⟨5507344264978, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507344264978 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 583677 (mod 8388608): B = 5508269109010 (mod 79164837199872), clock 43, endpoint 2183486096 + 31381059609 z. -/
def route38 : Chain :=
  ⟨⟨5508269109010, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5508269109010 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 584119 (mod 8388608): B = 5512440344338 (mod 79164837199872), clock 43, endpoint 19666256213 + 282429536481 z. -/
def route39 : Chain :=
  ⟨⟨5512440344338, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5512440344338 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 584417 (mod 8388608): B = 5515252625170 (mod 79164837199872), clock 43, endpoint 6558763115 + 94143178827 z. -/
def route40 : Chain :=
  ⟨⟨5515252625170, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5515252625170 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 584443 (mod 8388608): B = 5515497991954 (mod 79164837199872), clock 43, endpoint 19677164717 + 282429536481 z. -/
def route41 : Chain :=
  ⟨⟨5515497991954, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5515497991954 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 584610 (mod 8388608): B = 5517074001682 (mod 79164837199872), clock 43, endpoint 19682787314 + 282429536481 z. -/
def route42 : Chain :=
  ⟨⟨5517074001682, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5517074001682 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 584814 (mod 8388608): B = 5518999187218 (mod 79164837199872), clock 43, endpoint 177206900654 + 2541865828329 z. -/
def route43 : Chain :=
  ⟨⟨5518999187218, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5518999187218 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 585178 (mod 8388608): B = 5522434322194 (mod 79164837199872), clock 43, endpoint 19701910862 + 282429536481 z. -/
def route44 : Chain :=
  ⟨⟨5522434322194, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5522434322194 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 585217 (mod 8388608): B = 5522802372370 (mod 79164837199872), clock 43, endpoint 6567741308 + 94143178827 z. -/
def route45 : Chain :=
  ⟨⟨5522802372370, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5522802372370 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 585627 (mod 8388608): B = 5526671617810 (mod 79164837199872), clock 43, endpoint 19717027895 + 282429536481 z. -/
def route46 : Chain :=
  ⟨⟨5526671617810, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5526671617810 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 585810 (mod 8388608): B = 5528398622482 (mod 79164837199872), clock 43, endpoint 6574396394 + 94143178827 z. -/
def route47 : Chain :=
  ⟨⟨5528398622482, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5528398622482 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 585952 (mod 8388608): B = 5529738702610 (mod 79164837199872), clock 43, endpoint 19727970068 + 282429536481 z. -/
def route48 : Chain :=
  ⟨⟨5529738702610, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5529738702610 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 585983 (mod 8388608): B = 5530031255314 (mod 79164837199872), clock 43, endpoint 6576337928 + 94143178827 z. -/
def route49 : Chain :=
  ⟨⟨5530031255314, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5530031255314 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 586079 (mod 8388608): B = 5530937224978 (mod 79164837199872), clock 43, endpoint 730823924 + 10460353203 z. -/
def route50 : Chain :=
  ⟨⟨5530937224978, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5530937224978 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 586185 (mod 8388608): B = 5531937566482 (mod 79164837199872), clock 43, endpoint 2192868308 + 31381059609 z. -/
def route51 : Chain :=
  ⟨⟨5531937566482, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5531937566482 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 586575 (mod 8388608): B = 5535618068242 (mod 79164837199872), clock 43, endpoint 6582981791 + 94143178827 z. -/
def route52 : Chain :=
  ⟨⟨5535618068242, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5535618068242 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 587062 (mod 8388608): B = 5540213976850 (mod 79164837199872), clock 43, endpoint 6588447266 + 94143178827 z. -/
def route53 : Chain :=
  ⟨⟨5540213976850, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5540213976850 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 587586 (mod 8388608): B = 5545159061266 (mod 79164837199872), clock 43, endpoint 6594327983 + 94143178827 z. -/
def route54 : Chain :=
  ⟨⟨5545159061266, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5545159061266 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 587751 (mod 8388608): B = 5546716196626 (mod 79164837199872), clock 43, endpoint 2198726579 + 31381059609 z. -/
def route55 : Chain :=
  ⟨⟨5546716196626, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5546716196626 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 587990 (mod 8388608): B = 5548971683602 (mod 79164837199872), clock 43, endpoint 2199620657 + 31381059609 z. -/
def route56 : Chain :=
  ⟨⟨5548971683602, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5548971683602 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 588018 (mod 8388608): B = 5549235924754 (mod 79164837199872), clock 43, endpoint 19797528620 + 282429536481 z. -/
def route57 : Chain :=
  ⟨⟨5549235924754, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549235924754 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 588176 (mod 8388608): B = 5550726999826 (mod 79164837199872), clock 43, endpoint 6600949400 + 94143178827 z. -/
def route58 : Chain :=
  ⟨⟨5550726999826, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5550726999826 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 588381 (mod 8388608): B = 5552661622546 (mod 79164837199872), clock 43, endpoint 2201083355 + 31381059609 z. -/
def route59 : Chain :=
  ⟨⟨5552661622546, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5552661622546 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 588471 (mod 8388608): B = 5553510969106 (mod 79164837199872), clock 43, endpoint 19812780326 + 282429536481 z. -/
def route60 : Chain :=
  ⟨⟨5553510969106, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5553510969106 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 588516 (mod 8388608): B = 5553935642386 (mod 79164837199872), clock 43, endpoint 19814295395 + 282429536481 z. -/
def route61 : Chain :=
  ⟨⟨5553935642386, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5553935642386 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 588770 (mod 8388608): B = 5556332687122 (mod 79164837199872), clock 43, endpoint 6607615709 + 94143178827 z. -/
def route62 : Chain :=
  ⟨⟨5556332687122, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5556332687122 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 589184 (mod 8388608): B = 5560239681298 (mod 79164837199872), clock 43, endpoint 59510357309 + 847288609443 z. -/
def route63 : Chain :=
  ⟨⟨5560239681298, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5560239681298 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 589201 (mod 8388608): B = 5560400113426 (mod 79164837199872), clock 43, endpoint 19837358129 + 282429536481 z. -/
def route64 : Chain :=
  ⟨⟨5560400113426, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5560400113426 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 589257 (mod 8388608): B = 5560928595730 (mod 79164837199872), clock 43, endpoint 6613081184 + 94143178827 z. -/
def route65 : Chain :=
  ⟨⟨5560928595730, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5560928595730 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 589550 (mod 8388608): B = 5563693690642 (mod 79164837199872), clock 43, endpoint 19849108340 + 282429536481 z. -/
def route66 : Chain :=
  ⟨⟨5563693690642, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5563693690642 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 589654 (mod 8388608): B = 5564675157778 (mod 79164837199872), clock 43, endpoint 19852609835 + 282429536481 z. -/
def route67 : Chain :=
  ⟨⟨5564675157778, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5564675157778 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 590125 (mod 8388608): B = 5569120071442 (mod 79164837199872), clock 43, endpoint 6622822523 + 94143178827 z. -/
def route68 : Chain :=
  ⟨⟨5569120071442, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5569120071442 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 590192 (mod 8388608): B = 5569752362770 (mod 79164837199872), clock 43, endpoint 536509530146 + 7625597484987 z. -/
def route69 : Chain :=
  ⟨⟨5569752362770, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5569752362770 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 590231 (mod 8388608): B = 5570120412946 (mod 79164837199872), clock 43, endpoint 6624012134 + 94143178827 z. -/
def route70 : Chain :=
  ⟨⟨5570120412946, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5570120412946 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 590334 (mod 8388608): B = 5571092442898 (mod 79164837199872), clock 43, endpoint 6625168076 + 94143178827 z. -/
def route71 : Chain :=
  ⟨⟨5571092442898, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5571092442898 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 590780 (mod 8388608): B = 5575301426962 (mod 79164837199872), clock 43, endpoint 59671560764 + 847288609443 z. -/
def route72 : Chain :=
  ⟨⟨5575301426962, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5575301426962 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 590878 (mod 8388608): B = 5576226270994 (mod 79164837199872), clock 43, endpoint 59681459222 + 847288609443 z. -/
def route73 : Chain :=
  ⟨⟨5576226270994, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5576226270994 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 591023 (mod 8388608): B = 5577594662674 (mod 79164837199872), clock 43, endpoint 2210966849 + 31381059609 z. -/
def route74 : Chain :=
  ⟨⟨5577594662674, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5577594662674 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 591100 (mod 8388608): B = 5578321325842 (mod 79164837199872), clock 43, endpoint 6633764696 + 94143178827 z. -/
def route75 : Chain :=
  ⟨⟨5578321325842, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5578321325842 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 591395 (mod 8388608): B = 5581105295122 (mod 79164837199872), clock 43, endpoint 59733678638 + 847288609443 z. -/
def route76 : Chain :=
  ⟨⟨5581105295122, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5581105295122 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 592487 (mod 8388608): B = 5591410700050 (mod 79164837199872), clock 43, endpoint 2216443547 + 31381059609 z. -/
def route77 : Chain :=
  ⟨⟨5591410700050, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5591410700050 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 592809 (mod 8388608): B = 5594449473298 (mod 79164837199872), clock 43, endpoint 6652944362 + 94143178827 z. -/
def route78 : Chain :=
  ⟨⟨5594449473298, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5594449473298 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 592884 (mod 8388608): B = 5595157262098 (mod 79164837199872), clock 43, endpoint 538956671366 + 7625597484987 z. -/
def route79 : Chain :=
  ⟨⟨5595157262098, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5595157262098 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 592926 (mod 8388608): B = 5595553623826 (mod 79164837199872), clock 43, endpoint 19962772265 + 282429536481 z. -/
def route80 : Chain :=
  ⟨⟨5595553623826, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5595553623826 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 593003 (mod 8388608): B = 5596280286994 (mod 79164837199872), clock 43, endpoint 2218373858 + 31381059609 z. -/
def route81 : Chain :=
  ⟨⟨5596280286994, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5596280286994 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 593086 (mod 8388608): B = 5597063573266 (mod 79164837199872), clock 43, endpoint 6656053061 + 94143178827 z. -/
def route82 : Chain :=
  ⟨⟨5597063573266, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5597063573266 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 593259 (mod 8388608): B = 5598696206098 (mod 79164837199872), clock 43, endpoint 6657994595 + 94143178827 z. -/
def route83 : Chain :=
  ⟨⟨5598696206098, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5598696206098 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 593643 (mod 8388608): B = 5602320084754 (mod 79164837199872), clock 43, endpoint 6662304128 + 94143178827 z. -/
def route84 : Chain :=
  ⟨⟨5602320084754, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5602320084754 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 594039 (mod 8388608): B = 5606057209618 (mod 79164837199872), clock 43, endpoint 180002204984 + 2541865828329 z. -/
def route85 : Chain :=
  ⟨⟨5606057209618, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5606057209618 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 594051 (mod 8388608): B = 5606170455826 (mod 79164837199872), clock 43, endpoint 20000649017 + 282429536481 z. -/
def route86 : Chain :=
  ⟨⟨5606170455826, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5606170455826 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 594064 (mod 8388608): B = 5606293139218 (mod 79164837199872), clock 43, endpoint 60003260111 + 847288609443 z. -/
def route87 : Chain :=
  ⟨⟨5606293139218, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5606293139218 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 594539 (mod 8388608): B = 5610775801618 (mod 79164837199872), clock 43, endpoint 20017079111 + 282429536481 z. -/
def route88 : Chain :=
  ⟨⟨5610775801618, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5610775801618 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 594655 (mod 8388608): B = 5611870514962 (mod 79164837199872), clock 43, endpoint 6673661543 + 94143178827 z. -/
def route89 : Chain :=
  ⟨⟨5611870514962, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5611870514962 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 594930 (mod 8388608): B = 5614465740562 (mod 79164837199872), clock 43, endpoint 6676747796 + 94143178827 z. -/
def route90 : Chain :=
  ⟨⟨5614465740562, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5614465740562 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 595084 (mod 8388608): B = 5615919066898 (mod 79164837199872), clock 43, endpoint 20035428293 + 282429536481 z. -/
def route91 : Chain :=
  ⟨⟨5615919066898, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5615919066898 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 595347 (mod 8388608): B = 5618401046290 (mod 79164837199872), clock 43, endpoint 6681427679 + 94143178827 z. -/
def route92 : Chain :=
  ⟨⟨5618401046290, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5618401046290 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 595371 (mod 8388608): B = 5618627538706 (mod 79164837199872), clock 43, endpoint 2227232342 + 31381059609 z. -/
def route93 : Chain :=
  ⟨⟨5618627538706, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5618627538706 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 595734 (mod 8388608): B = 5622053236498 (mod 79164837199872), clock 43, endpoint 6685770881 + 94143178827 z. -/
def route94 : Chain :=
  ⟨⟨5622053236498, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5622053236498 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 595753 (mod 8388608): B = 5622232542994 (mod 79164837199872), clock 43, endpoint 2228661371 + 31381059609 z. -/
def route95 : Chain :=
  ⟨⟨5622232542994, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5622232542994 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 596138 (mod 8388608): B = 5625865858834 (mod 79164837199872), clock 43, endpoint 60212743805 + 847288609443 z. -/
def route96 : Chain :=
  ⟨⟨5625865858834, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5625865858834 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 596422 (mod 8388608): B = 5628546019090 (mod 79164837199872), clock 43, endpoint 20080476377 + 282429536481 z. -/
def route97 : Chain :=
  ⟨⟨5628546019090, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5628546019090 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 596627 (mod 8388608): B = 5630480641810 (mod 79164837199872), clock 43, endpoint 20087378363 + 282429536481 z. -/
def route98 : Chain :=
  ⟨⟨5630480641810, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5630480641810 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 596790 (mod 8388608): B = 5632018902802 (mod 79164837199872), clock 43, endpoint 20092866284 + 282429536481 z. -/
def route99 : Chain :=
  ⟨⟨5632018902802, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5632018902802 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 597120 (mod 8388608): B = 5635133173522 (mod 79164837199872), clock 43, endpoint 60311930393 + 847288609443 z. -/
def route100 : Chain :=
  ⟨⟨5635133173522, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5635133173522 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 597139 (mod 8388608): B = 5635312480018 (mod 79164837199872), clock 43, endpoint 60313849481 + 847288609443 z. -/
def route101 : Chain :=
  ⟨⟨5635312480018, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5635312480018 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 597393 (mod 8388608): B = 5637709524754 (mod 79164837199872), clock 43, endpoint 20113168223 + 282429536481 z. -/
def route102 : Chain :=
  ⟨⟨5637709524754, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5637709524754 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 597599 (mod 8388608): B = 5639653584658 (mod 79164837199872), clock 43, endpoint 2235567098 + 31381059609 z. -/
def route103 : Chain :=
  ⟨⟨5639653584658, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5639653584658 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 598689 (mod 8388608): B = 5649940115218 (mod 79164837199872), clock 43, endpoint 6718934081 + 94143178827 z. -/
def route104 : Chain :=
  ⟨⟨5649940115218, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5649940115218 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 599176 (mod 8388608): B = 5654536023826 (mod 79164837199872), clock 43, endpoint 6724399556 + 94143178827 z. -/
def route105 : Chain :=
  ⟨⟨5654536023826, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5654536023826 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 599792 (mod 8388608): B = 5660349329170 (mod 79164837199872), clock 43, endpoint 2243770922 + 31381059609 z. -/
def route106 : Chain :=
  ⟨⟨5660349329170, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5660349329170 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 599920 (mod 8388608): B = 5661557288722 (mod 79164837199872), clock 43, endpoint 60594743477 + 847288609443 z. -/
def route107 : Chain :=
  ⟨⟨5661557288722, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5661557288722 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 600063 (mod 8388608): B = 5662906806034 (mod 79164837199872), clock 43, endpoint 20203062383 + 282429536481 z. -/
def route108 : Chain :=
  ⟨⟨5662906806034, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5662906806034 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 600795 (mod 8388608): B = 5669814824722 (mod 79164837199872), clock 43, endpoint 20227707524 + 282429536481 z. -/
def route109 : Chain :=
  ⟨⟨5669814824722, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5669814824722 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 601156 (mod 8388608): B = 5673221648146 (mod 79164837199872), clock 43, endpoint 182158755758 + 2541865828329 z. -/
def route110 : Chain :=
  ⟨⟨5673221648146, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5673221648146 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 601928 (mod 8388608): B = 5680507154194 (mod 79164837199872), clock 43, endpoint 6755284541 + 94143178827 z. -/
def route111 : Chain :=
  ⟨⟨5680507154194, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5680507154194 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 602125 (mod 8388608): B = 5682366279442 (mod 79164837199872), clock 43, endpoint 2252498474 + 31381059609 z. -/
def route112 : Chain :=
  ⟨⟨5682366279442, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5682366279442 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 602270 (mod 8388608): B = 5683734671122 (mod 79164837199872), clock 43, endpoint 182496313376 + 2541865828329 z. -/
def route113 : Chain :=
  ⟨⟨5683734671122, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5683734671122 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 602612 (mod 8388608): B = 5686962188050 (mod 79164837199872), clock 43, endpoint 60866648057 + 847288609443 z. -/
def route114 : Chain :=
  ⟨⟨5686962188050, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5686962188050 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 602692 (mod 8388608): B = 5687717162770 (mod 79164837199872), clock 43, endpoint 6763858715 + 94143178827 z. -/
def route115 : Chain :=
  ⟨⟨5687717162770, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5687717162770 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 602751 (mod 8388608): B = 5688273956626 (mod 79164837199872), clock 43, endpoint 751613429 + 10460353203 z. -/
def route116 : Chain :=
  ⟨⟨5688273956626, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5688273956626 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 602972 (mod 8388608): B = 5690359574290 (mod 79164837199872), clock 43, endpoint 6767001083 + 94143178827 z. -/
def route117 : Chain :=
  ⟨⟨5690359574290, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5690359574290 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 603508 (mod 8388608): B = 5695417904914 (mod 79164837199872), clock 43, endpoint 20319049415 + 282429536481 z. -/
def route118 : Chain :=
  ⟨⟨5695417904914, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5695417904914 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 603681 (mod 8388608): B = 5697050537746 (mod 79164837199872), clock 43, endpoint 60974622053 + 847288609443 z. -/
def route119 : Chain :=
  ⟨⟨5697050537746, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5697050537746 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 603691 (mod 8388608): B = 5697144909586 (mod 79164837199872), clock 43, endpoint 2258356745 + 31381059609 z. -/
def route120 : Chain :=
  ⟨⟨5697144909586, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5697144909586 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 604224 (mod 8388608): B = 5702174928658 (mod 79164837199872), clock 43, endpoint 6781051955 + 94143178827 z. -/
def route121 : Chain :=
  ⟨⟨5702174928658, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702174928658 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 604289 (mod 8388608): B = 5702788345618 (mod 79164837199872), clock 43, endpoint 2260593812 + 31381059609 z. -/
def route122 : Chain :=
  ⟨⟨5702788345618, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702788345618 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 604796 (mod 8388608): B = 5707572997906 (mod 79164837199872), clock 43, endpoint 20362414088 + 282429536481 z. -/
def route123 : Chain :=
  ⟨⟨5707572997906, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5707572997906 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 604848 (mod 8388608): B = 5708063731474 (mod 79164837199872), clock 43, endpoint 61092494507 + 847288609443 z. -/
def route124 : Chain :=
  ⟨⟨5708063731474, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5708063731474 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 605085 (mod 8388608): B = 5710300344082 (mod 79164837199872), clock 43, endpoint 2263571579 + 31381059609 z. -/
def route125 : Chain :=
  ⟨⟨5710300344082, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5710300344082 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 605321 (mod 8388608): B = 5712527519506 (mod 79164837199872), clock 43, endpoint 20380089908 + 282429536481 z. -/
def route126 : Chain :=
  ⟨⟨5712527519506, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5712527519506 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 605632 (mod 8388608): B = 5715462483730 (mod 79164837199872), clock 43, endpoint 20390560724 + 282429536481 z. -/
def route127 : Chain :=
  ⟨⟨5715462483730, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5715462483730 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 605840 (mod 8388608): B = 5717425418002 (mod 79164837199872), clock 43, endpoint 183578073428 + 2541865828329 z. -/
def route128 : Chain :=
  ⟨⟨5717425418002, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5717425418002 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 606142 (mod 8388608): B = 5720275447570 (mod 79164837199872), clock 43, endpoint 6802577174 + 94143178827 z. -/
def route129 : Chain :=
  ⟨⟨5720275447570, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5720275447570 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 606294 (mod 8388608): B = 5721709899538 (mod 79164837199872), clock 43, endpoint 20412849089 + 282429536481 z. -/
def route130 : Chain :=
  ⟨⟨5721709899538, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5721709899538 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 606626 (mod 8388608): B = 5724843044626 (mod 79164837199872), clock 43, endpoint 6808008980 + 94143178827 z. -/
def route131 : Chain :=
  ⟨⟨5724843044626, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5724843044626 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 606928 (mod 8388608): B = 5727693074194 (mod 79164837199872), clock 43, endpoint 2270466083 + 31381059609 z. -/
def route132 : Chain :=
  ⟨⟨5727693074194, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5727693074194 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 607087 (mod 8388608): B = 5729193586450 (mod 79164837199872), clock 43, endpoint 6813182666 + 94143178827 z. -/
def route133 : Chain :=
  ⟨⟨5729193586450, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5729193586450 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 607384 (mod 8388608): B = 5731996430098 (mod 79164837199872), clock 43, endpoint 20449547453 + 282429536481 z. -/
def route134 : Chain :=
  ⟨⟨5731996430098, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5731996430098 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 607415 (mod 8388608): B = 5732288982802 (mod 79164837199872), clock 43, endpoint 2272287908 + 31381059609 z. -/
def route135 : Chain :=
  ⟨⟨5732288982802, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5732288982802 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 607421 (mod 8388608): B = 5732345605906 (mod 79164837199872), clock 43, endpoint 2272310354 + 31381059609 z. -/
def route136 : Chain :=
  ⟨⟨5732345605906, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5732345605906 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 607652 (mod 8388608): B = 5734525595410 (mod 79164837199872), clock 43, endpoint 61375711610 + 847288609443 z. -/
def route137 : Chain :=
  ⟨⟨5734525595410, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5734525595410 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 608227 (mod 8388608): B = 5739951976210 (mod 79164837199872), clock 43, endpoint 6825976589 + 94143178827 z. -/
def route138 : Chain :=
  ⟨⟨5739951976210, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5739951976210 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 608298 (mod 8388608): B = 5740622016274 (mod 79164837199872), clock 43, endpoint 758530379 + 10460353203 z. -/
def route139 : Chain :=
  ⟨⟨5740622016274, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5740622016274 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 608461 (mod 8388608): B = 5742160277266 (mod 79164837199872), clock 43, endpoint 758733635 + 10460353203 z. -/
def route140 : Chain :=
  ⟨⟨5742160277266, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5742160277266 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 608944 (mod 8388608): B = 5746718437138 (mod 79164837199872), clock 43, endpoint 61506209648 + 847288609443 z. -/
def route141 : Chain :=
  ⟨⟨5746718437138, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5746718437138 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 608956 (mod 8388608): B = 5746831683346 (mod 79164837199872), clock 43, endpoint 61507421705 + 847288609443 z. -/
def route142 : Chain :=
  ⟨⟨5746831683346, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5746831683346 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 609010 (mod 8388608): B = 5747341291282 (mod 79164837199872), clock 43, endpoint 20504291987 + 282429536481 z. -/
def route143 : Chain :=
  ⟨⟨5747341291282, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5747341291282 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 609098 (mod 8388608): B = 5748171763474 (mod 79164837199872), clock 43, endpoint 6835751597 + 94143178827 z. -/
def route144 : Chain :=
  ⟨⟨5748171763474, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5748171763474 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 609263 (mod 8388608): B = 5749728898834 (mod 79164837199872), clock 43, endpoint 759733706 + 10460353203 z. -/
def route145 : Chain :=
  ⟨⟨5749728898834, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5749728898834 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 609296 (mod 8388608): B = 5750040325906 (mod 79164837199872), clock 43, endpoint 61541763293 + 847288609443 z. -/
def route146 : Chain :=
  ⟨⟨5750040325906, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5750040325906 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 609742 (mod 8388608): B = 5754249309970 (mod 79164837199872), clock 43, endpoint 20528937128 + 282429536481 z. -/
def route147 : Chain :=
  ⟨⟨5754249309970, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5754249309970 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 609827 (mod 8388608): B = 5755051470610 (mod 79164837199872), clock 43, endpoint 61595396774 + 847288609443 z. -/
def route148 : Chain :=
  ⟨⟨5755051470610, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5755051470610 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 609952 (mod 8388608): B = 5756231118610 (mod 79164837199872), clock 43, endpoint 20536007456 + 282429536481 z. -/
def route149 : Chain :=
  ⟨⟨5756231118610, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5756231118610 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 610052 (mod 8388608): B = 5757174837010 (mod 79164837199872), clock 43, endpoint 184854368477 + 2541865828329 z. -/
def route150 : Chain :=
  ⟨⟨5757174837010, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5757174837010 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 610525 (mod 8388608): B = 5761638625042 (mod 79164837199872), clock 43, endpoint 61665898043 + 847288609443 z. -/
def route151 : Chain :=
  ⟨⟨5761638625042, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5761638625042 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 610770 (mod 8388608): B = 5763950735122 (mod 79164837199872), clock 43, endpoint 6854516021 + 94143178827 z. -/
def route152 : Chain :=
  ⟨⟨5763950735122, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5763950735122 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 610875 (mod 8388608): B = 5764941639442 (mod 79164837199872), clock 43, endpoint 6855694409 + 94143178827 z. -/
def route153 : Chain :=
  ⟨⟨5764941639442, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5764941639442 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 611001 (mod 8388608): B = 5766130724626 (mod 79164837199872), clock 43, endpoint 761900942 + 10460353203 z. -/
def route154 : Chain :=
  ⟨⟨5766130724626, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5766130724626 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 611219 (mod 8388608): B = 5768188030738 (mod 79164837199872), clock 43, endpoint 61735995281 + 847288609443 z. -/
def route155 : Chain :=
  ⟨⟨5768188030738, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5768188030738 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 611337 (mod 8388608): B = 5769301618450 (mod 79164837199872), clock 43, endpoint 6860879315 + 94143178827 z. -/
def route156 : Chain :=
  ⟨⟨5769301618450, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5769301618450 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 611559 (mod 8388608): B = 5771396673298 (mod 79164837199872), clock 43, endpoint 2287790255 + 31381059609 z. -/
def route157 : Chain :=
  ⟨⟨5771396673298, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5771396673298 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 611631 (mod 8388608): B = 5772076150546 (mod 79164837199872), clock 43, endpoint 762686534 + 10460353203 z. -/
def route158 : Chain :=
  ⟨⟨5772076150546, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5772076150546 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 611794 (mod 8388608): B = 5773614411538 (mod 79164837199872), clock 43, endpoint 20598024323 + 282429536481 z. -/
def route159 : Chain :=
  ⟨⟨5773614411538, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5773614411538 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 612151 (mod 8388608): B = 5776983486226 (mod 79164837199872), clock 43, endpoint 2290004876 + 31381059609 z. -/
def route160 : Chain :=
  ⟨⟨5776983486226, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5776983486226 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 613187 (mod 8388608): B = 5786760408850 (mod 79164837199872), clock 43, endpoint 61934772476 + 847288609443 z. -/
def route161 : Chain :=
  ⟨⟨5786760408850, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5786760408850 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 613275 (mod 8388608): B = 5787590881042 (mod 79164837199872), clock 43, endpoint 6882628988 + 94143178827 z. -/
def route162 : Chain :=
  ⟨⟨5787590881042, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5787590881042 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 614010 (mod 8388608): B = 5794527211282 (mod 79164837199872), clock 43, endpoint 6890877704 + 94143178827 z. -/
def route163 : Chain :=
  ⟨⟨5794527211282, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794527211282 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 614011 (mod 8388608): B = 5794536648466 (mod 79164837199872), clock 43, endpoint 62018000327 + 847288609443 z. -/
def route164 : Chain :=
  ⟨⟨5794536648466, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794536648466 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 614033 (mod 8388608): B = 5794744266514 (mod 79164837199872), clock 43, endpoint 20673407477 + 282429536481 z. -/
def route165 : Chain :=
  ⟨⟨5794744266514, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794744266514 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 614172 (mod 8388608): B = 5796056035090 (mod 79164837199872), clock 43, endpoint 20678087360 + 282429536481 z. -/
def route166 : Chain :=
  ⟨⟨5796056035090, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5796056035090 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 614239 (mod 8388608): B = 5796688326418 (mod 79164837199872), clock 43, endpoint 2297815904 + 31381059609 z. -/
def route167 : Chain :=
  ⟨⟨5796688326418, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5796688326418 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 614526 (mod 8388608): B = 5799396798226 (mod 79164837199872), clock 43, endpoint 62070017735 + 847288609443 z. -/
def route168 : Chain :=
  ⟨⟨5799396798226, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5799396798226 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 614561 (mod 8388608): B = 5799727099666 (mod 79164837199872), clock 43, endpoint 62073552899 + 847288609443 z. -/
def route169 : Chain :=
  ⟨⟨5799727099666, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5799727099666 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 615414 (mod 8388608): B = 5807777017618 (mod 79164837199872), clock 43, endpoint 20719903295 + 282429536481 z. -/
def route170 : Chain :=
  ⟨⟨5807777017618, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5807777017618 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 615446 (mod 8388608): B = 5808079007506 (mod 79164837199872), clock 43, endpoint 62162942033 + 847288609443 z. -/
def route171 : Chain :=
  ⟨⟨5808079007506, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5808079007506 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 615640 (mod 8388608): B = 5809909821202 (mod 79164837199872), clock 43, endpoint 62182536941 + 847288609443 z. -/
def route172 : Chain :=
  ⟨⟨5809909821202, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5809909821202 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 615770 (mod 8388608): B = 5811136655122 (mod 79164837199872), clock 43, endpoint 2303543243 + 31381059609 z. -/
def route173 : Chain :=
  ⟨⟨5811136655122, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5811136655122 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 615878 (mod 8388608): B = 5812155870994 (mod 79164837199872), clock 43, endpoint 20735525351 + 282429536481 z. -/
def route174 : Chain :=
  ⟨⟨5812155870994, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5812155870994 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 616014 (mod 8388608): B = 5813439328018 (mod 79164837199872), clock 43, endpoint 768152009 + 10460353203 z. -/
def route175 : Chain :=
  ⟨⟨5813439328018, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813439328018 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 616257 (mod 8388608): B = 5815732563730 (mod 79164837199872), clock 43, endpoint 2305365068 + 31381059609 z. -/
def route176 : Chain :=
  ⟨⟨5815732563730, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5815732563730 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 616863 (mod 8388608): B = 5821451497234 (mod 79164837199872), clock 43, endpoint 769210688 + 10460353203 z. -/
def route177 : Chain :=
  ⟨⟨5821451497234, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5821451497234 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 616953 (mod 8388608): B = 5822300843794 (mod 79164837199872), clock 43, endpoint 769322915 + 10460353203 z. -/
def route178 : Chain :=
  ⟨⟨5822300843794, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5822300843794 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 616954 (mod 8388608): B = 5822310280978 (mod 79164837199872), clock 43, endpoint 2307972485 + 31381059609 z. -/
def route179 : Chain :=
  ⟨⟨5822310280978, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5822310280978 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 617438 (mod 8388608): B = 5826877878034 (mod 79164837199872), clock 43, endpoint 62364143342 + 847288609443 z. -/
def route180 : Chain :=
  ⟨⟨5826877878034, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5826877878034 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 617705 (mod 8388608): B = 5829397606162 (mod 79164837199872), clock 43, endpoint 6932345735 + 94143178827 z. -/
def route181 : Chain :=
  ⟨⟨5829397606162, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5829397606162 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 617782 (mod 8388608): B = 5830124269330 (mod 79164837199872), clock 43, endpoint 20799629651 + 282429536481 z. -/
def route182 : Chain :=
  ⟨⟨5830124269330, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5830124269330 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 618454 (mod 8388608): B = 5836466056978 (mod 79164837199872), clock 43, endpoint 20822254697 + 282429536481 z. -/
def route183 : Chain :=
  ⟨⟨5836466056978, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5836466056978 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 619252 (mod 8388608): B = 5843996929810 (mod 79164837199872), clock 43, endpoint 62547365819 + 847288609443 z. -/
def route184 : Chain :=
  ⟨⟨5843996929810, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5843996929810 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 619643 (mod 8388608): B = 5847686868754 (mod 79164837199872), clock 43, endpoint 62586858647 + 847288609443 z. -/
def route185 : Chain :=
  ⟨⟨5847686868754, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5847686868754 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 619882 (mod 8388608): B = 5849942355730 (mod 79164837199872), clock 43, endpoint 2318925881 + 31381059609 z. -/
def route186 : Chain :=
  ⟨⟨5849942355730, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849942355730 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 619975 (mod 8388608): B = 5850820013842 (mod 79164837199872), clock 43, endpoint 20873464067 + 282429536481 z. -/
def route187 : Chain :=
  ⟨⟨5850820013842, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5850820013842 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 620374 (mod 8388608): B = 5854585450258 (mod 79164837199872), clock 43, endpoint 62660693063 + 847288609443 z. -/
def route188 : Chain :=
  ⟨⟨5854585450258, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5854585450258 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 620486 (mod 8388608): B = 5855642414866 (mod 79164837199872), clock 43, endpoint 62672005586 + 847288609443 z. -/
def route189 : Chain :=
  ⟨⟨5855642414866, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5855642414866 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 620873 (mod 8388608): B = 5859294605074 (mod 79164837199872), clock 43, endpoint 62711094395 + 847288609443 z. -/
def route190 : Chain :=
  ⟨⟨5859294605074, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5859294605074 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 620931 (mod 8388608): B = 5859841961746 (mod 79164837199872), clock 43, endpoint 62716952666 + 847288609443 z. -/
def route191 : Chain :=
  ⟨⟨5859841961746, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5859841961746 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 621552 (mod 8388608): B = 5865702453010 (mod 79164837199872), clock 43, endpoint 20926558856 + 282429536481 z. -/
def route192 : Chain :=
  ⟨⟨5865702453010, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5865702453010 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 621967 (mod 8388608): B = 5869618884370 (mod 79164837199872), clock 43, endpoint 2326725686 + 31381059609 z. -/
def route193 : Chain :=
  ⟨⟨5869618884370, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5869618884370 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 622361 (mod 8388608): B = 5873337134866 (mod 79164837199872), clock 43, endpoint 6984598817 + 94143178827 z. -/
def route194 : Chain :=
  ⟨⟨5873337134866, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5873337134866 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 622429 (mod 8388608): B = 5873978863378 (mod 79164837199872), clock 43, endpoint 62868257669 + 847288609443 z. -/
def route195 : Chain :=
  ⟨⟨5873978863378, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5873978863378 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 622537 (mod 8388608): B = 5874998079250 (mod 79164837199872), clock 43, endpoint 6986574020 + 94143178827 z. -/
def route196 : Chain :=
  ⟨⟨5874998079250, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5874998079250 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 622562 (mod 8388608): B = 5875234008850 (mod 79164837199872), clock 43, endpoint 20960563763 + 282429536481 z. -/
def route197 : Chain :=
  ⟨⟨5875234008850, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5875234008850 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 622625 (mod 8388608): B = 5875828551442 (mod 79164837199872), clock 43, endpoint 62888054582 + 847288609443 z. -/
def route198 : Chain :=
  ⟨⟨5875828551442, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5875828551442 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 622898 (mod 8388608): B = 5878404902674 (mod 79164837199872), clock 43, endpoint 566240659715 + 7625597484987 z. -/
def route199 : Chain :=
  ⟨⟨5878404902674, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5878404902674 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 623005 (mod 8388608): B = 5879414681362 (mod 79164837199872), clock 43, endpoint 20975478788 + 282429536481 z. -/
def route200 : Chain :=
  ⟨⟨5879414681362, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879414681362 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 623046 (mod 8388608): B = 5879801605906 (mod 79164837199872), clock 43, endpoint 2330762132 + 31381059609 z. -/
def route201 : Chain :=
  ⟨⟨5879801605906, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879801605906 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 623151 (mod 8388608): B = 5880792510226 (mod 79164837199872), clock 43, endpoint 2331154928 + 31381059609 z. -/
def route202 : Chain :=
  ⟨⟨5880792510226, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5880792510226 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 623177 (mod 8388608): B = 5881037877010 (mod 79164837199872), clock 43, endpoint 188831427491 + 2541865828329 z. -/
def route203 : Chain :=
  ⟨⟨5881037877010, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881037877010 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 623266 (mod 8388608): B = 5881877786386 (mod 79164837199872), clock 43, endpoint 6994755398 + 94143178827 z. -/
def route204 : Chain :=
  ⟨⟨5881877786386, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881877786386 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 623434 (mod 8388608): B = 5883463233298 (mod 79164837199872), clock 43, endpoint 2332213607 + 31381059609 z. -/
def route205 : Chain :=
  ⟨⟨5883463233298, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5883463233298 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 623582 (mod 8388608): B = 5884859936530 (mod 79164837199872), clock 43, endpoint 188954148161 + 2541865828329 z. -/
def route206 : Chain :=
  ⟨⟨5884859936530, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5884859936530 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 623943 (mod 8388608): B = 5888266759954 (mod 79164837199872), clock 43, endpoint 21007059581 + 282429536481 z. -/
def route207 : Chain :=
  ⟨⟨5888266759954, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5888266759954 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 624324 (mod 8388608): B = 5891862327058 (mod 79164837199872), clock 43, endpoint 63059661521 + 847288609443 z. -/
def route208 : Chain :=
  ⟨⟨5891862327058, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5891862327058 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 624832 (mod 8388608): B = 5896656416530 (mod 79164837199872), clock 43, endpoint 7012330211 + 94143178827 z. -/
def route209 : Chain :=
  ⟨⟨5896656416530, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5896656416530 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 624882 (mod 8388608): B = 5897128275730 (mod 79164837199872), clock 43, endpoint 189348066389 + 2541865828329 z. -/
def route210 : Chain :=
  ⟨⟨5897128275730, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5897128275730 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 625010 (mod 8388608): B = 5898336235282 (mod 79164837199872), clock 43, endpoint 7014327860 + 94143178827 z. -/
def route211 : Chain :=
  ⟨⟨5898336235282, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5898336235282 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 625058 (mod 8388608): B = 5898789220114 (mod 79164837199872), clock 43, endpoint 21044599652 + 282429536481 z. -/
def route212 : Chain :=
  ⟨⟨5898789220114, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5898789220114 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 625217 (mod 8388608): B = 5900289732370 (mod 79164837199872), clock 43, endpoint 7016650967 + 94143178827 z. -/
def route213 : Chain :=
  ⟨⟨5900289732370, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5900289732370 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 625322 (mod 8388608): B = 5901280636690 (mod 79164837199872), clock 43, endpoint 7017829355 + 94143178827 z. -/
def route214 : Chain :=
  ⟨⟨5901280636690, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5901280636690 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 625438 (mod 8388608): B = 5902375350034 (mod 79164837199872), clock 43, endpoint 63172180727 + 847288609443 z. -/
def route215 : Chain :=
  ⟨⟨5902375350034, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5902375350034 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 626283 (mod 8388608): B = 5910349770514 (mod 79164837199872), clock 43, endpoint 2342871470 + 31381059609 z. -/
def route216 : Chain :=
  ⟨⟨5910349770514, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5910349770514 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 626394 (mod 8388608): B = 5911397297938 (mod 79164837199872), clock 43, endpoint 2343286712 + 31381059609 z. -/
def route217 : Chain :=
  ⟨⟨5911397297938, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5911397297938 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 626401 (mod 8388608): B = 5911463358226 (mod 79164837199872), clock 43, endpoint 7029938693 + 94143178827 z. -/
def route218 : Chain :=
  ⟨⟨5911463358226, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5911463358226 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 626767 (mod 8388608): B = 5914917367570 (mod 79164837199872), clock 43, endpoint 21102138650 + 282429536481 z. -/
def route219 : Chain :=
  ⟨⟨5914917367570, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5914917367570 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 627478 (mod 8388608): B = 5921627205394 (mod 79164837199872), clock 43, endpoint 7042025585 + 94143178827 z. -/
def route220 : Chain :=
  ⟨⟨5921627205394, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5921627205394 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 627855 (mod 8388608): B = 5925185023762 (mod 79164837199872), clock 43, endpoint 2348752187 + 31381059609 z. -/
def route221 : Chain :=
  ⟨⟨5925185023762, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5925185023762 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 627865 (mod 8388608): B = 5925279395602 (mod 79164837199872), clock 43, endpoint 7046368787 + 94143178827 z. -/
def route222 : Chain :=
  ⟨⟨5925279395602, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5925279395602 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 627934 (mod 8388608): B = 5925930561298 (mod 79164837199872), clock 43, endpoint 21141429464 + 282429536481 z. -/
def route223 : Chain :=
  ⟨⟨5925930561298, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5925930561298 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 628364 (mod 8388608): B = 5929988550418 (mod 79164837199872), clock 43, endpoint 21155906801 + 282429536481 z. -/
def route224 : Chain :=
  ⟨⟨5929988550418, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5929988550418 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 628559 (mod 8388608): B = 5931828801298 (mod 79164837199872), clock 43, endpoint 7054157369 + 94143178827 z. -/
def route225 : Chain :=
  ⟨⟨5931828801298, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5931828801298 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 628627 (mod 8388608): B = 5932470529810 (mod 79164837199872), clock 43, endpoint 7054920515 + 94143178827 z. -/
def route226 : Chain :=
  ⟨⟨5932470529810, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5932470529810 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 628694 (mod 8388608): B = 5933102821138 (mod 79164837199872), clock 43, endpoint 63501051944 + 847288609443 z. -/
def route227 : Chain :=
  ⟨⟨5933102821138, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5933102821138 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 628712 (mod 8388608): B = 5933272690450 (mod 79164837199872), clock 43, endpoint 21167623343 + 282429536481 z. -/
def route228 : Chain :=
  ⟨⟨5933272690450, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5933272690450 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 629028 (mod 8388608): B = 5936254840594 (mod 79164837199872), clock 43, endpoint 190604362511 + 2541865828329 z. -/
def route229 : Chain :=
  ⟨⟨5936254840594, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5936254840594 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 629033 (mod 8388608): B = 5936302026514 (mod 79164837199872), clock 43, endpoint 2353158983 + 31381059609 z. -/
def route230 : Chain :=
  ⟨⟨5936302026514, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5936302026514 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 629046 (mod 8388608): B = 5936424709906 (mod 79164837199872), clock 43, endpoint 7059622844 + 94143178827 z. -/
def route231 : Chain :=
  ⟨⟨5936424709906, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5936424709906 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 629149 (mod 8388608): B = 5937396739858 (mod 79164837199872), clock 43, endpoint 7060778786 + 94143178827 z. -/
def route232 : Chain :=
  ⟨⟨5937396739858, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5937396739858 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 629808 (mod 8388608): B = 5943615844114 (mod 79164837199872), clock 43, endpoint 63613571150 + 847288609443 z. -/
def route233 : Chain :=
  ⟨⟨5943615844114, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5943615844114 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 629947 (mod 8388608): B = 5944927612690 (mod 79164837199872), clock 43, endpoint 572648497193 + 7625597484987 z. -/
def route234 : Chain :=
  ⟨⟨5944927612690, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5944927612690 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 630001 (mod 8388608): B = 5945437220626 (mod 79164837199872), clock 43, endpoint 21211021685 + 282429536481 z. -/
def route235 : Chain :=
  ⟨⟨5945437220626, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945437220626 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 630035 (mod 8388608): B = 5945758084882 (mod 79164837199872), clock 43, endpoint 21212166404 + 282429536481 z. -/
def route236 : Chain :=
  ⟨⟨5945758084882, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945758084882 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 630070 (mod 8388608): B = 5946088386322 (mod 79164837199872), clock 43, endpoint 21213344792 + 282429536481 z. -/
def route237 : Chain :=
  ⟨⟨5946088386322, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5946088386322 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 630112 (mod 8388608): B = 5946484748050 (mod 79164837199872), clock 43, endpoint 2357195429 + 31381059609 z. -/
def route238 : Chain :=
  ⟨⟨5946484748050, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5946484748050 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 630217 (mod 8388608): B = 5947475652370 (mod 79164837199872), clock 43, endpoint 2357588225 + 31381059609 z. -/
def route239 : Chain :=
  ⟨⟨5947475652370, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5947475652370 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 630639 (mod 8388608): B = 5951458144018 (mod 79164837199872), clock 43, endpoint 262129655 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨5951458144018, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5951458144018 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 630924 (mod 8388608): B = 5954147741458 (mod 79164837199872), clock 43, endpoint 7080699152 + 94143178827 z. -/
def route241 : Chain :=
  ⟨⟨5954147741458, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5954147741458 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 630994 (mod 8388608): B = 5954808344338 (mod 79164837199872), clock 43, endpoint 7081484744 + 94143178827 z. -/
def route242 : Chain :=
  ⟨⟨5954808344338, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5954808344338 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 631739 (mod 8388608): B = 5961839046418 (mod 79164837199872), clock 43, endpoint 63808611173 + 847288609443 z. -/
def route243 : Chain :=
  ⟨⟨5961839046418, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5961839046418 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 632171 (mod 8388608): B = 5965915909906 (mod 79164837199872), clock 43, endpoint 2364897971 + 31381059609 z. -/
def route244 : Chain :=
  ⟨⟨5965915909906, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5965915909906 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 632491 (mod 8388608): B = 5968935808786 (mod 79164837199872), clock 43, endpoint 7098285188 + 94143178827 z. -/
def route245 : Chain :=
  ⟨⟨5968935808786, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5968935808786 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 632558 (mod 8388608): B = 5969568100114 (mod 79164837199872), clock 43, endpoint 63891334001 + 847288609443 z. -/
def route246 : Chain :=
  ⟨⟨5969568100114, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5969568100114 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 633138 (mod 8388608): B = 5975041666834 (mod 79164837199872), clock 43, endpoint 63949916711 + 847288609443 z. -/
def route247 : Chain :=
  ⟨⟨5975041666834, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5975041666834 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 633145 (mod 8388608): B = 5975107727122 (mod 79164837199872), clock 43, endpoint 2368541621 + 31381059609 z. -/
def route248 : Chain :=
  ⟨⟨5975107727122, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5975107727122 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 633177 (mod 8388608): B = 5975409717010 (mod 79164837199872), clock 43, endpoint 2368661330 + 31381059609 z. -/
def route249 : Chain :=
  ⟨⟨5975409717010, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5975409717010 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 633518 (mod 8388608): B = 5978627796754 (mod 79164837199872), clock 43, endpoint 21329432831 + 282429536481 z. -/
def route250 : Chain :=
  ⟨⟨5978627796754, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5978627796754 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 633570 (mod 8388608): B = 5979118530322 (mod 79164837199872), clock 43, endpoint 7110394526 + 94143178827 z. -/
def route251 : Chain :=
  ⟨⟨5979118530322, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5979118530322 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 633660 (mod 8388608): B = 5979967876882 (mod 79164837199872), clock 43, endpoint 64002641150 + 847288609443 z. -/
def route252 : Chain :=
  ⟨⟨5979967876882, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5979967876882 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 633916 (mod 8388608): B = 5982383795986 (mod 79164837199872), clock 43, endpoint 64028498348 + 847288609443 z. -/
def route253 : Chain :=
  ⟨⟨5982383795986, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5982383795986 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 633970 (mod 8388608): B = 5982893403922 (mod 79164837199872), clock 43, endpoint 21344650868 + 282429536481 z. -/
def route254 : Chain :=
  ⟨⟨5982893403922, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5982893403922 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 634013 (mod 8388608): B = 5983299202834 (mod 79164837199872), clock 43, endpoint 790596245 + 10460353203 z. -/
def route255 : Chain :=
  ⟨⟨5983299202834, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5983299202834 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 634046 (mod 8388608): B = 5983610629906 (mod 79164837199872), clock 43, endpoint 2371912184 + 31381059609 z. -/
def route256 : Chain :=
  ⟨⟨5983610629906, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5983610629906 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 634456 (mod 8388608): B = 5987479875346 (mod 79164837199872), clock 43, endpoint 21361013624 + 282429536481 z. -/
def route257 : Chain :=
  ⟨⟨5987479875346, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5987479875346 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 634859 (mod 8388608): B = 5991283060498 (mod 79164837199872), clock 43, endpoint 7124860640 + 94143178827 z. -/
def route258 : Chain :=
  ⟨⟨5991283060498, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5991283060498 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 635024 (mod 8388608): B = 5992840195858 (mod 79164837199872), clock 43, endpoint 21380137175 + 282429536481 z. -/
def route259 : Chain :=
  ⟨⟨5992840195858, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5992840195858 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 635331 (mod 8388608): B = 5995737411346 (mod 79164837199872), clock 43, endpoint 64171419959 + 847288609443 z. -/
def route260 : Chain :=
  ⟨⟨5995737411346, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995737411346 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 635762 (mod 8388608): B = 5999804837650 (mod 79164837199872), clock 43, endpoint 64214952977 + 847288609443 z. -/
def route261 : Chain :=
  ⟨⟨5999804837650, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5999804837650 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 636495 (mod 8388608): B = 6006722293522 (mod 79164837199872), clock 43, endpoint 7143221045 + 94143178827 z. -/
def route262 : Chain :=
  ⟨⟨6006722293522, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006722293522 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 636615 (mod 8388608): B = 6007854755602 (mod 79164837199872), clock 43, endpoint 21433703321 + 282429536481 z. -/
def route263 : Chain :=
  ⟨⟨6007854755602, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6007854755602 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 636904 (mod 8388608): B = 6010582101778 (mod 79164837199872), clock 43, endpoint 21443433437 + 282429536481 z. -/
def route264 : Chain :=
  ⟨⟨6010582101778, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6010582101778 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 636996 (mod 8388608): B = 6011450322706 (mod 79164837199872), clock 43, endpoint 193018778219 + 2541865828329 z. -/
def route265 : Chain :=
  ⟨⟨6011450322706, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6011450322706 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 637250 (mod 8388608): B = 6013847367442 (mod 79164837199872), clock 43, endpoint 794632691 + 10460353203 z. -/
def route266 : Chain :=
  ⟨⟨6013847367442, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6013847367442 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 637328 (mod 8388608): B = 6014583467794 (mod 79164837199872), clock 43, endpoint 64373126294 + 847288609443 z. -/
def route267 : Chain :=
  ⟨⟨6014583467794, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6014583467794 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 637624 (mod 8388608): B = 6017376874258 (mod 79164837199872), clock 43, endpoint 193209071033 + 2541865828329 z. -/
def route268 : Chain :=
  ⟨⟨6017376874258, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6017376874258 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 637678 (mod 8388608): B = 6017886482194 (mod 79164837199872), clock 43, endpoint 7156497548 + 94143178827 z. -/
def route269 : Chain :=
  ⟨⟨6017886482194, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6017886482194 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 637971 (mod 8388608): B = 6020651577106 (mod 79164837199872), clock 43, endpoint 193314216890 + 2541865828329 z. -/
def route270 : Chain :=
  ⟨⟨6020651577106, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6020651577106 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 638536 (mod 8388608): B = 6025983586066 (mod 79164837199872), clock 43, endpoint 265412099 + 3486784401 z. -/
def route271 : Chain :=
  ⟨⟨6025983586066, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6025983586066 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 638772 (mod 8388608): B = 6028210761490 (mod 79164837199872), clock 43, endpoint 21506325680 + 282429536481 z. -/
def route272 : Chain :=
  ⟨⟨6028210761490, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6028210761490 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 639140 (mod 8388608): B = 6031683645202 (mod 79164837199872), clock 43, endpoint 7172905196 + 94143178827 z. -/
def route273 : Chain :=
  ⟨⟨6031683645202, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6031683645202 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 639177 (mod 8388608): B = 6032032821010 (mod 79164837199872), clock 43, endpoint 7173320438 + 94143178827 z. -/
def route274 : Chain :=
  ⟨⟨6032032821010, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6032032821010 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 639696 (mod 8388608): B = 6036930719506 (mod 79164837199872), clock 43, endpoint 64612305362 + 847288609443 z. -/
def route275 : Chain :=
  ⟨⟨6036930719506, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6036930719506 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 640221 (mod 8388608): B = 6041885241106 (mod 79164837199872), clock 43, endpoint 7185036980 + 94143178827 z. -/
def route276 : Chain :=
  ⟨⟨6041885241106, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6041885241106 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 640478 (mod 8388608): B = 6044310597394 (mod 79164837199872), clock 43, endpoint 21563763671 + 282429536481 z. -/
def route277 : Chain :=
  ⟨⟨6044310597394, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6044310597394 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 640896 (mod 8388608): B = 6048255340306 (mod 79164837199872), clock 43, endpoint 21577836989 + 282429536481 z. -/
def route278 : Chain :=
  ⟨⟨6048255340306, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6048255340306 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 641070 (mod 8388608): B = 6049897410322 (mod 79164837199872), clock 43, endpoint 21583695260 + 282429536481 z. -/
def route279 : Chain :=
  ⟨⟨6049897410322, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049897410322 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 641267 (mod 8388608): B = 6051756535570 (mod 79164837199872), clock 43, endpoint 21590327900 + 282429536481 z. -/
def route280 : Chain :=
  ⟨⟨6051756535570, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6051756535570 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 641313 (mod 8388608): B = 6052190646034 (mod 79164837199872), clock 43, endpoint 194326889744 + 2541865828329 z. -/
def route281 : Chain :=
  ⟨⟨6052190646034, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6052190646034 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 641620 (mod 8388608): B = 6055087861522 (mod 79164837199872), clock 43, endpoint 64806638348 + 847288609443 z. -/
def route282 : Chain :=
  ⟨⟨6055087861522, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6055087861522 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 642025 (mod 8388608): B = 6058909921042 (mod 79164837199872), clock 43, endpoint 2401760936 + 31381059609 z. -/
def route283 : Chain :=
  ⟨⟨6058909921042, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6058909921042 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 642219 (mod 8388608): B = 6060740734738 (mod 79164837199872), clock 43, endpoint 21622380050 + 282429536481 z. -/
def route284 : Chain :=
  ⟨⟨6060740734738, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6060740734738 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 643762 (mod 8388608): B = 6075302309650 (mod 79164837199872), clock 43, endpoint 802752968 + 10460353203 z. -/
def route285 : Chain :=
  ⟨⟨6075302309650, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6075302309650 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 644640 (mod 8388608): B = 6083588157202 (mod 79164837199872), clock 43, endpoint 7234630274 + 94143178827 z. -/
def route286 : Chain :=
  ⟨⟨6083588157202, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6083588157202 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 644769 (mod 8388608): B = 6084805553938 (mod 79164837199872), clock 43, endpoint 65124702065 + 847288609443 z. -/
def route287 : Chain :=
  ⟨⟨6084805553938, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6084805553938 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 645074 (mod 8388608): B = 6087683895058 (mod 79164837199872), clock 43, endpoint 21718502831 + 282429536481 z. -/
def route288 : Chain :=
  ⟨⟨6087683895058, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087683895058 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 645185 (mod 8388608): B = 6088731422482 (mod 79164837199872), clock 43, endpoint 804527408 + 10460353203 z. -/
def route289 : Chain :=
  ⟨⟨6088731422482, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6088731422482 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 645282 (mod 8388608): B = 6089646829330 (mod 79164837199872), clock 43, endpoint 195529552391 + 2541865828329 z. -/
def route290 : Chain :=
  ⟨⟨6089646829330, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6089646829330 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 645336 (mod 8388608): B = 6090156437266 (mod 79164837199872), clock 43, endpoint 7242441302 + 94143178827 z. -/
def route291 : Chain :=
  ⟨⟨6090156437266, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6090156437266 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 645442 (mod 8388608): B = 6091156778770 (mod 79164837199872), clock 43, endpoint 7243630913 + 94143178827 z. -/
def route292 : Chain :=
  ⟨⟨6091156778770, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6091156778770 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 645508 (mod 8388608): B = 6091779632914 (mod 79164837199872), clock 43, endpoint 65199344519 + 847288609443 z. -/
def route293 : Chain :=
  ⟨⟨6091779632914, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6091779632914 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 646385 (mod 8388608): B = 6100056043282 (mod 79164837199872), clock 43, endpoint 21762641873 + 282429536481 z. -/
def route294 : Chain :=
  ⟨⟨6100056043282, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6100056043282 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 646640 (mod 8388608): B = 6102462525202 (mod 79164837199872), clock 43, endpoint 21771227270 + 282429536481 z. -/
def route295 : Chain :=
  ⟨⟨6102462525202, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6102462525202 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 646651 (mod 8388608): B = 6102566334226 (mod 79164837199872), clock 43, endpoint 21771597620 + 282429536481 z. -/
def route296 : Chain :=
  ⟨⟨6102566334226, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6102566334226 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 647010 (mod 8388608): B = 6105954283282 (mod 79164837199872), clock 43, endpoint 7261228172 + 94143178827 z. -/
def route297 : Chain :=
  ⟨⟨6105954283282, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6105954283282 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 647215 (mod 8388608): B = 6107888906002 (mod 79164837199872), clock 43, endpoint 269019587 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨6107888906002, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6107888906002 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 647338 (mod 8388608): B = 6109049679634 (mod 79164837199872), clock 43, endpoint 21794727692 + 282429536481 z. -/
def route299 : Chain :=
  ⟨⟨6109049679634, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6109049679634 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 647425 (mod 8388608): B = 6109870714642 (mod 79164837199872), clock 43, endpoint 7265885609 + 94143178827 z. -/
def route300 : Chain :=
  ⟨⟨6109870714642, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6109870714642 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 647703 (mod 8388608): B = 6112494251794 (mod 79164837199872), clock 43, endpoint 7269005531 + 94143178827 z. -/
def route301 : Chain :=
  ⟨⟨6112494251794, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6112494251794 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 648086 (mod 8388608): B = 6116108693266 (mod 79164837199872), clock 43, endpoint 7273303841 + 94143178827 z. -/
def route302 : Chain :=
  ⟨⟨6116108693266, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6116108693266 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 648194 (mod 8388608): B = 6117127909138 (mod 79164837199872), clock 43, endpoint 7274515898 + 94143178827 z. -/
def route303 : Chain :=
  ⟨⟨6117127909138, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117127909138 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 648532 (mod 8388608): B = 6120317677330 (mod 79164837199872), clock 43, endpoint 65504782649 + 847288609443 z. -/
def route304 : Chain :=
  ⟨⟨6120317677330, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6120317677330 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 648538 (mod 8388608): B = 6120374300434 (mod 79164837199872), clock 43, endpoint 65505388682 + 847288609443 z. -/
def route305 : Chain :=
  ⟨⟨6120374300434, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6120374300434 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 648605 (mod 8388608): B = 6121006591762 (mod 79164837199872), clock 43, endpoint 21837385331 + 282429536481 z. -/
def route306 : Chain :=
  ⟨⟨6121006591762, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6121006591762 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 648798 (mod 8388608): B = 6122827968274 (mod 79164837199872), clock 43, endpoint 21843883298 + 282429536481 z. -/
def route307 : Chain :=
  ⟨⟨6122827968274, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6122827968274 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 648856 (mod 8388608): B = 6123375324946 (mod 79164837199872), clock 43, endpoint 21845836055 + 282429536481 z. -/
def route308 : Chain :=
  ⟨⟨6123375324946, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6123375324946 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 649119 (mod 8388608): B = 6125857304338 (mod 79164837199872), clock 43, endpoint 809432993 + 10460353203 z. -/
def route309 : Chain :=
  ⟨⟨6125857304338, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6125857304338 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 649295 (mod 8388608): B = 6127518248722 (mod 79164837199872), clock 43, endpoint 2428957379 + 31381059609 z. -/
def route310 : Chain :=
  ⟨⟨6127518248722, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6127518248722 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 649693 (mod 8388608): B = 6131274247954 (mod 79164837199872), clock 43, endpoint 7291338788 + 94143178827 z. -/
def route311 : Chain :=
  ⟨⟨6131274247954, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6131274247954 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 649982 (mod 8388608): B = 6134001594130 (mod 79164837199872), clock 43, endpoint 21883746476 + 282429536481 z. -/
def route312 : Chain :=
  ⟨⟨6134001594130, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6134001594130 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 650017 (mod 8388608): B = 6134331895570 (mod 79164837199872), clock 43, endpoint 21884924864 + 282429536481 z. -/
def route313 : Chain :=
  ⟨⟨6134331895570, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6134331895570 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 650269 (mod 8388608): B = 6136710065938 (mod 79164837199872), clock 43, endpoint 2432601029 + 31381059609 z. -/
def route314 : Chain :=
  ⟨⟨6136710065938, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6136710065938 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 650992 (mod 8388608): B = 6143533149970 (mod 79164837199872), clock 43, endpoint 21917751383 + 282429536481 z. -/
def route315 : Chain :=
  ⟨⟨6143533149970, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6143533149970 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 651096 (mod 8388608): B = 6144514617106 (mod 79164837199872), clock 43, endpoint 21921252878 + 282429536481 z. -/
def route316 : Chain :=
  ⟨⟨6144514617106, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6144514617106 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 651138 (mod 8388608): B = 6144910978834 (mod 79164837199872), clock 43, endpoint 2435851883 + 31381059609 z. -/
def route317 : Chain :=
  ⟨⟨6144910978834, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6144910978834 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 651730 (mod 8388608): B = 6150497791762 (mod 79164837199872), clock 43, endpoint 2438066504 + 31381059609 z. -/
def route318 : Chain :=
  ⟨⟨6150497791762, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6150497791762 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 652116 (mod 8388608): B = 6154140544786 (mod 79164837199872), clock 43, endpoint 197600350193 + 2541865828329 z. -/
def route319 : Chain :=
  ⟨⟨6154140544786, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6154140544786 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 652125 (mod 8388608): B = 6154225479442 (mod 79164837199872), clock 43, endpoint 7318632494 + 94143178827 z. -/
def route320 : Chain :=
  ⟨⟨6154225479442, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6154225479442 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 652368 (mod 8388608): B = 6156518715154 (mod 79164837199872), clock 43, endpoint 7321359620 + 94143178827 z. -/
def route321 : Chain :=
  ⟨⟨6156518715154, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6156518715154 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 652732 (mod 8388608): B = 6159953850130 (mod 79164837199872), clock 43, endpoint 21976334093 + 282429536481 z. -/
def route322 : Chain :=
  ⟨⟨6159953850130, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159953850130 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 652733 (mod 8388608): B = 6159963287314 (mod 79164837199872), clock 43, endpoint 21976367762 + 282429536481 z. -/
def route323 : Chain :=
  ⟨⟨6159963287314, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159963287314 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 652854 (mod 8388608): B = 6161105186578 (mod 79164837199872), clock 43, endpoint 65941324850 + 847288609443 z. -/
def route324 : Chain :=
  ⟨⟨6161105186578, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6161105186578 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 653108 (mod 8388608): B = 6163502231314 (mod 79164837199872), clock 43, endpoint 65966980034 + 847288609443 z. -/
def route325 : Chain :=
  ⟨⟨6163502231314, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6163502231314 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 654334 (mod 8388608): B = 6175072218898 (mod 79164837199872), clock 43, endpoint 22030270589 + 282429536481 z. -/
def route326 : Chain :=
  ⟨⟨6175072218898, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6175072218898 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 654415 (mod 8388608): B = 6175836630802 (mod 79164837199872), clock 43, endpoint 22032997715 + 282429536481 z. -/
def route327 : Chain :=
  ⟨⟨6175836630802, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6175836630802 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 654548 (mod 8388608): B = 6177091776274 (mod 79164837199872), clock 43, endpoint 66112426763 + 847288609443 z. -/
def route328 : Chain :=
  ⟨⟨6177091776274, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177091776274 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 654967 (mod 8388608): B = 6181045956370 (mod 79164837199872), clock 43, endpoint 2450175842 + 31381059609 z. -/
def route329 : Chain :=
  ⟨⟨6181045956370, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6181045956370 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 654971 (mod 8388608): B = 6181083705106 (mod 79164837199872), clock 43, endpoint 22051717247 + 282429536481 z. -/
def route330 : Chain :=
  ⟨⟨6181083705106, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6181083705106 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 655005 (mod 8388608): B = 6181404569362 (mod 79164837199872), clock 43, endpoint 2450317997 + 31381059609 z. -/
def route331 : Chain :=
  ⟨⟨6181404569362, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6181404569362 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 655069 (mod 8388608): B = 6182008549138 (mod 79164837199872), clock 43, endpoint 22055016737 + 282429536481 z. -/
def route332 : Chain :=
  ⟨⟨6182008549138, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6182008549138 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 655745 (mod 8388608): B = 6188388085522 (mod 79164837199872), clock 43, endpoint 7359258818 + 94143178827 z. -/
def route333 : Chain :=
  ⟨⟨6188388085522, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6188388085522 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 656387 (mod 8388608): B = 6194446757650 (mod 79164837199872), clock 43, endpoint 22099391453 + 282429536481 z. -/
def route334 : Chain :=
  ⟨⟨6194446757650, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6194446757650 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 656388 (mod 8388608): B = 6194456194834 (mod 79164837199872), clock 43, endpoint 66298275362 + 847288609443 z. -/
def route335 : Chain :=
  ⟨⟨6194456194834, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6194456194834 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 656431 (mod 8388608): B = 6194861993746 (mod 79164837199872), clock 43, endpoint 2455652540 + 31381059609 z. -/
def route336 : Chain :=
  ⟨⟨6194861993746, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6194861993746 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 656479 (mod 8388608): B = 6195314978578 (mod 79164837199872), clock 43, endpoint 7367496311 + 94143178827 z. -/
def route337 : Chain :=
  ⟨⟨6195314978578, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6195314978578 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 656673 (mod 8388608): B = 6197145792274 (mod 79164837199872), clock 43, endpoint 2456557841 + 31381059609 z. -/
def route338 : Chain :=
  ⟨⟨6197145792274, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6197145792274 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 656990 (mod 8388608): B = 6200137379602 (mod 79164837199872), clock 43, endpoint 22119693392 + 282429536481 z. -/
def route339 : Chain :=
  ⟨⟨6200137379602, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6200137379602 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 657103 (mod 8388608): B = 6201203781394 (mod 79164837199872), clock 43, endpoint 66370493711 + 847288609443 z. -/
def route340 : Chain :=
  ⟨⟨6201203781394, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6201203781394 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 657255 (mod 8388608): B = 6202638233362 (mod 79164837199872), clock 43, endpoint 7376205161 + 94143178827 z. -/
def route341 : Chain :=
  ⟨⟨6202638233362, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6202638233362 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 657341 (mod 8388608): B = 6203449831186 (mod 79164837199872), clock 43, endpoint 2459056772 + 31381059609 z. -/
def route342 : Chain :=
  ⟨⟨6203449831186, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6203449831186 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 657520 (mod 8388608): B = 6205139087122 (mod 79164837199872), clock 43, endpoint 7379179184 + 94143178827 z. -/
def route343 : Chain :=
  ⟨⟨6205139087122, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6205139087122 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 657730 (mod 8388608): B = 6207120895762 (mod 79164837199872), clock 43, endpoint 7381535960 + 94143178827 z. -/
def route344 : Chain :=
  ⟨⟨6207120895762, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6207120895762 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 658032 (mod 8388608): B = 6209970925330 (mod 79164837199872), clock 43, endpoint 66464327045 + 847288609443 z. -/
def route345 : Chain :=
  ⟨⟨6209970925330, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209970925330 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 658423 (mod 8388608): B = 6213660864274 (mod 79164837199872), clock 43, endpoint 66503819873 + 847288609443 z. -/
def route346 : Chain :=
  ⟨⟨6213660864274, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6213660864274 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 658590 (mod 8388608): B = 6215236874002 (mod 79164837199872), clock 43, endpoint 66520687652 + 847288609443 z. -/
def route347 : Chain :=
  ⟨⟨6215236874002, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215236874002 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 658697 (mod 8388608): B = 6216246652690 (mod 79164837199872), clock 43, endpoint 2464129451 + 31381059609 z. -/
def route348 : Chain :=
  ⟨⟨6216246652690, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6216246652690 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 659111 (mod 8388608): B = 6220153646866 (mod 79164837199872), clock 43, endpoint 2465678189 + 31381059609 z. -/
def route349 : Chain :=
  ⟨⟨6220153646866, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6220153646866 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 659154 (mod 8388608): B = 6220559445778 (mod 79164837199872), clock 43, endpoint 66577654289 + 847288609443 z. -/
def route350 : Chain :=
  ⟨⟨6220559445778, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6220559445778 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 659392 (mod 8388608): B = 6222805495570 (mod 79164837199872), clock 43, endpoint 22200564467 + 282429536481 z. -/
def route351 : Chain :=
  ⟨⟨6222805495570, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6222805495570 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 659423 (mod 8388608): B = 6223098048274 (mod 79164837199872), clock 43, endpoint 2466845354 + 31381059609 z. -/
def route352 : Chain :=
  ⟨⟨6223098048274, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6223098048274 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 659780 (mod 8388608): B = 6226467122962 (mod 79164837199872), clock 43, endpoint 599767948919 + 7625597484987 z. -/
def route353 : Chain :=
  ⟨⟨6226467122962, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6226467122962 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 659913 (mod 8388608): B = 6227722268434 (mod 79164837199872), clock 43, endpoint 2468678402 + 31381059609 z. -/
def route354 : Chain :=
  ⟨⟨6227722268434, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227722268434 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 660166 (mod 8388608): B = 6230109875986 (mod 79164837199872), clock 43, endpoint 7408874558 + 94143178827 z. -/
def route355 : Chain :=
  ⟨⟨6230109875986, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6230109875986 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 660252 (mod 8388608): B = 6230921473810 (mod 79164837199872), clock 43, endpoint 66688557419 + 847288609443 z. -/
def route356 : Chain :=
  ⟨⟨6230921473810, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6230921473810 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 660688 (mod 8388608): B = 6235036086034 (mod 79164837199872), clock 43, endpoint 7414732829 + 94143178827 z. -/
def route357 : Chain :=
  ⟨⟨6235036086034, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6235036086034 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 661067 (mod 8388608): B = 6238612778770 (mod 79164837199872), clock 43, endpoint 22256958743 + 282429536481 z. -/
def route358 : Chain :=
  ⟨⟨6238612778770, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6238612778770 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 661188 (mod 8388608): B = 6239754678034 (mod 79164837199872), clock 43, endpoint 66783097793 + 847288609443 z. -/
def route359 : Chain :=
  ⟨⟨6239754678034, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6239754678034 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 661199 (mod 8388608): B = 6239858487058 (mod 79164837199872), clock 43, endpoint 2473489217 + 31381059609 z. -/
def route360 : Chain :=
  ⟨⟨6239858487058, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6239858487058 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 661282 (mod 8388608): B = 6240641773330 (mod 79164837199872), clock 43, endpoint 7421399138 + 94143178827 z. -/
def route361 : Chain :=
  ⟨⟨6240641773330, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6240641773330 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 661469 (mod 8388608): B = 6242406526738 (mod 79164837199872), clock 43, endpoint 200434440323 + 2541865828329 z. -/
def route362 : Chain :=
  ⟨⟨6242406526738, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6242406526738 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 661513 (mod 8388608): B = 6242821762834 (mod 79164837199872), clock 43, endpoint 824887955 + 10460353203 z. -/
def route363 : Chain :=
  ⟨⟨6242821762834, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6242821762834 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 661966 (mod 8388608): B = 6247096807186 (mod 79164837199872), clock 43, endpoint 2476358498 + 31381059609 z. -/
def route364 : Chain :=
  ⟨⟨6247096807186, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6247096807186 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 662038 (mod 8388608): B = 6247776284434 (mod 79164837199872), clock 43, endpoint 22289650589 + 282429536481 z. -/
def route365 : Chain :=
  ⟨⟨6247776284434, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6247776284434 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 662105 (mod 8388608): B = 6248408575762 (mod 79164837199872), clock 43, endpoint 825626162 + 10460353203 z. -/
def route366 : Chain :=
  ⟨⟨6248408575762, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6248408575762 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 662765 (mod 8388608): B = 6254637117202 (mod 79164837199872), clock 43, endpoint 2479347488 + 31381059609 z. -/
def route367 : Chain :=
  ⟨⟨6254637117202, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6254637117202 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 663009 (mod 8388608): B = 6256939790098 (mod 79164837199872), clock 43, endpoint 275584475 + 3486784401 z. -/
def route368 : Chain :=
  ⟨⟨6256939790098, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6256939790098 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 663118 (mod 8388608): B = 6257968443154 (mod 79164837199872), clock 43, endpoint 2480668031 + 31381059609 z. -/
def route369 : Chain :=
  ⟨⟨6257968443154, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6257968443154 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 663280 (mod 8388608): B = 6259497266962 (mod 79164837199872), clock 43, endpoint 22331466524 + 282429536481 z. -/
def route370 : Chain :=
  ⟨⟨6259497266962, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6259497266962 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 663540 (mod 8388608): B = 6261950934802 (mod 79164837199872), clock 43, endpoint 67020660785 + 847288609443 z. -/
def route371 : Chain :=
  ⟨⟨6261950934802, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6261950934802 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 664579 (mod 8388608): B = 6271756168978 (mod 79164837199872), clock 43, endpoint 22375201547 + 282429536481 z. -/
def route372 : Chain :=
  ⟨⟨6271756168978, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6271756168978 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 664797 (mod 8388608): B = 6273813475090 (mod 79164837199872), clock 43, endpoint 7460847074 + 94143178827 z. -/
def route373 : Chain :=
  ⟨⟨6273813475090, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6273813475090 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 665438 (mod 8388608): B = 6279862710034 (mod 79164837199872), clock 43, endpoint 22404122552 + 282429536481 z. -/
def route374 : Chain :=
  ⟨⟨6279862710034, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6279862710034 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 665484 (mod 8388608): B = 6280296820498 (mod 79164837199872), clock 43, endpoint 22405671290 + 282429536481 z. -/
def route375 : Chain :=
  ⟨⟨6280296820498, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6280296820498 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 665502 (mod 8388608): B = 6280466689810 (mod 79164837199872), clock 43, endpoint 67218831953 + 847288609443 z. -/
def route376 : Chain :=
  ⟨⟨6280466689810, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6280466689810 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 665598 (mod 8388608): B = 6281372659474 (mod 79164837199872), clock 43, endpoint 7469836490 + 94143178827 z. -/
def route377 : Chain :=
  ⟨⟨6281372659474, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6281372659474 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 666177 (mod 8388608): B = 6286836789010 (mod 79164837199872), clock 43, endpoint 2492111486 + 31381059609 z. -/
def route378 : Chain :=
  ⟨⟨6286836789010, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6286836789010 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 666190 (mod 8388608): B = 6286959472402 (mod 79164837199872), clock 43, endpoint 7476480353 + 94143178827 z. -/
def route379 : Chain :=
  ⟨⟨6286959472402, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6286959472402 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 666814 (mod 8388608): B = 6292848275218 (mod 79164837199872), clock 43, endpoint 67351350089 + 847288609443 z. -/
def route380 : Chain :=
  ⟨⟨6292848275218, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6292848275218 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 667351 (mod 8388608): B = 6297916043026 (mod 79164837199872), clock 43, endpoint 67405589594 + 847288609443 z. -/
def route381 : Chain :=
  ⟨⟨6297916043026, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6297916043026 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 667953 (mod 8388608): B = 6303597227794 (mod 79164837199872), clock 43, endpoint 2498755349 + 31381059609 z. -/
def route382 : Chain :=
  ⟨⟨6303597227794, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6303597227794 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 668313 (mod 8388608): B = 6306994614034 (mod 79164837199872), clock 43, endpoint 7500306233 + 94143178827 z. -/
def route383 : Chain :=
  ⟨⟨6306994614034, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6306994614034 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 668337 (mod 8388608): B = 6307221106450 (mod 79164837199872), clock 43, endpoint 277799096 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨6307221106450, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6307221106450 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 668512 (mod 8388608): B = 6308872613650 (mod 79164837199872), clock 43, endpoint 833615507 + 10460353203 z. -/
def route385 : Chain :=
  ⟨⟨6308872613650, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6308872613650 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 668685 (mod 8388608): B = 6310505246482 (mod 79164837199872), clock 43, endpoint 22513443284 + 282429536481 z. -/
def route386 : Chain :=
  ⟨⟨6310505246482, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6310505246482 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 669321 (mod 8388608): B = 6316507295506 (mod 79164837199872), clock 43, endpoint 7511618756 + 94143178827 z. -/
def route387 : Chain :=
  ⟨⟨6316507295506, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6316507295506 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 669697 (mod 8388608): B = 6320055676690 (mod 79164837199872), clock 43, endpoint 2505279503 + 31381059609 z. -/
def route388 : Chain :=
  ⟨⟨6320055676690, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6320055676690 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 670006 (mod 8388608): B = 6322971766546 (mod 79164837199872), clock 43, endpoint 2506435445 + 31381059609 z. -/
def route389 : Chain :=
  ⟨⟨6322971766546, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6322971766546 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 670041 (mod 8388608): B = 6323302067986 (mod 79164837199872), clock 43, endpoint 2506566377 + 31381059609 z. -/
def route390 : Chain :=
  ⟨⟨6323302067986, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6323302067986 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 670052 (mod 8388608): B = 6323405877010 (mod 79164837199872), clock 43, endpoint 7519822580 + 94143178827 z. -/
def route391 : Chain :=
  ⟨⟨6323405877010, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6323405877010 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 670192 (mod 8388608): B = 6324727082770 (mod 79164837199872), clock 43, endpoint 7521393764 + 94143178827 z. -/
def route392 : Chain :=
  ⟨⟨6324727082770, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6324727082770 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 670468 (mod 8388608): B = 6327331745554 (mod 79164837199872), clock 43, endpoint 67720421162 + 847288609443 z. -/
def route393 : Chain :=
  ⟨⟨6327331745554, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6327331745554 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 670575 (mod 8388608): B = 6328341524242 (mod 79164837199872), clock 43, endpoint 2508564026 + 31381059609 z. -/
def route394 : Chain :=
  ⟨⟨6328341524242, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6328341524242 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 670993 (mod 8388608): B = 6332286267154 (mod 79164837199872), clock 43, endpoint 7530383180 + 94143178827 z. -/
def route395 : Chain :=
  ⟨⟨6332286267154, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6332286267154 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 671054 (mod 8388608): B = 6332861935378 (mod 79164837199872), clock 43, endpoint 22593203300 + 282429536481 z. -/
def route396 : Chain :=
  ⟨⟨6332861935378, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6332861935378 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 671120 (mod 8388608): B = 6333484789522 (mod 79164837199872), clock 43, endpoint 2510602823 + 31381059609 z. -/
def route397 : Chain :=
  ⟨⟨6333484789522, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6333484789522 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 671166 (mod 8388608): B = 6333918899986 (mod 79164837199872), clock 43, endpoint 7532324714 + 94143178827 z. -/
def route398 : Chain :=
  ⟨⟨6333918899986, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6333918899986 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 671972 (mod 8388608): B = 6341525270290 (mod 79164837199872), clock 43, endpoint 67872332189 + 847288609443 z. -/
def route399 : Chain :=
  ⟨⟨6341525270290, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6341525270290 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 672315 (mod 8388608): B = 6344762224402 (mod 79164837199872), clock 43, endpoint 7545219644 + 94143178827 z. -/
def route400 : Chain :=
  ⟨⟨6344762224402, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6344762224402 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 672342 (mod 8388608): B = 6345017028370 (mod 79164837199872), clock 43, endpoint 22636567973 + 282429536481 z. -/
def route401 : Chain :=
  ⟨⟨6345017028370, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6345017028370 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 672672 (mod 8388608): B = 6348131299090 (mod 79164837199872), clock 43, endpoint 67943035460 + 847288609443 z. -/
def route402 : Chain :=
  ⟨⟨6348131299090, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6348131299090 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 672969 (mod 8388608): B = 6350934142738 (mod 79164837199872), clock 43, endpoint 22657677950 + 282429536481 z. -/
def route403 : Chain :=
  ⟨⟨6350934142738, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6350934142738 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 673022 (mod 8388608): B = 6351434313490 (mod 79164837199872), clock 43, endpoint 203935161287 + 2541865828329 z. -/
def route404 : Chain :=
  ⟨⟨6351434313490, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6351434313490 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 673060 (mod 8388608): B = 6351792926482 (mod 79164837199872), clock 43, endpoint 67982225273 + 847288609443 z. -/
def route405 : Chain :=
  ⟨⟨6351792926482, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6351792926482 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 673742 (mod 8388608): B = 6358229085970 (mod 79164837199872), clock 43, endpoint 7561234496 + 94143178827 z. -/
def route406 : Chain :=
  ⟨⟨6358229085970, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6358229085970 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 673947 (mod 8388608): B = 6360163708690 (mod 79164837199872), clock 43, endpoint 22690605473 + 282429536481 z. -/
def route407 : Chain :=
  ⟨⟨6360163708690, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6360163708690 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 674174 (mod 8388608): B = 6362305949458 (mod 79164837199872), clock 43, endpoint 68094744479 + 847288609443 z. -/
def route408 : Chain :=
  ⟨⟨6362305949458, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6362305949458 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 674491 (mod 8388608): B = 6365297536786 (mod 79164837199872), clock 43, endpoint 22708920989 + 282429536481 z. -/
def route409 : Chain :=
  ⟨⟨6365297536786, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6365297536786 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 674545 (mod 8388608): B = 6365807144722 (mod 79164837199872), clock 43, endpoint 7570246358 + 94143178827 z. -/
def route410 : Chain :=
  ⟨⟨6365807144722, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6365807144722 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 674558 (mod 8388608): B = 6365929828114 (mod 79164837199872), clock 43, endpoint 204400590824 + 2541865828329 z. -/
def route411 : Chain :=
  ⟨⟨6365929828114, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6365929828114 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 674838 (mod 8388608): B = 6368572239634 (mod 79164837199872), clock 43, endpoint 68161811582 + 847288609443 z. -/
def route412 : Chain :=
  ⟨⟨6368572239634, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6368572239634 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 675007 (mod 8388608): B = 6370167123730 (mod 79164837199872), clock 43, endpoint 7575431264 + 94143178827 z. -/
def route413 : Chain :=
  ⟨⟨6370167123730, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6370167123730 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 675229 (mod 8388608): B = 6372262178578 (mod 79164837199872), clock 43, endpoint 2525974238 + 31381059609 z. -/
def route414 : Chain :=
  ⟨⟨6372262178578, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6372262178578 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 675417 (mod 8388608): B = 6374036369170 (mod 79164837199872), clock 43, endpoint 7580032589 + 94143178827 z. -/
def route415 : Chain :=
  ⟨⟨6374036369170, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6374036369170 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 676206 (mod 8388608): B = 6381482307346 (mod 79164837199872), clock 43, endpoint 22766661992 + 282429536481 z. -/
def route416 : Chain :=
  ⟨⟨6381482307346, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6381482307346 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 676578 (mod 8388608): B = 6384992939794 (mod 79164837199872), clock 43, endpoint 22779186572 + 282429536481 z. -/
def route417 : Chain :=
  ⟨⟨6384992939794, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6384992939794 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 677274 (mod 8388608): B = 6391561219858 (mod 79164837199872), clock 43, endpoint 22802619656 + 282429536481 z. -/
def route418 : Chain :=
  ⟨⟨6391561219858, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6391561219858 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 677387 (mod 8388608): B = 6392627621650 (mod 79164837199872), clock 43, endpoint 2534047130 + 31381059609 z. -/
def route419 : Chain :=
  ⟨⟨6392627621650, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6392627621650 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 677422 (mod 8388608): B = 6392957923090 (mod 79164837199872), clock 43, endpoint 68422807658 + 847288609443 z. -/
def route420 : Chain :=
  ⟨⟨6392957923090, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6392957923090 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 677433 (mod 8388608): B = 6393061732114 (mod 79164837199872), clock 43, endpoint 7602657635 + 94143178827 z. -/
def route421 : Chain :=
  ⟨⟨6393061732114, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6393061732114 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 678013 (mod 8388608): B = 6398535298834 (mod 79164837199872), clock 43, endpoint 845462981 + 10460353203 z. -/
def route422 : Chain :=
  ⟨⟨6398535298834, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6398535298834 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 678196 (mod 8388608): B = 6400262303506 (mod 79164837199872), clock 43, endpoint 68500985276 + 847288609443 z. -/
def route423 : Chain :=
  ⟨⟨6400262303506, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6400262303506 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 678788 (mod 8388608): B = 6405849116434 (mod 79164837199872), clock 43, endpoint 68560780043 + 847288609443 z. -/
def route424 : Chain :=
  ⟨⟨6405849116434, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6405849116434 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 679730 (mod 8388608): B = 6414738943762 (mod 79164837199872), clock 43, endpoint 7628436272 + 94143178827 z. -/
def route425 : Chain :=
  ⟨⟨6414738943762, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6414738943762 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 679739 (mod 8388608): B = 6414823878418 (mod 79164837199872), clock 43, endpoint 68656835486 + 847288609443 z. -/
def route426 : Chain :=
  ⟨⟨6414823878418, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6414823878418 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 680354 (mod 8388608): B = 6420627746578 (mod 79164837199872), clock 43, endpoint 618470580242 + 7625597484987 z. -/
def route427 : Chain :=
  ⟨⟨6420627746578, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6420627746578 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 680494 (mod 8388608): B = 6421948952338 (mod 79164837199872), clock 43, endpoint 68733094016 + 847288609443 z. -/
def route428 : Chain :=
  ⟨⟨6421948952338, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6421948952338 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 680807 (mod 8388608): B = 6424902790930 (mod 79164837199872), clock 43, endpoint 282982340 + 3486784401 z. -/
def route429 : Chain :=
  ⟨⟨6424902790930, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6424902790930 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 680836 (mod 8388608): B = 6425176469266 (mod 79164837199872), clock 43, endpoint 22922545871 + 282429536481 z. -/
def route430 : Chain :=
  ⟨⟨6425176469266, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6425176469266 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 680946 (mod 8388608): B = 6426214559506 (mod 79164837199872), clock 43, endpoint 619008733145 + 7625597484987 z. -/
def route431 : Chain :=
  ⟨⟨6426214559506, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6426214559506 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 680973 (mod 8388608): B = 6426469363474 (mod 79164837199872), clock 43, endpoint 849154016 + 10460353203 z. -/
def route432 : Chain :=
  ⟨⟨6426469363474, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6426469363474 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 681219 (mod 8388608): B = 6428790910738 (mod 79164837199872), clock 43, endpoint 22935440801 + 282429536481 z. -/
def route433 : Chain :=
  ⟨⟨6428790910738, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6428790910738 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 681522 (mod 8388608): B = 6431650377490 (mod 79164837199872), clock 43, endpoint 22945642274 + 282429536481 z. -/
def route434 : Chain :=
  ⟨⟨6431650377490, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6431650377490 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 681662 (mod 8388608): B = 6432971583250 (mod 79164837199872), clock 43, endpoint 22950355826 + 282429536481 z. -/
def route435 : Chain :=
  ⟨⟨6432971583250, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6432971583250 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 681694 (mod 8388608): B = 6433273573138 (mod 79164837199872), clock 43, endpoint 206562898865 + 2541865828329 z. -/
def route436 : Chain :=
  ⟨⟨6433273573138, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6433273573138 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 681776 (mod 8388608): B = 6434047422226 (mod 79164837199872), clock 43, endpoint 22954194002 + 282429536481 z. -/
def route437 : Chain :=
  ⟨⟨6434047422226, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6434047422226 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 681821 (mod 8388608): B = 6434472095506 (mod 79164837199872), clock 43, endpoint 7651903025 + 94143178827 z. -/
def route438 : Chain :=
  ⟨⟨6434472095506, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6434472095506 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 681904 (mod 8388608): B = 6435255381778 (mod 79164837199872), clock 43, endpoint 22958503535 + 282429536481 z. -/
def route439 : Chain :=
  ⟨⟨6435255381778, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6435255381778 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 682124 (mod 8388608): B = 6437331562258 (mod 79164837199872), clock 43, endpoint 22965910544 + 282429536481 z. -/
def route440 : Chain :=
  ⟨⟨6437331562258, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6437331562258 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 682199 (mod 8388608): B = 6438039351058 (mod 79164837199872), clock 43, endpoint 68905306982 + 847288609443 z. -/
def route441 : Chain :=
  ⟨⟨6438039351058, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6438039351058 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 683203 (mod 8388608): B = 6447514283794 (mod 79164837199872), clock 43, endpoint 23002238558 + 282429536481 z. -/
def route442 : Chain :=
  ⟨⟨6447514283794, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6447514283794 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 683400 (mod 8388608): B = 6449373409042 (mod 79164837199872), clock 43, endpoint 207079840784 + 2541865828329 z. -/
def route443 : Chain :=
  ⟨⟨6449373409042, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6449373409042 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 683785 (mod 8388608): B = 6453006724882 (mod 79164837199872), clock 43, endpoint 23021833466 + 282429536481 z. -/
def route444 : Chain :=
  ⟨⟨6453006724882, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6453006724882 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 683874 (mod 8388608): B = 6453846634258 (mod 79164837199872), clock 43, endpoint 7674943313 + 94143178827 z. -/
def route445 : Chain :=
  ⟨⟨6453846634258, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6453846634258 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 684039 (mod 8388608): B = 6455403769618 (mod 79164837199872), clock 43, endpoint 2558931689 + 31381059609 z. -/
def route446 : Chain :=
  ⟨⟨6455403769618, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6455403769618 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 684067 (mod 8388608): B = 6455668010770 (mod 79164837199872), clock 43, endpoint 69093983711 + 847288609443 z. -/
def route447 : Chain :=
  ⟨⟨6455668010770, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6455668010770 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 684288 (mod 8388608): B = 6457753628434 (mod 79164837199872), clock 43, endpoint 69116305745 + 847288609443 z. -/
def route448 : Chain :=
  ⟨⟨6457753628434, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6457753628434 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 684354 (mod 8388608): B = 6458376482578 (mod 79164837199872), clock 43, endpoint 2560110077 + 31381059609 z. -/
def route449 : Chain :=
  ⟨⟨6458376482578, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6458376482578 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 684458 (mod 8388608): B = 6459357949714 (mod 79164837199872), clock 43, endpoint 853499711 + 10460353203 z. -/
def route450 : Chain :=
  ⟨⟨6459357949714, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6459357949714 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 684543 (mod 8388608): B = 6460160110354 (mod 79164837199872), clock 43, endpoint 69142061936 + 847288609443 z. -/
def route451 : Chain :=
  ⟨⟨6460160110354, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6460160110354 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 685117 (mod 8388608): B = 6465577053970 (mod 79164837199872), clock 43, endpoint 854321465 + 10460353203 z. -/
def route452 : Chain :=
  ⟨⟨6465577053970, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6465577053970 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 685481 (mod 8388608): B = 6469012188946 (mod 79164837199872), clock 43, endpoint 7692978260 + 94143178827 z. -/
def route453 : Chain :=
  ⟨⟨6469012188946, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6469012188946 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 685790 (mod 8388608): B = 6471928278802 (mod 79164837199872), clock 43, endpoint 207804044288 + 2541865828329 z. -/
def route454 : Chain :=
  ⟨⟨6471928278802, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6471928278802 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 685827 (mod 8388608): B = 6472277454610 (mod 79164837199872), clock 43, endpoint 69271751936 + 847288609443 z. -/
def route455 : Chain :=
  ⟨⟨6472277454610, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6472277454610 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 686032 (mod 8388608): B = 6474212077330 (mod 79164837199872), clock 43, endpoint 69292457894 + 847288609443 z. -/
def route456 : Chain :=
  ⟨⟨6474212077330, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6474212077330 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 686272 (mod 8388608): B = 6476477001490 (mod 79164837199872), clock 43, endpoint 69316699016 + 847288609443 z. -/
def route457 : Chain :=
  ⟨⟨6476477001490, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6476477001490 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 686678 (mod 8388608): B = 6480308498194 (mod 79164837199872), clock 43, endpoint 69357706913 + 847288609443 z. -/
def route458 : Chain :=
  ⟨⟨6480308498194, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6480308498194 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 686727 (mod 8388608): B = 6480770920210 (mod 79164837199872), clock 43, endpoint 7706961794 + 94143178827 z. -/
def route459 : Chain :=
  ⟨⟨6480770920210, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6480770920210 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 686762 (mod 8388608): B = 6481101221650 (mod 79164837199872), clock 43, endpoint 7707354590 + 94143178827 z. -/
def route460 : Chain :=
  ⟨⟨6481101221650, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6481101221650 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 686799 (mod 8388608): B = 6481450397458 (mod 79164837199872), clock 43, endpoint 7707769832 + 94143178827 z. -/
def route461 : Chain :=
  ⟨⟨6481450397458, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6481450397458 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 686847 (mod 8388608): B = 6481903382290 (mod 79164837199872), clock 43, endpoint 208124330114 + 2541865828329 z. -/
def route462 : Chain :=
  ⟨⟨6481903382290, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6481903382290 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 687073 (mod 8388608): B = 6484036185874 (mod 79164837199872), clock 43, endpoint 69397603760 + 847288609443 z. -/
def route463 : Chain :=
  ⟨⟨6484036185874, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6484036185874 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 687321 (mod 8388608): B = 6486376607506 (mod 79164837199872), clock 43, endpoint 7713628103 + 94143178827 z. -/
def route464 : Chain :=
  ⟨⟨6486376607506, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6486376607506 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 687657 (mod 8388608): B = 6489547501330 (mod 79164837199872), clock 43, endpoint 857488772 + 10460353203 z. -/
def route465 : Chain :=
  ⟨⟨6489547501330, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6489547501330 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 687859 (mod 8388608): B = 6491453812498 (mod 79164837199872), clock 43, endpoint 23158997813 + 282429536481 z. -/
def route466 : Chain :=
  ⟨⟨6491453812498, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6491453812498 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 688039 (mod 8388608): B = 6493152505618 (mod 79164837199872), clock 43, endpoint 857965115 + 10460353203 z. -/
def route467 : Chain :=
  ⟨⟨6493152505618, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6493152505618 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 688398 (mod 8388608): B = 6496540454674 (mod 79164837199872), clock 43, endpoint 7725714995 + 94143178827 z. -/
def route468 : Chain :=
  ⟨⟨6496540454674, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6496540454674 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 688505 (mod 8388608): B = 6497550233362 (mod 79164837199872), clock 43, endpoint 7726915829 + 94143178827 z. -/
def route469 : Chain :=
  ⟨⟨6497550233362, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6497550233362 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 688572 (mod 8388608): B = 6498182524690 (mod 79164837199872), clock 43, endpoint 7727667752 + 94143178827 z. -/
def route470 : Chain :=
  ⟨⟨6498182524690, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6498182524690 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 689826 (mod 8388608): B = 6510016753426 (mod 79164837199872), clock 43, endpoint 69675669632 + 847288609443 z. -/
def route471 : Chain :=
  ⟨⟨6510016753426, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510016753426 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 689853 (mod 8388608): B = 6510271557394 (mod 79164837199872), clock 43, endpoint 23226132251 + 282429536481 z. -/
def route472 : Chain :=
  ⟨⟨6510271557394, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6510271557394 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 690096 (mod 8388608): B = 6512564793106 (mod 79164837199872), clock 43, endpoint 23234313629 + 282429536481 z. -/
def route473 : Chain :=
  ⟨⟨6512564793106, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6512564793106 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 690313 (mod 8388608): B = 6514612662034 (mod 79164837199872), clock 43, endpoint 7747206545 + 94143178827 z. -/
def route474 : Chain :=
  ⟨⟨6514612662034, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6514612662034 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 690811 (mod 8388608): B = 6519312379666 (mod 79164837199872), clock 43, endpoint 209325477680 + 2541865828329 z. -/
def route475 : Chain :=
  ⟨⟨6519312379666, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6519312379666 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 690990 (mod 8388608): B = 6521001635602 (mod 79164837199872), clock 43, endpoint 23264413022 + 282429536481 z. -/
def route476 : Chain :=
  ⟨⟨6521001635602, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6521001635602 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 691209 (mod 8388608): B = 6523068378898 (mod 79164837199872), clock 43, endpoint 861918014 + 10460353203 z. -/
def route477 : Chain :=
  ⟨⟨6523068378898, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6523068378898 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 691247 (mod 8388608): B = 6523426991890 (mod 79164837199872), clock 43, endpoint 861965399 + 10460353203 z. -/
def route478 : Chain :=
  ⟨⟨6523426991890, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6523426991890 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 691535 (mod 8388608): B = 6526144900882 (mod 79164837199872), clock 43, endpoint 7760920736 + 94143178827 z. -/
def route479 : Chain :=
  ⟨⟨6526144900882, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6526144900882 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 692016 (mod 8388608): B = 6530684186386 (mod 79164837199872), clock 43, endpoint 69896869859 + 847288609443 z. -/
def route480 : Chain :=
  ⟨⟨6530684186386, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6530684186386 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 692127 (mod 8388608): B = 6531731713810 (mod 79164837199872), clock 43, endpoint 7767564599 + 94143178827 z. -/
def route481 : Chain :=
  ⟨⟨6531731713810, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6531731713810 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 692297 (mod 8388608): B = 6533336035090 (mod 79164837199872), clock 43, endpoint 7769472464 + 94143178827 z. -/
def route482 : Chain :=
  ⟨⟨6533336035090, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6533336035090 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 692364 (mod 8388608): B = 6533968326418 (mod 79164837199872), clock 43, endpoint 69932019485 + 847288609443 z. -/
def route483 : Chain :=
  ⟨⟨6533968326418, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6533968326418 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 692393 (mod 8388608): B = 6534242004754 (mod 79164837199872), clock 43, endpoint 863394428 + 10460353203 z. -/
def route484 : Chain :=
  ⟨⟨6534242004754, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6534242004754 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 692703 (mod 8388608): B = 6537167531794 (mod 79164837199872), clock 43, endpoint 2591342966 + 31381059609 z. -/
def route485 : Chain :=
  ⟨⟨6537167531794, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6537167531794 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 692771 (mod 8388608): B = 6537809260306 (mod 79164837199872), clock 43, endpoint 69973128386 + 847288609443 z. -/
def route486 : Chain :=
  ⟨⟨6537809260306, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6537809260306 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 692846 (mod 8388608): B = 6538517049106 (mod 79164837199872), clock 43, endpoint 23326901246 + 282429536481 z. -/
def route487 : Chain :=
  ⟨⟨6538517049106, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6538517049106 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 693403 (mod 8388608): B = 6543773560594 (mod 79164837199872), clock 43, endpoint 23345654447 + 282429536481 z. -/
def route488 : Chain :=
  ⟨⟨6543773560594, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6543773560594 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 693410 (mod 8388608): B = 6543839620882 (mod 79164837199872), clock 43, endpoint 210113011118 + 2541865828329 z. -/
def route489 : Chain :=
  ⟨⟨6543839620882, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6543839620882 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 694035 (mod 8388608): B = 6549737860882 (mod 79164837199872), clock 43, endpoint 70100798294 + 847288609443 z. -/
def route490 : Chain :=
  ⟨⟨6549737860882, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6549737860882 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 694110 (mod 8388608): B = 6550445649682 (mod 79164837199872), clock 43, endpoint 210325120931 + 2541865828329 z. -/
def route491 : Chain :=
  ⟨⟨6550445649682, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6550445649682 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 694227 (mod 8388608): B = 6551549800210 (mod 79164837199872), clock 43, endpoint 23373397064 + 282429536481 z. -/
def route492 : Chain :=
  ⟨⟨6551549800210, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6551549800210 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 694317 (mod 8388608): B = 6552399146770 (mod 79164837199872), clock 43, endpoint 7792142402 + 94143178827 z. -/
def route493 : Chain :=
  ⟨⟨6552399146770, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6552399146770 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 694424 (mod 8388608): B = 6553408925458 (mod 79164837199872), clock 43, endpoint 23380029704 + 282429536481 z. -/
def route494 : Chain :=
  ⟨⟨6553408925458, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6553408925458 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 694479 (mod 8388608): B = 6553927970578 (mod 79164837199872), clock 43, endpoint 2597986829 + 31381059609 z. -/
def route495 : Chain :=
  ⟨⟨6553927970578, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6553927970578 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 694785 (mod 8388608): B = 6556815748882 (mod 79164837199872), clock 43, endpoint 23392183934 + 282429536481 z. -/
def route496 : Chain :=
  ⟨⟨6556815748882, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6556815748882 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 695248 (mod 8388608): B = 6561185165074 (mod 79164837199872), clock 43, endpoint 23407772321 + 282429536481 z. -/
def route497 : Chain :=
  ⟨⟨6561185165074, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6561185165074 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 695465 (mod 8388608): B = 6563233034002 (mod 79164837199872), clock 43, endpoint 7805026109 + 94143178827 z. -/
def route498 : Chain :=
  ⟨⟨6563233034002, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6563233034002 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 695569 (mod 8388608): B = 6564214501138 (mod 79164837199872), clock 43, endpoint 7806193274 + 94143178827 z. -/
def route499 : Chain :=
  ⟨⟨6564214501138, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6564214501138 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 695868 (mod 8388608): B = 6567036219154 (mod 79164837199872), clock 43, endpoint 70285939859 + 847288609443 z. -/
def route500 : Chain :=
  ⟨⟨6567036219154, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6567036219154 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 696161 (mod 8388608): B = 6569801314066 (mod 79164837199872), clock 43, endpoint 7812837137 + 94143178827 z. -/
def route501 : Chain :=
  ⟨⟨6569801314066, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6569801314066 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 696507 (mod 8388608): B = 6573066579730 (mod 79164837199872), clock 43, endpoint 70350481847 + 847288609443 z. -/
def route502 : Chain :=
  ⟨⟨6573066579730, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6573066579730 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 696771 (mod 8388608): B = 6575557996306 (mod 79164837199872), clock 43, endpoint 211131441236 + 2541865828329 z. -/
def route503 : Chain :=
  ⟨⟨6575557996306, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6575557996306 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 696862 (mod 8388608): B = 6576416780050 (mod 79164837199872), clock 43, endpoint 70386338504 + 847288609443 z. -/
def route504 : Chain :=
  ⟨⟨6576416780050, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6576416780050 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 697130 (mod 8388608): B = 6578945945362 (mod 79164837199872), clock 43, endpoint 2607903992 + 31381059609 z. -/
def route505 : Chain :=
  ⟨⟨6578945945362, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6578945945362 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 697168 (mod 8388608): B = 6579304558354 (mod 79164837199872), clock 43, endpoint 70417245935 + 847288609443 z. -/
def route506 : Chain :=
  ⟨⟨6579304558354, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6579304558354 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 697240 (mod 8388608): B = 6579984035602 (mod 79164837199872), clock 43, endpoint 7824946475 + 94143178827 z. -/
def route507 : Chain :=
  ⟨⟨6579984035602, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6579984035602 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 697586 (mod 8388608): B = 6583249301266 (mod 79164837199872), clock 43, endpoint 70459465889 + 847288609443 z. -/
def route508 : Chain :=
  ⟨⟨6583249301266, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6583249301266 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 697611 (mod 8388608): B = 6583485230866 (mod 79164837199872), clock 43, endpoint 2609703371 + 31381059609 z. -/
def route509 : Chain :=
  ⟨⟨6583485230866, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6583485230866 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 697646 (mod 8388608): B = 6583815532306 (mod 79164837199872), clock 43, endpoint 2609834303 + 31381059609 z. -/
def route510 : Chain :=
  ⟨⟨6583815532306, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6583815532306 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 697867 (mod 8388608): B = 6585901149970 (mod 79164837199872), clock 43, endpoint 7831983134 + 94143178827 z. -/
def route511 : Chain :=
  ⟨⟨6585901149970, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6585901149970 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 697902 (mod 8388608): B = 6586231451410 (mod 79164837199872), clock 43, endpoint 7832375930 + 94143178827 z. -/
def route512 : Chain :=
  ⟨⟨6586231451410, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6586231451410 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 698795 (mod 8388608): B = 6594658856722 (mod 79164837199872), clock 43, endpoint 2614132613 + 31381059609 z. -/
def route513 : Chain :=
  ⟨⟨6594658856722, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6594658856722 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 698913 (mod 8388608): B = 6595772444434 (mod 79164837199872), clock 43, endpoint 7843722122 + 94143178827 z. -/
def route514 : Chain :=
  ⟨⟨6595772444434, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6595772444434 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 698945 (mod 8388608): B = 6596074434322 (mod 79164837199872), clock 43, endpoint 70596731243 + 847288609443 z. -/
def route515 : Chain :=
  ⟨⟨6596074434322, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6596074434322 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 698991 (mod 8388608): B = 6596508544786 (mod 79164837199872), clock 43, endpoint 2614865834 + 31381059609 z. -/
def route516 : Chain :=
  ⟨⟨6596508544786, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6596508544786 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 699028 (mod 8388608): B = 6596857720594 (mod 79164837199872), clock 43, endpoint 70605114626 + 847288609443 z. -/
def route517 : Chain :=
  ⟨⟨6596857720594, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6596857720594 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 699069 (mod 8388608): B = 6597244645138 (mod 79164837199872), clock 43, endpoint 23536418609 + 282429536481 z. -/
def route518 : Chain :=
  ⟨⟨6597244645138, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6597244645138 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 699362 (mod 8388608): B = 6600009740050 (mod 79164837199872), clock 43, endpoint 70638850190 + 847288609443 z. -/
def route519 : Chain :=
  ⟨⟨6600009740050, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6600009740050 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 699808 (mod 8388608): B = 6604218724114 (mod 79164837199872), clock 43, endpoint 23561299424 + 282429536481 z. -/
def route520 : Chain :=
  ⟨⟨6604218724114, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6604218724114 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 700516 (mod 8388608): B = 6610900250386 (mod 79164837199872), clock 43, endpoint 23585136527 + 282429536481 z. -/
def route521 : Chain :=
  ⟨⟨6610900250386, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6610900250386 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 700571 (mod 8388608): B = 6611419295506 (mod 79164837199872), clock 43, endpoint 2620776476 + 31381059609 z. -/
def route522 : Chain :=
  ⟨⟨6611419295506, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6611419295506 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 700928 (mod 8388608): B = 6614788370194 (mod 79164837199872), clock 43, endpoint 70797023507 + 847288609443 z. -/
def route523 : Chain :=
  ⟨⟨6614788370194, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6614788370194 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 700946 (mod 8388608): B = 6614958239506 (mod 79164837199872), clock 43, endpoint 23599613864 + 282429536481 z. -/
def route524 : Chain :=
  ⟨⟨6614958239506, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6614958239506 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 700966 (mod 8388608): B = 6615146983186 (mod 79164837199872), clock 43, endpoint 7866762410 + 94143178827 z. -/
def route525 : Chain :=
  ⟨⟨6615146983186, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6615146983186 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 701523 (mod 8388608): B = 6620403494674 (mod 79164837199872), clock 43, endpoint 7873013477 + 94143178827 z. -/
def route526 : Chain :=
  ⟨⟨6620403494674, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6620403494674 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 702032 (mod 8388608): B = 6625207021330 (mod 79164837199872), clock 43, endpoint 2626241951 + 31381059609 z. -/
def route527 : Chain :=
  ⟨⟨6625207021330, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6625207021330 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 702339 (mod 8388608): B = 6628104236818 (mod 79164837199872), clock 43, endpoint 70939541099 + 847288609443 z. -/
def route528 : Chain :=
  ⟨⟨6628104236818, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6628104236818 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 702419 (mod 8388608): B = 6628859211538 (mod 79164837199872), clock 43, endpoint 23649207158 + 282429536481 z. -/
def route529 : Chain :=
  ⟨⟨6628859211538, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6628859211538 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 702587 (mod 8388608): B = 6630444658450 (mod 79164837199872), clock 43, endpoint 70964590259 + 847288609443 z. -/
def route530 : Chain :=
  ⟨⟨6630444658450, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6630444658450 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 702637 (mod 8388608): B = 6630916517650 (mod 79164837199872), clock 43, endpoint 7885515611 + 94143178827 z. -/
def route531 : Chain :=
  ⟨⟨6630916517650, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6630916517650 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 702653 (mod 8388608): B = 6631067512594 (mod 79164837199872), clock 43, endpoint 23657085524 + 282429536481 z. -/
def route532 : Chain :=
  ⟨⟨6631067512594, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6631067512594 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 702745 (mod 8388608): B = 6631935733522 (mod 79164837199872), clock 43, endpoint 7886727668 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨6631935733522, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6631935733522 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 703194 (mod 8388608): B = 6636173029138 (mod 79164837199872), clock 43, endpoint 7891766678 + 94143178827 z. -/
def route534 : Chain :=
  ⟨⟨6636173029138, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6636173029138 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 703261 (mod 8388608): B = 6636805320466 (mod 79164837199872), clock 43, endpoint 71032667411 + 847288609443 z. -/
def route535 : Chain :=
  ⟨⟨6636805320466, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6636805320466 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 704167 (mod 8388608): B = 6645355409170 (mod 79164837199872), clock 43, endpoint 2634228803 + 31381059609 z. -/
def route536 : Chain :=
  ⟨⟨6645355409170, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6645355409170 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 704411 (mod 8388608): B = 6647658082066 (mod 79164837199872), clock 43, endpoint 7905424754 + 94143178827 z. -/
def route537 : Chain :=
  ⟨⟨6647658082066, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6647658082066 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 704478 (mod 8388608): B = 6648290373394 (mod 79164837199872), clock 43, endpoint 71155590095 + 847288609443 z. -/
def route538 : Chain :=
  ⟨⟨6648290373394, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6648290373394 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 704900 (mod 8388608): B = 6652272865042 (mod 79164837199872), clock 43, endpoint 7910912675 + 94143178827 z. -/
def route539 : Chain :=
  ⟨⟨6652272865042, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6652272865042 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 705543 (mod 8388608): B = 6658340974354 (mod 79164837199872), clock 43, endpoint 23754386693 + 282429536481 z. -/
def route540 : Chain :=
  ⟨⟨6658340974354, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6658340974354 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 705552 (mod 8388608): B = 6658425909010 (mod 79164837199872), clock 43, endpoint 23754689705 + 282429536481 z. -/
def route541 : Chain :=
  ⟨⟨6658425909010, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6658425909010 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 705889 (mod 8388608): B = 6661606240018 (mod 79164837199872), clock 43, endpoint 23766035897 + 282429536481 z. -/
def route542 : Chain :=
  ⟨⟨6661606240018, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6661606240018 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 705899 (mod 8388608): B = 6661700611858 (mod 79164837199872), clock 43, endpoint 2640708065 + 31381059609 z. -/
def route543 : Chain :=
  ⟨⟨6661700611858, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6661700611858 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 706281 (mod 8388608): B = 6665305616146 (mod 79164837199872), clock 43, endpoint 2642137094 + 31381059609 z. -/
def route544 : Chain :=
  ⟨⟨6665305616146, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6665305616146 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 706482 (mod 8388608): B = 6667202490130 (mod 79164837199872), clock 43, endpoint 23786001155 + 282429536481 z. -/
def route545 : Chain :=
  ⟨⟨6667202490130, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6667202490130 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 706558 (mod 8388608): B = 6667919716114 (mod 79164837199872), clock 43, endpoint 2643173327 + 31381059609 z. -/
def route546 : Chain :=
  ⟨⟨6667919716114, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6667919716114 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 706841 (mod 8388608): B = 6670590439186 (mod 79164837199872), clock 43, endpoint 2644232006 + 31381059609 z. -/
def route547 : Chain :=
  ⟨⟨6670590439186, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6670590439186 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 706974 (mod 8388608): B = 6671845584658 (mod 79164837199872), clock 43, endpoint 71407697759 + 847288609443 z. -/
def route548 : Chain :=
  ⟨⟨6671845584658, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6671845584658 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 707150 (mod 8388608): B = 6673506529042 (mod 79164837199872), clock 43, endpoint 2645387948 + 31381059609 z. -/
def route549 : Chain :=
  ⟨⟨6673506529042, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6673506529042 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 707986 (mod 8388608): B = 6681396014866 (mod 79164837199872), clock 43, endpoint 882838451 + 10460353203 z. -/
def route550 : Chain :=
  ⟨⟨6681396014866, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6681396014866 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 708048 (mod 8388608): B = 6681981120274 (mod 79164837199872), clock 43, endpoint 23838725594 + 282429536481 z. -/
def route551 : Chain :=
  ⟨⟨6681981120274, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6681981120274 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 708082 (mod 8388608): B = 6682301984530 (mod 79164837199872), clock 43, endpoint 23839870313 + 282429536481 z. -/
def route552 : Chain :=
  ⟨⟨6682301984530, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6682301984530 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 708137 (mod 8388608): B = 6682821029650 (mod 79164837199872), clock 43, endpoint 7947240689 + 94143178827 z. -/
def route553 : Chain :=
  ⟨⟨6682821029650, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6682821029650 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 708301 (mod 8388608): B = 6684368727826 (mod 79164837199872), clock 43, endpoint 883231247 + 10460353203 z. -/
def route554 : Chain :=
  ⟨⟨6684368727826, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6684368727826 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 708937 (mod 8388608): B = 6690370776850 (mod 79164837199872), clock 43, endpoint 7956218882 + 94143178827 z. -/
def route555 : Chain :=
  ⟨⟨6690370776850, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6690370776850 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 709209 (mod 8388608): B = 6692937690898 (mod 79164837199872), clock 43, endpoint 2653090490 + 31381059609 z. -/
def route556 : Chain :=
  ⟨⟨6692937690898, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6692937690898 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 709232 (mod 8388608): B = 6693154746130 (mod 79164837199872), clock 43, endpoint 23878588772 + 282429536481 z. -/
def route557 : Chain :=
  ⟨⟨6693154746130, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6693154746130 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 709424 (mod 8388608): B = 6694966685458 (mod 79164837199872), clock 43, endpoint 7961684357 + 94143178827 z. -/
def route558 : Chain :=
  ⟨⟨6694966685458, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6694966685458 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 709609 (mod 8388608): B = 6696712564498 (mod 79164837199872), clock 43, endpoint 2654586857 + 31381059609 z. -/
def route559 : Chain :=
  ⟨⟨6696712564498, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6696712564498 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 709946 (mod 8388608): B = 6699892895506 (mod 79164837199872), clock 43, endpoint 7967542628 + 94143178827 z. -/
def route560 : Chain :=
  ⟨⟨6699892895506, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6699892895506 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 710160 (mod 8388608): B = 6701912452882 (mod 79164837199872), clock 43, endpoint 71729498648 + 847288609443 z. -/
def route561 : Chain :=
  ⟨⟨6701912452882, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6701912452882 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 710422 (mod 8388608): B = 6704384995090 (mod 79164837199872), clock 43, endpoint 2657628218 + 31381059609 z. -/
def route562 : Chain :=
  ⟨⟨6704384995090, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6704384995090 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 710546 (mod 8388608): B = 6705555205906 (mod 79164837199872), clock 43, endpoint 7974276275 + 94143178827 z. -/
def route563 : Chain :=
  ⟨⟨6705555205906, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6705555205906 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 710798 (mod 8388608): B = 6707933376274 (mod 79164837199872), clock 43, endpoint 23931313211 + 282429536481 z. -/
def route564 : Chain :=
  ⟨⟨6707933376274, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6707933376274 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 711038 (mod 8388608): B = 6710198300434 (mod 79164837199872), clock 43, endpoint 71818180751 + 847288609443 z. -/
def route565 : Chain :=
  ⟨⟨6710198300434, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6710198300434 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 711095 (mod 8388608): B = 6710736219922 (mod 79164837199872), clock 43, endpoint 7980437558 + 94143178827 z. -/
def route566 : Chain :=
  ⟨⟨6710736219922, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6710736219922 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 711470 (mod 8388608): B = 6714275163922 (mod 79164837199872), clock 43, endpoint 23953938257 + 282429536481 z. -/
def route567 : Chain :=
  ⟨⟨6714275163922, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6714275163922 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 711756 (mod 8388608): B = 6716974198546 (mod 79164837199872), clock 43, endpoint 7987855790 + 94143178827 z. -/
def route568 : Chain :=
  ⟨⟨6716974198546, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6716974198546 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 711986 (mod 8388608): B = 6719144750866 (mod 79164837199872), clock 43, endpoint 71913933182 + 847288609443 z. -/
def route569 : Chain :=
  ⟨⟨6719144750866, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6719144750866 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 712019 (mod 8388608): B = 6719456177938 (mod 79164837199872), clock 43, endpoint 23972422112 + 282429536481 z. -/
def route570 : Chain :=
  ⟨⟨6719456177938, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6719456177938 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 712281 (mod 8388608): B = 6721928720146 (mod 79164837199872), clock 43, endpoint 7993747730 + 94143178827 z. -/
def route571 : Chain :=
  ⟨⟨6721928720146, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6721928720146 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 713292 (mod 8388608): B = 6731469713170 (mod 79164837199872), clock 43, endpoint 24015281762 + 282429536481 z. -/
def route572 : Chain :=
  ⟨⟨6731469713170, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6731469713170 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 713796 (mod 8388608): B = 6736226053906 (mod 79164837199872), clock 43, endpoint 72096751640 + 847288609443 z. -/
def route573 : Chain :=
  ⟨⟨6736226053906, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6736226053906 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 713810 (mod 8388608): B = 6736358174482 (mod 79164837199872), clock 43, endpoint 8010907301 + 94143178827 z. -/
def route574 : Chain :=
  ⟨⟨6736358174482, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6736358174482 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 713945 (mod 8388608): B = 6737632194322 (mod 79164837199872), clock 43, endpoint 2670807458 + 31381059609 z. -/
def route575 : Chain :=
  ⟨⟨6737632194322, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6737632194322 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 714232 (mod 8388608): B = 6740340666130 (mod 79164837199872), clock 43, endpoint 8015643299 + 94143178827 z. -/
def route576 : Chain :=
  ⟨⟨6740340666130, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6740340666130 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 714385 (mod 8388608): B = 6741784555282 (mod 79164837199872), clock 43, endpoint 24052081133 + 282429536481 z. -/
def route577 : Chain :=
  ⟨⟨6741784555282, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6741784555282 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 714608 (mod 8388608): B = 6743889047314 (mod 79164837199872), clock 43, endpoint 649608906908 + 7625597484987 z. -/
def route578 : Chain :=
  ⟨⟨6743889047314, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6743889047314 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 714766 (mod 8388608): B = 6745380122386 (mod 79164837199872), clock 43, endpoint 24064908725 + 282429536481 z. -/
def route579 : Chain :=
  ⟨⟨6745380122386, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6745380122386 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 714920 (mod 8388608): B = 6746833448722 (mod 79164837199872), clock 43, endpoint 24070093631 + 282429536481 z. -/
def route580 : Chain :=
  ⟨⟨6746833448722, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6746833448722 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 714941 (mod 8388608): B = 6747031629586 (mod 79164837199872), clock 43, endpoint 24070800665 + 282429536481 z. -/
def route581 : Chain :=
  ⟨⟨6747031629586, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6747031629586 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 715367 (mod 8388608): B = 6751051869970 (mod 79164837199872), clock 43, endpoint 892042346 + 10460353203 z. -/
def route582 : Chain :=
  ⟨⟨6751051869970, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6751051869970 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 715721 (mod 8388608): B = 6754392633106 (mod 79164837199872), clock 43, endpoint 2677451321 + 31381059609 z. -/
def route583 : Chain :=
  ⟨⟨6754392633106, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6754392633106 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 716274 (mod 8388608): B = 6759611395858 (mod 79164837199872), clock 43, endpoint 24115680407 + 282429536481 z. -/
def route584 : Chain :=
  ⟨⟨6759611395858, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6759611395858 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 717527 (mod 8388608): B = 6771436187410 (mod 79164837199872), clock 43, endpoint 24157866692 + 282429536481 z. -/
def route585 : Chain :=
  ⟨⟨6771436187410, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6771436187410 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 717727 (mod 8388608): B = 6773323624210 (mod 79164837199872), clock 43, endpoint 24164600339 + 282429536481 z. -/
def route586 : Chain :=
  ⟨⟨6773323624210, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6773323624210 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 717846 (mod 8388608): B = 6774446649106 (mod 79164837199872), clock 43, endpoint 72505820567 + 847288609443 z. -/
def route587 : Chain :=
  ⟨⟨6774446649106, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6774446649106 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 718061 (mod 8388608): B = 6776475643666 (mod 79164837199872), clock 43, endpoint 8058615176 + 94143178827 z. -/
def route588 : Chain :=
  ⟨⟨6776475643666, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6776475643666 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 718078 (mod 8388608): B = 6776636075794 (mod 79164837199872), clock 43, endpoint 72529253651 + 847288609443 z. -/
def route589 : Chain :=
  ⟨⟨6776636075794, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6776636075794 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 718231 (mod 8388608): B = 6778079964946 (mod 79164837199872), clock 43, endpoint 8060523041 + 94143178827 z. -/
def route590 : Chain :=
  ⟨⟨6778079964946, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6778079964946 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 718882 (mod 8388608): B = 6784223571730 (mod 79164837199872), clock 43, endpoint 2689276349 + 31381059609 z. -/
def route591 : Chain :=
  ⟨⟨6784223571730, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6784223571730 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 719544 (mod 8388608): B = 6790470987538 (mod 79164837199872), clock 43, endpoint 2691752834 + 31381059609 z. -/
def route592 : Chain :=
  ⟨⟨6790470987538, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6790470987538 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 719744 (mod 8388608): B = 6792358424338 (mod 79164837199872), clock 43, endpoint 24232509146 + 282429536481 z. -/
def route593 : Chain :=
  ⟨⟨6792358424338, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6792358424338 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 719888 (mod 8388608): B = 6793717378834 (mod 79164837199872), clock 43, endpoint 72712072109 + 847288609443 z. -/
def route594 : Chain :=
  ⟨⟨6793717378834, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6793717378834 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 720283 (mod 8388608): B = 6797445066514 (mod 79164837199872), clock 43, endpoint 72751968956 + 847288609443 z. -/
def route595 : Chain :=
  ⟨⟨6797445066514, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6797445066514 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 720553 (mod 8388608): B = 6799993106194 (mod 79164837199872), clock 43, endpoint 2695527416 + 31381059609 z. -/
def route596 : Chain :=
  ⟨⟨6799993106194, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6799993106194 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 720877 (mod 8388608): B = 6803050753810 (mod 79164837199872), clock 43, endpoint 8090218415 + 94143178827 z. -/
def route597 : Chain :=
  ⟨⟨6803050753810, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6803050753810 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 721067 (mod 8388608): B = 6804843818770 (mod 79164837199872), clock 43, endpoint 24277052207 + 282429536481 z. -/
def route598 : Chain :=
  ⟨⟨6804843818770, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6804843818770 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 721710 (mod 8388608): B = 6810911928082 (mod 79164837199872), clock 43, endpoint 72896102624 + 847288609443 z. -/
def route599 : Chain :=
  ⟨⟨6810911928082, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6810911928082 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 722304 (mod 8388608): B = 6816517615378 (mod 79164837199872), clock 43, endpoint 8106233267 + 94143178827 z. -/
def route600 : Chain :=
  ⟨⟨6816517615378, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6816517615378 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 722374 (mod 8388608): B = 6817178218258 (mod 79164837199872), clock 43, endpoint 8107018859 + 94143178827 z. -/
def route601 : Chain :=
  ⟨⟨6817178218258, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6817178218258 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 722390 (mod 8388608): B = 6817329213202 (mod 79164837199872), clock 43, endpoint 24321595268 + 282429536481 z. -/
def route602 : Chain :=
  ⟨⟨6817329213202, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6817329213202 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 722635 (mod 8388608): B = 6819641323282 (mod 79164837199872), clock 43, endpoint 24329843984 + 282429536481 z. -/
def route603 : Chain :=
  ⟨⟨6819641323282, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6819641323282 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 722722 (mod 8388608): B = 6820462358290 (mod 79164837199872), clock 43, endpoint 8110924373 + 94143178827 z. -/
def route604 : Chain :=
  ⟨⟨6820462358290, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6820462358290 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 723017 (mod 8388608): B = 6823246327570 (mod 79164837199872), clock 43, endpoint 24342705245 + 282429536481 z. -/
def route605 : Chain :=
  ⟨⟨6823246327570, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6823246327570 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 723175 (mod 8388608): B = 6824737402642 (mod 79164837199872), clock 43, endpoint 8116008275 + 94143178827 z. -/
def route606 : Chain :=
  ⟨⟨6824737402642, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6824737402642 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 723396 (mod 8388608): B = 6826823020306 (mod 79164837199872), clock 43, endpoint 73066396502 + 847288609443 z. -/
def route607 : Chain :=
  ⟨⟨6826823020306, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6826823020306 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 723663 (mod 8388608): B = 6829342748434 (mod 79164837199872), clock 43, endpoint 8121484973 + 94143178827 z. -/
def route608 : Chain :=
  ⟨⟨6829342748434, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6829342748434 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 724130 (mod 8388608): B = 6833749913362 (mod 79164837199872), clock 43, endpoint 24380177978 + 282429536481 z. -/
def route609 : Chain :=
  ⟨⟨6833749913362, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6833749913362 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 724258 (mod 8388608): B = 6834957872914 (mod 79164837199872), clock 43, endpoint 8128162505 + 94143178827 z. -/
def route610 : Chain :=
  ⟨⟨6834957872914, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6834957872914 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 724640 (mod 8388608): B = 6838562877202 (mod 79164837199872), clock 43, endpoint 8132449592 + 94143178827 z. -/
def route611 : Chain :=
  ⟨⟨6838562877202, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6838562877202 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 724737 (mod 8388608): B = 6839478284050 (mod 79164837199872), clock 43, endpoint 24400614590 + 282429536481 z. -/
def route612 : Chain :=
  ⟨⟨6839478284050, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6839478284050 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 724898 (mod 8388608): B = 6840997670674 (mod 79164837199872), clock 43, endpoint 24406035176 + 282429536481 z. -/
def route613 : Chain :=
  ⟨⟨6840997670674, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6840997670674 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 724939 (mod 8388608): B = 6841384595218 (mod 79164837199872), clock 43, endpoint 2711935064 + 31381059609 z. -/
def route614 : Chain :=
  ⟨⟨6841384595218, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6841384595218 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 724950 (mod 8388608): B = 6841488404242 (mod 79164837199872), clock 43, endpoint 8135928641 + 94143178827 z. -/
def route615 : Chain :=
  ⟨⟨6841488404242, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6841488404242 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 724952 (mod 8388608): B = 6841507278610 (mod 79164837199872), clock 43, endpoint 8135951087 + 94143178827 z. -/
def route616 : Chain :=
  ⟨⟨6841507278610, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6841507278610 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 725003 (mod 8388608): B = 6841988574994 (mod 79164837199872), clock 43, endpoint 24409570340 + 282429536481 z. -/
def route617 : Chain :=
  ⟨⟨6841988574994, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6841988574994 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 725183 (mod 8388608): B = 6843687268114 (mod 79164837199872), clock 43, endpoint 904282616 + 10460353203 z. -/
def route618 : Chain :=
  ⟨⟨6843687268114, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6843687268114 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 725426 (mod 8388608): B = 6845980503826 (mod 79164837199872), clock 43, endpoint 2713756889 + 31381059609 z. -/
def route619 : Chain :=
  ⟨⟨6845980503826, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6845980503826 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 725492 (mod 8388608): B = 6846603357970 (mod 79164837199872), clock 43, endpoint 219834306890 + 2541865828329 z. -/
def route620 : Chain :=
  ⟨⟨6846603357970, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6846603357970 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 725553 (mod 8388608): B = 6847179026194 (mod 79164837199872), clock 43, endpoint 8142695954 + 94143178827 z. -/
def route621 : Chain :=
  ⟨⟨6847179026194, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6847179026194 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 725627 (mod 8388608): B = 6847877377810 (mod 79164837199872), clock 43, endpoint 24430579310 + 282429536481 z. -/
def route622 : Chain :=
  ⟨⟨6847877377810, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6847877377810 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 726416 (mod 8388608): B = 6855323315986 (mod 79164837199872), clock 43, endpoint 8152381181 + 94143178827 z. -/
def route623 : Chain :=
  ⟨⟨6855323315986, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6855323315986 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 726429 (mod 8388608): B = 6855445999378 (mod 79164837199872), clock 43, endpoint 24457581227 + 282429536481 z. -/
def route624 : Chain :=
  ⟨⟨6855445999378, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6855445999378 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 726656 (mod 8388608): B = 6857588240146 (mod 79164837199872), clock 43, endpoint 220187015210 + 2541865828329 z. -/
def route625 : Chain :=
  ⟨⟨6857588240146, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6857588240146 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 726674 (mod 8388608): B = 6857758109458 (mod 79164837199872), clock 43, endpoint 24465829943 + 282429536481 z. -/
def route626 : Chain :=
  ⟨⟨6857758109458, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6857758109458 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 726846 (mod 8388608): B = 6859381305106 (mod 79164837199872), clock 43, endpoint 24471620876 + 282429536481 z. -/
def route627 : Chain :=
  ⟨⟨6859381305106, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6859381305106 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 726951 (mod 8388608): B = 6860372209426 (mod 79164837199872), clock 43, endpoint 220276404362 + 2541865828329 z. -/
def route628 : Chain :=
  ⟨⟨6860372209426, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6860372209426 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 726967 (mod 8388608): B = 6860523204370 (mod 79164837199872), clock 43, endpoint 73427084192 + 847288609443 z. -/
def route629 : Chain :=
  ⟨⟨6860523204370, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6860523204370 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 727247 (mod 8388608): B = 6863165615890 (mod 79164837199872), clock 43, endpoint 73455365504 + 847288609443 z. -/
def route630 : Chain :=
  ⟨⟨6863165615890, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6863165615890 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 727924 (mod 8388608): B = 6869554589458 (mod 79164837199872), clock 43, endpoint 24507915221 + 282429536481 z. -/
def route631 : Chain :=
  ⟨⟨6869554589458, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6869554589458 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 728292 (mod 8388608): B = 6873027473170 (mod 79164837199872), clock 43, endpoint 8173435043 + 94143178827 z. -/
def route632 : Chain :=
  ⟨⟨6873027473170, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6873027473170 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 728516 (mod 8388608): B = 6875141402386 (mod 79164837199872), clock 43, endpoint 24527846810 + 282429536481 z. -/
def route633 : Chain :=
  ⟨⟨6875141402386, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6875141402386 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 728566 (mod 8388608): B = 6875613261586 (mod 79164837199872), clock 43, endpoint 24529530221 + 282429536481 z. -/
def route634 : Chain :=
  ⟨⟨6875613261586, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6875613261586 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 728698 (mod 8388608): B = 6876858969874 (mod 79164837199872), clock 43, endpoint 2725997159 + 31381059609 z. -/
def route635 : Chain :=
  ⟨⟨6876858969874, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6876858969874 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 729058 (mod 8388608): B = 6880256356114 (mod 79164837199872), clock 43, endpoint 8182031663 + 94143178827 z. -/
def route636 : Chain :=
  ⟨⟨6880256356114, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6880256356114 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 729212 (mod 8388608): B = 6881709682450 (mod 79164837199872), clock 43, endpoint 24551279894 + 282429536481 z. -/
def route637 : Chain :=
  ⟨⟨6881709682450, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6881709682450 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 729465 (mod 8388608): B = 6884097290002 (mod 79164837199872), clock 43, endpoint 2728866440 + 31381059609 z. -/
def route638 : Chain :=
  ⟨⟨6884097290002, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6884097290002 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 729475 (mod 8388608): B = 6884191661842 (mod 79164837199872), clock 43, endpoint 8186711546 + 94143178827 z. -/
def route639 : Chain :=
  ⟨⟨6884191661842, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6884191661842 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 730067 (mod 8388608): B = 6889778474770 (mod 79164837199872), clock 43, endpoint 8193355409 + 94143178827 z. -/
def route640 : Chain :=
  ⟨⟨6889778474770, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6889778474770 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 730091 (mod 8388608): B = 6890004967186 (mod 79164837199872), clock 43, endpoint 910402751 + 10460353203 z. -/
def route641 : Chain :=
  ⟨⟨6890004967186, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6890004967186 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 730134 (mod 8388608): B = 6890410766098 (mod 79164837199872), clock 43, endpoint 663722693912 + 7625597484987 z. -/
def route642 : Chain :=
  ⟨⟨6890410766098, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6890410766098 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 730146 (mod 8388608): B = 6890524012306 (mod 79164837199872), clock 43, endpoint 73748178047 + 847288609443 z. -/
def route643 : Chain :=
  ⟨⟨6890524012306, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6890524012306 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 730544 (mod 8388608): B = 6894280011538 (mod 79164837199872), clock 43, endpoint 73788377906 + 847288609443 z. -/
def route644 : Chain :=
  ⟨⟨6894280011538, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6894280011538 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 730557 (mod 8388608): B = 6894402694930 (mod 79164837199872), clock 43, endpoint 8198854553 + 94143178827 z. -/
def route645 : Chain :=
  ⟨⟨6894402694930, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6894402694930 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 730610 (mod 8388608): B = 6894902865682 (mod 79164837199872), clock 43, endpoint 73795044215 + 847288609443 z. -/
def route646 : Chain :=
  ⟨⟨6894902865682, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6894902865682 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 730838 (mod 8388608): B = 6897054543634 (mod 79164837199872), clock 43, endpoint 73818073280 + 847288609443 z. -/
def route647 : Chain :=
  ⟨⟨6897054543634, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6897054543634 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 731047 (mod 8388608): B = 6899026915090 (mod 79164837199872), clock 43, endpoint 8204353697 + 94143178827 z. -/
def route648 : Chain :=
  ⟨⟨6899026915090, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6899026915090 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 731248 (mod 8388608): B = 6900923789074 (mod 79164837199872), clock 43, endpoint 664735366766 + 7625597484987 z. -/
def route649 : Chain :=
  ⟨⟨6900923789074, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6900923789074 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 731336 (mod 8388608): B = 6901754261266 (mod 79164837199872), clock 43, endpoint 24622791203 + 282429536481 z. -/
def route650 : Chain :=
  ⟨⟨6901754261266, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6901754261266 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 731695 (mod 8388608): B = 6905142210322 (mod 79164837199872), clock 43, endpoint 912402893 + 10460353203 z. -/
def route651 : Chain :=
  ⟨⟨6905142210322, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6905142210322 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 731974 (mod 8388608): B = 6907775184658 (mod 79164837199872), clock 43, endpoint 24644271530 + 282429536481 z. -/
def route652 : Chain :=
  ⟨⟨6907775184658, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6907775184658 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 732317 (mod 8388608): B = 6911012138770 (mod 79164837199872), clock 43, endpoint 24655819736 + 282429536481 z. -/
def route653 : Chain :=
  ⟨⟨6911012138770, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6911012138770 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 732425 (mod 8388608): B = 6912031354642 (mod 79164837199872), clock 43, endpoint 2739939545 + 31381059609 z. -/
def route654 : Chain :=
  ⟨⟨6912031354642, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6912031354642 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 732498 (mod 8388608): B = 6912720269074 (mod 79164837199872), clock 43, endpoint 2740212632 + 31381059609 z. -/
def route655 : Chain :=
  ⟨⟨6912720269074, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6912720269074 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 732608 (mod 8388608): B = 6913758359314 (mod 79164837199872), clock 43, endpoint 8221872395 + 94143178827 z. -/
def route656 : Chain :=
  ⟨⟨6913758359314, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6913758359314 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 732705 (mod 8388608): B = 6914673766162 (mod 79164837199872), clock 43, endpoint 24668883002 + 282429536481 z. -/
def route657 : Chain :=
  ⟨⟨6914673766162, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6914673766162 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 732817 (mod 8388608): B = 6915730730770 (mod 79164837199872), clock 43, endpoint 8224217948 + 94143178827 z. -/
def route658 : Chain :=
  ⟨⟨6915730730770, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6915730730770 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 732991 (mod 8388608): B = 6917372800786 (mod 79164837199872), clock 43, endpoint 8226170705 + 94143178827 z. -/
def route659 : Chain :=
  ⟨⟨6917372800786, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6917372800786 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 733042 (mod 8388608): B = 6917854097170 (mod 79164837199872), clock 43, endpoint 24680229194 + 282429536481 z. -/
def route660 : Chain :=
  ⟨⟨6917854097170, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6917854097170 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 733616 (mod 8388608): B = 6923271040786 (mod 79164837199872), clock 43, endpoint 74098664264 + 847288609443 z. -/
def route661 : Chain :=
  ⟨⟨6923271040786, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6923271040786 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 733819 (mod 8388608): B = 6925186789138 (mod 79164837199872), clock 43, endpoint 24706389404 + 282429536481 z. -/
def route662 : Chain :=
  ⟨⟨6925186789138, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6925186789138 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 733959 (mod 8388608): B = 6926507994898 (mod 79164837199872), clock 43, endpoint 2745678107 + 31381059609 z. -/
def route663 : Chain :=
  ⟨⟨6926507994898, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6926507994898 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 734167 (mod 8388608): B = 6928470929170 (mod 79164837199872), clock 43, endpoint 24718105946 + 282429536481 z. -/
def route664 : Chain :=
  ⟨⟨6928470929170, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6928470929170 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 734281 (mod 8388608): B = 6929546768146 (mod 79164837199872), clock 43, endpoint 8240648042 + 94143178827 z. -/
def route665 : Chain :=
  ⟨⟨6929546768146, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6929546768146 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 734609 (mod 8388608): B = 6932642164498 (mod 79164837199872), clock 43, endpoint 24732987302 + 282429536481 z. -/
def route666 : Chain :=
  ⟨⟨6932642164498, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6932642164498 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 734678 (mod 8388608): B = 6933293330194 (mod 79164837199872), clock 43, endpoint 24735310409 + 282429536481 z. -/
def route667 : Chain :=
  ⟨⟨6933293330194, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6933293330194 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 734761 (mod 8388608): B = 6934076616466 (mod 79164837199872), clock 43, endpoint 2748678320 + 31381059609 z. -/
def route668 : Chain :=
  ⟨⟨6934076616466, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6934076616466 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 734769 (mod 8388608): B = 6934152113938 (mod 79164837199872), clock 43, endpoint 916236083 + 10460353203 z. -/
def route669 : Chain :=
  ⟨⟨6934152113938, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6934152113938 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 735166 (mod 8388608): B = 6937898675986 (mod 79164837199872), clock 43, endpoint 24751740503 + 282429536481 z. -/
def route670 : Chain :=
  ⟨⟨6937898675986, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6937898675986 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 735305 (mod 8388608): B = 6939210444562 (mod 79164837199872), clock 43, endpoint 24756420386 + 282429536481 z. -/
def route671 : Chain :=
  ⟨⟨6939210444562, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6939210444562 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 735430 (mod 8388608): B = 6940390092562 (mod 79164837199872), clock 43, endpoint 8253542972 + 94143178827 z. -/
def route672 : Chain :=
  ⟨⟨6940390092562, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6940390092562 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 736360 (mod 8388608): B = 6949166673682 (mod 79164837199872), clock 43, endpoint 24791940362 + 282429536481 z. -/
def route673 : Chain :=
  ⟨⟨6949166673682, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6949166673682 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 736384 (mod 8388608): B = 6949393166098 (mod 79164837199872), clock 43, endpoint 24792748400 + 282429536481 z. -/
def route674 : Chain :=
  ⟨⟨6949393166098, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6949393166098 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 736470 (mod 8388608): B = 6950204763922 (mod 79164837199872), clock 43, endpoint 74386931600 + 847288609443 z. -/
def route675 : Chain :=
  ⟨⟨6950204763922, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6950204763922 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 736566 (mod 8388608): B = 6951110733586 (mod 79164837199872), clock 43, endpoint 2755430669 + 31381059609 z. -/
def route676 : Chain :=
  ⟨⟨6951110733586, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6951110733586 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 736682 (mod 8388608): B = 6952205446930 (mod 79164837199872), clock 43, endpoint 8267593844 + 94143178827 z. -/
def route677 : Chain :=
  ⟨⟨6952205446930, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6952205446930 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 736846 (mod 8388608): B = 6953753145106 (mod 79164837199872), clock 43, endpoint 2756478125 + 31381059609 z. -/
def route678 : Chain :=
  ⟨⟨6953753145106, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6953753145106 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 737521 (mod 8388608): B = 6960123244306 (mod 79164837199872), clock 43, endpoint 8277009725 + 94143178827 z. -/
def route679 : Chain :=
  ⟨⟨6960123244306, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6960123244306 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 738215 (mod 8388608): B = 6966672650002 (mod 79164837199872), clock 43, endpoint 8284798307 + 94143178827 z. -/
def route680 : Chain :=
  ⟨⟨6966672650002, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6966672650002 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 738334 (mod 8388608): B = 6967795674898 (mod 79164837199872), clock 43, endpoint 74575204310 + 847288609443 z. -/
def route681 : Chain :=
  ⟨⟨6967795674898, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6967795674898 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 738734 (mod 8388608): B = 6971570548498 (mod 79164837199872), clock 43, endpoint 74615606183 + 847288609443 z. -/
def route682 : Chain :=
  ⟨⟨6971570548498, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6971570548498 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 739134 (mod 8388608): B = 6975345422098 (mod 79164837199872), clock 43, endpoint 24885336017 + 282429536481 z. -/
def route683 : Chain :=
  ⟨⟨6975345422098, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6975345422098 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 739176 (mod 8388608): B = 6975741783826 (mod 79164837199872), clock 43, endpoint 2765194454 + 31381059609 z. -/
def route684 : Chain :=
  ⟨⟨6975741783826, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6975741783826 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 739344 (mod 8388608): B = 6977327230738 (mod 79164837199872), clock 43, endpoint 224031657089 + 2541865828329 z. -/
def route685 : Chain :=
  ⟨⟨6977327230738, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6977327230738 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 739561 (mod 8388608): B = 6979375099666 (mod 79164837199872), clock 43, endpoint 2766634706 + 31381059609 z. -/
def route686 : Chain :=
  ⟨⟨6979375099666, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6979375099666 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 740248 (mod 8388608): B = 6985858445074 (mod 79164837199872), clock 43, endpoint 24922842419 + 282429536481 z. -/
def route687 : Chain :=
  ⟨⟨6985858445074, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6985858445074 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 740338 (mod 8388608): B = 6986707791634 (mod 79164837199872), clock 43, endpoint 8308624187 + 94143178827 z. -/
def route688 : Chain :=
  ⟨⟨6986707791634, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6986707791634 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 741103 (mod 8388608): B = 6993927237394 (mod 79164837199872), clock 43, endpoint 8317209584 + 94143178827 z. -/
def route689 : Chain :=
  ⟨⟨6993927237394, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6993927237394 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 741455 (mod 8388608): B = 6997249126162 (mod 79164837199872), clock 43, endpoint 8321159990 + 94143178827 z. -/
def route690 : Chain :=
  ⟨⟨6997249126162, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6997249126162 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 741507 (mod 8388608): B = 6997739859730 (mod 79164837199872), clock 43, endpoint 74895692138 + 847288609443 z. -/
def route691 : Chain :=
  ⟨⟨6997739859730, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6997739859730 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 742095 (mod 8388608): B = 7003288923922 (mod 79164837199872), clock 43, endpoint 24985027631 + 282429536481 z. -/
def route692 : Chain :=
  ⟨⟨7003288923922, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7003288923922 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 742179 (mod 8388608): B = 7004081647378 (mod 79164837199872), clock 43, endpoint 74963567279 + 847288609443 z. -/
def route693 : Chain :=
  ⟨⟨7004081647378, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7004081647378 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 742260 (mod 8388608): B = 7004846059282 (mod 79164837199872), clock 43, endpoint 74971748657 + 847288609443 z. -/
def route694 : Chain :=
  ⟨⟨7004846059282, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7004846059282 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 742303 (mod 8388608): B = 7005251858194 (mod 79164837199872), clock 43, endpoint 24992030621 + 282429536481 z. -/
def route695 : Chain :=
  ⟨⟨7005251858194, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7005251858194 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 742423 (mod 8388608): B = 7006384320274 (mod 79164837199872), clock 43, endpoint 74988212420 + 847288609443 z. -/
def route696 : Chain :=
  ⟨⟨7006384320274, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006384320274 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 742452 (mod 8388608): B = 7006657998610 (mod 79164837199872), clock 43, endpoint 24997047185 + 282429536481 z. -/
def route697 : Chain :=
  ⟨⟨7006657998610, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7006657998610 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 742580 (mod 8388608): B = 7007865958162 (mod 79164837199872), clock 43, endpoint 25001356718 + 282429536481 z. -/
def route698 : Chain :=
  ⟨⟨7007865958162, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7007865958162 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 743316 (mod 8388608): B = 7014811725586 (mod 79164837199872), clock 43, endpoint 75078409592 + 847288609443 z. -/
def route699 : Chain :=
  ⟨⟨7014811725586, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7014811725586 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 743555 (mod 8388608): B = 7017067212562 (mod 79164837199872), clock 43, endpoint 25034183237 + 282429536481 z. -/
def route700 : Chain :=
  ⟨⟨7017067212562, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7017067212562 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 743699 (mod 8388608): B = 7018426167058 (mod 79164837199872), clock 43, endpoint 75117094382 + 847288609443 z. -/
def route701 : Chain :=
  ⟨⟨7018426167058, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7018426167058 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 743922 (mod 8388608): B = 7020530659090 (mod 79164837199872), clock 43, endpoint 8348846492 + 94143178827 z. -/
def route702 : Chain :=
  ⟨⟨7020530659090, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7020530659090 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 744251 (mod 8388608): B = 7023635492626 (mod 79164837199872), clock 43, endpoint 25057616321 + 282429536481 z. -/
def route703 : Chain :=
  ⟨⟨7023635492626, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7023635492626 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 744375 (mod 8388608): B = 7024805703442 (mod 79164837199872), clock 43, endpoint 8353930394 + 94143178827 z. -/
def route704 : Chain :=
  ⟨⟨7024805703442, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7024805703442 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 744577 (mod 8388608): B = 7026712014610 (mod 79164837199872), clock 43, endpoint 2785399130 + 31381059609 z. -/
def route705 : Chain :=
  ⟨⟨7026712014610, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7026712014610 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 744636 (mod 8388608): B = 7027268808466 (mod 79164837199872), clock 43, endpoint 75211735760 + 847288609443 z. -/
def route706 : Chain :=
  ⟨⟨7027268808466, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7027268808466 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 745455 (mod 8388608): B = 7034997862162 (mod 79164837199872), clock 43, endpoint 2788683653 + 31381059609 z. -/
def route707 : Chain :=
  ⟨⟨7034997862162, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7034997862162 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 745666 (mod 8388608): B = 7036989107986 (mod 79164837199872), clock 43, endpoint 8368418954 + 94143178827 z. -/
def route708 : Chain :=
  ⟨⟨7036989107986, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7036989107986 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 745816 (mod 8388608): B = 7038404685586 (mod 79164837199872), clock 43, endpoint 75330921275 + 847288609443 z. -/
def route709 : Chain :=
  ⟨⟨7038404685586, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7038404685586 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 746003 (mod 8388608): B = 7040169438994 (mod 79164837199872), clock 43, endpoint 25116603050 + 282429536481 z. -/
def route710 : Chain :=
  ⟨⟨7040169438994, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7040169438994 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 746432 (mod 8388608): B = 7044217990930 (mod 79164837199872), clock 43, endpoint 25131046718 + 282429536481 z. -/
def route711 : Chain :=
  ⟨⟨7044217990930, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7044217990930 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 746465 (mod 8388608): B = 7044529418002 (mod 79164837199872), clock 43, endpoint 8377385924 + 94143178827 z. -/
def route712 : Chain :=
  ⟨⟨7044529418002, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7044529418002 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 746914 (mod 8388608): B = 7048766713618 (mod 79164837199872), clock 43, endpoint 75441824408 + 847288609443 z. -/
def route713 : Chain :=
  ⟨⟨7048766713618, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7048766713618 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 747647 (mod 8388608): B = 7055684169490 (mod 79164837199872), clock 43, endpoint 8390651204 + 94143178827 z. -/
def route714 : Chain :=
  ⟨⟨7055684169490, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7055684169490 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 747940 (mod 8388608): B = 7058449264402 (mod 79164837199872), clock 43, endpoint 226636365602 + 2541865828329 z. -/
def route715 : Chain :=
  ⟨⟨7058449264402, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7058449264402 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 748018 (mod 8388608): B = 7059185364754 (mod 79164837199872), clock 43, endpoint 2798271614 + 31381059609 z. -/
def route716 : Chain :=
  ⟨⟨7059185364754, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7059185364754 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 748080 (mod 8388608): B = 7059770470162 (mod 79164837199872), clock 43, endpoint 25186531952 + 282429536481 z. -/
def route717 : Chain :=
  ⟨⟨7059770470162, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7059770470162 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 748139 (mod 8388608): B = 7060327264018 (mod 79164837199872), clock 43, endpoint 8396172794 + 94143178827 z. -/
def route718 : Chain :=
  ⟨⟨7060327264018, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060327264018 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 748169 (mod 8388608): B = 7060610379538 (mod 79164837199872), clock 43, endpoint 8396509475 + 94143178827 z. -/
def route719 : Chain :=
  ⟨⟨7060610379538, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060610379538 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 748486 (mod 8388608): B = 7063601966866 (mod 79164837199872), clock 43, endpoint 25200201251 + 282429536481 z. -/
def route720 : Chain :=
  ⟨⟨7063601966866, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7063601966866 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 748566 (mod 8388608): B = 7064356941586 (mod 79164837199872), clock 43, endpoint 75608684126 + 847288609443 z. -/
def route721 : Chain :=
  ⟨⟨7064356941586, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7064356941586 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 748865 (mod 8388608): B = 7067178659602 (mod 79164837199872), clock 43, endpoint 8404320503 + 94143178827 z. -/
def route722 : Chain :=
  ⟨⟨7067178659602, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7067178659602 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 748893 (mod 8388608): B = 7067442900754 (mod 79164837199872), clock 43, endpoint 2801544914 + 31381059609 z. -/
def route723 : Chain :=
  ⟨⟨7067442900754, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7067442900754 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 748959 (mod 8388608): B = 7068065754898 (mod 79164837199872), clock 43, endpoint 933930605 + 10460353203 z. -/
def route724 : Chain :=
  ⟨⟨7068065754898, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7068065754898 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 749056 (mod 8388608): B = 7068981161746 (mod 79164837199872), clock 43, endpoint 25219392140 + 282429536481 z. -/
def route725 : Chain :=
  ⟨⟨7068981161746, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7068981161746 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 749151 (mod 8388608): B = 7069877694226 (mod 79164837199872), clock 43, endpoint 8407530209 + 94143178827 z. -/
def route726 : Chain :=
  ⟨⟨7069877694226, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7069877694226 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 749298 (mod 8388608): B = 7071264960274 (mod 79164837199872), clock 43, endpoint 227047858643 + 2541865828329 z. -/
def route727 : Chain :=
  ⟨⟨7071264960274, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7071264960274 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 749460 (mod 8388608): B = 7072793784082 (mod 79164837199872), clock 43, endpoint 227096946911 + 2541865828329 z. -/
def route728 : Chain :=
  ⟨⟨7072793784082, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7072793784082 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 749517 (mod 8388608): B = 7073331703570 (mod 79164837199872), clock 43, endpoint 2803879244 + 31381059609 z. -/
def route729 : Chain :=
  ⟨⟨7073331703570, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7073331703570 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 749581 (mod 8388608): B = 7073935683346 (mod 79164837199872), clock 43, endpoint 25237067960 + 282429536481 z. -/
def route730 : Chain :=
  ⟨⟨7073935683346, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7073935683346 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 749769 (mod 8388608): B = 7075709873938 (mod 79164837199872), clock 43, endpoint 75730192751 + 847288609443 z. -/
def route731 : Chain :=
  ⟨⟨7075709873938, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7075709873938 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 749807 (mod 8388608): B = 7076068486930 (mod 79164837199872), clock 43, endpoint 8414892326 + 94143178827 z. -/
def route732 : Chain :=
  ⟨⟨7076068486930, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7076068486930 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 749902 (mod 8388608): B = 7076965019410 (mod 79164837199872), clock 43, endpoint 25247875457 + 282429536481 z. -/
def route733 : Chain :=
  ⟨⟨7076965019410, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7076965019410 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 749979 (mod 8388608): B = 7077691682578 (mod 79164837199872), clock 43, endpoint 8416822637 + 94143178827 z. -/
def route734 : Chain :=
  ⟨⟨7077691682578, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7077691682578 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 750345 (mod 8388608): B = 7081145691922 (mod 79164837199872), clock 43, endpoint 25262790482 + 282429536481 z. -/
def route735 : Chain :=
  ⟨⟨7081145691922, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7081145691922 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 750525 (mod 8388608): B = 7082844385042 (mod 79164837199872), clock 43, endpoint 935883362 + 10460353203 z. -/
def route736 : Chain :=
  ⟨⟨7082844385042, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7082844385042 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 750743 (mod 8388608): B = 7084901691154 (mod 79164837199872), clock 43, endpoint 75828571301 + 847288609443 z. -/
def route737 : Chain :=
  ⟨⟨7084901691154, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7084901691154 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 750991 (mod 8388608): B = 7087242112786 (mod 79164837199872), clock 43, endpoint 8428180052 + 94143178827 z. -/
def route738 : Chain :=
  ⟨⟨7087242112786, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7087242112786 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 751056 (mod 8388608): B = 7087855529746 (mod 79164837199872), clock 43, endpoint 75860185763 + 847288609443 z. -/
def route739 : Chain :=
  ⟨⟨7087855529746, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7087855529746 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 751261 (mod 8388608): B = 7089790152466 (mod 79164837199872), clock 43, endpoint 2810403398 + 31381059609 z. -/
def route740 : Chain :=
  ⟨⟨7089790152466, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7089790152466 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 751293 (mod 8388608): B = 7090092142354 (mod 79164837199872), clock 43, endpoint 2810523107 + 31381059609 z. -/
def route741 : Chain :=
  ⟨⟨7090092142354, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7090092142354 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 751327 (mod 8388608): B = 7090413006610 (mod 79164837199872), clock 43, endpoint 936883433 + 10460353203 z. -/
def route742 : Chain :=
  ⟨⟨7090413006610, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7090413006610 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 751804 (mod 8388608): B = 7094914543378 (mod 79164837199872), clock 43, endpoint 227807211773 + 2541865828329 z. -/
def route743 : Chain :=
  ⟨⟨7094914543378, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7094914543378 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 752111 (mod 8388608): B = 7097811758866 (mod 79164837199872), clock 43, endpoint 8440749524 + 94143178827 z. -/
def route744 : Chain :=
  ⟨⟨7097811758866, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7097811758866 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 752175 (mod 8388608): B = 7098415738642 (mod 79164837199872), clock 43, endpoint 8441467778 + 94143178827 z. -/
def route745 : Chain :=
  ⟨⟨7098415738642, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7098415738642 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 752445 (mod 8388608): B = 7100963778322 (mod 79164837199872), clock 43, endpoint 2814832640 + 31381059609 z. -/
def route746 : Chain :=
  ⟨⟨7100963778322, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7100963778322 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 752590 (mod 8388608): B = 7102332170002 (mod 79164837199872), clock 43, endpoint 8446125215 + 94143178827 z. -/
def route747 : Chain :=
  ⟨⟨7102332170002, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7102332170002 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 752754 (mod 8388608): B = 7103879868178 (mod 79164837199872), clock 43, endpoint 2815988582 + 31381059609 z. -/
def route748 : Chain :=
  ⟨⟨7103879868178, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7103879868178 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 753031 (mod 8388608): B = 7106493968146 (mod 79164837199872), clock 43, endpoint 2817024815 + 31381059609 z. -/
def route749 : Chain :=
  ⟨⟨7106493968146, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7106493968146 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 753066 (mod 8388608): B = 7106824269586 (mod 79164837199872), clock 43, endpoint 2817155747 + 31381059609 z. -/
def route750 : Chain :=
  ⟨⟨7106824269586, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7106824269586 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 753219 (mod 8388608): B = 7108268158738 (mod 79164837199872), clock 43, endpoint 76078658870 + 847288609443 z. -/
def route751 : Chain :=
  ⟨⟨7108268158738, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7108268158738 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 753938 (mod 8388608): B = 7115053494034 (mod 79164837199872), clock 43, endpoint 2820417824 + 31381059609 z. -/
def route752 : Chain :=
  ⟨⟨7115053494034, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7115053494034 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 754287 (mod 8388608): B = 7118347071250 (mod 79164837199872), clock 43, endpoint 940574468 + 10460353203 z. -/
def route753 : Chain :=
  ⟨⟨7118347071250, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7118347071250 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 754366 (mod 8388608): B = 7119092608786 (mod 79164837199872), clock 43, endpoint 8466056804 + 94143178827 z. -/
def route754 : Chain :=
  ⟨⟨7119092608786, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7119092608786 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 754632 (mod 8388608): B = 7121602899730 (mod 79164837199872), clock 43, endpoint 2823014018 + 31381059609 z. -/
def route755 : Chain :=
  ⟨⟨7121602899730, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7121602899730 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 754798 (mod 8388608): B = 7123169472274 (mod 79164837199872), clock 43, endpoint 228714435749 + 2541865828329 z. -/
def route756 : Chain :=
  ⟨⟨7123169472274, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7123169472274 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 754841 (mod 8388608): B = 7123575271186 (mod 79164837199872), clock 43, endpoint 941265290 + 10460353203 z. -/
def route757 : Chain :=
  ⟨⟨7123575271186, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7123575271186 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 754879 (mod 8388608): B = 7123933884178 (mod 79164837199872), clock 43, endpoint 941312675 + 10460353203 z. -/
def route758 : Chain :=
  ⟨⟨7123933884178, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7123933884178 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 755326 (mod 8388608): B = 7128152305426 (mod 79164837199872), clock 43, endpoint 76291475717 + 847288609443 z. -/
def route759 : Chain :=
  ⟨⟨7128152305426, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7128152305426 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 755732 (mod 8388608): B = 7131983802130 (mod 79164837199872), clock 43, endpoint 76332483614 + 847288609443 z. -/
def route760 : Chain :=
  ⟨⟨7131983802130, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7131983802130 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 755899 (mod 8388608): B = 7133559811858 (mod 79164837199872), clock 43, endpoint 8483261267 + 94143178827 z. -/
def route761 : Chain :=
  ⟨⟨7133559811858, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7133559811858 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 755967 (mod 8388608): B = 7134201540370 (mod 79164837199872), clock 43, endpoint 8484024413 + 94143178827 z. -/
def route762 : Chain :=
  ⟨⟨7134201540370, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7134201540370 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 756063 (mod 8388608): B = 7135107510034 (mod 79164837199872), clock 43, endpoint 942789089 + 10460353203 z. -/
def route763 : Chain :=
  ⟨⟨7135107510034, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7135107510034 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 756096 (mod 8388608): B = 7135418937106 (mod 79164837199872), clock 43, endpoint 2828490716 + 31381059609 z. -/
def route764 : Chain :=
  ⟨⟨7135418937106, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7135418937106 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 756176 (mod 8388608): B = 7136173911826 (mod 79164837199872), clock 43, endpoint 8486369966 + 94143178827 z. -/
def route765 : Chain :=
  ⟨⟨7136173911826, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7136173911826 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 756297 (mod 8388608): B = 7137315811090 (mod 79164837199872), clock 43, endpoint 25463183753 + 282429536481 z. -/
def route766 : Chain :=
  ⟨⟨7137315811090, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7137315811090 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 756489 (mod 8388608): B = 7139127750418 (mod 79164837199872), clock 43, endpoint 8489882684 + 94143178827 z. -/
def route767 : Chain :=
  ⟨⟨7139127750418, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7139127750418 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 756559 (mod 8388608): B = 7139788353298 (mod 79164837199872), clock 43, endpoint 8490668276 + 94143178827 z. -/
def route768 : Chain :=
  ⟨⟨7139788353298, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7139788353298 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 756864 (mod 8388608): B = 7142666694418 (mod 79164837199872), clock 43, endpoint 25482273635 + 282429536481 z. -/
def route769 : Chain :=
  ⟨⟨7142666694418, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7142666694418 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 756978 (mod 8388608): B = 7143742533394 (mod 79164837199872), clock 43, endpoint 8495370605 + 94143178827 z. -/
def route770 : Chain :=
  ⟨⟨7143742533394, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7143742533394 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 757283 (mod 8388608): B = 7146620874514 (mod 79164837199872), clock 43, endpoint 76489141862 + 847288609443 z. -/
def route771 : Chain :=
  ⟨⟨7146620874514, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7146620874514 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 757444 (mod 8388608): B = 7148140261138 (mod 79164837199872), clock 43, endpoint 25501801205 + 282429536481 z. -/
def route772 : Chain :=
  ⟨⟨7148140261138, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7148140261138 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 757570 (mod 8388608): B = 7149329346322 (mod 79164837199872), clock 43, endpoint 8502014468 + 94143178827 z. -/
def route773 : Chain :=
  ⟨⟨7149329346322, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7149329346322 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 757634 (mod 8388608): B = 7149933326098 (mod 79164837199872), clock 43, endpoint 25508198168 + 282429536481 z. -/
def route774 : Chain :=
  ⟨⟨7149933326098, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7149933326098 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 757742 (mod 8388608): B = 7150952541970 (mod 79164837199872), clock 43, endpoint 8503944779 + 94143178827 z. -/
def route775 : Chain :=
  ⟨⟨7150952541970, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7150952541970 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 757874 (mod 8388608): B = 7152198250258 (mod 79164837199872), clock 43, endpoint 25516278542 + 282429536481 z. -/
def route776 : Chain :=
  ⟨⟨7152198250258, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7152198250258 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 758160 (mod 8388608): B = 7154897284882 (mod 79164837199872), clock 43, endpoint 8508635885 + 94143178827 z. -/
def route777 : Chain :=
  ⟨⟨7154897284882, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7154897284882 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 758455 (mod 8388608): B = 7157681254162 (mod 79164837199872), clock 43, endpoint 25535839781 + 282429536481 z. -/
def route778 : Chain :=
  ⟨⟨7157681254162, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7157681254162 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 758754 (mod 8388608): B = 7160502972178 (mod 79164837199872), clock 43, endpoint 8515302194 + 94143178827 z. -/
def route779 : Chain :=
  ⟨⟨7160502972178, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7160502972178 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 758819 (mod 8388608): B = 7161116389138 (mod 79164837199872), clock 43, endpoint 76644285041 + 847288609443 z. -/
def route780 : Chain :=
  ⟨⟨7161116389138, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7161116389138 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 758977 (mod 8388608): B = 7162607464210 (mod 79164837199872), clock 43, endpoint 25553414594 + 282429536481 z. -/
def route781 : Chain :=
  ⟨⟨7162607464210, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7162607464210 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 759135 (mod 8388608): B = 7164098539282 (mod 79164837199872), clock 43, endpoint 8519578058 + 94143178827 z. -/
def route782 : Chain :=
  ⟨⟨7164098539282, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7164098539282 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 759187 (mod 8388608): B = 7164589272850 (mod 79164837199872), clock 43, endpoint 25560484922 + 282429536481 z. -/
def route783 : Chain :=
  ⟨⟨7164589272850, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7164589272850 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 759204 (mod 8388608): B = 7164749704978 (mod 79164837199872), clock 43, endpoint 8520352427 + 94143178827 z. -/
def route784 : Chain :=
  ⟨⟨7164749704978, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7164749704978 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 759626 (mod 8388608): B = 7168732196626 (mod 79164837199872), clock 43, endpoint 8525088425 + 94143178827 z. -/
def route785 : Chain :=
  ⟨⟨7168732196626, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7168732196626 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 759638 (mod 8388608): B = 7168845442834 (mod 79164837199872), clock 43, endpoint 25575669290 + 282429536481 z. -/
def route786 : Chain :=
  ⟨⟨7168845442834, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7168845442834 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 760111 (mod 8388608): B = 7173309230866 (mod 79164837199872), clock 43, endpoint 947836829 + 10460353203 z. -/
def route787 : Chain :=
  ⟨⟨7173309230866, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7173309230866 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 760126 (mod 8388608): B = 7173450788626 (mod 79164837199872), clock 43, endpoint 25592099384 + 282429536481 z. -/
def route788 : Chain :=
  ⟨⟨7173450788626, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7173450788626 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 760239 (mod 8388608): B = 7174517190418 (mod 79164837199872), clock 43, endpoint 947996441 + 10460353203 z. -/
def route789 : Chain :=
  ⟨⟨7174517190418, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7174517190418 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 760699 (mod 8388608): B = 7178858295058 (mod 79164837199872), clock 43, endpoint 76834173827 + 847288609443 z. -/
def route790 : Chain :=
  ⟨⟨7178858295058, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7178858295058 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 760772 (mod 8388608): B = 7179547209490 (mod 79164837199872), clock 43, endpoint 8537949686 + 94143178827 z. -/
def route791 : Chain :=
  ⟨⟨7179547209490, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7179547209490 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 760794 (mod 8388608): B = 7179754827538 (mod 79164837199872), clock 43, endpoint 2846065529 + 31381059609 z. -/
def route792 : Chain :=
  ⟨⟨7179754827538, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7179754827538 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 760910 (mod 8388608): B = 7180849540882 (mod 79164837199872), clock 43, endpoint 8539498424 + 94143178827 z. -/
def route793 : Chain :=
  ⟨⟨7180849540882, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7180849540882 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 761159 (mod 8388608): B = 7183199399698 (mod 79164837199872), clock 43, endpoint 76880635976 + 847288609443 z. -/
def route794 : Chain :=
  ⟨⟨7183199399698, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7183199399698 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 761956 (mod 8388608): B = 7190720835346 (mod 79164837199872), clock 43, endpoint 8551237412 + 94143178827 z. -/
def route795 : Chain :=
  ⟨⟨7190720835346, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7190720835346 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 761991 (mod 8388608): B = 7191051136786 (mod 79164837199872), clock 43, endpoint 8551630208 + 94143178827 z. -/
def route796 : Chain :=
  ⟨⟨7191051136786, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7191051136786 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 762465 (mod 8388608): B = 7195524362002 (mod 79164837199872), clock 43, endpoint 2852316596 + 31381059609 z. -/
def route797 : Chain :=
  ⟨⟨7195524362002, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7195524362002 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 762570 (mod 8388608): B = 7196515266322 (mod 79164837199872), clock 43, endpoint 2852709392 + 31381059609 z. -/
def route798 : Chain :=
  ⟨⟨7196515266322, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7196515266322 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 762880 (mod 8388608): B = 7199440793362 (mod 79164837199872), clock 43, endpoint 77054465018 + 847288609443 z. -/
def route799 : Chain :=
  ⟨⟨7199440793362, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7199440793362 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 762956 (mod 8388608): B = 7200158019346 (mod 79164837199872), clock 43, endpoint 25687380458 + 282429536481 z. -/
def route800 : Chain :=
  ⟨⟨7200158019346, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7200158019346 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 763518 (mod 8388608): B = 7205461716754 (mod 79164837199872), clock 43, endpoint 694070153993 + 7625597484987 z. -/
def route801 : Chain :=
  ⟨⟨7205461716754, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7205461716754 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 763730 (mod 8388608): B = 7207462399762 (mod 79164837199872), clock 43, endpoint 8571146555 + 94143178827 z. -/
def route802 : Chain :=
  ⟨⟨7207462399762, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7207462399762 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 764825 (mod 8388608): B = 7217796116242 (mod 79164837199872), clock 43, endpoint 25750306370 + 282429536481 z. -/
def route803 : Chain :=
  ⟨⟨7217796116242, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7217796116242 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 764905 (mod 8388608): B = 7218551090962 (mod 79164837199872), clock 43, endpoint 953814809 + 10460353203 z. -/
def route804 : Chain :=
  ⟨⟨7218551090962, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7218551090962 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 765250 (mod 8388608): B = 7221806919442 (mod 79164837199872), clock 43, endpoint 2862735041 + 31381059609 z. -/
def route805 : Chain :=
  ⟨⟨7221806919442, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7221806919442 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 765331 (mod 8388608): B = 7222571331346 (mod 79164837199872), clock 43, endpoint 8589114164 + 94143178827 z. -/
def route806 : Chain :=
  ⟨⟨7222571331346, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7222571331346 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 765660 (mod 8388608): B = 7225676164882 (mod 79164837199872), clock 43, endpoint 25778419337 + 282429536481 z. -/
def route807 : Chain :=
  ⟨⟨7225676164882, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7225676164882 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 765938 (mod 8388608): B = 7228299702034 (mod 79164837199872), clock 43, endpoint 232090011929 + 2541865828329 z. -/
def route808 : Chain :=
  ⟨⟨7228299702034, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7228299702034 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 766396 (mod 8388608): B = 7232621932306 (mod 79164837199872), clock 43, endpoint 77409597449 + 847288609443 z. -/
def route809 : Chain :=
  ⟨⟨7232621932306, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7232621932306 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 766415 (mod 8388608): B = 7232801238802 (mod 79164837199872), clock 43, endpoint 8601279617 + 94143178827 z. -/
def route810 : Chain :=
  ⟨⟨7232801238802, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7232801238802 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 766931 (mod 8388608): B = 7237670825746 (mod 79164837199872), clock 43, endpoint 77463634952 + 847288609443 z. -/
def route811 : Chain :=
  ⟨⟨7237670825746, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7237670825746 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 766967 (mod 8388608): B = 7238010564370 (mod 79164837199872), clock 43, endpoint 8607474569 + 94143178827 z. -/
def route812 : Chain :=
  ⟨⟨7238010564370, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7238010564370 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 767402 (mod 8388608): B = 7242115739410 (mod 79164837199872), clock 43, endpoint 25837069385 + 282429536481 z. -/
def route813 : Chain :=
  ⟨⟨7242115739410, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7242115739410 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 767561 (mod 8388608): B = 7243616251666 (mod 79164837199872), clock 43, endpoint 8614140878 + 94143178827 z. -/
def route814 : Chain :=
  ⟨⟨7243616251666, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7243616251666 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 767578 (mod 8388608): B = 7243776683794 (mod 79164837199872), clock 43, endpoint 25842994991 + 282429536481 z. -/
def route815 : Chain :=
  ⟨⟨7243776683794, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7243776683794 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 768481 (mod 8388608): B = 7252298460946 (mod 79164837199872), clock 43, endpoint 25873397399 + 282429536481 z. -/
def route816 : Chain :=
  ⟨⟨7252298460946, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7252298460946 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 768700 (mod 8388608): B = 7254365204242 (mod 79164837199872), clock 43, endpoint 25880770739 + 282429536481 z. -/
def route817 : Chain :=
  ⟨⟨7254365204242, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7254365204242 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 768798 (mod 8388608): B = 7255290048274 (mod 79164837199872), clock 43, endpoint 77652210674 + 847288609443 z. -/
def route818 : Chain :=
  ⟨⟨7255290048274, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7255290048274 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 769543 (mod 8388608): B = 7262320750354 (mod 79164837199872), clock 43, endpoint 8636384351 + 94143178827 z. -/
def route819 : Chain :=
  ⟨⟨7262320750354, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7262320750354 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 770081 (mod 8388608): B = 7267397955346 (mod 79164837199872), clock 43, endpoint 25927266557 + 282429536481 z. -/
def route820 : Chain :=
  ⟨⟨7267397955346, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7267397955346 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 770082 (mod 8388608): B = 7267407392530 (mod 79164837199872), clock 43, endpoint 25927300226 + 282429536481 z. -/
def route821 : Chain :=
  ⟨⟨7267407392530, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7267407392530 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 770511 (mod 8388608): B = 7271455944466 (mod 79164837199872), clock 43, endpoint 2882415989 + 31381059609 z. -/
def route822 : Chain :=
  ⟨⟨7271455944466, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7271455944466 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 770750 (mod 8388608): B = 7273711431442 (mod 79164837199872), clock 43, endpoint 2883310067 + 31381059609 z. -/
def route823 : Chain :=
  ⟨⟨7273711431442, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7273711431442 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 770925 (mod 8388608): B = 7275362938642 (mod 79164837199872), clock 43, endpoint 2883964727 + 31381059609 z. -/
def route824 : Chain :=
  ⟨⟨7275362938642, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7275362938642 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 771791 (mod 8388608): B = 7283535539986 (mod 79164837199872), clock 43, endpoint 25984839224 + 282429536481 z. -/
def route825 : Chain :=
  ⟨⟨7283535539986, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7283535539986 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 771807 (mod 8388608): B = 7283686534930 (mod 79164837199872), clock 43, endpoint 8661792638 + 94143178827 z. -/
def route826 : Chain :=
  ⟨⟨7283686534930, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7283686534930 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 771822 (mod 8388608): B = 7283828092690 (mod 79164837199872), clock 43, endpoint 25985882936 + 282429536481 z. -/
def route827 : Chain :=
  ⟨⟨7283828092690, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7283828092690 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 771842 (mod 8388608): B = 7284016836370 (mod 79164837199872), clock 43, endpoint 8662185434 + 94143178827 z. -/
def route828 : Chain :=
  ⟨⟨7284016836370, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7284016836370 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 771951 (mod 8388608): B = 7285045489426 (mod 79164837199872), clock 43, endpoint 962600969 + 10460353203 z. -/
def route829 : Chain :=
  ⟨⟨7285045489426, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7285045489426 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 772009 (mod 8388608): B = 7285592846098 (mod 79164837199872), clock 43, endpoint 962673293 + 10460353203 z. -/
def route830 : Chain :=
  ⟨⟨7285592846098, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7285592846098 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 772201 (mod 8388608): B = 7287404785426 (mod 79164837199872), clock 43, endpoint 8666214401 + 94143178827 z. -/
def route831 : Chain :=
  ⟨⟨7287404785426, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7287404785426 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 772310 (mod 8388608): B = 7288433438482 (mod 79164837199872), clock 43, endpoint 26002313030 + 282429536481 z. -/
def route832 : Chain :=
  ⟨⟨7288433438482, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7288433438482 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 772526 (mod 8388608): B = 7290471870226 (mod 79164837199872), clock 43, endpoint 2889953930 + 31381059609 z. -/
def route833 : Chain :=
  ⟨⟨7290471870226, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7290471870226 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 772607 (mod 8388608): B = 7291236282130 (mod 79164837199872), clock 43, endpoint 8670770831 + 94143178827 z. -/
def route834 : Chain :=
  ⟨⟨7291236282130, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7291236282130 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 772841 (mod 8388608): B = 7293444583186 (mod 79164837199872), clock 43, endpoint 2891132318 + 31381059609 z. -/
def route835 : Chain :=
  ⟨⟨7293444583186, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7293444583186 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 772889 (mod 8388608): B = 7293897568018 (mod 79164837199872), clock 43, endpoint 8673935645 + 94143178827 z. -/
def route836 : Chain :=
  ⟨⟨7293897568018, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7293897568018 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 773118 (mod 8388608): B = 7296058683154 (mod 79164837199872), clock 43, endpoint 2892168551 + 31381059609 z. -/
def route837 : Chain :=
  ⟨⟨7296058683154, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7296058683154 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 773246 (mod 8388608): B = 7297266642706 (mod 79164837199872), clock 43, endpoint 78101479460 + 847288609443 z. -/
def route838 : Chain :=
  ⟨⟨7297266642706, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7297266642706 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 773312 (mod 8388608): B = 7297889496850 (mod 79164837199872), clock 43, endpoint 78108145769 + 847288609443 z. -/
def route839 : Chain :=
  ⟨⟨7297889496850, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7297889496850 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 773504 (mod 8388608): B = 7299701436178 (mod 79164837199872), clock 43, endpoint 26042512889 + 282429536481 z. -/
def route840 : Chain :=
  ⟨⟨7299701436178, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7299701436178 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 773885 (mod 8388608): B = 7303297003282 (mod 79164837199872), clock 43, endpoint 2895037832 + 31381059609 z. -/
def route841 : Chain :=
  ⟨⟨7303297003282, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7303297003282 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 773980 (mod 8388608): B = 7304193535762 (mod 79164837199872), clock 43, endpoint 26058538964 + 282429536481 z. -/
def route842 : Chain :=
  ⟨⟨7304193535762, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7304193535762 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 774032 (mod 8388608): B = 7304684269330 (mod 79164837199872), clock 43, endpoint 78180869135 + 847288609443 z. -/
def route843 : Chain :=
  ⟨⟨7304684269330, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7304684269330 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 774070 (mod 8388608): B = 7305042882322 (mod 79164837199872), clock 43, endpoint 8687189702 + 94143178827 z. -/
def route844 : Chain :=
  ⟨⟨7305042882322, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7305042882322 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 774102 (mod 8388608): B = 7305344872210 (mod 79164837199872), clock 43, endpoint 78187939463 + 847288609443 z. -/
def route845 : Chain :=
  ⟨⟨7305344872210, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7305344872210 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 774396 (mod 8388608): B = 7308119404306 (mod 79164837199872), clock 43, endpoint 78217634834 + 847288609443 z. -/
def route846 : Chain :=
  ⟨⟨7308119404306, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7308119404306 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 774509 (mod 8388608): B = 7309185806098 (mod 79164837199872), clock 43, endpoint 965790722 + 10460353203 z. -/
def route847 : Chain :=
  ⟨⟨7309185806098, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7309185806098 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 774536 (mod 8388608): B = 7309440610066 (mod 79164837199872), clock 43, endpoint 234695326466 + 2541865828329 z. -/
def route848 : Chain :=
  ⟨⟨7309440610066, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7309440610066 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 775140 (mod 8388608): B = 7315140669202 (mod 79164837199872), clock 43, endpoint 26097594104 + 282429536481 z. -/
def route849 : Chain :=
  ⟨⟨7315140669202, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7315140669202 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 775241 (mod 8388608): B = 7316093824786 (mod 79164837199872), clock 43, endpoint 2900110511 + 31381059609 z. -/
def route850 : Chain :=
  ⟨⟨7316093824786, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316093824786 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 775279 (mod 8388608): B = 7316452437778 (mod 79164837199872), clock 43, endpoint 2900252666 + 31381059609 z. -/
def route851 : Chain :=
  ⟨⟨7316452437778, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7316452437778 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 775705 (mod 8388608): B = 7320472678162 (mod 79164837199872), clock 43, endpoint 8705538884 + 94143178827 z. -/
def route852 : Chain :=
  ⟨⟨7320472678162, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7320472678162 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 775945 (mod 8388608): B = 7322737602322 (mod 79164837199872), clock 43, endpoint 26124697025 + 282429536481 z. -/
def route853 : Chain :=
  ⟨⟨7322737602322, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7322737602322 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 776459 (mod 8388608): B = 7327588314898 (mod 79164837199872), clock 43, endpoint 968222315 + 10460353203 z. -/
def route854 : Chain :=
  ⟨⟨7327588314898, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7327588314898 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 776471 (mod 8388608): B = 7327701561106 (mod 79164837199872), clock 43, endpoint 8714135504 + 94143178827 z. -/
def route855 : Chain :=
  ⟨⟨7327701561106, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7327701561106 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 776498 (mod 8388608): B = 7327956365074 (mod 79164837199872), clock 43, endpoint 26143315553 + 282429536481 z. -/
def route856 : Chain :=
  ⟨⟨7327956365074, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7327956365074 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 776731 (mod 8388608): B = 7330155228946 (mod 79164837199872), clock 43, endpoint 26151160250 + 282429536481 z. -/
def route857 : Chain :=
  ⟨⟨7330155228946, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7330155228946 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 776798 (mod 8388608): B = 7330787520274 (mod 79164837199872), clock 43, endpoint 78460248059 + 847288609443 z. -/
def route858 : Chain :=
  ⟨⟨7330787520274, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7330787520274 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 777195 (mod 8388608): B = 7334534082322 (mod 79164837199872), clock 43, endpoint 2907420257 + 31381059609 z. -/
def route859 : Chain :=
  ⟨⟨7334534082322, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7334534082322 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 777284 (mod 8388608): B = 7335373991698 (mod 79164837199872), clock 43, endpoint 78509336330 + 847288609443 z. -/
def route860 : Chain :=
  ⟨⟨7335373991698, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7335373991698 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 777323 (mod 8388608): B = 7335742041874 (mod 79164837199872), clock 43, endpoint 26171091839 + 282429536481 z. -/
def route861 : Chain :=
  ⟨⟨7335742041874, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7335742041874 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 777399 (mod 8388608): B = 7336459267858 (mod 79164837199872), clock 43, endpoint 2908183403 + 31381059609 z. -/
def route862 : Chain :=
  ⟨⟨7336459267858, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7336459267858 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 777480 (mod 8388608): B = 7337223679762 (mod 79164837199872), clock 43, endpoint 8725459250 + 94143178827 z. -/
def route863 : Chain :=
  ⟨⟨7337223679762, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7337223679762 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 777615 (mod 8388608): B = 7338497699602 (mod 79164837199872), clock 43, endpoint 2908991441 + 31381059609 z. -/
def route864 : Chain :=
  ⟨⟨7338497699602, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7338497699602 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 777844 (mod 8388608): B = 7340658814738 (mod 79164837199872), clock 43, endpoint 26188632983 + 282429536481 z. -/
def route865 : Chain :=
  ⟨⟨7340658814738, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7340658814738 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 777879 (mod 8388608): B = 7340989116178 (mod 79164837199872), clock 43, endpoint 26189811371 + 282429536481 z. -/
def route866 : Chain :=
  ⟨⟨7340989116178, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7340989116178 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 777915 (mod 8388608): B = 7341328854802 (mod 79164837199872), clock 43, endpoint 26191023428 + 282429536481 z. -/
def route867 : Chain :=
  ⟨⟨7341328854802, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7341328854802 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 778224 (mod 8388608): B = 7344244944658 (mod 79164837199872), clock 43, endpoint 78604280723 + 847288609443 z. -/
def route868 : Chain :=
  ⟨⟨7344244944658, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7344244944658 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 778281 (mod 8388608): B = 7344782864146 (mod 79164837199872), clock 43, endpoint 8734448666 + 94143178827 z. -/
def route869 : Chain :=
  ⟨⟨7344782864146, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7344782864146 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 778607 (mod 8388608): B = 7347859386130 (mod 79164837199872), clock 43, endpoint 2912702429 + 31381059609 z. -/
def route870 : Chain :=
  ⟨⟨7347859386130, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7347859386130 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 778994 (mod 8388608): B = 7351511576338 (mod 79164837199872), clock 43, endpoint 26227351442 + 282429536481 z. -/
def route871 : Chain :=
  ⟨⟨7351511576338, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7351511576338 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 779044 (mod 8388608): B = 7351983435538 (mod 79164837199872), clock 43, endpoint 78687104555 + 847288609443 z. -/
def route872 : Chain :=
  ⟨⟨7351983435538, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7351983435538 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 779376 (mod 8388608): B = 7355116580626 (mod 79164837199872), clock 43, endpoint 26240212703 + 282429536481 z. -/
def route873 : Chain :=
  ⟨⟨7355116580626, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7355116580626 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 779465 (mod 8388608): B = 7355956490002 (mod 79164837199872), clock 43, endpoint 8747736392 + 94143178827 z. -/
def route874 : Chain :=
  ⟨⟨7355956490002, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7355956490002 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 779883 (mod 8388608): B = 7359901232914 (mod 79164837199872), clock 43, endpoint 8752427498 + 94143178827 z. -/
def route875 : Chain :=
  ⟨⟨7359901232914, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7359901232914 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 779952 (mod 8388608): B = 7360552398610 (mod 79164837199872), clock 43, endpoint 8753201867 + 94143178827 z. -/
def route876 : Chain :=
  ⟨⟨7360552398610, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7360552398610 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 780112 (mod 8388608): B = 7362062348050 (mod 79164837199872), clock 43, endpoint 78794977547 + 847288609443 z. -/
def route877 : Chain :=
  ⟨⟨7362062348050, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7362062348050 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 780267 (mod 8388608): B = 7363525111570 (mod 79164837199872), clock 43, endpoint 8756737031 + 94143178827 z. -/
def route878 : Chain :=
  ⟨⟨7363525111570, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7363525111570 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 780846 (mod 8388608): B = 7368989241106 (mod 79164837199872), clock 43, endpoint 2921078333 + 31381059609 z. -/
def route879 : Chain :=
  ⟨⟨7368989241106, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7368989241106 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 781203 (mod 8388608): B = 7372358315794 (mod 79164837199872), clock 43, endpoint 78905173646 + 847288609443 z. -/
def route880 : Chain :=
  ⟨⟨7372358315794, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7372358315794 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 781639 (mod 8388608): B = 7376472928018 (mod 79164837199872), clock 43, endpoint 26316403895 + 282429536481 z. -/
def route881 : Chain :=
  ⟨⟨7376472928018, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7376472928018 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 781903 (mod 8388608): B = 7378964344594 (mod 79164837199872), clock 43, endpoint 8775097436 + 94143178827 z. -/
def route882 : Chain :=
  ⟨⟨7378964344594, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7378964344594 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 782370 (mod 8388608): B = 7383371509522 (mod 79164837199872), clock 43, endpoint 26341015367 + 282429536481 z. -/
def route883 : Chain :=
  ⟨⟨7383371509522, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7383371509522 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 782480 (mod 8388608): B = 7384409599762 (mod 79164837199872), clock 43, endpoint 79034156612 + 847288609443 z. -/
def route884 : Chain :=
  ⟨⟨7384409599762, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7384409599762 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 782552 (mod 8388608): B = 7385089077010 (mod 79164837199872), clock 43, endpoint 2927460332 + 31381059609 z. -/
def route885 : Chain :=
  ⟨⟨7385089077010, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7385089077010 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 782599 (mod 8388608): B = 7385532624658 (mod 79164837199872), clock 43, endpoint 2927636156 + 31381059609 z. -/
def route886 : Chain :=
  ⟨⟨7385532624658, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7385532624658 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 782665 (mod 8388608): B = 7386155478802 (mod 79164837199872), clock 43, endpoint 79052842478 + 847288609443 z. -/
def route887 : Chain :=
  ⟨⟨7386155478802, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7386155478802 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 782702 (mod 8388608): B = 7386504654610 (mod 79164837199872), clock 43, endpoint 8784064406 + 94143178827 z. -/
def route888 : Chain :=
  ⟨⟨7386504654610, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7386504654610 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 783344 (mod 8388608): B = 7392563326738 (mod 79164837199872), clock 43, endpoint 26373808217 + 282429536481 z. -/
def route889 : Chain :=
  ⟨⟨7392563326738, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7392563326738 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 783744 (mod 8388608): B = 7396338200338 (mod 79164837199872), clock 43, endpoint 79161826520 + 847288609443 z. -/
def route890 : Chain :=
  ⟨⟨7396338200338, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7396338200338 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 784116 (mod 8388608): B = 7399848832786 (mod 79164837199872), clock 43, endpoint 79199400257 + 847288609443 z. -/
def route891 : Chain :=
  ⟨⟨7399848832786, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7399848832786 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 784129 (mod 8388608): B = 7399971516178 (mod 79164837199872), clock 43, endpoint 8800079258 + 94143178827 z. -/
def route892 : Chain :=
  ⟨⟨7399971516178, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7399971516178 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 784223 (mod 8388608): B = 7400858611474 (mod 79164837199872), clock 43, endpoint 2933711399 + 31381059609 z. -/
def route893 : Chain :=
  ⟨⟨7400858611474, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7400858611474 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 784519 (mod 8388608): B = 7403652017938 (mod 79164837199872), clock 43, endpoint 8804456129 + 94143178827 z. -/
def route894 : Chain :=
  ⟨⟨7403652017938, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7403652017938 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 784545 (mod 8388608): B = 7403897384722 (mod 79164837199872), clock 43, endpoint 79242731264 + 847288609443 z. -/
def route895 : Chain :=
  ⟨⟨7403897384722, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7403897384722 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 784737 (mod 8388608): B = 7405709324050 (mod 79164837199872), clock 43, endpoint 26420708054 + 282429536481 z. -/
def route896 : Chain :=
  ⟨⟨7405709324050, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7405709324050 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 785121 (mod 8388608): B = 7409333202706 (mod 79164837199872), clock 43, endpoint 26433636653 + 282429536481 z. -/
def route897 : Chain :=
  ⟨⟨7409333202706, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7409333202706 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 785131 (mod 8388608): B = 7409427574546 (mod 79164837199872), clock 43, endpoint 26433973334 + 282429536481 z. -/
def route898 : Chain :=
  ⟨⟨7409427574546, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7409427574546 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 785245 (mod 8388608): B = 7410503413522 (mod 79164837199872), clock 43, endpoint 8812603838 + 94143178827 z. -/
def route899 : Chain :=
  ⟨⟨7410503413522, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7410503413522 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 785380 (mod 8388608): B = 7411777433362 (mod 79164837199872), clock 43, endpoint 79327070165 + 847288609443 z. -/
def route900 : Chain :=
  ⟨⟨7411777433362, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7411777433362 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 785862 (mod 8388608): B = 7416326156050 (mod 79164837199872), clock 43, endpoint 26458584806 + 282429536481 z. -/
def route901 : Chain :=
  ⟨⟨7416326156050, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7416326156050 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 786030 (mod 8388608): B = 7417911602962 (mod 79164837199872), clock 43, endpoint 238178169605 + 2541865828329 z. -/
def route902 : Chain :=
  ⟨⟨7417911602962, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7417911602962 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 786164 (mod 8388608): B = 7419176185618 (mod 79164837199872), clock 43, endpoint 26468752610 + 282429536481 z. -/
def route903 : Chain :=
  ⟨⟨7419176185618, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7419176185618 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 786192 (mod 8388608): B = 7419440426770 (mod 79164837199872), clock 43, endpoint 79409085959 + 847288609443 z. -/
def route904 : Chain :=
  ⟨⟨7419440426770, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7419440426770 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 786392 (mod 8388608): B = 7421327863570 (mod 79164837199872), clock 43, endpoint 8825476322 + 94143178827 z. -/
def route905 : Chain :=
  ⟨⟨7421327863570, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7421327863570 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 786687 (mod 8388608): B = 7424111832850 (mod 79164837199872), clock 43, endpoint 26486361092 + 282429536481 z. -/
def route906 : Chain :=
  ⟨⟨7424111832850, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7424111832850 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 786756 (mod 8388608): B = 7424762998546 (mod 79164837199872), clock 43, endpoint 26488684199 + 282429536481 z. -/
def route907 : Chain :=
  ⟨⟨7424762998546, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7424762998546 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 786845 (mod 8388608): B = 7425602907922 (mod 79164837199872), clock 43, endpoint 8830560224 + 94143178827 z. -/
def route908 : Chain :=
  ⟨⟨7425602907922, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7425602907922 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 787715 (mod 8388608): B = 7433813258002 (mod 79164837199872), clock 43, endpoint 8840324009 + 94143178827 z. -/
def route909 : Chain :=
  ⟨⟨7433813258002, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7433813258002 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 787918 (mod 8388608): B = 7435729006354 (mod 79164837199872), clock 43, endpoint 2947534076 + 31381059609 z. -/
def route910 : Chain :=
  ⟨⟨7435729006354, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7435729006354 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 787928 (mod 8388608): B = 7435823378194 (mod 79164837199872), clock 43, endpoint 8842714454 + 94143178827 z. -/
def route911 : Chain :=
  ⟨⟨7435823378194, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7435823378194 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 788017 (mod 8388608): B = 7436663287570 (mod 79164837199872), clock 43, endpoint 2947904426 + 31381059609 z. -/
def route912 : Chain :=
  ⟨⟨7436663287570, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7436663287570 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 788183 (mod 8388608): B = 7438229860114 (mod 79164837199872), clock 43, endpoint 26536728755 + 282429536481 z. -/
def route913 : Chain :=
  ⟨⟨7438229860114, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7438229860114 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 788609 (mod 8388608): B = 7442250100498 (mod 79164837199872), clock 43, endpoint 2950119047 + 31381059609 z. -/
def route914 : Chain :=
  ⟨⟨7442250100498, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7442250100498 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 788620 (mod 8388608): B = 7442353909522 (mod 79164837199872), clock 43, endpoint 8850480590 + 94143178827 z. -/
def route915 : Chain :=
  ⟨⟨7442353909522, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7442353909522 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 788722 (mod 8388608): B = 7443316502290 (mod 79164837199872), clock 43, endpoint 79664627783 + 847288609443 z. -/
def route916 : Chain :=
  ⟨⟨7443316502290, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7443316502290 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 789491 (mod 8388608): B = 7450573696786 (mod 79164837199872), clock 43, endpoint 8860255598 + 94143178827 z. -/
def route917 : Chain :=
  ⟨⟨7450573696786, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7450573696786 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 789539 (mod 8388608): B = 7451026681618 (mod 79164837199872), clock 43, endpoint 79747148600 + 847288609443 z. -/
def route918 : Chain :=
  ⟨⟨7451026681618, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7451026681618 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 789575 (mod 8388608): B = 7451366420242 (mod 79164837199872), clock 43, endpoint 26583594923 + 282429536481 z. -/
def route919 : Chain :=
  ⟨⟨7451366420242, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7451366420242 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 789664 (mod 8388608): B = 7452206329618 (mod 79164837199872), clock 43, endpoint 8862197132 + 94143178827 z. -/
def route920 : Chain :=
  ⟨⟨7452206329618, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7452206329618 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 789970 (mod 8388608): B = 7455094107922 (mod 79164837199872), clock 43, endpoint 26596893872 + 282429536481 z. -/
def route921 : Chain :=
  ⟨⟨7455094107922, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7455094107922 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 790458 (mod 8388608): B = 7459699453714 (mod 79164837199872), clock 43, endpoint 2957035997 + 31381059609 z. -/
def route922 : Chain :=
  ⟨⟨7459699453714, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7459699453714 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 790562 (mod 8388608): B = 7460680920850 (mod 79164837199872), clock 43, endpoint 26616825461 + 282429536481 z. -/
def route923 : Chain :=
  ⟨⟨7460680920850, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7460680920850 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 790676 (mod 8388608): B = 7461756759826 (mod 79164837199872), clock 43, endpoint 79861990913 + 847288609443 z. -/
def route924 : Chain :=
  ⟨⟨7461756759826, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7461756759826 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 790690 (mod 8388608): B = 7461888880402 (mod 79164837199872), clock 43, endpoint 26621134994 + 282429536481 z. -/
def route925 : Chain :=
  ⟨⟨7461888880402, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7461888880402 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 791491 (mod 8388608): B = 7469448064786 (mod 79164837199872), clock 43, endpoint 79944309722 + 847288609443 z. -/
def route926 : Chain :=
  ⟨⟨7469448064786, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7469448064786 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 791757 (mod 8388608): B = 7471958355730 (mod 79164837199872), clock 43, endpoint 8885686331 + 94143178827 z. -/
def route927 : Chain :=
  ⟨⟨7471958355730, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7471958355730 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 791997 (mod 8388608): B = 7474223279890 (mod 79164837199872), clock 43, endpoint 8888379788 + 94143178827 z. -/
def route928 : Chain :=
  ⟨⟨7474223279890, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7474223279890 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 792064 (mod 8388608): B = 7474855571218 (mod 79164837199872), clock 43, endpoint 80002185401 + 847288609443 z. -/
def route929 : Chain :=
  ⟨⟨7474855571218, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7474855571218 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 792855 (mod 8388608): B = 7482320383762 (mod 79164837199872), clock 43, endpoint 2966002967 + 31381059609 z. -/
def route930 : Chain :=
  ⟨⟨7482320383762, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7482320383762 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 793309 (mod 8388608): B = 7486604865298 (mod 79164837199872), clock 43, endpoint 329744594 + 3486784401 z. -/
def route931 : Chain :=
  ⟨⟨7486604865298, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7486604865298 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 793816 (mod 8388608): B = 7491389517586 (mod 79164837199872), clock 43, endpoint 80179145588 + 847288609443 z. -/
def route932 : Chain :=
  ⟨⟨7491389517586, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7491389517586 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 794143 (mod 8388608): B = 7494475476754 (mod 79164837199872), clock 43, endpoint 990273755 + 10460353203 z. -/
def route933 : Chain :=
  ⟨⟨7494475476754, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7494475476754 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 794477 (mod 8388608): B = 7497627496210 (mod 79164837199872), clock 43, endpoint 2972070731 + 31381059609 z. -/
def route934 : Chain :=
  ⟨⟨7497627496210, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7497627496210 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 794717 (mod 8388608): B = 7499892420370 (mod 79164837199872), clock 43, endpoint 8918905646 + 94143178827 z. -/
def route935 : Chain :=
  ⟨⟨7499892420370, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7499892420370 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 795284 (mod 8388608): B = 7505243303698 (mod 79164837199872), clock 43, endpoint 26775806816 + 282429536481 z. -/
def route936 : Chain :=
  ⟨⟨7505243303698, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7505243303698 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 795306 (mod 8388608): B = 7505450921746 (mod 79164837199872), clock 43, endpoint 8925515840 + 94143178827 z. -/
def route937 : Chain :=
  ⟨⟨7505450921746, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7505450921746 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 796331 (mod 8388608): B = 7515124035346 (mod 79164837199872), clock 43, endpoint 26811057449 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨7515124035346, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7515124035346 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 796502 (mod 8388608): B = 7516737793810 (mod 79164837199872), clock 43, endpoint 241351332419 + 2541865828329 z. -/
def route939 : Chain :=
  ⟨⟨7516737793810, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7516737793810 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 797410 (mod 8388608): B = 7525306756882 (mod 79164837199872), clock 43, endpoint 26847385463 + 282429536481 z. -/
def route940 : Chain :=
  ⟨⟨7525306756882, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7525306756882 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 797722 (mod 8388608): B = 7528251158290 (mod 79164837199872), clock 43, endpoint 26857889948 + 282429536481 z. -/
def route941 : Chain :=
  ⟨⟨7528251158290, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7528251158290 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 797725 (mod 8388608): B = 7528279469842 (mod 79164837199872), clock 43, endpoint 26857990955 + 282429536481 z. -/
def route942 : Chain :=
  ⟨⟨7528279469842, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7528279469842 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 797951 (mod 8388608): B = 7530412273426 (mod 79164837199872), clock 43, endpoint 8955199991 + 94143178827 z. -/
def route943 : Chain :=
  ⟨⟨7530412273426, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7530412273426 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 798000 (mod 8388608): B = 7530874695442 (mod 79164837199872), clock 43, endpoint 26867249714 + 282429536481 z. -/
def route944 : Chain :=
  ⟨⟨7530874695442, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7530874695442 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 798431 (mod 8388608): B = 7534942121746 (mod 79164837199872), clock 43, endpoint 2986862303 + 31381059609 z. -/
def route945 : Chain :=
  ⟨⟨7534942121746, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7534942121746 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 798742 (mod 8388608): B = 7537877085970 (mod 79164837199872), clock 43, endpoint 26892231536 + 282429536481 z. -/
def route946 : Chain :=
  ⟨⟨7537877085970, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7537877085970 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 798813 (mod 8388608): B = 7538547126034 (mod 79164837199872), clock 43, endpoint 2988291332 + 31381059609 z. -/
def route947 : Chain :=
  ⟨⟨7538547126034, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7538547126034 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 798975 (mod 8388608): B = 7540075949842 (mod 79164837199872), clock 43, endpoint 26900076233 + 282429536481 z. -/
def route948 : Chain :=
  ⟨⟨7540075949842, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7540075949842 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 799415 (mod 8388608): B = 7544228310802 (mod 79164837199872), clock 43, endpoint 8971630085 + 94143178827 z. -/
def route949 : Chain :=
  ⟨⟨7544228310802, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7544228310802 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 799899 (mod 8388608): B = 7548795907858 (mod 79164837199872), clock 43, endpoint 8977061891 + 94143178827 z. -/
def route950 : Chain :=
  ⟨⟨7548795907858, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7548795907858 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 800576 (mod 8388608): B = 7555184881426 (mod 79164837199872), clock 43, endpoint 26953979060 + 282429536481 z. -/
def route951 : Chain :=
  ⟨⟨7555184881426, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7555184881426 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 801191 (mod 8388608): B = 7560988749586 (mod 79164837199872), clock 43, endpoint 8991561674 + 94143178827 z. -/
def route952 : Chain :=
  ⟨⟨7560988749586, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7560988749586 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 801428 (mod 8388608): B = 7563225362194 (mod 79164837199872), clock 43, endpoint 80947993160 + 847288609443 z. -/
def route953 : Chain :=
  ⟨⟨7563225362194, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7563225362194 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 801672 (mod 8388608): B = 7565528035090 (mod 79164837199872), clock 43, endpoint 80972638301 + 847288609443 z. -/
def route954 : Chain :=
  ⟨⟨7565528035090, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7565528035090 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 801844 (mod 8388608): B = 7567151230738 (mod 79164837199872), clock 43, endpoint 26996670368 + 282429536481 z. -/
def route955 : Chain :=
  ⟨⟨7567151230738, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7567151230738 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 801953 (mod 8388608): B = 7568179883794 (mod 79164837199872), clock 43, endpoint 9000113402 + 94143178827 z. -/
def route956 : Chain :=
  ⟨⟨7568179883794, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7568179883794 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 802212 (mod 8388608): B = 7570624114450 (mod 79164837199872), clock 43, endpoint 27009060275 + 282429536481 z. -/
def route957 : Chain :=
  ⟨⟨7570624114450, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7570624114450 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 802246 (mod 8388608): B = 7570944978706 (mod 79164837199872), clock 43, endpoint 243091844948 + 2541865828329 z. -/
def route958 : Chain :=
  ⟨⟨7570944978706, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7570944978706 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 802475 (mod 8388608): B = 7573106093842 (mod 79164837199872), clock 43, endpoint 9005971673 + 94143178827 z. -/
def route959 : Chain :=
  ⟨⟨7573106093842, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573106093842 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 802569 (mod 8388608): B = 7573993189138 (mod 79164837199872), clock 43, endpoint 3002342204 + 31381059609 z. -/
def route960 : Chain :=
  ⟨⟨7573993189138, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7573993189138 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 802654 (mod 8388608): B = 7574795349778 (mod 79164837199872), clock 43, endpoint 81071824889 + 847288609443 z. -/
def route961 : Chain :=
  ⟨⟨7574795349778, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7574795349778 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 803231 (mod 8388608): B = 7580240604946 (mod 79164837199872), clock 43, endpoint 3004818689 + 31381059609 z. -/
def route962 : Chain :=
  ⟨⟨7580240604946, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7580240604946 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 803918 (mod 8388608): B = 7586723950354 (mod 79164837199872), clock 43, endpoint 27066498266 + 282429536481 z. -/
def route963 : Chain :=
  ⟨⟨7586723950354, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7586723950354 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 804135 (mod 8388608): B = 7588771819282 (mod 79164837199872), clock 43, endpoint 3008200475 + 31381059609 z. -/
def route964 : Chain :=
  ⟨⟨7588771819282, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7588771819282 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 804146 (mod 8388608): B = 7588875628306 (mod 79164837199872), clock 43, endpoint 9024724874 + 94143178827 z. -/
def route965 : Chain :=
  ⟨⟨7588875628306, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7588875628306 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 804455 (mod 8388608): B = 7591791718162 (mod 79164837199872), clock 43, endpoint 1003132523 + 10460353203 z. -/
def route966 : Chain :=
  ⟨⟨7591791718162, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7591791718162 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 804514 (mod 8388608): B = 7592348512018 (mod 79164837199872), clock 43, endpoint 27086564531 + 282429536481 z. -/
def route967 : Chain :=
  ⟨⟨7592348512018, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7592348512018 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 805948 (mod 8388608): B = 7605881433874 (mod 79164837199872), clock 43, endpoint 27134844761 + 282429536481 z. -/
def route968 : Chain :=
  ⟨⟨7605881433874, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7605881433874 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 806306 (mod 8388608): B = 7609259945746 (mod 79164837199872), clock 43, endpoint 9048965996 + 94143178827 z. -/
def route969 : Chain :=
  ⟨⟨7609259945746, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7609259945746 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 806815 (mod 8388608): B = 7614063472402 (mod 79164837199872), clock 43, endpoint 3018226124 + 31381059609 z. -/
def route970 : Chain :=
  ⟨⟨7614063472402, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7614063472402 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 806888 (mod 8388608): B = 7614752386834 (mod 79164837199872), clock 43, endpoint 27166492892 + 282429536481 z. -/
def route971 : Chain :=
  ⟨⟨7614752386834, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7614752386834 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 806953 (mod 8388608): B = 7615365803794 (mod 79164837199872), clock 43, endpoint 81506043980 + 847288609443 z. -/
def route972 : Chain :=
  ⟨⟨7615365803794, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7615365803794 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 806990 (mod 8388608): B = 7615714979602 (mod 79164837199872), clock 43, endpoint 3018880784 + 31381059609 z. -/
def route973 : Chain :=
  ⟨⟨7615714979602, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7615714979602 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 807548 (mod 8388608): B = 7620980928274 (mod 79164837199872), clock 43, endpoint 81566141759 + 847288609443 z. -/
def route974 : Chain :=
  ⟨⟨7620980928274, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7620980928274 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 807626 (mod 8388608): B = 7621717028626 (mod 79164837199872), clock 43, endpoint 3021260006 + 31381059609 z. -/
def route975 : Chain :=
  ⟨⟨7621717028626, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7621717028626 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 807662 (mod 8388608): B = 7622056767250 (mod 79164837199872), clock 43, endpoint 9064184033 + 94143178827 z. -/
def route976 : Chain :=
  ⟨⟨7622056767250, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7622056767250 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 807940 (mod 8388608): B = 7624680304402 (mod 79164837199872), clock 43, endpoint 9067303955 + 94143178827 z. -/
def route977 : Chain :=
  ⟨⟨7624680304402, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7624680304402 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 807977 (mod 8388608): B = 7625029480210 (mod 79164837199872), clock 43, endpoint 9067719197 + 94143178827 z. -/
def route978 : Chain :=
  ⟨⟨7625029480210, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7625029480210 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 808359 (mod 8388608): B = 7628634484498 (mod 79164837199872), clock 43, endpoint 9072006284 + 94143178827 z. -/
def route979 : Chain :=
  ⟨⟨7628634484498, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7628634484498 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 808686 (mod 8388608): B = 7631720443666 (mod 79164837199872), clock 43, endpoint 245043255233 + 2541865828329 z. -/
def route980 : Chain :=
  ⟨⟨7631720443666, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7631720443666 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 808871 (mod 8388608): B = 7633466322706 (mod 79164837199872), clock 43, endpoint 3025917443 + 31381059609 z. -/
def route981 : Chain :=
  ⟨⟨7633466322706, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7633466322706 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 808942 (mod 8388608): B = 7634136362770 (mod 79164837199872), clock 43, endpoint 27235647425 + 282429536481 z. -/
def route982 : Chain :=
  ⟨⟨7634136362770, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7634136362770 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 808943 (mod 8388608): B = 7634145799954 (mod 79164837199872), clock 43, endpoint 1008728930 + 10460353203 z. -/
def route983 : Chain :=
  ⟨⟨7634145799954, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7634145799954 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 809054 (mod 8388608): B = 7635193327378 (mod 79164837199872), clock 43, endpoint 9079806089 + 94143178827 z. -/
def route984 : Chain :=
  ⟨⟨7635193327378, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7635193327378 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 809161 (mod 8388608): B = 7636203106066 (mod 79164837199872), clock 43, endpoint 9081006923 + 94143178827 z. -/
def route985 : Chain :=
  ⟨⟨7636203106066, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7636203106066 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 809174 (mod 8388608): B = 7636325789458 (mod 79164837199872), clock 43, endpoint 245191126079 + 2541865828329 z. -/
def route986 : Chain :=
  ⟨⟨7636325789458, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7636325789458 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 809486 (mod 8388608): B = 7639270190866 (mod 79164837199872), clock 43, endpoint 81761888816 + 847288609443 z. -/
def route987 : Chain :=
  ⟨⟨7639270190866, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7639270190866 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 809646 (mod 8388608): B = 7640780140306 (mod 79164837199872), clock 43, endpoint 9086449952 + 94143178827 z. -/
def route988 : Chain :=
  ⟨⟨7640780140306, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7640780140306 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 809821 (mod 8388608): B = 7642431647506 (mod 79164837199872), clock 43, endpoint 9088413932 + 94143178827 z. -/
def route989 : Chain :=
  ⟨⟨7642431647506, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7642431647506 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 809975 (mod 8388608): B = 7643884973842 (mod 79164837199872), clock 43, endpoint 27270426701 + 282429536481 z. -/
def route990 : Chain :=
  ⟨⟨7643884973842, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7643884973842 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 810170 (mod 8388608): B = 7645725224722 (mod 79164837199872), clock 43, endpoint 9092330669 + 94143178827 z. -/
def route991 : Chain :=
  ⟨⟨7645725224722, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7645725224722 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 810205 (mod 8388608): B = 7646055526162 (mod 79164837199872), clock 43, endpoint 9092723465 + 94143178827 z. -/
def route992 : Chain :=
  ⟨⟨7646055526162, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7646055526162 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 810625 (mod 8388608): B = 7650019143442 (mod 79164837199872), clock 43, endpoint 9097437017 + 94143178827 z. -/
def route993 : Chain :=
  ⟨⟨7650019143442, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7650019143442 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 811179 (mod 8388608): B = 7655247343378 (mod 79164837199872), clock 43, endpoint 9103654415 + 94143178827 z. -/
def route994 : Chain :=
  ⟨⟨7655247343378, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7655247343378 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 811246 (mod 8388608): B = 7655879634706 (mod 79164837199872), clock 43, endpoint 81939657044 + 847288609443 z. -/
def route995 : Chain :=
  ⟨⟨7655879634706, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7655879634706 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 811251 (mod 8388608): B = 7655926820626 (mod 79164837199872), clock 43, endpoint 27313387355 + 282429536481 z. -/
def route996 : Chain :=
  ⟨⟨7655926820626, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7655926820626 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 811260 (mod 8388608): B = 7656011755282 (mod 79164837199872), clock 43, endpoint 81941071106 + 847288609443 z. -/
def route997 : Chain :=
  ⟨⟨7656011755282, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7656011755282 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 811651 (mod 8388608): B = 7659701694226 (mod 79164837199872), clock 43, endpoint 81980563934 + 847288609443 z. -/
def route998 : Chain :=
  ⟨⟨7659701694226, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7659701694226 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 811694 (mod 8388608): B = 7660107493138 (mod 79164837199872), clock 43, endpoint 3036478043 + 31381059609 z. -/
def route999 : Chain :=
  ⟨⟨7660107493138, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7660107493138 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 811839 (mod 8388608): B = 7661475884818 (mod 79164837199872), clock 43, endpoint 9111061424 + 94143178827 z. -/
def route1000 : Chain :=
  ⟨⟨7661475884818, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7661475884818 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 812273 (mod 8388608): B = 7665571622674 (mod 79164837199872), clock 43, endpoint 27347796281 + 282429536481 z. -/
def route1001 : Chain :=
  ⟨⟨7665571622674, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7665571622674 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 812647 (mod 8388608): B = 7669101129490 (mod 79164837199872), clock 43, endpoint 1013347712 + 10460353203 z. -/
def route1002 : Chain :=
  ⟨⟨7669101129490, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7669101129490 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 812815 (mod 8388608): B = 7670686576402 (mod 79164837199872), clock 43, endpoint 9122014820 + 94143178827 z. -/
def route1003 : Chain :=
  ⟨⟨7670686576402, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7670686576402 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 813502 (mod 8388608): B = 7677169921810 (mod 79164837199872), clock 43, endpoint 27389174528 + 282429536481 z. -/
def route1004 : Chain :=
  ⟨⟨7677169921810, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7677169921810 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 813614 (mod 8388608): B = 7678226886418 (mod 79164837199872), clock 43, endpoint 82178836112 + 847288609443 z. -/
def route1005 : Chain :=
  ⟨⟨7678226886418, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7678226886418 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 814067 (mod 8388608): B = 7682501930770 (mod 79164837199872), clock 43, endpoint 9136065692 + 94143178827 z. -/
def route1006 : Chain :=
  ⟨⟨7682501930770, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7682501930770 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 814187 (mod 8388608): B = 7683634392850 (mod 79164837199872), clock 43, endpoint 246710135360 + 2541865828329 z. -/
def route1007 : Chain :=
  ⟨⟨7683634392850, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7683634392850 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 814415 (mod 8388608): B = 7685786070802 (mod 79164837199872), clock 43, endpoint 3046657070 + 31381059609 z. -/
def route1008 : Chain :=
  ⟨⟨7685786070802, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7685786070802 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 815599 (mod 8388608): B = 7696959696658 (mod 79164837199872), clock 43, endpoint 3051086312 + 31381059609 z. -/
def route1009 : Chain :=
  ⟨⟨7696959696658, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7696959696658 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 815600 (mod 8388608): B = 7696969133842 (mod 79164837199872), clock 43, endpoint 9153270155 + 94143178827 z. -/
def route1010 : Chain :=
  ⟨⟨7696969133842, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7696969133842 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 816109 (mod 8388608): B = 7701772660498 (mod 79164837199872), clock 43, endpoint 3052994177 + 31381059609 z. -/
def route1011 : Chain :=
  ⟨⟨7701772660498, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7701772660498 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 816694 (mod 8388608): B = 7707293413138 (mod 79164837199872), clock 43, endpoint 27496643501 + 282429536481 z. -/
def route1012 : Chain :=
  ⟨⟨7707293413138, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7707293413138 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 816883 (mod 8388608): B = 7709077040914 (mod 79164837199872), clock 43, endpoint 27503006795 + 282429536481 z. -/
def route1013 : Chain :=
  ⟨⟨7709077040914, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7709077040914 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 817040 (mod 8388608): B = 7710558678802 (mod 79164837199872), clock 43, endpoint 82524878117 + 847288609443 z. -/
def route1014 : Chain :=
  ⟨⟨7710558678802, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7710558678802 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 817476 (mod 8388608): B = 7714673291026 (mod 79164837199872), clock 43, endpoint 82568916155 + 847288609443 z. -/
def route1015 : Chain :=
  ⟨⟨7714673291026, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7714673291026 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 817534 (mod 8388608): B = 7715220647698 (mod 79164837199872), clock 43, endpoint 82574774426 + 847288609443 z. -/
def route1016 : Chain :=
  ⟨⟨7715220647698, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7715220647698 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 817642 (mod 8388608): B = 7716239863570 (mod 79164837199872), clock 43, endpoint 1019576333 + 10460353203 z. -/
def route1017 : Chain :=
  ⟨⟨7716239863570, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7716239863570 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 818068 (mod 8388608): B = 7720260103954 (mod 79164837199872), clock 43, endpoint 82628710922 + 847288609443 z. -/
def route1018 : Chain :=
  ⟨⟨7720260103954, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7720260103954 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 818347 (mod 8388608): B = 7722893078290 (mod 79164837199872), clock 43, endpoint 82656891227 + 847288609443 z. -/
def route1019 : Chain :=
  ⟨⟨7722893078290, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7722893078290 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 818643 (mod 8388608): B = 7725686484754 (mod 79164837199872), clock 43, endpoint 27562262870 + 282429536481 z. -/
def route1020 : Chain :=
  ⟨⟨7725686484754, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7725686484754 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 818983 (mod 8388608): B = 7728895127314 (mod 79164837199872), clock 43, endpoint 27573710066 + 282429536481 z. -/
def route1021 : Chain :=
  ⟨⟨7728895127314, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7728895127314 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 818996 (mod 8388608): B = 7729017810706 (mod 79164837199872), clock 43, endpoint 82722443258 + 847288609443 z. -/
def route1022 : Chain :=
  ⟨⟨7729017810706, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7729017810706 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 819014 (mod 8388608): B = 7729187680018 (mod 79164837199872), clock 43, endpoint 27574753781 + 282429536481 z. -/
def route1023 : Chain :=
  ⟨⟨7729187680018, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7729187680018 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 819420 (mod 8388608): B = 7733019176722 (mod 79164837199872), clock 43, endpoint 27588423080 + 282429536481 z. -/
def route1024 : Chain :=
  ⟨⟨7733019176722, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7733019176722 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 819652 (mod 8388608): B = 7735208603410 (mod 79164837199872), clock 43, endpoint 27596234108 + 282429536481 z. -/
def route1025 : Chain :=
  ⟨⟨7735208603410, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7735208603410 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 819777 (mod 8388608): B = 7736388251410 (mod 79164837199872), clock 43, endpoint 9200147546 + 94143178827 z. -/
def route1026 : Chain :=
  ⟨⟨7736388251410, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7736388251410 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 819966 (mod 8388608): B = 7738171879186 (mod 79164837199872), clock 43, endpoint 27606805931 + 282429536481 z. -/
def route1027 : Chain :=
  ⟨⟨7738171879186, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7738171879186 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 819967 (mod 8388608): B = 7738181316370 (mod 79164837199872), clock 43, endpoint 27606839600 + 282429536481 z. -/
def route1028 : Chain :=
  ⟨⟨7738181316370, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7738181316370 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 820018 (mod 8388608): B = 7738662612754 (mod 79164837199872), clock 43, endpoint 82825670036 + 847288609443 z. -/
def route1029 : Chain :=
  ⟨⟨7738662612754, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7738662612754 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 820284 (mod 8388608): B = 7741172903698 (mod 79164837199872), clock 43, endpoint 82852537277 + 847288609443 z. -/
def route1030 : Chain :=
  ⟨⟨7741172903698, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7741172903698 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 820538 (mod 8388608): B = 7743569948434 (mod 79164837199872), clock 43, endpoint 27626064155 + 282429536481 z. -/
def route1031 : Chain :=
  ⟨⟨7743569948434, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7743569948434 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 820846 (mod 8388608): B = 7746476601106 (mod 79164837199872), clock 43, endpoint 82909301903 + 847288609443 z. -/
def route1032 : Chain :=
  ⟨⟨7746476601106, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7746476601106 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 821080 (mod 8388608): B = 7748684902162 (mod 79164837199872), clock 43, endpoint 27644312333 + 282429536481 z. -/
def route1033 : Chain :=
  ⟨⟨7748684902162, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7748684902162 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 821227 (mod 8388608): B = 7750072168210 (mod 79164837199872), clock 43, endpoint 3072140174 + 31381059609 z. -/
def route1034 : Chain :=
  ⟨⟨7750072168210, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7750072168210 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 821289 (mod 8388608): B = 7750657273618 (mod 79164837199872), clock 43, endpoint 27651348992 + 282429536481 z. -/
def route1035 : Chain :=
  ⟨⟨7750657273618, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7750657273618 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 821304 (mod 8388608): B = 7750798831378 (mod 79164837199872), clock 43, endpoint 27651854015 + 282429536481 z. -/
def route1036 : Chain :=
  ⟨⟨7750798831378, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7750798831378 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 821344 (mod 8388608): B = 7751176318738 (mod 79164837199872), clock 43, endpoint 9217733582 + 94143178827 z. -/
def route1037 : Chain :=
  ⟨⟨7751176318738, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7751176318738 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 821819 (mod 8388608): B = 7755658981138 (mod 79164837199872), clock 43, endpoint 3074354795 + 31381059609 z. -/
def route1038 : Chain :=
  ⟨⟨7755658981138, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7755658981138 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 822066 (mod 8388608): B = 7757989965586 (mod 79164837199872), clock 43, endpoint 27677509202 + 282429536481 z. -/
def route1039 : Chain :=
  ⟨⟨7757989965586, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7757989965586 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 822112 (mod 8388608): B = 7758424076050 (mod 79164837199872), clock 43, endpoint 9226352648 + 94143178827 z. -/
def route1040 : Chain :=
  ⟨⟨7758424076050, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7758424076050 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 822164 (mod 8388608): B = 7758914809618 (mod 79164837199872), clock 43, endpoint 83042426063 + 847288609443 z. -/
def route1041 : Chain :=
  ⟨⟨7758914809618, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7758914809618 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 822351 (mod 8388608): B = 7760679563026 (mod 79164837199872), clock 43, endpoint 83061313940 + 847288609443 z. -/
def route1042 : Chain :=
  ⟨⟨7760679563026, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7760679563026 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 822621 (mod 8388608): B = 7763227602706 (mod 79164837199872), clock 43, endpoint 3077355008 + 31381059609 z. -/
def route1043 : Chain :=
  ⟨⟨7763227602706, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7763227602706 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 822717 (mod 8388608): B = 7764133572370 (mod 79164837199872), clock 43, endpoint 27699427217 + 282429536481 z. -/
def route1044 : Chain :=
  ⟨⟨7764133572370, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7764133572370 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 822806 (mod 8388608): B = 7764973481746 (mod 79164837199872), clock 43, endpoint 9234141230 + 94143178827 z. -/
def route1045 : Chain :=
  ⟨⟨7764973481746, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7764973481746 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 823037 (mod 8388608): B = 7767153471250 (mod 79164837199872), clock 43, endpoint 1026303743 + 10460353203 z. -/
def route1046 : Chain :=
  ⟨⟨7767153471250, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7767153471250 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 823449 (mod 8388608): B = 7771041591058 (mod 79164837199872), clock 43, endpoint 27724072358 + 282429536481 z. -/
def route1047 : Chain :=
  ⟨⟨7771041591058, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7771041591058 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 823563 (mod 8388608): B = 7772117430034 (mod 79164837199872), clock 43, endpoint 3080878949 + 31381059609 z. -/
def route1048 : Chain :=
  ⟨⟨7772117430034, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7772117430034 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 823620 (mod 8388608): B = 7772655349522 (mod 79164837199872), clock 43, endpoint 249568466600 + 2541865828329 z. -/
def route1049 : Chain :=
  ⟨⟨7772655349522, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7772655349522 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 824318 (mod 8388608): B = 7779242503954 (mod 79164837199872), clock 43, endpoint 27753330044 + 282429536481 z. -/
def route1050 : Chain :=
  ⟨⟨7779242503954, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7779242503954 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 824580 (mod 8388608): B = 7781715046162 (mod 79164837199872), clock 43, endpoint 9254050373 + 94143178827 z. -/
def route1051 : Chain :=
  ⟨⟨7781715046162, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7781715046162 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 824843 (mod 8388608): B = 7784197025554 (mod 79164837199872), clock 43, endpoint 27771005864 + 282429536481 z. -/
def route1052 : Chain :=
  ⟨⟨7784197025554, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7784197025554 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 825661 (mod 8388608): B = 7791916642066 (mod 79164837199872), clock 43, endpoint 9266182157 + 94143178827 z. -/
def route1053 : Chain :=
  ⟨⟨7791916642066, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7791916642066 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 825796 (mod 8388608): B = 7793190661906 (mod 79164837199872), clock 43, endpoint 83409275036 + 847288609443 z. -/
def route1054 : Chain :=
  ⟨⟨7793190661906, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7793190661906 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 825826 (mod 8388608): B = 7793473777426 (mod 79164837199872), clock 43, endpoint 3089344637 + 31381059609 z. -/
def route1055 : Chain :=
  ⟨⟨7793473777426, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7793473777426 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 826027 (mod 8388608): B = 7795370651410 (mod 79164837199872), clock 43, endpoint 27810869042 + 282429536481 z. -/
def route1056 : Chain :=
  ⟨⟨7795370651410, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7795370651410 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 826135 (mod 8388608): B = 7796389867282 (mod 79164837199872), clock 43, endpoint 3090500579 + 31381059609 z. -/
def route1057 : Chain :=
  ⟨⟨7796389867282, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7796389867282 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 826217 (mod 8388608): B = 7797163716370 (mod 79164837199872), clock 43, endpoint 3090807335 + 31381059609 z. -/
def route1058 : Chain :=
  ⟨⟨7797163716370, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7797163716370 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 826845 (mod 8388608): B = 7803090267922 (mod 79164837199872), clock 43, endpoint 9279469883 + 94143178827 z. -/
def route1059 : Chain :=
  ⟨⟨7803090267922, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7803090267922 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 827188 (mod 8388608): B = 7806327222034 (mod 79164837199872), clock 43, endpoint 751948861862 + 7625597484987 z. -/
def route1060 : Chain :=
  ⟨⟨7806327222034, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7806327222034 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 827902 (mod 8388608): B = 7813065371410 (mod 79164837199872), clock 43, endpoint 250865972633 + 2541865828329 z. -/
def route1061 : Chain :=
  ⟨⟨7813065371410, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7813065371410 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 827984 (mod 8388608): B = 7813839220498 (mod 79164837199872), clock 43, endpoint 3097417529 + 31381059609 z. -/
def route1062 : Chain :=
  ⟨⟨7813839220498, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7813839220498 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 828322 (mod 8388608): B = 7817028988690 (mod 79164837199872), clock 43, endpoint 27888137615 + 282429536481 z. -/
def route1063 : Chain :=
  ⟨⟨7817028988690, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7817028988690 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 828860 (mod 8388608): B = 7822106193682 (mod 79164837199872), clock 43, endpoint 83718753356 + 847288609443 z. -/
def route1064 : Chain :=
  ⟨⟨7822106193682, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7822106193682 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 828920 (mod 8388608): B = 7822672424722 (mod 79164837199872), clock 43, endpoint 3100919024 + 31381059609 z. -/
def route1065 : Chain :=
  ⟨⟨7822672424722, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7822672424722 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 828947 (mod 8388608): B = 7822927228690 (mod 79164837199872), clock 43, endpoint 27909180254 + 282429536481 z. -/
def route1066 : Chain :=
  ⟨⟨7822927228690, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7822927228690 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 829095 (mod 8388608): B = 7824323931922 (mod 79164837199872), clock 43, endpoint 3101573684 + 31381059609 z. -/
def route1067 : Chain :=
  ⟨⟨7824323931922, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7824323931922 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 829411 (mod 8388608): B = 7827306082066 (mod 79164837199872), clock 43, endpoint 27924802310 + 282429536481 z. -/
def route1068 : Chain :=
  ⟨⟨7827306082066, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7827306082066 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 829674 (mod 8388608): B = 7829788061458 (mod 79164837199872), clock 43, endpoint 9311219021 + 94143178827 z. -/
def route1069 : Chain :=
  ⟨⟨7829788061458, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7829788061458 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 829993 (mod 8388608): B = 7832798523154 (mod 79164837199872), clock 43, endpoint 27944397218 + 282429536481 z. -/
def route1070 : Chain :=
  ⟨⟨7832798523154, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7832798523154 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 830601 (mod 8388608): B = 7838536331026 (mod 79164837199872), clock 43, endpoint 83894602493 + 847288609443 z. -/
def route1071 : Chain :=
  ⟨⟨7838536331026, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7838536331026 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 831231 (mod 8388608): B = 7844481756946 (mod 79164837199872), clock 43, endpoint 9328692827 + 94143178827 z. -/
def route1072 : Chain :=
  ⟨⟨7844481756946, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7844481756946 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 831488 (mod 8388608): B = 7846907113234 (mod 79164837199872), clock 43, endpoint 27994731212 + 282429536481 z. -/
def route1073 : Chain :=
  ⟨⟨7846907113234, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7846907113234 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 831639 (mod 8388608): B = 7848332128018 (mod 79164837199872), clock 43, endpoint 27999815114 + 282429536481 z. -/
def route1074 : Chain :=
  ⟨⟨7848332128018, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7848332128018 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 832089 (mod 8388608): B = 7852578860818 (mod 79164837199872), clock 43, endpoint 1037591327 + 10460353203 z. -/
def route1075 : Chain :=
  ⟨⟨7852578860818, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7852578860818 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 832205 (mod 8388608): B = 7853673574162 (mod 79164837199872), clock 43, endpoint 84056613995 + 847288609443 z. -/
def route1076 : Chain :=
  ⟨⟨7853673574162, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7853673574162 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 832615 (mod 8388608): B = 7857542819602 (mod 79164837199872), clock 43, endpoint 3114741701 + 31381059609 z. -/
def route1077 : Chain :=
  ⟨⟨7857542819602, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7857542819602 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 832883 (mod 8388608): B = 7860071984914 (mod 79164837199872), clock 43, endpoint 28041698387 + 282429536481 z. -/
def route1078 : Chain :=
  ⟨⟨7860071984914, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7860071984914 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 832935 (mod 8388608): B = 7860562718482 (mod 79164837199872), clock 43, endpoint 9347816378 + 94143178827 z. -/
def route1079 : Chain :=
  ⟨⟨7860562718482, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7860562718482 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 833264 (mod 8388608): B = 7863667552018 (mod 79164837199872), clock 43, endpoint 28054525979 + 282429536481 z. -/
def route1080 : Chain :=
  ⟨⟨7863667552018, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7863667552018 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 833275 (mod 8388608): B = 7863771361042 (mod 79164837199872), clock 43, endpoint 28054896329 + 282429536481 z. -/
def route1081 : Chain :=
  ⟨⟨7863771361042, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7863771361042 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 833752 (mod 8388608): B = 7868272897810 (mod 79164837199872), clock 43, endpoint 28070956073 + 282429536481 z. -/
def route1082 : Chain :=
  ⟨⟨7868272897810, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7868272897810 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 834016 (mod 8388608): B = 7870764314386 (mod 79164837199872), clock 43, endpoint 9359948162 + 94143178827 z. -/
def route1083 : Chain :=
  ⟨⟨7870764314386, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7870764314386 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 834503 (mod 8388608): B = 7875360222994 (mod 79164837199872), clock 43, endpoint 9365413637 + 94143178827 z. -/
def route1084 : Chain :=
  ⟨⟨7875360222994, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7875360222994 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 834756 (mod 8388608): B = 7877747830546 (mod 79164837199872), clock 43, endpoint 252942830720 + 2541865828329 z. -/
def route1085 : Chain :=
  ⟨⟨7877747830546, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7877747830546 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 834850 (mod 8388608): B = 7878634925842 (mod 79164837199872), clock 43, endpoint 84323771354 + 847288609443 z. -/
def route1086 : Chain :=
  ⟨⟨7878634925842, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7878634925842 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 834935 (mod 8388608): B = 7879437086482 (mod 79164837199872), clock 43, endpoint 28110785582 + 282429536481 z. -/
def route1087 : Chain :=
  ⟨⟨7879437086482, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7879437086482 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 835050 (mod 8388608): B = 7880522362642 (mod 79164837199872), clock 43, endpoint 3123850826 + 31381059609 z. -/
def route1088 : Chain :=
  ⟨⟨7880522362642, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7880522362642 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 835512 (mod 8388608): B = 7884882341650 (mod 79164837199872), clock 43, endpoint 9376737383 + 94143178827 z. -/
def route1089 : Chain :=
  ⟨⟨7884882341650, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7884882341650 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 835679 (mod 8388608): B = 7886458351378 (mod 79164837199872), clock 43, endpoint 1042067954 + 10460353203 z. -/
def route1090 : Chain :=
  ⟨⟨7886458351378, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7886458351378 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 835755 (mod 8388608): B = 7887175577362 (mod 79164837199872), clock 43, endpoint 9379464509 + 94143178827 z. -/
def route1091 : Chain :=
  ⟨⟨7887175577362, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7887175577362 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 836606 (mod 8388608): B = 7895206620946 (mod 79164837199872), clock 43, endpoint 28167045185 + 282429536481 z. -/
def route1092 : Chain :=
  ⟨⟨7895206620946, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7895206620946 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 836756 (mod 8388608): B = 7896622198546 (mod 79164837199872), clock 43, endpoint 28172095418 + 282429536481 z. -/
def route1093 : Chain :=
  ⟨⟨7896622198546, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7896622198546 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 836858 (mod 8388608): B = 7897584791314 (mod 79164837199872), clock 43, endpoint 3130614398 + 31381059609 z. -/
def route1094 : Chain :=
  ⟨⟨7897584791314, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7897584791314 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 837755 (mod 8388608): B = 7906049945362 (mod 79164837199872), clock 43, endpoint 28205729975 + 282429536481 z. -/
def route1095 : Chain :=
  ⟨⟨7906049945362, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7906049945362 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 837772 (mod 8388608): B = 7906210377490 (mod 79164837199872), clock 43, endpoint 84618907004 + 847288609443 z. -/
def route1096 : Chain :=
  ⟨⟨7906210377490, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7906210377490 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 837843 (mod 8388608): B = 7906880417554 (mod 79164837199872), clock 43, endpoint 9402897593 + 94143178827 z. -/
def route1097 : Chain :=
  ⟨⟨7906880417554, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7906880417554 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 838911 (mod 8388608): B = 7916959330066 (mod 79164837199872), clock 43, endpoint 3138294494 + 31381059609 z. -/
def route1098 : Chain :=
  ⟨⟨7916959330066, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7916959330066 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 838946 (mod 8388608): B = 7917289631506 (mod 79164837199872), clock 43, endpoint 3138425426 + 31381059609 z. -/
def route1099 : Chain :=
  ⟨⟨7917289631506, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7917289631506 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 839201 (mod 8388608): B = 7919696113426 (mod 79164837199872), clock 43, endpoint 9418138076 + 94143178827 z. -/
def route1100 : Chain :=
  ⟨⟨7919696113426, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7919696113426 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 839727 (mod 8388608): B = 7924660072210 (mod 79164837199872), clock 43, endpoint 1047115694 + 10460353203 z. -/
def route1101 : Chain :=
  ⟨⟨7924660072210, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7924660072210 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 839990 (mod 8388608): B = 7927142051602 (mod 79164837199872), clock 43, endpoint 3142330940 + 31381059609 z. -/
def route1102 : Chain :=
  ⟨⟨7927142051602, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7927142051602 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 840029 (mod 8388608): B = 7927510101778 (mod 79164837199872), clock 43, endpoint 28282291517 + 282429536481 z. -/
def route1103 : Chain :=
  ⟨⟨7927510101778, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7927510101778 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 840040 (mod 8388608): B = 7927613910802 (mod 79164837199872), clock 43, endpoint 28282661867 + 282429536481 z. -/
def route1104 : Chain :=
  ⟨⟨7927613910802, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7927613910802 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 840176 (mod 8388608): B = 7928897367826 (mod 79164837199872), clock 43, endpoint 9429080249 + 94143178827 z. -/
def route1105 : Chain :=
  ⟨⟨7928897367826, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7928897367826 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 840227 (mod 8388608): B = 7929378664210 (mod 79164837199872), clock 43, endpoint 84866873474 + 847288609443 z. -/
def route1106 : Chain :=
  ⟨⟨7929378664210, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7929378664210 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 840494 (mod 8388608): B = 7931898392338 (mod 79164837199872), clock 43, endpoint 84893841722 + 847288609443 z. -/
def route1107 : Chain :=
  ⟨⟨7931898392338, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7931898392338 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 840851 (mod 8388608): B = 7935267467026 (mod 79164837199872), clock 43, endpoint 84929900390 + 847288609443 z. -/
def route1108 : Chain :=
  ⟨⟨7935267467026, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7935267467026 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 840941 (mod 8388608): B = 7936116813586 (mod 79164837199872), clock 43, endpoint 3145888550 + 31381059609 z. -/
def route1109 : Chain :=
  ⟨⟨7936116813586, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7936116813586 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 840993 (mod 8388608): B = 7936607547154 (mod 79164837199872), clock 43, endpoint 28314747686 + 282429536481 z. -/
def route1110 : Chain :=
  ⟨⟨7936607547154, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7936607547154 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 841038 (mod 8388608): B = 7937032220434 (mod 79164837199872), clock 43, endpoint 28316262755 + 282429536481 z. -/
def route1111 : Chain :=
  ⟨⟨7937032220434, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7937032220434 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 841584 (mod 8388608): B = 7942184922898 (mod 79164837199872), clock 43, endpoint 28334645606 + 282429536481 z. -/
def route1112 : Chain :=
  ⟨⟨7942184922898, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7942184922898 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 841591 (mod 8388608): B = 7942250983186 (mod 79164837199872), clock 43, endpoint 3148320143 + 31381059609 z. -/
def route1113 : Chain :=
  ⟨⟨7942250983186, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7942250983186 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 841642 (mod 8388608): B = 7942732279570 (mod 79164837199872), clock 43, endpoint 28336598363 + 282429536481 z. -/
def route1114 : Chain :=
  ⟨⟨7942732279570, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7942732279570 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 841756 (mod 8388608): B = 7943808118546 (mod 79164837199872), clock 43, endpoint 85021309619 + 847288609443 z. -/
def route1115 : Chain :=
  ⟨⟨7943808118546, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7943808118546 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 841776 (mod 8388608): B = 7943996862226 (mod 79164837199872), clock 43, endpoint 255069989138 + 2541865828329 z. -/
def route1116 : Chain :=
  ⟨⟨7943996862226, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7943996862226 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 841801 (mod 8388608): B = 7944232791826 (mod 79164837199872), clock 43, endpoint 3149105735 + 31381059609 z. -/
def route1117 : Chain :=
  ⟨⟨7944232791826, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7944232791826 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 841951 (mod 8388608): B = 7945648369426 (mod 79164837199872), clock 43, endpoint 9449000615 + 94143178827 z. -/
def route1118 : Chain :=
  ⟨⟨7945648369426, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7945648369426 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 842068 (mod 8388608): B = 7946752519954 (mod 79164837199872), clock 43, endpoint 85052823077 + 847288609443 z. -/
def route1119 : Chain :=
  ⟨⟨7946752519954, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7946752519954 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 842071 (mod 8388608): B = 7946780831506 (mod 79164837199872), clock 43, endpoint 28351042031 + 282429536481 z. -/
def route1120 : Chain :=
  ⟨⟨7946780831506, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7946780831506 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 842266 (mod 8388608): B = 7948621082386 (mod 79164837199872), clock 43, endpoint 9452535779 + 94143178827 z. -/
def route1121 : Chain :=
  ⟨⟨7948621082386, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7948621082386 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 842281 (mod 8388608): B = 7948762640146 (mod 79164837199872), clock 43, endpoint 28358112359 + 282429536481 z. -/
def route1122 : Chain :=
  ⟨⟨7948762640146, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7948762640146 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 842500 (mod 8388608): B = 7950829383442 (mod 79164837199872), clock 43, endpoint 28365485699 + 282429536481 z. -/
def route1123 : Chain :=
  ⟨⟨7950829383442, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7950829383442 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 842746 (mod 8388608): B = 7953150930706 (mod 79164837199872), clock 43, endpoint 3152640899 + 31381059609 z. -/
def route1124 : Chain :=
  ⟨⟨7953150930706, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7953150930706 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 842938 (mod 8388608): B = 7954962870034 (mod 79164837199872), clock 43, endpoint 9460077461 + 94143178827 z. -/
def route1125 : Chain :=
  ⟨⟨7954962870034, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7954962870034 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 843518 (mod 8388608): B = 7960436436754 (mod 79164837199872), clock 43, endpoint 9466586651 + 94143178827 z. -/
def route1126 : Chain :=
  ⟨⟨7960436436754, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7960436436754 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 843788 (mod 8388608): B = 7962984476434 (mod 79164837199872), clock 43, endpoint 28408850372 + 282429536481 z. -/
def route1127 : Chain :=
  ⟨⟨7962984476434, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7962984476434 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 843794 (mod 8388608): B = 7963041099538 (mod 79164837199872), clock 43, endpoint 85227157145 + 847288609443 z. -/
def route1128 : Chain :=
  ⟨⟨7963041099538, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7963041099538 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 844926 (mod 8388608): B = 7973723991826 (mod 79164837199872), clock 43, endpoint 28447164812 + 282429536481 z. -/
def route1129 : Chain :=
  ⟨⟨7973723991826, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7973723991826 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 845038 (mod 8388608): B = 7974780956434 (mod 79164837199872), clock 43, endpoint 3161215073 + 31381059609 z. -/
def route1130 : Chain :=
  ⟨⟨7974780956434, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7974780956434 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 845401 (mod 8388608): B = 7978206654226 (mod 79164837199872), clock 43, endpoint 9487719074 + 94143178827 z. -/
def route1131 : Chain :=
  ⟨⟨7978206654226, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7978206654226 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 845459 (mod 8388608): B = 7978754010898 (mod 79164837199872), clock 43, endpoint 28465109975 + 282429536481 z. -/
def route1132 : Chain :=
  ⟨⟨7978754010898, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7978754010898 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 845571 (mod 8388608): B = 7979810975506 (mod 79164837199872), clock 43, endpoint 9489626939 + 94143178827 z. -/
def route1133 : Chain :=
  ⟨⟨7979810975506, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7979810975506 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 845821 (mod 8388608): B = 7982170271506 (mod 79164837199872), clock 43, endpoint 9492432626 + 94143178827 z. -/
def route1134 : Chain :=
  ⟨⟨7982170271506, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7982170271506 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 845940 (mod 8388608): B = 7983293296402 (mod 79164837199872), clock 43, endpoint 85443913172 + 847288609443 z. -/
def route1135 : Chain :=
  ⟨⟨7983293296402, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7983293296402 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 846040 (mod 8388608): B = 7984237014802 (mod 79164837199872), clock 43, endpoint 28484671214 + 282429536481 z. -/
def route1136 : Chain :=
  ⟨⟨7984237014802, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7984237014802 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 846146 (mod 8388608): B = 7985237356306 (mod 79164837199872), clock 43, endpoint 28488240047 + 282429536481 z. -/
def route1137 : Chain :=
  ⟨⟨7985237356306, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7985237356306 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 846239 (mod 8388608): B = 7986115014418 (mod 79164837199872), clock 43, endpoint 1055235971 + 10460353203 z. -/
def route1138 : Chain :=
  ⟨⟨7986115014418, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7986115014418 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 846335 (mod 8388608): B = 7987020984082 (mod 79164837199872), clock 43, endpoint 85483810019 + 847288609443 z. -/
def route1139 : Chain :=
  ⟨⟨7987020984082, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7987020984082 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 846738 (mod 8388608): B = 7990824169234 (mod 79164837199872), clock 43, endpoint 28508171636 + 282429536481 z. -/
def route1140 : Chain :=
  ⟨⟨7990824169234, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7990824169234 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 846755 (mod 8388608): B = 7990984601362 (mod 79164837199872), clock 43, endpoint 9502914665 + 94143178827 z. -/
def route1141 : Chain :=
  ⟨⟨7990984601362, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7990984601362 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 846817 (mod 8388608): B = 7991569706770 (mod 79164837199872), clock 43, endpoint 28510831424 + 282429536481 z. -/
def route1142 : Chain :=
  ⟨⟨7991569706770, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7991569706770 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 847371 (mod 8388608): B = 7996797906706 (mod 79164837199872), clock 43, endpoint 3169942625 + 31381059609 z. -/
def route1143 : Chain :=
  ⟨⟨7996797906706, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7996797906706 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 847521 (mod 8388608): B = 7998213484306 (mod 79164837199872), clock 43, endpoint 9511511285 + 94143178827 z. -/
def route1144 : Chain :=
  ⟨⟨7998213484306, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7998213484306 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 847597 (mod 8388608): B = 7998930710290 (mod 79164837199872), clock 43, endpoint 9512364215 + 94143178827 z. -/
def route1145 : Chain :=
  ⟨⟨7998930710290, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7998930710290 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 848035 (mod 8388608): B = 8003064196882 (mod 79164837199872), clock 43, endpoint 28551839321 + 282429536481 z. -/
def route1146 : Chain :=
  ⟨⟨8003064196882, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8003064196882 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 848113 (mod 8388608): B = 8003800297234 (mod 79164837199872), clock 43, endpoint 85663396334 + 847288609443 z. -/
def route1147 : Chain :=
  ⟨⟨8003800297234, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8003800297234 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 848740 (mod 8388608): B = 8009717411602 (mod 79164837199872), clock 43, endpoint 9525191807 + 94143178827 z. -/
def route1148 : Chain :=
  ⟨⟨8009717411602, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8009717411602 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 848801 (mod 8388608): B = 8010293079826 (mod 79164837199872), clock 43, endpoint 28577629181 + 282429536481 z. -/
def route1149 : Chain :=
  ⟨⟨8010293079826, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8010293079826 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 848861 (mod 8388608): B = 8010859310866 (mod 79164837199872), clock 43, endpoint 28579649276 + 282429536481 z. -/
def route1150 : Chain :=
  ⟨⟨8010859310866, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8010859310866 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 848862 (mod 8388608): B = 8010868748050 (mod 79164837199872), clock 43, endpoint 257217146480 + 2541865828329 z. -/
def route1151 : Chain :=
  ⟨⟨8010868748050, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8010868748050 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 848937 (mod 8388608): B = 8011576536850 (mod 79164837199872), clock 43, endpoint 3175800896 + 31381059609 z. -/
def route1152 : Chain :=
  ⟨⟨8011576536850, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8011576536850 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 849630 (mod 8388608): B = 8018116505362 (mod 79164837199872), clock 43, endpoint 85816620416 + 847288609443 z. -/
def route1153 : Chain :=
  ⟨⟨8018116505362, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8018116505362 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 850690 (mod 8388608): B = 8028119920402 (mod 79164837199872), clock 43, endpoint 3182358719 + 31381059609 z. -/
def route1154 : Chain :=
  ⟨⟨8028119920402, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8028119920402 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 850923 (mod 8388608): B = 8030318784274 (mod 79164837199872), clock 43, endpoint 3183230351 + 31381059609 z. -/
def route1155 : Chain :=
  ⟨⟨8030318784274, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8030318784274 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 851559 (mod 8388608): B = 8036320833298 (mod 79164837199872), clock 43, endpoint 3185609573 + 31381059609 z. -/
def route1156 : Chain :=
  ⟨⟨8036320833298, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8036320833298 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 851667 (mod 8388608): B = 8037340049170 (mod 79164837199872), clock 43, endpoint 28674122312 + 282429536481 z. -/
def route1157 : Chain :=
  ⟨⟨8037340049170, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8037340049170 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 851687 (mod 8388608): B = 8037528792850 (mod 79164837199872), clock 43, endpoint 3186088409 + 31381059609 z. -/
def route1158 : Chain :=
  ⟨⟨8037528792850, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8037528792850 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 852143 (mod 8388608): B = 8041832148754 (mod 79164837199872), clock 43, endpoint 3187794266 + 31381059609 z. -/
def route1159 : Chain :=
  ⟨⟨8041832148754, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8041832148754 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 852209 (mod 8388608): B = 8042455002898 (mod 79164837199872), clock 43, endpoint 3188041166 + 31381059609 z. -/
def route1160 : Chain :=
  ⟨⟨8042455002898, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042455002898 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 852251 (mod 8388608): B = 8042851364626 (mod 79164837199872), clock 43, endpoint 28693784555 + 282429536481 z. -/
def route1161 : Chain :=
  ⟨⟨8042851364626, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8042851364626 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 852395 (mod 8388608): B = 8044210319122 (mod 79164837199872), clock 43, endpoint 9566210927 + 94143178827 z. -/
def route1162 : Chain :=
  ⟨⟨8044210319122, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8044210319122 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 852464 (mod 8388608): B = 8044861484818 (mod 79164837199872), clock 43, endpoint 9566985296 + 94143178827 z. -/
def route1163 : Chain :=
  ⟨⟨8044861484818, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8044861484818 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 852624 (mod 8388608): B = 8046371434258 (mod 79164837199872), clock 43, endpoint 86119028408 + 847288609443 z. -/
def route1164 : Chain :=
  ⟨⟨8046371434258, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8046371434258 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 852828 (mod 8388608): B = 8048296619794 (mod 79164837199872), clock 43, endpoint 28713211121 + 282429536481 z. -/
def route1165 : Chain :=
  ⟨⟨8048296619794, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8048296619794 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 852882 (mod 8388608): B = 8048806227730 (mod 79164837199872), clock 43, endpoint 9571676402 + 94143178827 z. -/
def route1166 : Chain :=
  ⟨⟨8048806227730, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8048806227730 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 852989 (mod 8388608): B = 8049816006418 (mod 79164837199872), clock 43, endpoint 9572877236 + 94143178827 z. -/
def route1167 : Chain :=
  ⟨⟨8049816006418, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8049816006418 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 853664 (mod 8388608): B = 8056186105618 (mod 79164837199872), clock 43, endpoint 28741357757 + 282429536481 z. -/
def route1168 : Chain :=
  ⟨⟨8056186105618, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8056186105618 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 853769 (mod 8388608): B = 8057177009938 (mod 79164837199872), clock 43, endpoint 28744892921 + 282429536481 z. -/
def route1169 : Chain :=
  ⟨⟨8057177009938, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8057177009938 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 853858 (mod 8388608): B = 8058016919314 (mod 79164837199872), clock 43, endpoint 9582629798 + 94143178827 z. -/
def route1170 : Chain :=
  ⟨⟨8058016919314, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8058016919314 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 854232 (mod 8388608): B = 8061546426130 (mod 79164837199872), clock 43, endpoint 28760481308 + 282429536481 z. -/
def route1171 : Chain :=
  ⟨⟨8061546426130, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8061546426130 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 854361 (mod 8388608): B = 8062763822866 (mod 79164837199872), clock 43, endpoint 28764824510 + 282429536481 z. -/
def route1172 : Chain :=
  ⟨⟨8062763822866, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8062763822866 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 854425 (mod 8388608): B = 8063367802642 (mod 79164837199872), clock 43, endpoint 9588993092 + 94143178827 z. -/
def route1173 : Chain :=
  ⟨⟨8063367802642, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8063367802642 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 854587 (mod 8388608): B = 8064896626450 (mod 79164837199872), clock 43, endpoint 86317300586 + 847288609443 z. -/
def route1174 : Chain :=
  ⟨⟨8064896626450, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8064896626450 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 855780 (mod 8388608): B = 8076155186962 (mod 79164837199872), clock 43, endpoint 86437799156 + 847288609443 z. -/
def route1175 : Chain :=
  ⟨⟨8076155186962, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8076155186962 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 855927 (mod 8388608): B = 8077542453010 (mod 79164837199872), clock 43, endpoint 28817548949 + 282429536481 z. -/
def route1176 : Chain :=
  ⟨⟨8077542453010, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8077542453010 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 855972 (mod 8388608): B = 8077967126290 (mod 79164837199872), clock 43, endpoint 28819064018 + 282429536481 z. -/
def route1177 : Chain :=
  ⟨⟨8077967126290, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8077967126290 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 856398 (mod 8388608): B = 8081987366674 (mod 79164837199872), clock 43, endpoint 9611135561 + 94143178827 z. -/
def route1178 : Chain :=
  ⟨⟨8081987366674, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8081987366674 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 856836 (mod 8388608): B = 8086120853266 (mod 79164837199872), clock 43, endpoint 86544460091 + 847288609443 z. -/
def route1179 : Chain :=
  ⟨⟨8086120853266, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8086120853266 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 856877 (mod 8388608): B = 8086507777810 (mod 79164837199872), clock 43, endpoint 1068501251 + 10460353203 z. -/
def route1180 : Chain :=
  ⟨⟨8086507777810, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8086507777810 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 857755 (mod 8388608): B = 8094793625362 (mod 79164837199872), clock 43, endpoint 9626364821 + 94143178827 z. -/
def route1181 : Chain :=
  ⟨⟨8094793625362, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8094793625362 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 857950 (mod 8388608): B = 8096633876242 (mod 79164837199872), clock 43, endpoint 86656979297 + 847288609443 z. -/
def route1182 : Chain :=
  ⟨⟨8096633876242, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8096633876242 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 858223 (mod 8388608): B = 8099210227474 (mod 79164837199872), clock 43, endpoint 3210539024 + 31381059609 z. -/
def route1183 : Chain :=
  ⟨⟨8099210227474, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8099210227474 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 858236 (mod 8388608): B = 8099332910866 (mod 79164837199872), clock 43, endpoint 86685866633 + 847288609443 z. -/
def route1184 : Chain :=
  ⟨⟨8099332910866, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8099332910866 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 859409 (mod 8388608): B = 8110402727698 (mod 79164837199872), clock 43, endpoint 28934781707 + 282429536481 z. -/
def route1185 : Chain :=
  ⟨⟨8110402727698, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8110402727698 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 859485 (mod 8388608): B = 8111119953682 (mod 79164837199872), clock 43, endpoint 3215260055 + 31381059609 z. -/
def route1186 : Chain :=
  ⟨⟨8111119953682, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8111119953682 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 859837 (mod 8388608): B = 8114441842450 (mod 79164837199872), clock 43, endpoint 28949191706 + 282429536481 z. -/
def route1187 : Chain :=
  ⟨⟨8114441842450, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8114441842450 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 860001 (mod 8388608): B = 8115989540626 (mod 79164837199872), clock 43, endpoint 28954713296 + 282429536481 z. -/
def route1188 : Chain :=
  ⟨⟨8115989540626, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8115989540626 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 860080 (mod 8388608): B = 8116735078162 (mod 79164837199872), clock 43, endpoint 28957373084 + 282429536481 z. -/
def route1189 : Chain :=
  ⟨⟨8116735078162, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8116735078162 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 860115 (mod 8388608): B = 8117065379602 (mod 79164837199872), clock 43, endpoint 28958551472 + 282429536481 z. -/
def route1190 : Chain :=
  ⟨⟨8117065379602, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8117065379602 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 860904 (mod 8388608): B = 8124511317778 (mod 79164837199872), clock 43, endpoint 28985115701 + 282429536481 z. -/
def route1191 : Chain :=
  ⟨⟨8124511317778, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8124511317778 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 861080 (mod 8388608): B = 8126172262162 (mod 79164837199872), clock 43, endpoint 28991041310 + 282429536481 z. -/
def route1192 : Chain :=
  ⟨⟨8126172262162, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8126172262162 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 861507 (mod 8388608): B = 8130201939730 (mod 79164837199872), clock 43, endpoint 29005417640 + 282429536481 z. -/
def route1193 : Chain :=
  ⟨⟨8130201939730, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8130201939730 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 861901 (mod 8388608): B = 8133920190226 (mod 79164837199872), clock 43, endpoint 9672894308 + 94143178827 z. -/
def route1194 : Chain :=
  ⟨⟨8133920190226, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8133920190226 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 862178 (mod 8388608): B = 8136534290194 (mod 79164837199872), clock 43, endpoint 9676003007 + 94143178827 z. -/
def route1195 : Chain :=
  ⟨⟨8136534290194, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8136534290194 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 862205 (mod 8388608): B = 8136789094162 (mod 79164837199872), clock 43, endpoint 1075145114 + 10460353203 z. -/
def route1196 : Chain :=
  ⟨⟨8136789094162, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8136789094162 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 863191 (mod 8388608): B = 8146094157586 (mod 79164837199872), clock 43, endpoint 87186344789 + 847288609443 z. -/
def route1197 : Chain :=
  ⟨⟨8146094157586, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8146094157586 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 863209 (mod 8388608): B = 8146264026898 (mod 79164837199872), clock 43, endpoint 29062720964 + 282429536481 z. -/
def route1198 : Chain :=
  ⟨⟨8146264026898, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8146264026898 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 863387 (mod 8388608): B = 8147943845650 (mod 79164837199872), clock 43, endpoint 29068713902 + 282429536481 z. -/
def route1199 : Chain :=
  ⟨⟨8147943845650, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8147943845650 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 863574 (mod 8388608): B = 8149708599058 (mod 79164837199872), clock 43, endpoint 87225029579 + 847288609443 z. -/
def route1200 : Chain :=
  ⟨⟨8149708599058, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8149708599058 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 863906 (mod 8388608): B = 8152841744146 (mod 79164837199872), clock 43, endpoint 3231798635 + 31381059609 z. -/
def route1201 : Chain :=
  ⟨⟨8152841744146, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8152841744146 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 863979 (mod 8388608): B = 8153530658578 (mod 79164837199872), clock 43, endpoint 29088645491 + 282429536481 z. -/
def route1202 : Chain :=
  ⟨⟨8153530658578, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8153530658578 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 864019 (mod 8388608): B = 8153908145938 (mod 79164837199872), clock 43, endpoint 87269976659 + 847288609443 z. -/
def route1203 : Chain :=
  ⟨⟨8153908145938, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8153908145938 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 864186 (mod 8388608): B = 8155484155666 (mod 79164837199872), clock 43, endpoint 3232846091 + 31381059609 z. -/
def route1204 : Chain :=
  ⟨⟨8155484155666, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8155484155666 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 864211 (mod 8388608): B = 8155720085266 (mod 79164837199872), clock 43, endpoint 29096456519 + 282429536481 z. -/
def route1205 : Chain :=
  ⟨⟨8155720085266, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8155720085266 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 864269 (mod 8388608): B = 8156267441938 (mod 79164837199872), clock 43, endpoint 9699469760 + 94143178827 z. -/
def route1206 : Chain :=
  ⟨⟨8156267441938, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8156267441938 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 864474 (mod 8388608): B = 8158202064658 (mod 79164837199872), clock 43, endpoint 9701770421 + 94143178827 z. -/
def route1207 : Chain :=
  ⟨⟨8158202064658, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8158202064658 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 864546 (mod 8388608): B = 8158881541906 (mod 79164837199872), clock 43, endpoint 9702578459 + 94143178827 z. -/
def route1208 : Chain :=
  ⟨⟨8158881541906, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8158881541906 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 865776 (mod 8388608): B = 8170489278226 (mod 79164837199872), clock 43, endpoint 87447441869 + 847288609443 z. -/
def route1209 : Chain :=
  ⟨⟨8170489278226, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8170489278226 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 866145 (mod 8388608): B = 8173971599122 (mod 79164837199872), clock 43, endpoint 9720523622 + 94143178827 z. -/
def route1210 : Chain :=
  ⟨⟨8173971599122, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8173971599122 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 866320 (mod 8388608): B = 8175623106322 (mod 79164837199872), clock 43, endpoint 87502388411 + 847288609443 z. -/
def route1211 : Chain :=
  ⟨⟨8175623106322, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8175623106322 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 866491 (mod 8388608): B = 8177236864786 (mod 79164837199872), clock 43, endpoint 87519660212 + 847288609443 z. -/
def route1212 : Chain :=
  ⟨⟨8177236864786, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8177236864786 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 866866 (mod 8388608): B = 8180775808786 (mod 79164837199872), clock 43, endpoint 3242871740 + 31381059609 z. -/
def route1213 : Chain :=
  ⟨⟨8180775808786, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8180775808786 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 866926 (mod 8388608): B = 8181342039826 (mod 79164837199872), clock 43, endpoint 29187865748 + 282429536481 z. -/
def route1214 : Chain :=
  ⟨⟨8181342039826, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8181342039826 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 867101 (mod 8388608): B = 8182993547026 (mod 79164837199872), clock 43, endpoint 29193757688 + 282429536481 z. -/
def route1215 : Chain :=
  ⟨⟨8182993547026, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8182993547026 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 867204 (mod 8388608): B = 8183965576978 (mod 79164837199872), clock 43, endpoint 262775029628 + 2541865828329 z. -/
def route1216 : Chain :=
  ⟨⟨8183965576978, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8183965576978 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 867229 (mod 8388608): B = 8184201506578 (mod 79164837199872), clock 43, endpoint 9732689075 + 94143178827 z. -/
def route1217 : Chain :=
  ⟨⟨8184201506578, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8184201506578 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 867805 (mod 8388608): B = 8189637324562 (mod 79164837199872), clock 43, endpoint 3246384458 + 31381059609 z. -/
def route1218 : Chain :=
  ⟨⟨8189637324562, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8189637324562 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 868168 (mod 8388608): B = 8193063022354 (mod 79164837199872), clock 43, endpoint 29229681683 + 282429536481 z. -/
def route1219 : Chain :=
  ⟨⟨8193063022354, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8193063022354 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 868397 (mod 8388608): B = 8195224137490 (mod 79164837199872), clock 43, endpoint 3248599079 + 31381059609 z. -/
def route1220 : Chain :=
  ⟨⟨8195224137490, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8195224137490 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 868475 (mod 8388608): B = 8195960237842 (mod 79164837199872), clock 43, endpoint 87720053483 + 847288609443 z. -/
def route1221 : Chain :=
  ⟨⟨8195960237842, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8195960237842 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 868539 (mod 8388608): B = 8196564217618 (mod 79164837199872), clock 43, endpoint 29242172594 + 282429536481 z. -/
def route1222 : Chain :=
  ⟨⟨8196564217618, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8196564217618 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 868598 (mod 8388608): B = 8197121011474 (mod 79164837199872), clock 43, endpoint 29244159020 + 282429536481 z. -/
def route1223 : Chain :=
  ⟨⟨8197121011474, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8197121011474 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 869581 (mod 8388608): B = 8206397763346 (mod 79164837199872), clock 43, endpoint 3253028321 + 31381059609 z. -/
def route1224 : Chain :=
  ⟨⟨8206397763346, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8206397763346 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 870186 (mod 8388608): B = 8212107259666 (mod 79164837199872), clock 43, endpoint 9765874721 + 94143178827 z. -/
def route1225 : Chain :=
  ⟨⟨8212107259666, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8212107259666 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 870320 (mod 8388608): B = 8213371842322 (mod 79164837199872), clock 43, endpoint 87906407105 + 847288609443 z. -/
def route1226 : Chain :=
  ⟨⟨8213371842322, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8213371842322 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 870623 (mod 8388608): B = 8216231309074 (mod 79164837199872), clock 43, endpoint 87937011521 + 847288609443 z. -/
def route1227 : Chain :=
  ⟨⟨8216231309074, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8216231309074 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 870896 (mod 8388608): B = 8218807660306 (mod 79164837199872), clock 43, endpoint 29321528600 + 282429536481 z. -/
def route1228 : Chain :=
  ⟨⟨8218807660306, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8218807660306 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 870937 (mod 8388608): B = 8219194584850 (mod 79164837199872), clock 43, endpoint 3258101000 + 31381059609 z. -/
def route1229 : Chain :=
  ⟨⟨8219194584850, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8219194584850 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 870964 (mod 8388608): B = 8219449388818 (mod 79164837199872), clock 43, endpoint 29323818038 + 282429536481 z. -/
def route1230 : Chain :=
  ⟨⟨8219449388818, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8219449388818 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 871123 (mod 8388608): B = 8220949901074 (mod 79164837199872), clock 43, endpoint 9776390429 + 94143178827 z. -/
def route1231 : Chain :=
  ⟨⟨8220949901074, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8220949901074 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 871325 (mod 8388608): B = 8222856212242 (mod 79164837199872), clock 43, endpoint 3259552475 + 31381059609 z. -/
def route1232 : Chain :=
  ⟨⟨8222856212242, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8222856212242 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 871647 (mod 8388608): B = 8225894985490 (mod 79164837199872), clock 43, endpoint 9782271146 + 94143178827 z. -/
def route1233 : Chain :=
  ⟨⟨8225894985490, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8225894985490 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 871983 (mod 8388608): B = 8229065879314 (mod 79164837199872), clock 43, endpoint 1087337999 + 10460353203 z. -/
def route1234 : Chain :=
  ⟨⟨8229065879314, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8229065879314 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 872226 (mod 8388608): B = 8231359115026 (mod 79164837199872), clock 43, endpoint 3262923038 + 31381059609 z. -/
def route1235 : Chain :=
  ⟨⟨8231359115026, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8231359115026 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 872252 (mod 8388608): B = 8231604481810 (mod 79164837199872), clock 43, endpoint 29367182711 + 282429536481 z. -/
def route1236 : Chain :=
  ⟨⟨8231604481810, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8231604481810 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 872304 (mod 8388608): B = 8232095215378 (mod 79164837199872), clock 43, endpoint 88106800376 + 847288609443 z. -/
def route1237 : Chain :=
  ⟨⟨8232095215378, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8232095215378 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 872960 (mod 8388608): B = 8238286008082 (mod 79164837199872), clock 43, endpoint 29391019814 + 282429536481 z. -/
def route1238 : Chain :=
  ⟨⟨8238286008082, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8238286008082 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 873316 (mod 8388608): B = 8241645645586 (mod 79164837199872), clock 43, endpoint 9801001901 + 94143178827 z. -/
def route1239 : Chain :=
  ⟨⟨8241645645586, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8241645645586 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 873490 (mod 8388608): B = 8243287715602 (mod 79164837199872), clock 43, endpoint 9802954658 + 94143178827 z. -/
def route1240 : Chain :=
  ⟨⟨8243287715602, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8243287715602 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 873703 (mod 8388608): B = 8245297835794 (mod 79164837199872), clock 43, endpoint 9805345103 + 94143178827 z. -/
def route1241 : Chain :=
  ⟨⟨8245297835794, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8245297835794 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 874295 (mod 8388608): B = 8250884648722 (mod 79164837199872), clock 43, endpoint 9811988966 + 94143178827 z. -/
def route1242 : Chain :=
  ⟨⟨8250884648722, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8250884648722 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 874480 (mod 8388608): B = 8252630527762 (mod 79164837199872), clock 43, endpoint 29442195515 + 282429536481 z. -/
def route1243 : Chain :=
  ⟨⟨8252630527762, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8252630527762 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 874654 (mod 8388608): B = 8254272597778 (mod 79164837199872), clock 43, endpoint 29448053786 + 282429536481 z. -/
def route1244 : Chain :=
  ⟨⟨8254272597778, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8254272597778 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 874849 (mod 8388608): B = 8256112848658 (mod 79164837199872), clock 43, endpoint 9818206364 + 94143178827 z. -/
def route1245 : Chain :=
  ⟨⟨8256112848658, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8256112848658 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 874935 (mod 8388608): B = 8256924446482 (mod 79164837199872), clock 43, endpoint 29457514559 + 282429536481 z. -/
def route1246 : Chain :=
  ⟨⟨8256924446482, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8256924446482 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 874987 (mod 8388608): B = 8257415180050 (mod 79164837199872), clock 43, endpoint 9819755102 + 94143178827 z. -/
def route1247 : Chain :=
  ⟨⟨8257415180050, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8257415180050 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 875139 (mod 8388608): B = 8258849632018 (mod 79164837199872), clock 43, endpoint 88393148624 + 847288609443 z. -/
def route1248 : Chain :=
  ⟨⟨8258849632018, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8258849632018 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 875197 (mod 8388608): B = 8259396988690 (mod 79164837199872), clock 43, endpoint 9822111878 + 94143178827 z. -/
def route1249 : Chain :=
  ⟨⟨8259396988690, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8259396988690 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 875469 (mod 8388608): B = 8261963902738 (mod 79164837199872), clock 43, endpoint 3275054822 + 31381059609 z. -/
def route1250 : Chain :=
  ⟨⟨8261963902738, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8261963902738 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 875553 (mod 8388608): B = 8262756626194 (mod 79164837199872), clock 43, endpoint 88434964559 + 847288609443 z. -/
def route1251 : Chain :=
  ⟨⟨8262756626194, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8262756626194 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 875780 (mod 8388608): B = 8264898866962 (mod 79164837199872), clock 43, endpoint 29485964207 + 282429536481 z. -/
def route1252 : Chain :=
  ⟨⟨8264898866962, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8264898866962 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 875915 (mod 8388608): B = 8266172886802 (mod 79164837199872), clock 43, endpoint 3276723269 + 31381059609 z. -/
def route1253 : Chain :=
  ⟨⟨8266172886802, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8266172886802 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 875943 (mod 8388608): B = 8266437127954 (mod 79164837199872), clock 43, endpoint 29491452128 + 282429536481 z. -/
def route1254 : Chain :=
  ⟨⟨8266437127954, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8266437127954 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 876233 (mod 8388608): B = 8269173911314 (mod 79164837199872), clock 43, endpoint 3277912880 + 31381059609 z. -/
def route1255 : Chain :=
  ⟨⟨8269173911314, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8269173911314 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 876240 (mod 8388608): B = 8269239971602 (mod 79164837199872), clock 43, endpoint 9833817197 + 94143178827 z. -/
def route1256 : Chain :=
  ⟨⟨8269239971602, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8269239971602 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 876299 (mod 8388608): B = 8269796765458 (mod 79164837199872), clock 43, endpoint 1092719927 + 10460353203 z. -/
def route1257 : Chain :=
  ⟨⟨8269796765458, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8269796765458 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 876337 (mod 8388608): B = 8270155378450 (mod 79164837199872), clock 43, endpoint 1092767312 + 10460353203 z. -/
def route1258 : Chain :=
  ⟨⟨8270155378450, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8270155378450 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 876542 (mod 8388608): B = 8272090001170 (mod 79164837199872), clock 43, endpoint 3279068822 + 31381059609 z. -/
def route1259 : Chain :=
  ⟨⟨8272090001170, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8272090001170 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 876574 (mod 8388608): B = 8272391991058 (mod 79164837199872), clock 43, endpoint 88538090330 + 847288609443 z. -/
def route1260 : Chain :=
  ⟨⟨8272391991058, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8272391991058 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 876647 (mod 8388608): B = 8273080905490 (mod 79164837199872), clock 43, endpoint 3279461618 + 31381059609 z. -/
def route1261 : Chain :=
  ⟨⟨8273080905490, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8273080905490 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 876921 (mod 8388608): B = 8275666693906 (mod 79164837199872), clock 43, endpoint 29524379654 + 282429536481 z. -/
def route1262 : Chain :=
  ⟨⟨8275666693906, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8275666693906 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 877332 (mod 8388608): B = 8279545376530 (mod 79164837199872), clock 43, endpoint 88614651872 + 847288609443 z. -/
def route1263 : Chain :=
  ⟨⟨8279545376530, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8279545376530 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 877857 (mod 8388608): B = 8284499898130 (mod 79164837199872), clock 43, endpoint 266003037983 + 2541865828329 z. -/
def route1264 : Chain :=
  ⟨⟨8284499898130, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8284499898130 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 877865 (mod 8388608): B = 8284575395602 (mod 79164837199872), clock 43, endpoint 1094672684 + 10460353203 z. -/
def route1265 : Chain :=
  ⟨⟨8284575395602, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8284575395602 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 877903 (mod 8388608): B = 8284934008594 (mod 79164837199872), clock 43, endpoint 1094720069 + 10460353203 z. -/
def route1266 : Chain :=
  ⟨⟨8284934008594, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8284934008594 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 878448 (mod 8388608): B = 8290077273874 (mod 79164837199872), clock 43, endpoint 266182119263 + 2541865828329 z. -/
def route1267 : Chain :=
  ⟨⟨8290077273874, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8290077273874 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 878878 (mod 8388608): B = 8294135262994 (mod 79164837199872), clock 43, endpoint 29590268366 + 282429536481 z. -/
def route1268 : Chain :=
  ⟨⟨8294135262994, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8294135262994 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 879771 (mod 8388608): B = 8302562668306 (mod 79164837199872), clock 43, endpoint 266583006812 + 2541865828329 z. -/
def route1269 : Chain :=
  ⟨⟨8302562668306, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8302562668306 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 879787 (mod 8388608): B = 8302713663250 (mod 79164837199872), clock 43, endpoint 29620872782 + 282429536481 z. -/
def route1270 : Chain :=
  ⟨⟨8302713663250, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8302713663250 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 880000 (mod 8388608): B = 8304723783442 (mod 79164837199872), clock 43, endpoint 9876014705 + 94143178827 z. -/
def route1271 : Chain :=
  ⟨⟨8304723783442, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8304723783442 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 880278 (mod 8388608): B = 8307347320594 (mod 79164837199872), clock 43, endpoint 9879134627 + 94143178827 z. -/
def route1272 : Chain :=
  ⟨⟨8307347320594, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8307347320594 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 880594 (mod 8388608): B = 8310329470738 (mod 79164837199872), clock 43, endpoint 9882681014 + 94143178827 z. -/
def route1273 : Chain :=
  ⟨⟨8310329470738, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8310329470738 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 880624 (mod 8388608): B = 8310612586258 (mod 79164837199872), clock 43, endpoint 88947159257 + 847288609443 z. -/
def route1274 : Chain :=
  ⟨⟨8310612586258, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8310612586258 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 880659 (mod 8388608): B = 8310942887698 (mod 79164837199872), clock 43, endpoint 88950694421 + 847288609443 z. -/
def route1275 : Chain :=
  ⟨⟨8310942887698, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8310942887698 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 881431 (mod 8388608): B = 8318228393746 (mod 79164837199872), clock 43, endpoint 29676223343 + 282429536481 z. -/
def route1276 : Chain :=
  ⟨⟨8318228393746, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8318228393746 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 881454 (mod 8388608): B = 8318445448978 (mod 79164837199872), clock 43, endpoint 29676997712 + 282429536481 z. -/
def route1277 : Chain :=
  ⟨⟨8318445448978, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8318445448978 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 881705 (mod 8388608): B = 8320814182162 (mod 79164837199872), clock 43, endpoint 89056345313 + 847288609443 z. -/
def route1278 : Chain :=
  ⟨⟨8320814182162, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8320814182162 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 881914 (mod 8388608): B = 8322786553618 (mod 79164837199872), clock 43, endpoint 3299165012 + 31381059609 z. -/
def route1279 : Chain :=
  ⟨⟨8322786553618, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8322786553618 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 881966 (mod 8388608): B = 8323277287186 (mod 79164837199872), clock 43, endpoint 29694235844 + 282429536481 z. -/
def route1280 : Chain :=
  ⟨⟨8323277287186, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8323277287186 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 882055 (mod 8388608): B = 8324117196562 (mod 79164837199872), clock 43, endpoint 9899077439 + 94143178827 z. -/
def route1281 : Chain :=
  ⟨⟨8324117196562, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8324117196562 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 882158 (mod 8388608): B = 8325089226514 (mod 79164837199872), clock 43, endpoint 9900233381 + 94143178827 z. -/
def route1282 : Chain :=
  ⟨⟨8325089226514, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8325089226514 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 882193 (mod 8388608): B = 8325419527954 (mod 79164837199872), clock 43, endpoint 9900626177 + 94143178827 z. -/
def route1283 : Chain :=
  ⟨⟨8325419527954, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8325419527954 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 882506 (mod 8388608): B = 8328373366546 (mod 79164837199872), clock 43, endpoint 3301379633 + 31381059609 z. -/
def route1284 : Chain :=
  ⟨⟨8328373366546, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8328373366546 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 882535 (mod 8388608): B = 8328647044882 (mod 79164837199872), clock 43, endpoint 3301488119 + 31381059609 z. -/
def route1285 : Chain :=
  ⟨⟨8328647044882, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8328647044882 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 882684 (mod 8388608): B = 8330053185298 (mod 79164837199872), clock 43, endpoint 29718409628 + 282429536481 z. -/
def route1286 : Chain :=
  ⟨⟨8330053185298, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8330053185298 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 882809 (mod 8388608): B = 8331232833298 (mod 79164837199872), clock 43, endpoint 3302513129 + 31381059609 z. -/
def route1287 : Chain :=
  ⟨⟨8331232833298, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8331232833298 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 883274 (mod 8388608): B = 8335621123858 (mod 79164837199872), clock 43, endpoint 9912757961 + 94143178827 z. -/
def route1288 : Chain :=
  ⟨⟨8335621123858, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8335621123858 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 883719 (mod 8388608): B = 8339820670738 (mod 79164837199872), clock 43, endpoint 3305917361 + 31381059609 z. -/
def route1289 : Chain :=
  ⟨⟨8339820670738, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8339820670738 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 883844 (mod 8388608): B = 8341000318738 (mod 79164837199872), clock 43, endpoint 267817182914 + 2541865828329 z. -/
def route1290 : Chain :=
  ⟨⟨8341000318738, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8341000318738 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 883899 (mod 8388608): B = 8341519363858 (mod 79164837199872), clock 43, endpoint 9919772174 + 94143178827 z. -/
def route1291 : Chain :=
  ⟨⟨8341519363858, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8341519363858 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 884314 (mod 8388608): B = 8345435795218 (mod 79164837199872), clock 43, endpoint 89319866501 + 847288609443 z. -/
def route1292 : Chain :=
  ⟨⟨8345435795218, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8345435795218 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 884423 (mod 8388608): B = 8346464448274 (mod 79164837199872), clock 43, endpoint 9925652891 + 94143178827 z. -/
def route1293 : Chain :=
  ⟨⟨8346464448274, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8346464448274 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 884516 (mod 8388608): B = 8347342106386 (mod 79164837199872), clock 43, endpoint 89340269444 + 847288609443 z. -/
def route1294 : Chain :=
  ⟨⟨8347342106386, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8347342106386 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 884755 (mod 8388608): B = 8349597593362 (mod 79164837199872), clock 43, endpoint 89364409562 + 847288609443 z. -/
def route1295 : Chain :=
  ⟨⟨8349597593362, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8349597593362 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 884910 (mod 8388608): B = 8351060356882 (mod 79164837199872), clock 43, endpoint 9931118366 + 94143178827 z. -/
def route1296 : Chain :=
  ⟨⟨8351060356882, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351060356882 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 884959 (mod 8388608): B = 8351522778898 (mod 79164837199872), clock 43, endpoint 29795004839 + 282429536481 z. -/
def route1297 : Chain :=
  ⟨⟨8351522778898, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351522778898 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 884961 (mod 8388608): B = 8351541653266 (mod 79164837199872), clock 43, endpoint 29795072177 + 282429536481 z. -/
def route1298 : Chain :=
  ⟨⟨8351541653266, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351541653266 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 884978 (mod 8388608): B = 8351702085394 (mod 79164837199872), clock 43, endpoint 9931881512 + 94143178827 z. -/
def route1299 : Chain :=
  ⟨⟨8351702085394, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8351702085394 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 885190 (mod 8388608): B = 8353702768402 (mod 79164837199872), clock 43, endpoint 9934260734 + 94143178827 z. -/
def route1300 : Chain :=
  ⟨⟨8353702768402, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8353702768402 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 885639 (mod 8388608): B = 8357940064018 (mod 79164837199872), clock 43, endpoint 9939299744 + 94143178827 z. -/
def route1301 : Chain :=
  ⟨⟨8357940064018, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8357940064018 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 885795 (mod 8388608): B = 8359412264722 (mod 79164837199872), clock 43, endpoint 29823151475 + 282429536481 z. -/
def route1302 : Chain :=
  ⟨⟨8359412264722, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8359412264722 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 885919 (mod 8388608): B = 8360582475538 (mod 79164837199872), clock 43, endpoint 9942442112 + 94143178827 z. -/
def route1303 : Chain :=
  ⟨⟨8360582475538, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8360582475538 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 886475 (mod 8388608): B = 8365829549842 (mod 79164837199872), clock 43, endpoint 9948681956 + 94143178827 z. -/
def route1304 : Chain :=
  ⟨⟨8365829549842, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8365829549842 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 886618 (mod 8388608): B = 8367179067154 (mod 79164837199872), clock 43, endpoint 29850860423 + 282429536481 z. -/
def route1305 : Chain :=
  ⟨⟨8367179067154, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8367179067154 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 886716 (mod 8388608): B = 8368103911186 (mod 79164837199872), clock 43, endpoint 89562479726 + 847288609443 z. -/
def route1306 : Chain :=
  ⟨⟨8368103911186, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8368103911186 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 886754 (mod 8388608): B = 8368462524178 (mod 79164837199872), clock 43, endpoint 9951813101 + 94143178827 z. -/
def route1307 : Chain :=
  ⟨⟨8368462524178, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8368462524178 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 887296 (mod 8388608): B = 8373577477906 (mod 79164837199872), clock 43, endpoint 89621062436 + 847288609443 z. -/
def route1308 : Chain :=
  ⟨⟨8373577477906, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8373577477906 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 887934 (mod 8388608): B = 8379598401298 (mod 79164837199872), clock 43, endpoint 807169530755 + 7625597484987 z. -/
def route1309 : Chain :=
  ⟨⟨8379598401298, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8379598401298 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 888134 (mod 8388608): B = 8381485838098 (mod 79164837199872), clock 43, endpoint 3322433495 + 31381059609 z. -/
def route1310 : Chain :=
  ⟨⟨8381485838098, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8381485838098 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 888219 (mod 8388608): B = 8382287998738 (mod 79164837199872), clock 43, endpoint 29904763250 + 282429536481 z. -/
def route1311 : Chain :=
  ⟨⟨8382287998738, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8382287998738 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 888449 (mod 8388608): B = 8384458551058 (mod 79164837199872), clock 43, endpoint 3323611883 + 31381059609 z. -/
def route1312 : Chain :=
  ⟨⟨8384458551058, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8384458551058 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 888649 (mod 8388608): B = 8386345987858 (mod 79164837199872), clock 43, endpoint 29919240587 + 282429536481 z. -/
def route1313 : Chain :=
  ⟨⟨8386345987858, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8386345987858 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 888963 (mod 8388608): B = 8389309263634 (mod 79164837199872), clock 43, endpoint 89789437226 + 847288609443 z. -/
def route1314 : Chain :=
  ⟨⟨8389309263634, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8389309263634 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 889886 (mod 8388608): B = 8398019784466 (mod 79164837199872), clock 43, endpoint 9986962727 + 94143178827 z. -/
def route1315 : Chain :=
  ⟨⟨8398019784466, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8398019784466 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 890224 (mod 8388608): B = 8401209552658 (mod 79164837199872), clock 43, endpoint 89916804119 + 847288609443 z. -/
def route1316 : Chain :=
  ⟨⟨8401209552658, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8401209552658 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 890320 (mod 8388608): B = 8402115522322 (mod 79164837199872), clock 43, endpoint 29975500190 + 282429536481 z. -/
def route1317 : Chain :=
  ⟨⟨8402115522322, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8402115522322 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 890375 (mod 8388608): B = 8402634567442 (mod 79164837199872), clock 43, endpoint 9992450648 + 94143178827 z. -/
def route1318 : Chain :=
  ⟨⟨8402634567442, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8402634567442 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 890397 (mod 8388608): B = 8402842185490 (mod 79164837199872), clock 43, endpoint 3330899183 + 31381059609 z. -/
def route1319 : Chain :=
  ⟨⟨8402842185490, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8402842185490 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 890443 (mod 8388608): B = 8403276295954 (mod 79164837199872), clock 43, endpoint 9993213794 + 94143178827 z. -/
def route1320 : Chain :=
  ⟨⟨8403276295954, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8403276295954 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 890875 (mod 8388608): B = 8407353159442 (mod 79164837199872), clock 43, endpoint 89982558161 + 847288609443 z. -/
def route1321 : Chain :=
  ⟨⟨8407353159442, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8407353159442 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 891972 (mod 8388608): B = 8417705750290 (mod 79164837199872), clock 43, endpoint 810840242585 + 7625597484987 z. -/
def route1322 : Chain :=
  ⟨⟨8417705750290, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8417705750290 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 893348 (mod 8388608): B = 8430691315474 (mod 79164837199872), clock 43, endpoint 30077447573 + 282429536481 z. -/
def route1323 : Chain :=
  ⟨⟨8430691315474, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8430691315474 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 893663 (mod 8388608): B = 8433664028434 (mod 79164837199872), clock 43, endpoint 30088053065 + 282429536481 z. -/
def route1324 : Chain :=
  ⟨⟨8433664028434, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8433664028434 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 893949 (mod 8388608): B = 8436363063058 (mod 79164837199872), clock 43, endpoint 3344186909 + 31381059609 z. -/
def route1325 : Chain :=
  ⟨⟨8436363063058, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8436363063058 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 894585 (mod 8388608): B = 8442365112082 (mod 79164837199872), clock 43, endpoint 3346566131 + 31381059609 z. -/
def route1326 : Chain :=
  ⟨⟨8442365112082, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8442365112082 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 894818 (mod 8388608): B = 8444563975954 (mod 79164837199872), clock 43, endpoint 3347437763 + 31381059609 z. -/
def route1327 : Chain :=
  ⟨⟨8444563975954, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8444563975954 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 894934 (mod 8388608): B = 8445658689298 (mod 79164837199872), clock 43, endpoint 10043615126 + 94143178827 z. -/
def route1328 : Chain :=
  ⟨⟨8445658689298, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8445658689298 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 895410 (mod 8388608): B = 8450150788882 (mod 79164837199872), clock 43, endpoint 3349652384 + 31381059609 z. -/
def route1329 : Chain :=
  ⟨⟨8450150788882, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8450150788882 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 895456 (mod 8388608): B = 8450584899346 (mod 79164837199872), clock 43, endpoint 10049473397 + 94143178827 z. -/
def route1330 : Chain :=
  ⟨⟨8450584899346, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8450584899346 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 895769 (mod 8388608): B = 8453538737938 (mod 79164837199872), clock 43, endpoint 3350995373 + 31381059609 z. -/
def route1331 : Chain :=
  ⟨⟨8453538737938, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453538737938 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 895811 (mod 8388608): B = 8453935099666 (mod 79164837199872), clock 43, endpoint 271443351683 + 2541865828329 z. -/
def route1332 : Chain :=
  ⟨⟨8453935099666, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8453935099666 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 895831 (mod 8388608): B = 8454123843346 (mod 79164837199872), clock 43, endpoint 30161045774 + 282429536481 z. -/
def route1333 : Chain :=
  ⟨⟨8454123843346, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8454123843346 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 895837 (mod 8388608): B = 8454180466450 (mod 79164837199872), clock 43, endpoint 814353690161 + 7625597484987 z. -/
def route1334 : Chain :=
  ⟨⟨8454180466450, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8454180466450 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 896317 (mod 8388608): B = 8458710314770 (mod 79164837199872), clock 43, endpoint 3353045393 + 31381059609 z. -/
def route1335 : Chain :=
  ⟨⟨8458710314770, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8458710314770 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 896700 (mod 8388608): B = 8462324756242 (mod 79164837199872), clock 43, endpoint 90570910382 + 847288609443 z. -/
def route1336 : Chain :=
  ⟨⟨8462324756242, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8462324756242 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 897310 (mod 8388608): B = 8468081438482 (mod 79164837199872), clock 43, endpoint 90632523233 + 847288609443 z. -/
def route1337 : Chain :=
  ⟨⟨8468081438482, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8468081438482 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 897473 (mod 8388608): B = 8469619699474 (mod 79164837199872), clock 43, endpoint 90648986996 + 847288609443 z. -/
def route1338 : Chain :=
  ⟨⟨8469619699474, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8469619699474 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 898265 (mod 8388608): B = 8477093949202 (mod 79164837199872), clock 43, endpoint 3360332693 + 31381059609 z. -/
def route1339 : Chain :=
  ⟨⟨8477093949202, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8477093949202 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 898520 (mod 8388608): B = 8479500431122 (mod 79164837199872), clock 43, endpoint 90754738895 + 847288609443 z. -/
def route1340 : Chain :=
  ⟨⟨8479500431122, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8479500431122 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 898536 (mod 8388608): B = 8479651426066 (mod 79164837199872), clock 43, endpoint 90756354962 + 847288609443 z. -/
def route1341 : Chain :=
  ⟨⟨8479651426066, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8479651426066 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 898765 (mod 8388608): B = 8481812541202 (mod 79164837199872), clock 43, endpoint 10086609449 + 94143178827 z. -/
def route1342 : Chain :=
  ⟨⟨8481812541202, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8481812541202 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 898962 (mod 8388608): B = 8483671666450 (mod 79164837199872), clock 43, endpoint 3362940110 + 31381059609 z. -/
def route1343 : Chain :=
  ⟨⟨8483671666450, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8483671666450 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 899060 (mod 8388608): B = 8484596510482 (mod 79164837199872), clock 43, endpoint 272427844232 + 2541865828329 z. -/
def route1344 : Chain :=
  ⟨⟨8484596510482, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8484596510482 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 899357 (mod 8388608): B = 8487399354130 (mod 79164837199872), clock 43, endpoint 10093253312 + 94143178827 z. -/
def route1345 : Chain :=
  ⟨⟨8487399354130, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8487399354130 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 899421 (mod 8388608): B = 8488003333906 (mod 79164837199872), clock 43, endpoint 30281914700 + 282429536481 z. -/
def route1346 : Chain :=
  ⟨⟨8488003333906, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8488003333906 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 899425 (mod 8388608): B = 8488041082642 (mod 79164837199872), clock 43, endpoint 10094016458 + 94143178827 z. -/
def route1347 : Chain :=
  ⟨⟨8488041082642, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8488041082642 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 899554 (mod 8388608): B = 8489258479378 (mod 79164837199872), clock 43, endpoint 3365154731 + 31381059609 z. -/
def route1348 : Chain :=
  ⟨⟨8489258479378, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8489258479378 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 899739 (mod 8388608): B = 8491004358418 (mod 79164837199872), clock 43, endpoint 10097540399 + 94143178827 z. -/
def route1349 : Chain :=
  ⟨⟨8491004358418, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8491004358418 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 899936 (mod 8388608): B = 8492863483666 (mod 79164837199872), clock 43, endpoint 3366583760 + 31381059609 z. -/
def route1350 : Chain :=
  ⟨⟨8492863483666, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8492863483666 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 899947 (mod 8388608): B = 8492967292690 (mod 79164837199872), clock 43, endpoint 10099874729 + 94143178827 z. -/
def route1351 : Chain :=
  ⟨⟨8492967292690, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8492967292690 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 900051 (mod 8388608): B = 8493948759826 (mod 79164837199872), clock 43, endpoint 10101041894 + 94143178827 z. -/
def route1352 : Chain :=
  ⟨⟨8493948759826, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8493948759826 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 900172 (mod 8388608): B = 8495090659090 (mod 79164837199872), clock 43, endpoint 30307199537 + 282429536481 z. -/
def route1353 : Chain :=
  ⟨⟨8495090659090, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8495090659090 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 900539 (mod 8388608): B = 8498554105618 (mod 79164837199872), clock 43, endpoint 10106518592 + 94143178827 z. -/
def route1354 : Chain :=
  ⟨⟨8498554105618, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8498554105618 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 901021 (mod 8388608): B = 8503102828306 (mod 79164837199872), clock 43, endpoint 3370642652 + 31381059609 z. -/
def route1355 : Chain :=
  ⟨⟨8503102828306, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8503102828306 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 901120 (mod 8388608): B = 8504037109522 (mod 79164837199872), clock 43, endpoint 91017351038 + 847288609443 z. -/
def route1356 : Chain :=
  ⟨⟨8504037109522, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8504037109522 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 901432 (mod 8388608): B = 8506981510930 (mod 79164837199872), clock 43, endpoint 3372180167 + 31381059609 z. -/
def route1357 : Chain :=
  ⟨⟨8506981510930, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8506981510930 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 901746 (mod 8388608): B = 8509944786706 (mod 79164837199872), clock 43, endpoint 1124451605 + 10460353203 z. -/
def route1358 : Chain :=
  ⟨⟨8509944786706, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8509944786706 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 901923 (mod 8388608): B = 8511615168274 (mod 79164837199872), clock 43, endpoint 30366152597 + 282429536481 z. -/
def route1359 : Chain :=
  ⟨⟨8511615168274, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8511615168274 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 902260 (mod 8388608): B = 8514795499282 (mod 79164837199872), clock 43, endpoint 30377498789 + 282429536481 z. -/
def route1360 : Chain :=
  ⟨⟨8514795499282, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8514795499282 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 902616 (mod 8388608): B = 8518155136786 (mod 79164837199872), clock 43, endpoint 3376609409 + 31381059609 z. -/
def route1361 : Chain :=
  ⟨⟨8518155136786, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518155136786 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 902699 (mod 8388608): B = 8518938423058 (mod 79164837199872), clock 43, endpoint 10130759714 + 94143178827 z. -/
def route1362 : Chain :=
  ⟨⟨8518938423058, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8518938423058 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 902826 (mod 8388608): B = 8520136945426 (mod 79164837199872), clock 43, endpoint 3377395001 + 31381059609 z. -/
def route1363 : Chain :=
  ⟨⟨8520136945426, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8520136945426 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 903616 (mod 8388608): B = 8527592320786 (mod 79164837199872), clock 43, endpoint 91269458702 + 847288609443 z. -/
def route1364 : Chain :=
  ⟨⟨8527592320786, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8527592320786 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 903964 (mod 8388608): B = 8530876460818 (mod 79164837199872), clock 43, endpoint 91304608328 + 847288609443 z. -/
def route1365 : Chain :=
  ⟨⟨8530876460818, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8530876460818 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 904164 (mod 8388608): B = 8532763897618 (mod 79164837199872), clock 43, endpoint 91324809263 + 847288609443 z. -/
def route1366 : Chain :=
  ⟨⟨8532763897618, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8532763897618 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 904354 (mod 8388608): B = 8534556962578 (mod 79164837199872), clock 43, endpoint 91344000152 + 847288609443 z. -/
def route1367 : Chain :=
  ⟨⟨8534556962578, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8534556962578 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 904368 (mod 8388608): B = 8534689083154 (mod 79164837199872), clock 43, endpoint 10149490469 + 94143178827 z. -/
def route1368 : Chain :=
  ⟨⟨8534689083154, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8534689083154 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 904370 (mod 8388608): B = 8534707957522 (mod 79164837199872), clock 43, endpoint 10149512915 + 94143178827 z. -/
def route1369 : Chain :=
  ⟨⟨8534707957522, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8534707957522 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 904708 (mod 8388608): B = 8537897725714 (mod 79164837199872), clock 43, endpoint 30459918602 + 282429536481 z. -/
def route1370 : Chain :=
  ⟨⟨8537897725714, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8537897725714 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 904994 (mod 8388608): B = 8540596760338 (mod 79164837199872), clock 43, endpoint 91408643147 + 847288609443 z. -/
def route1371 : Chain :=
  ⟨⟨8540596760338, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8540596760338 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 905127 (mod 8388608): B = 8541851905810 (mod 79164837199872), clock 43, endpoint 3386002844 + 31381059609 z. -/
def route1372 : Chain :=
  ⟨⟨8541851905810, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8541851905810 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 905471 (mod 8388608): B = 8545098297106 (mod 79164837199872), clock 43, endpoint 3387289718 + 31381059609 z. -/
def route1373 : Chain :=
  ⟨⟨8545098297106, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8545098297106 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 905898 (mod 8388608): B = 8549127974674 (mod 79164837199872), clock 43, endpoint 91499951369 + 847288609443 z. -/
def route1374 : Chain :=
  ⟨⟨8549127974674, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8549127974674 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 905951 (mod 8388608): B = 8549628145426 (mod 79164837199872), clock 43, endpoint 30501768206 + 282429536481 z. -/
def route1375 : Chain :=
  ⟨⟨8549628145426, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8549628145426 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 906063 (mod 8388608): B = 8550685110034 (mod 79164837199872), clock 43, endpoint 3389504339 + 31381059609 z. -/
def route1376 : Chain :=
  ⟨⟨8550685110034, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8550685110034 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 906350 (mod 8388608): B = 8553393581842 (mod 79164837199872), clock 43, endpoint 91545605480 + 847288609443 z. -/
def route1377 : Chain :=
  ⟨⟨8553393581842, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8553393581842 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 906460 (mod 8388608): B = 8554431672082 (mod 79164837199872), clock 43, endpoint 30518905331 + 282429536481 z. -/
def route1378 : Chain :=
  ⟨⟨8554431672082, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8554431672082 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 906666 (mod 8388608): B = 8556375731986 (mod 79164837199872), clock 43, endpoint 10175280329 + 94143178827 z. -/
def route1379 : Chain :=
  ⟨⟨8556375731986, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8556375731986 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 907464 (mod 8388608): B = 8563906604818 (mod 79164837199872), clock 43, endpoint 91658124686 + 847288609443 z. -/
def route1380 : Chain :=
  ⟨⟨8563906604818, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8563906604818 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 907675 (mod 8388608): B = 8565897850642 (mod 79164837199872), clock 43, endpoint 10186604075 + 94143178827 z. -/
def route1381 : Chain :=
  ⟨⟨8565897850642, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8565897850642 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 908004 (mod 8388608): B = 8569002684178 (mod 79164837199872), clock 43, endpoint 30570889070 + 282429536481 z. -/
def route1382 : Chain :=
  ⟨⟨8569002684178, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8569002684178 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 908148 (mod 8388608): B = 8570361638674 (mod 79164837199872), clock 43, endpoint 91727211881 + 847288609443 z. -/
def route1383 : Chain :=
  ⟨⟨8570361638674, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8570361638674 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 908334 (mod 8388608): B = 8572116954898 (mod 79164837199872), clock 43, endpoint 91745998751 + 847288609443 z. -/
def route1384 : Chain :=
  ⟨⟨8572116954898, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8572116954898 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 908778 (mod 8388608): B = 8576307064594 (mod 79164837199872), clock 43, endpoint 3399660920 + 31381059609 z. -/
def route1385 : Chain :=
  ⟨⟨8576307064594, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8576307064594 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 908847 (mod 8388608): B = 8576958230290 (mod 79164837199872), clock 43, endpoint 377768783 + 3486784401 z. -/
def route1386 : Chain :=
  ⟨⟨8576958230290, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8576958230290 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 908859 (mod 8388608): B = 8577071476498 (mod 79164837199872), clock 43, endpoint 10199891801 + 94143178827 z. -/
def route1387 : Chain :=
  ⟨⟨8577071476498, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8577071476498 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 909436 (mod 8388608): B = 8582516731666 (mod 79164837199872), clock 43, endpoint 91857305900 + 847288609443 z. -/
def route1388 : Chain :=
  ⟨⟨8582516731666, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8582516731666 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 910045 (mod 8388608): B = 8588263976722 (mod 79164837199872), clock 43, endpoint 91918817759 + 847288609443 z. -/
def route1389 : Chain :=
  ⟨⟨8588263976722, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8588263976722 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 910408 (mod 8388608): B = 8591689674514 (mod 79164837199872), clock 43, endpoint 30651827483 + 282429536481 z. -/
def route1390 : Chain :=
  ⟨⟨8591689674514, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8591689674514 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 910798 (mod 8388608): B = 8595370176274 (mod 79164837199872), clock 43, endpoint 1135739189 + 10460353203 z. -/
def route1391 : Chain :=
  ⟨⟨8595370176274, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8595370176274 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 910806 (mod 8388608): B = 8595445673746 (mod 79164837199872), clock 43, endpoint 91995682304 + 847288609443 z. -/
def route1392 : Chain :=
  ⟨⟨8595445673746, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8595445673746 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 911346 (mod 8388608): B = 8600541753106 (mod 79164837199872), clock 43, endpoint 30683408276 + 282429536481 z. -/
def route1393 : Chain :=
  ⟨⟨8600541753106, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8600541753106 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 911439 (mod 8388608): B = 8601419411218 (mod 79164837199872), clock 43, endpoint 10228846475 + 94143178827 z. -/
def route1394 : Chain :=
  ⟨⟨8601419411218, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8601419411218 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 912239 (mod 8388608): B = 8608969158418 (mod 79164837199872), clock 43, endpoint 1137536075 + 10460353203 z. -/
def route1395 : Chain :=
  ⟨⟨8608969158418, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8608969158418 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 912413 (mod 8388608): B = 8610611228434 (mod 79164837199872), clock 43, endpoint 10239777425 + 94143178827 z. -/
def route1396 : Chain :=
  ⟨⟨8610611228434, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8610611228434 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 912502 (mod 8388608): B = 8611451137810 (mod 79164837199872), clock 43, endpoint 3413592083 + 31381059609 z. -/
def route1397 : Chain :=
  ⟨⟨8611451137810, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8611451137810 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 912585 (mod 8388608): B = 8612234424082 (mod 79164837199872), clock 43, endpoint 10241707736 + 94143178827 z. -/
def route1398 : Chain :=
  ⟨⟨8612234424082, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8612234424082 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 912607 (mod 8388608): B = 8612442042130 (mod 79164837199872), clock 43, endpoint 3413984879 + 31381059609 z. -/
def route1399 : Chain :=
  ⟨⟨8612442042130, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8612442042130 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 913300 (mod 8388608): B = 8618982010642 (mod 79164837199872), clock 43, endpoint 92247587957 + 847288609443 z. -/
def route1400 : Chain :=
  ⟨⟨8618982010642, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8618982010642 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 913384 (mod 8388608): B = 8619774734098 (mod 79164837199872), clock 43, endpoint 10250674706 + 94143178827 z. -/
def route1401 : Chain :=
  ⟨⟨8619774734098, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8619774734098 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 913421 (mod 8388608): B = 8620123909906 (mod 79164837199872), clock 43, endpoint 10251089948 + 94143178827 z. -/
def route1402 : Chain :=
  ⟨⟨8620123909906, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8620123909906 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 913578 (mod 8388608): B = 8621605547794 (mod 79164837199872), clock 43, endpoint 30758555756 + 282429536481 z. -/
def route1403 : Chain :=
  ⟨⟨8621605547794, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8621605547794 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 913968 (mod 8388608): B = 8625286049554 (mod 79164837199872), clock 43, endpoint 30771686360 + 282429536481 z. -/
def route1404 : Chain :=
  ⟨⟨8625286049554, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8625286049554 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 914185 (mod 8388608): B = 8627333918482 (mod 79164837199872), clock 43, endpoint 10259664122 + 94143178827 z. -/
def route1405 : Chain :=
  ⟨⟨8627333918482, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8627333918482 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 914664 (mod 8388608): B = 8631854329618 (mod 79164837199872), clock 43, endpoint 30795119444 + 282429536481 z. -/
def route1406 : Chain :=
  ⟨⟨8631854329618, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8631854329618 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 914951 (mod 8388608): B = 8634562801426 (mod 79164837199872), clock 43, endpoint 10268260742 + 94143178827 z. -/
def route1407 : Chain :=
  ⟨⟨8634562801426, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8634562801426 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 915280 (mod 8388608): B = 8637667634962 (mod 79164837199872), clock 43, endpoint 30815859071 + 282429536481 z. -/
def route1408 : Chain :=
  ⟨⟨8637667634962, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8637667634962 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 915580 (mod 8388608): B = 8640498790162 (mod 79164837199872), clock 43, endpoint 277433635835 + 2541865828329 z. -/
def route1409 : Chain :=
  ⟨⟨8640498790162, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8640498790162 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 915879 (mod 8388608): B = 8643320508178 (mod 79164837199872), clock 43, endpoint 3426225149 + 31381059609 z. -/
def route1410 : Chain :=
  ⟨⟨8643320508178, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8643320508178 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 916042 (mod 8388608): B = 8644858769170 (mod 79164837199872), clock 43, endpoint 10280504753 + 94143178827 z. -/
def route1411 : Chain :=
  ⟨⟨8644858769170, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8644858769170 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 916112 (mod 8388608): B = 8645519372050 (mod 79164837199872), clock 43, endpoint 92531613098 + 847288609443 z. -/
def route1412 : Chain :=
  ⟨⟨8645519372050, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8645519372050 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 916254 (mod 8388608): B = 8646859452178 (mod 79164837199872), clock 43, endpoint 30848651921 + 282429536481 z. -/
def route1413 : Chain :=
  ⟨⟨8646859452178, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8646859452178 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 916340 (mod 8388608): B = 8647671050002 (mod 79164837199872), clock 43, endpoint 832991779469 + 7625597484987 z. -/
def route1414 : Chain :=
  ⟨⟨8647671050002, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8647671050002 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 916527 (mod 8388608): B = 8649435803410 (mod 79164837199872), clock 43, endpoint 3428649263 + 31381059609 z. -/
def route1415 : Chain :=
  ⟨⟨8649435803410, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8649435803410 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 916731 (mod 8388608): B = 8651360988946 (mod 79164837199872), clock 43, endpoint 92594134991 + 847288609443 z. -/
def route1416 : Chain :=
  ⟨⟨8651360988946, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8651360988946 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 916785 (mod 8388608): B = 8651870596882 (mod 79164837199872), clock 43, endpoint 1143204806 + 10460353203 z. -/
def route1417 : Chain :=
  ⟨⟨8651870596882, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8651870596882 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 916898 (mod 8388608): B = 8652936998674 (mod 79164837199872), clock 43, endpoint 92611002773 + 847288609443 z. -/
def route1418 : Chain :=
  ⟨⟨8652936998674, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8652936998674 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 916962 (mod 8388608): B = 8653540978450 (mod 79164837199872), clock 43, endpoint 30872489024 + 282429536481 z. -/
def route1419 : Chain :=
  ⟨⟨8653540978450, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8653540978450 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 917105 (mod 8388608): B = 8654890495762 (mod 79164837199872), clock 43, endpoint 30877303580 + 282429536481 z. -/
def route1420 : Chain :=
  ⟨⟨8654890495762, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8654890495762 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 917654 (mod 8388608): B = 8660071509778 (mod 79164837199872), clock 43, endpoint 1144288424 + 10460353203 z. -/
def route1421 : Chain :=
  ⟨⟨8660071509778, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8660071509778 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 917756 (mod 8388608): B = 8661034102546 (mod 79164837199872), clock 43, endpoint 92697664781 + 847288609443 z. -/
def route1422 : Chain :=
  ⟨⟨8661034102546, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8661034102546 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 917995 (mod 8388608): B = 8663289589522 (mod 79164837199872), clock 43, endpoint 30907268300 + 282429536481 z. -/
def route1423 : Chain :=
  ⟨⟨8663289589522, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8663289589522 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 918218 (mod 8388608): B = 8665394081554 (mod 79164837199872), clock 43, endpoint 3434975147 + 31381059609 z. -/
def route1424 : Chain :=
  ⟨⟨8665394081554, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8665394081554 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 918830 (mod 8388608): B = 8671169638162 (mod 79164837199872), clock 43, endpoint 278418431405 + 2541865828329 z. -/
def route1425 : Chain :=
  ⟨⟨8671169638162, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8671169638162 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 918850 (mod 8388608): B = 8671358381842 (mod 79164837199872), clock 43, endpoint 10312018211 + 94143178827 z. -/
def route1426 : Chain :=
  ⟨⟨8671358381842, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8671358381842 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 918946 (mod 8388608): B = 8672264351506 (mod 79164837199872), clock 43, endpoint 30939286781 + 282429536481 z. -/
def route1427 : Chain :=
  ⟨⟨8672264351506, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8672264351506 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 919126 (mod 8388608): B = 8673963044626 (mod 79164837199872), clock 43, endpoint 92836041185 + 847288609443 z. -/
def route1428 : Chain :=
  ⟨⟨8673963044626, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8673963044626 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 919254 (mod 8388608): B = 8675171004178 (mod 79164837199872), clock 43, endpoint 92848969781 + 847288609443 z. -/
def route1429 : Chain :=
  ⟨⟨8675171004178, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8675171004178 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 919282 (mod 8388608): B = 8675435245330 (mod 79164837199872), clock 43, endpoint 278555393738 + 2541865828329 z. -/
def route1430 : Chain :=
  ⟨⟨8675435245330, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8675435245330 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 919401 (mod 8388608): B = 8676558270226 (mod 79164837199872), clock 43, endpoint 1146466883 + 10460353203 z. -/
def route1431 : Chain :=
  ⟨⟨8676558270226, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8676558270226 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 919791 (mod 8388608): B = 8680238771986 (mod 79164837199872), clock 43, endpoint 10322578811 + 94143178827 z. -/
def route1432 : Chain :=
  ⟨⟨8680238771986, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8680238771986 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 919894 (mod 8388608): B = 8681210801938 (mod 79164837199872), clock 43, endpoint 10323734753 + 94143178827 z. -/
def route1433 : Chain :=
  ⟨⟨8681210801938, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8681210801938 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 920434 (mod 8388608): B = 8686306881298 (mod 79164837199872), clock 43, endpoint 30989385101 + 282429536481 z. -/
def route1434 : Chain :=
  ⟨⟨8686306881298, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8686306881298 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 921008 (mod 8388608): B = 8691723824914 (mod 79164837199872), clock 43, endpoint 279078395933 + 2541865828329 z. -/
def route1435 : Chain :=
  ⟨⟨8691723824914, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8691723824914 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 921035 (mod 8388608): B = 8691978628882 (mod 79164837199872), clock 43, endpoint 3445513301 + 31381059609 z. -/
def route1436 : Chain :=
  ⟨⟨8691978628882, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8691978628882 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 921067 (mod 8388608): B = 8692280618770 (mod 79164837199872), clock 43, endpoint 3445633010 + 31381059609 z. -/
def route1437 : Chain :=
  ⟨⟨8692280618770, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8692280618770 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 921174 (mod 8388608): B = 8693290397458 (mod 79164837199872), clock 43, endpoint 31014299585 + 282429536481 z. -/
def route1438 : Chain :=
  ⟨⟨8693290397458, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8693290397458 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 921383 (mod 8388608): B = 8695262768914 (mod 79164837199872), clock 43, endpoint 31021336244 + 282429536481 z. -/
def route1439 : Chain :=
  ⟨⟨8695262768914, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8695262768914 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 921616 (mod 8388608): B = 8697461632786 (mod 79164837199872), clock 43, endpoint 93087542819 + 847288609443 z. -/
def route1440 : Chain :=
  ⟨⟨8697461632786, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8697461632786 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 921998 (mod 8388608): B = 8701066637074 (mod 79164837199872), clock 43, endpoint 31042042202 + 282429536481 z. -/
def route1441 : Chain :=
  ⟨⟨8701066637074, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8701066637074 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 922057 (mod 8388608): B = 8701623430930 (mod 79164837199872), clock 43, endpoint 10348009544 + 94143178827 z. -/
def route1442 : Chain :=
  ⟨⟨8701623430930, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8701623430930 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 922333 (mod 8388608): B = 8704228093714 (mod 79164837199872), clock 43, endpoint 3450369008 + 31381059609 z. -/
def route1443 : Chain :=
  ⟨⟨8704228093714, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8704228093714 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 923201 (mod 8388608): B = 8712419569426 (mod 79164837199872), clock 43, endpoint 10360848359 + 94143178827 z. -/
def route1444 : Chain :=
  ⟨⟨8712419569426, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8712419569426 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 923236 (mod 8388608): B = 8712749870866 (mod 79164837199872), clock 43, endpoint 10361241155 + 94143178827 z. -/
def route1445 : Chain :=
  ⟨⟨8712749870866, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8712749870866 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 923330 (mod 8388608): B = 8713636966162 (mod 79164837199872), clock 43, endpoint 3454098698 + 31381059609 z. -/
def route1446 : Chain :=
  ⟨⟨8713636966162, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8713636966162 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 923631 (mod 8388608): B = 8716477558546 (mod 79164837199872), clock 43, endpoint 3455224715 + 31381059609 z. -/
def route1447 : Chain :=
  ⟨⟨8716477558546, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8716477558546 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 923668 (mod 8388608): B = 8716826734354 (mod 79164837199872), clock 43, endpoint 279884413226 + 2541865828329 z. -/
def route1448 : Chain :=
  ⟨⟨8716826734354, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8716826734354 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 923723 (mod 8388608): B = 8717345779474 (mod 79164837199872), clock 43, endpoint 10366706630 + 94143178827 z. -/
def route1449 : Chain :=
  ⟨⟨8717345779474, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8717345779474 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 923817 (mod 8388608): B = 8718232874770 (mod 79164837199872), clock 43, endpoint 3455920523 + 31381059609 z. -/
def route1450 : Chain :=
  ⟨⟨8718232874770, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8718232874770 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 924110 (mod 8388608): B = 8720997969682 (mod 79164837199872), clock 43, endpoint 10371049832 + 94143178827 z. -/
def route1451 : Chain :=
  ⟨⟨8720997969682, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8720997969682 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 924283 (mod 8388608): B = 8722630602514 (mod 79164837199872), clock 43, endpoint 280070766848 + 2541865828329 z. -/
def route1452 : Chain :=
  ⟨⟨8722630602514, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8722630602514 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 924349 (mod 8388608): B = 8723253456658 (mod 79164837199872), clock 43, endpoint 93363588596 + 847288609443 z. -/
def route1453 : Chain :=
  ⟨⟨8723253456658, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8723253456658 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 924382 (mod 8388608): B = 8723564883730 (mod 79164837199872), clock 43, endpoint 93366921746 + 847288609443 z. -/
def route1454 : Chain :=
  ⟨⟨8723564883730, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8723564883730 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 924446 (mod 8388608): B = 8724168863506 (mod 79164837199872), clock 43, endpoint 31124462015 + 282429536481 z. -/
def route1455 : Chain :=
  ⟨⟨8724168863506, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8724168863506 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 924750 (mod 8388608): B = 8727037767442 (mod 79164837199872), clock 43, endpoint 31134697157 + 282429536481 z. -/
def route1456 : Chain :=
  ⟨⟨8727037767442, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8727037767442 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 925291 (mod 8388608): B = 8732143283986 (mod 79164837199872), clock 43, endpoint 10384303889 + 94143178827 z. -/
def route1457 : Chain :=
  ⟨⟨8732143283986, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8732143283986 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 925313 (mod 8388608): B = 8732350902034 (mod 79164837199872), clock 43, endpoint 3461516930 + 31381059609 z. -/
def route1458 : Chain :=
  ⟨⟨8732350902034, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8732350902034 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 925394 (mod 8388608): B = 8733115313938 (mod 79164837199872), clock 43, endpoint 10385459831 + 94143178827 z. -/
def route1459 : Chain :=
  ⟨⟨8733115313938, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8733115313938 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 925810 (mod 8388608): B = 8737041182482 (mod 79164837199872), clock 43, endpoint 93511156421 + 847288609443 z. -/
def route1460 : Chain :=
  ⟨⟨8737041182482, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8737041182482 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 925870 (mod 8388608): B = 8737607413522 (mod 79164837199872), clock 43, endpoint 3463600619 + 31381059609 z. -/
def route1461 : Chain :=
  ⟨⟨8737607413522, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8737607413522 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 926153 (mod 8388608): B = 8740278136594 (mod 79164837199872), clock 43, endpoint 3464659298 + 31381059609 z. -/
def route1462 : Chain :=
  ⟨⟨8740278136594, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740278136594 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 926160 (mod 8388608): B = 8740344196882 (mod 79164837199872), clock 43, endpoint 10394056451 + 94143178827 z. -/
def route1463 : Chain :=
  ⟨⟨8740344196882, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740344196882 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 926191 (mod 8388608): B = 8740636749586 (mod 79164837199872), clock 43, endpoint 3464801453 + 31381059609 z. -/
def route1464 : Chain :=
  ⟨⟨8740636749586, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740636749586 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 926192 (mod 8388608): B = 8740646186770 (mod 79164837199872), clock 43, endpoint 841947661838 + 7625597484987 z. -/
def route1465 : Chain :=
  ⟨⟨8740646186770, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8740646186770 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 926745 (mod 8388608): B = 8745864949522 (mod 79164837199872), clock 43, endpoint 3466873919 + 31381059609 z. -/
def route1466 : Chain :=
  ⟨⟨8745864949522, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8745864949522 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 927184 (mod 8388608): B = 8750007873298 (mod 79164837199872), clock 43, endpoint 280949810519 + 2541865828329 z. -/
def route1467 : Chain :=
  ⟨⟨8750007873298, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8750007873298 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 927376 (mod 8388608): B = 8751819812626 (mod 79164837199872), clock 43, endpoint 93669329738 + 847288609443 z. -/
def route1468 : Chain :=
  ⟨⟨8751819812626, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8751819812626 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 927440 (mod 8388608): B = 8752423792402 (mod 79164837199872), clock 43, endpoint 31225264679 + 282429536481 z. -/
def route1469 : Chain :=
  ⟨⟨8752423792402, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8752423792402 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 927554 (mod 8388608): B = 8753499631378 (mod 79164837199872), clock 43, endpoint 10409700953 + 94143178827 z. -/
def route1470 : Chain :=
  ⟨⟨8753499631378, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8753499631378 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 927986 (mod 8388608): B = 8757576494866 (mod 79164837199872), clock 43, endpoint 31243647530 + 282429536481 z. -/
def route1471 : Chain :=
  ⟨⟨8757576494866, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8757576494866 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 928144 (mod 8388608): B = 8759067569938 (mod 79164837199872), clock 43, endpoint 10416322370 + 94143178827 z. -/
def route1472 : Chain :=
  ⟨⟨8759067569938, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8759067569938 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 928167 (mod 8388608): B = 8759284625170 (mod 79164837199872), clock 43, endpoint 1157397833 + 10460353203 z. -/
def route1473 : Chain :=
  ⟨⟨8759284625170, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8759284625170 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 928216 (mod 8388608): B = 8759747047186 (mod 79164837199872), clock 43, endpoint 10417130408 + 94143178827 z. -/
def route1474 : Chain :=
  ⟨⟨8759747047186, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8759747047186 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 928439 (mod 8388608): B = 8761851539218 (mod 79164837199872), clock 43, endpoint 31258899236 + 282429536481 z. -/
def route1475 : Chain :=
  ⟨⟨8761851539218, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8761851539218 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 929120 (mod 8388608): B = 8768278261522 (mod 79164837199872), clock 43, endpoint 10427275766 + 94143178827 z. -/
def route1476 : Chain :=
  ⟨⟨8768278261522, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8768278261522 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 929152 (mod 8388608): B = 8768580251410 (mod 79164837199872), clock 43, endpoint 93848714039 + 847288609443 z. -/
def route1477 : Chain :=
  ⟨⟨8768580251410, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8768580251410 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 929744 (mod 8388608): B = 8774167064338 (mod 79164837199872), clock 43, endpoint 93908508806 + 847288609443 z. -/
def route1478 : Chain :=
  ⟨⟨8774167064338, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8774167064338 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 929758 (mod 8388608): B = 8774299184914 (mod 79164837199872), clock 43, endpoint 93909922868 + 847288609443 z. -/
def route1479 : Chain :=
  ⟨⟨8774299184914, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8774299184914 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 929761 (mod 8388608): B = 8774327496466 (mod 79164837199872), clock 43, endpoint 31303408628 + 282429536481 z. -/
def route1480 : Chain :=
  ⟨⟨8774327496466, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8774327496466 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 929936 (mod 8388608): B = 8775979003666 (mod 79164837199872), clock 43, endpoint 93927901700 + 847288609443 z. -/
def route1481 : Chain :=
  ⟨⟨8775979003666, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8775979003666 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 930094 (mod 8388608): B = 8777470078738 (mod 79164837199872), clock 43, endpoint 10438206716 + 94143178827 z. -/
def route1482 : Chain :=
  ⟨⟨8777470078738, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8777470078738 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 930097 (mod 8388608): B = 8777498390290 (mod 79164837199872), clock 43, endpoint 10438240385 + 94143178827 z. -/
def route1483 : Chain :=
  ⟨⟨8777498390290, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8777498390290 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 930364 (mod 8388608): B = 8780018118418 (mod 79164837199872), clock 43, endpoint 31323710567 + 282429536481 z. -/
def route1484 : Chain :=
  ⟨⟨8780018118418, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8780018118418 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 930372 (mod 8388608): B = 8780093615890 (mod 79164837199872), clock 43, endpoint 10441326638 + 94143178827 z. -/
def route1485 : Chain :=
  ⟨⟨8780093615890, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8780093615890 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 930492 (mod 8388608): B = 8781226077970 (mod 79164837199872), clock 43, endpoint 31328020100 + 282429536481 z. -/
def route1486 : Chain :=
  ⟨⟨8781226077970, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8781226077970 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 930727 (mod 8388608): B = 8783443816210 (mod 79164837199872), clock 43, endpoint 10445310713 + 94143178827 z. -/
def route1487 : Chain :=
  ⟨⟨8783443816210, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8783443816210 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 930778 (mod 8388608): B = 8783925112594 (mod 79164837199872), clock 43, endpoint 3481961024 + 31381059609 z. -/
def route1488 : Chain :=
  ⟨⟨8783925112594, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8783925112594 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 932000 (mod 8388608): B = 8795457351442 (mod 79164837199872), clock 43, endpoint 31378791782 + 282429536481 z. -/
def route1489 : Chain :=
  ⟨⟨8795457351442, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8795457351442 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 932147 (mod 8388608): B = 8796844617490 (mod 79164837199872), clock 43, endpoint 10461247004 + 94143178827 z. -/
def route1490 : Chain :=
  ⟨⟨8796844617490, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8796844617490 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 932720 (mod 8388608): B = 8802252123922 (mod 79164837199872), clock 43, endpoint 31403032904 + 282429536481 z. -/
def route1491 : Chain :=
  ⟨⟨8802252123922, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8802252123922 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 932894 (mod 8388608): B = 8803894193938 (mod 79164837199872), clock 43, endpoint 31408891175 + 282429536481 z. -/
def route1492 : Chain :=
  ⟨⟨8803894193938, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8803894193938 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 933011 (mod 8388608): B = 8804998344466 (mod 79164837199872), clock 43, endpoint 94238491070 + 847288609443 z. -/
def route1493 : Chain :=
  ⟨⟨8804998344466, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8804998344466 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 933095 (mod 8388608): B = 8805791067922 (mod 79164837199872), clock 43, endpoint 10471886165 + 94143178827 z. -/
def route1494 : Chain :=
  ⟨⟨8805791067922, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8805791067922 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 933714 (mod 8388608): B = 8811632684818 (mod 79164837199872), clock 43, endpoint 10478833040 + 94143178827 z. -/
def route1495 : Chain :=
  ⟨⟨8811632684818, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8811632684818 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 933738 (mod 8388608): B = 8811859177234 (mod 79164837199872), clock 43, endpoint 3493034129 + 31381059609 z. -/
def route1496 : Chain :=
  ⟨⟨8811859177234, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8811859177234 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 934081 (mod 8388608): B = 8815096131346 (mod 79164837199872), clock 43, endpoint 31448855357 + 282429536481 z. -/
def route1497 : Chain :=
  ⟨⟨8815096131346, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8815096131346 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 934306 (mod 8388608): B = 8817219497746 (mod 79164837199872), clock 43, endpoint 10485476903 + 94143178827 z. -/
def route1498 : Chain :=
  ⟨⟨8817219497746, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8817219497746 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 934878 (mod 8388608): B = 8822617566994 (mod 79164837199872), clock 43, endpoint 31475688932 + 282429536481 z. -/
def route1499 : Chain :=
  ⟨⟨8822617566994, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8822617566994 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 935234 (mod 8388608): B = 8825977204498 (mod 79164837199872), clock 43, endpoint 3498630536 + 31381059609 z. -/
def route1500 : Chain :=
  ⟨⟨8825977204498, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8825977204498 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 935373 (mod 8388608): B = 8827288973074 (mod 79164837199872), clock 43, endpoint 388794503 + 3486784401 z. -/
def route1501 : Chain :=
  ⟨⟨8827288973074, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8827288973074 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 935896 (mod 8388608): B = 8832224620306 (mod 79164837199872), clock 43, endpoint 3501107021 + 31381059609 z. -/
def route1502 : Chain :=
  ⟨⟨8832224620306, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8832224620306 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 935907 (mod 8388608): B = 8832328429330 (mod 79164837199872), clock 43, endpoint 10503444512 + 94143178827 z. -/
def route1503 : Chain :=
  ⟨⟨8832328429330, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8832328429330 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 936418 (mod 8388608): B = 8837150830354 (mod 79164837199872), clock 43, endpoint 3503059778 + 31381059609 z. -/
def route1504 : Chain :=
  ⟨⟨8837150830354, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8837150830354 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 936809 (mod 8388608): B = 8840840769298 (mod 79164837199872), clock 43, endpoint 3504522476 + 31381059609 z. -/
def route1505 : Chain :=
  ⟨⟨8840840769298, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8840840769298 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 936993 (mod 8388608): B = 8842577211154 (mod 79164837199872), clock 43, endpoint 283922075036 + 2541865828329 z. -/
def route1506 : Chain :=
  ⟨⟨8842577211154, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8842577211154 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 937161 (mod 8388608): B = 8844162658066 (mod 79164837199872), clock 43, endpoint 10517517830 + 94143178827 z. -/
def route1507 : Chain :=
  ⟨⟨8844162658066, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8844162658066 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 937373 (mod 8388608): B = 8846163341074 (mod 79164837199872), clock 43, endpoint 10519897052 + 94143178827 z. -/
def route1508 : Chain :=
  ⟨⟨8846163341074, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8846163341074 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 937668 (mod 8388608): B = 8848947310354 (mod 79164837199872), clock 43, endpoint 94708869833 + 847288609443 z. -/
def route1509 : Chain :=
  ⟨⟨8848947310354, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8848947310354 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 938395 (mod 8388608): B = 8855808143122 (mod 79164837199872), clock 43, endpoint 31594100078 + 282429536481 z. -/
def route1510 : Chain :=
  ⟨⟨8855808143122, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8855808143122 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 938464 (mod 8388608): B = 8856459308818 (mod 79164837199872), clock 43, endpoint 31596423185 + 282429536481 z. -/
def route1511 : Chain :=
  ⟨⟨8856459308818, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8856459308818 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 938474 (mod 8388608): B = 8856553680658 (mod 79164837199872), clock 43, endpoint 3510751097 + 31381059609 z. -/
def route1512 : Chain :=
  ⟨⟨8856553680658, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8856553680658 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 938657 (mod 8388608): B = 8858280685330 (mod 79164837199872), clock 43, endpoint 10534307051 + 94143178827 z. -/
def route1513 : Chain :=
  ⟨⟨8858280685330, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8858280685330 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 938672 (mod 8388608): B = 8858422243090 (mod 79164837199872), clock 43, endpoint 284430835577 + 2541865828329 z. -/
def route1514 : Chain :=
  ⟨⟨8858422243090, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8858422243090 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 938684 (mod 8388608): B = 8858535489298 (mod 79164837199872), clock 43, endpoint 31603830194 + 282429536481 z. -/
def route1515 : Chain :=
  ⟨⟨8858535489298, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8858535489298 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 939249 (mod 8388608): B = 8863867498258 (mod 79164837199872), clock 43, endpoint 10540950914 + 94143178827 z. -/
def route1516 : Chain :=
  ⟨⟨8863867498258, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8863867498258 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 939378 (mod 8388608): B = 8865084894994 (mod 79164837199872), clock 43, endpoint 3514132883 + 31381059609 z. -/
def route1517 : Chain :=
  ⟨⟨8865084894994, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8865084894994 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 939531 (mod 8388608): B = 8866528784146 (mod 79164837199872), clock 43, endpoint 10544115728 + 94143178827 z. -/
def route1518 : Chain :=
  ⟨⟨8866528784146, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8866528784146 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 939665 (mod 8388608): B = 8867793366802 (mod 79164837199872), clock 43, endpoint 94910576168 + 847288609443 z. -/
def route1519 : Chain :=
  ⟨⟨8867793366802, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8867793366802 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 939738 (mod 8388608): B = 8868482281234 (mod 79164837199872), clock 43, endpoint 10546438835 + 94143178827 z. -/
def route1520 : Chain :=
  ⟨⟨8868482281234, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8868482281234 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 939908 (mod 8388608): B = 8870086602514 (mod 79164837199872), clock 43, endpoint 94935120302 + 847288609443 z. -/
def route1521 : Chain :=
  ⟨⟨8870086602514, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8870086602514 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 940161 (mod 8388608): B = 8872474210066 (mod 79164837199872), clock 43, endpoint 10551186056 + 94143178827 z. -/
def route1522 : Chain :=
  ⟨⟨8872474210066, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8872474210066 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 940317 (mod 8388608): B = 8873946410770 (mod 79164837199872), clock 43, endpoint 3517645601 + 31381059609 z. -/
def route1523 : Chain :=
  ⟨⟨8873946410770, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8873946410770 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 940527 (mod 8388608): B = 8875928219410 (mod 79164837199872), clock 43, endpoint 3518431193 + 31381059609 z. -/
def route1524 : Chain :=
  ⟨⟨8875928219410, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8875928219410 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 941014 (mod 8388608): B = 8880524128018 (mod 79164837199872), clock 43, endpoint 95046831470 + 847288609443 z. -/
def route1525 : Chain :=
  ⟨⟨8880524128018, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8880524128018 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 941442 (mod 8388608): B = 8884563242770 (mod 79164837199872), clock 43, endpoint 10565562386 + 94143178827 z. -/
def route1526 : Chain :=
  ⟨⟨8884563242770, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884563242770 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 941535 (mod 8388608): B = 8885440900882 (mod 79164837199872), clock 43, endpoint 1174067345 + 10460353203 z. -/
def route1527 : Chain :=
  ⟨⟨8885440900882, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885440900882 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 941544 (mod 8388608): B = 8885525835538 (mod 79164837199872), clock 43, endpoint 95100363947 + 847288609443 z. -/
def route1528 : Chain :=
  ⟨⟨8885525835538, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8885525835538 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 941806 (mod 8388608): B = 8887998377746 (mod 79164837199872), clock 43, endpoint 31708942391 + 282429536481 z. -/
def route1529 : Chain :=
  ⟨⟨8887998377746, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8887998377746 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 941979 (mod 8388608): B = 8889631010578 (mod 79164837199872), clock 43, endpoint 285432902939 + 2541865828329 z. -/
def route1530 : Chain :=
  ⟨⟨8889631010578, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889631010578 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 942001 (mod 8388608): B = 8889838628626 (mod 79164837199872), clock 43, endpoint 10571835899 + 94143178827 z. -/
def route1531 : Chain :=
  ⟨⟨8889838628626, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889838628626 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 942093 (mod 8388608): B = 8890706849554 (mod 79164837199872), clock 43, endpoint 3524289464 + 31381059609 z. -/
def route1532 : Chain :=
  ⟨⟨8890706849554, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8890706849554 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 942409 (mod 8388608): B = 8893688999698 (mod 79164837199872), clock 43, endpoint 31729244330 + 282429536481 z. -/
def route1533 : Chain :=
  ⟨⟨8893688999698, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8893688999698 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 942719 (mod 8388608): B = 8896614526738 (mod 79164837199872), clock 43, endpoint 1175543759 + 10460353203 z. -/
def route1534 : Chain :=
  ⟨⟨8896614526738, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8896614526738 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 942940 (mod 8388608): B = 8898700144402 (mod 79164837199872), clock 43, endpoint 10582374053 + 94143178827 z. -/
def route1535 : Chain :=
  ⟨⟨8898700144402, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8898700144402 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 943341 (mod 8388608): B = 8902484455186 (mod 79164837199872), clock 43, endpoint 31760623118 + 282429536481 z. -/
def route1536 : Chain :=
  ⟨⟨8902484455186, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8902484455186 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 943457 (mod 8388608): B = 8903579168530 (mod 79164837199872), clock 43, endpoint 31764528629 + 282429536481 z. -/
def route1537 : Chain :=
  ⟨⟨8903579168530, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8903579168530 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 943670 (mod 8388608): B = 8905589288722 (mod 79164837199872), clock 43, endpoint 10590566654 + 94143178827 z. -/
def route1538 : Chain :=
  ⟨⟨8905589288722, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8905589288722 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 944192 (mod 8388608): B = 8910515498770 (mod 79164837199872), clock 43, endpoint 10596424925 + 94143178827 z. -/
def route1539 : Chain :=
  ⟨⟨8910515498770, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8910515498770 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 945120 (mod 8388608): B = 8919273205522 (mod 79164837199872), clock 43, endpoint 3535613210 + 31381059609 z. -/
def route1540 : Chain :=
  ⟨⟨8919273205522, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8919273205522 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 945124 (mod 8388608): B = 8919310954258 (mod 79164837199872), clock 43, endpoint 31820653559 + 282429536481 z. -/
def route1541 : Chain :=
  ⟨⟨8919310954258, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8919310954258 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 945225 (mod 8388608): B = 8920264109842 (mod 79164837199872), clock 43, endpoint 3536006006 + 31381059609 z. -/
def route1542 : Chain :=
  ⟨⟨8920264109842, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8920264109842 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 945275 (mod 8388608): B = 8920735969042 (mod 79164837199872), clock 43, endpoint 31825737461 + 282429536481 z. -/
def route1543 : Chain :=
  ⟨⟨8920735969042, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8920735969042 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 945330 (mod 8388608): B = 8921255014162 (mod 79164837199872), clock 43, endpoint 3536398802 + 31381059609 z. -/
def route1544 : Chain :=
  ⟨⟨8921255014162, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8921255014162 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 945375 (mod 8388608): B = 8921679687442 (mod 79164837199872), clock 43, endpoint 95487312854 + 847288609443 z. -/
def route1545 : Chain :=
  ⟨⟨8921679687442, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8921679687442 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 945750 (mod 8388608): B = 8925218631442 (mod 79164837199872), clock 43, endpoint 286575568805 + 2541865828329 z. -/
def route1546 : Chain :=
  ⟨⟨8925218631442, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8925218631442 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 945863 (mod 8388608): B = 8926285033234 (mod 79164837199872), clock 43, endpoint 10615178126 + 94143178827 z. -/
def route1547 : Chain :=
  ⟨⟨8926285033234, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8926285033234 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 945922 (mod 8388608): B = 8926841827090 (mod 79164837199872), clock 43, endpoint 3538613423 + 31381059609 z. -/
def route1548 : Chain :=
  ⟨⟨8926841827090, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8926841827090 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 946000 (mod 8388608): B = 8927577927442 (mod 79164837199872), clock 43, endpoint 95550440771 + 847288609443 z. -/
def route1549 : Chain :=
  ⟨⟨8927577927442, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8927577927442 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 946046 (mod 8388608): B = 8928012037906 (mod 79164837199872), clock 43, endpoint 95555086985 + 847288609443 z. -/
def route1550 : Chain :=
  ⟨⟨8928012037906, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8928012037906 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 946051 (mod 8388608): B = 8928059223826 (mod 79164837199872), clock 43, endpoint 95555592008 + 847288609443 z. -/
def route1551 : Chain :=
  ⟨⟨8928059223826, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8928059223826 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 946158 (mod 8388608): B = 8929069002514 (mod 79164837199872), clock 43, endpoint 31855466504 + 282429536481 z. -/
def route1552 : Chain :=
  ⟨⟨8929069002514, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8929069002514 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 946797 (mod 8388608): B = 8935099363090 (mod 79164837199872), clock 43, endpoint 3541886723 + 31381059609 z. -/
def route1553 : Chain :=
  ⟨⟨8935099363090, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8935099363090 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 946804 (mod 8388608): B = 8935165423378 (mod 79164837199872), clock 43, endpoint 10625738726 + 94143178827 z. -/
def route1554 : Chain :=
  ⟨⟨8935165423378, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8935165423378 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 946893 (mod 8388608): B = 8936005332754 (mod 79164837199872), clock 43, endpoint 31880212652 + 282429536481 z. -/
def route1555 : Chain :=
  ⟨⟨8936005332754, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8936005332754 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 947863 (mod 8388608): B = 8945159401234 (mod 79164837199872), clock 43, endpoint 31912870826 + 282429536481 z. -/
def route1556 : Chain :=
  ⟨⟨8945159401234, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8945159401234 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 948351 (mod 8388608): B = 8949764747026 (mod 79164837199872), clock 43, endpoint 31929300920 + 282429536481 z. -/
def route1557 : Chain :=
  ⟨⟨8949764747026, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8949764747026 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 948547 (mod 8388608): B = 8951614435090 (mod 79164837199872), clock 43, endpoint 31935899891 + 282429536481 z. -/
def route1558 : Chain :=
  ⟨⟨8951614435090, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8951614435090 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 948882 (mod 8388608): B = 8954775891730 (mod 79164837199872), clock 43, endpoint 3549686528 + 31381059609 z. -/
def route1559 : Chain :=
  ⟨⟨8954775891730, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8954775891730 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 949159 (mod 8388608): B = 8957389991698 (mod 79164837199872), clock 43, endpoint 3550722761 + 31381059609 z. -/
def route1560 : Chain :=
  ⟨⟨8957389991698, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8957389991698 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 949538 (mod 8388608): B = 8960966684434 (mod 79164837199872), clock 43, endpoint 31969265105 + 282429536481 z. -/
def route1561 : Chain :=
  ⟨⟨8960966684434, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8960966684434 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 949570 (mod 8388608): B = 8961268674322 (mod 79164837199872), clock 43, endpoint 31970342486 + 282429536481 z. -/
def route1562 : Chain :=
  ⟨⟨8961268674322, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8961268674322 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 949883 (mod 8388608): B = 8964222512914 (mod 79164837199872), clock 43, endpoint 95942641916 + 847288609443 z. -/
def route1563 : Chain :=
  ⟨⟨8964222512914, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8964222512914 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 949961 (mod 8388608): B = 8964958613266 (mod 79164837199872), clock 43, endpoint 3553722974 + 31381059609 z. -/
def route1564 : Chain :=
  ⟨⟨8964958613266, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8964958613266 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 950057 (mod 8388608): B = 8965864582930 (mod 79164837199872), clock 43, endpoint 31986738911 + 282429536481 z. -/
def route1565 : Chain :=
  ⟨⟨8965864582930, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8965864582930 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 950145 (mod 8388608): B = 8966695055122 (mod 79164837199872), clock 43, endpoint 10663233905 + 94143178827 z. -/
def route1566 : Chain :=
  ⟨⟨8966695055122, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8966695055122 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 950283 (mod 8388608): B = 8967997386514 (mod 79164837199872), clock 43, endpoint 95983043789 + 847288609443 z. -/
def route1567 : Chain :=
  ⟨⟨8967997386514, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8967997386514 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 950354 (mod 8388608): B = 8968667426578 (mod 79164837199872), clock 43, endpoint 10665579458 + 94143178827 z. -/
def route1568 : Chain :=
  ⟨⟨8968667426578, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8968667426578 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 950683 (mod 8388608): B = 8971772260114 (mod 79164837199872), clock 43, endpoint 32007815219 + 282429536481 z. -/
def route1569 : Chain :=
  ⟨⟨8971772260114, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8971772260114 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 950738 (mod 8388608): B = 8972291305234 (mod 79164837199872), clock 43, endpoint 10669888991 + 94143178827 z. -/
def route1570 : Chain :=
  ⟨⟨8972291305234, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8972291305234 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 950946 (mod 8388608): B = 8974254239506 (mod 79164837199872), clock 43, endpoint 10672223321 + 94143178827 z. -/
def route1571 : Chain :=
  ⟨⟨8974254239506, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8974254239506 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 951251 (mod 8388608): B = 8977132580626 (mod 79164837199872), clock 43, endpoint 32026938770 + 282429536481 z. -/
def route1572 : Chain :=
  ⟨⟨8977132580626, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8977132580626 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 951564 (mod 8388608): B = 8980086419218 (mod 79164837199872), clock 43, endpoint 32037476924 + 282429536481 z. -/
def route1573 : Chain :=
  ⟨⟨8980086419218, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8980086419218 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 951966 (mod 8388608): B = 8983880167186 (mod 79164837199872), clock 43, endpoint 288459103949 + 2541865828329 z. -/
def route1574 : Chain :=
  ⟨⟨8983880167186, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8983880167186 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 952119 (mod 8388608): B = 8985324056338 (mod 79164837199872), clock 43, endpoint 3561795866 + 31381059609 z. -/
def route1575 : Chain :=
  ⟨⟨8985324056338, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8985324056338 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 952319 (mod 8388608): B = 8987211493138 (mod 79164837199872), clock 43, endpoint 32062896434 + 282429536481 z. -/
def route1576 : Chain :=
  ⟨⟨8987211493138, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8987211493138 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 952512 (mod 8388608): B = 8989032869650 (mod 79164837199872), clock 43, endpoint 10689798134 + 94143178827 z. -/
def route1577 : Chain :=
  ⟨⟨8989032869650, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8989032869650 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 952990 (mod 8388608): B = 8993543843602 (mod 79164837199872), clock 43, endpoint 96256463435 + 847288609443 z. -/
def route1578 : Chain :=
  ⟨⟨8993543843602, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8993543843602 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 953001 (mod 8388608): B = 8993647652626 (mod 79164837199872), clock 43, endpoint 10695286055 + 94143178827 z. -/
def route1579 : Chain :=
  ⟨⟨8993647652626, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8993647652626 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 953106 (mod 8388608): B = 8994638556946 (mod 79164837199872), clock 43, endpoint 10696464443 + 94143178827 z. -/
def route1580 : Chain :=
  ⟨⟨8994638556946, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8994638556946 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 953520 (mod 8388608): B = 8998545551122 (mod 79164837199872), clock 43, endpoint 96309995915 + 847288609443 z. -/
def route1581 : Chain :=
  ⟨⟨8998545551122, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8998545551122 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 954128 (mod 8388608): B = 9004283358994 (mod 79164837199872), clock 43, endpoint 289114220261 + 2541865828329 z. -/
def route1582 : Chain :=
  ⟨⟨9004283358994, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9004283358994 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 954529 (mod 8388608): B = 9008067669778 (mod 79164837199872), clock 43, endpoint 96411909629 + 847288609443 z. -/
def route1583 : Chain :=
  ⟨⟨9008067669778, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9008067669778 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 954775 (mod 8388608): B = 9010389217042 (mod 79164837199872), clock 43, endpoint 10715195198 + 94143178827 z. -/
def route1584 : Chain :=
  ⟨⟨9010389217042, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9010389217042 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 955115 (mod 8388608): B = 9013597859602 (mod 79164837199872), clock 43, endpoint 32157032789 + 282429536481 z. -/
def route1585 : Chain :=
  ⟨⟨9013597859602, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9013597859602 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 955452 (mod 8388608): B = 9016778190610 (mod 79164837199872), clock 43, endpoint 32168378981 + 282429536481 z. -/
def route1586 : Chain :=
  ⟨⟨9016778190610, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9016778190610 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 955566 (mod 8388608): B = 9017854029586 (mod 79164837199872), clock 43, endpoint 3574690796 + 31381059609 z. -/
def route1587 : Chain :=
  ⟨⟨9017854029586, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9017854029586 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 956478 (mod 8388608): B = 9026460741394 (mod 79164837199872), clock 43, endpoint 96608767736 + 847288609443 z. -/
def route1588 : Chain :=
  ⟨⟨9026460741394, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9026460741394 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 956922 (mod 8388608): B = 9030650851090 (mod 79164837199872), clock 43, endpoint 3579763475 + 31381059609 z. -/
def route1589 : Chain :=
  ⟨⟨9030650851090, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9030650851090 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 957422 (mod 8388608): B = 9035369443090 (mod 79164837199872), clock 43, endpoint 10744901795 + 94143178827 z. -/
def route1590 : Chain :=
  ⟨⟨9035369443090, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9035369443090 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 957636 (mod 8388608): B = 9037389000466 (mod 79164837199872), clock 43, endpoint 290177193440 + 2541865828329 z. -/
def route1591 : Chain :=
  ⟨⟨9037389000466, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9037389000466 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 957726 (mod 8388608): B = 9038238347026 (mod 79164837199872), clock 43, endpoint 32244940523 + 282429536481 z. -/
def route1592 : Chain :=
  ⟨⟨9038238347026, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9038238347026 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 957764 (mod 8388608): B = 9038596960018 (mod 79164837199872), clock 43, endpoint 290215979234 + 2541865828329 z. -/
def route1593 : Chain :=
  ⟨⟨9038596960018, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9038596960018 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 957998 (mod 8388608): B = 9040805261074 (mod 79164837199872), clock 43, endpoint 96762294839 + 847288609443 z. -/
def route1594 : Chain :=
  ⟨⟨9040805261074, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9040805261074 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 958001 (mod 8388608): B = 9040833572626 (mod 79164837199872), clock 43, endpoint 3583799921 + 31381059609 z. -/
def route1595 : Chain :=
  ⟨⟨9040833572626, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9040833572626 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 958255 (mod 8388608): B = 9043230617362 (mod 79164837199872), clock 43, endpoint 3584750114 + 31381059609 z. -/
def route1596 : Chain :=
  ⟨⟨9043230617362, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9043230617362 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 958571 (mod 8388608): B = 9046212767506 (mod 79164837199872), clock 43, endpoint 10757796725 + 94143178827 z. -/
def route1597 : Chain :=
  ⟨⟨9046212767506, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9046212767506 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 958604 (mod 8388608): B = 9046524194578 (mod 79164837199872), clock 43, endpoint 10758167075 + 94143178827 z. -/
def route1598 : Chain :=
  ⟨⟨9046524194578, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9046524194578 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 958813 (mod 8388608): B = 9048496566034 (mod 79164837199872), clock 43, endpoint 10760512628 + 94143178827 z. -/
def route1599 : Chain :=
  ⟨⟨9048496566034, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9048496566034 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 958875 (mod 8388608): B = 9049081671442 (mod 79164837199872), clock 43, endpoint 32283625313 + 282429536481 z. -/
def route1600 : Chain :=
  ⟨⟨9049081671442, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9049081671442 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 959163 (mod 8388608): B = 9051799580434 (mod 79164837199872), clock 43, endpoint 10764440588 + 94143178827 z. -/
def route1601 : Chain :=
  ⟨⟨9051799580434, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9051799580434 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 959266 (mod 8388608): B = 9052771610386 (mod 79164837199872), clock 43, endpoint 10765596530 + 94143178827 z. -/
def route1602 : Chain :=
  ⟨⟨9052771610386, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9052771610386 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 960400 (mod 8388608): B = 9063473377042 (mod 79164837199872), clock 43, endpoint 97004908064 + 847288609443 z. -/
def route1603 : Chain :=
  ⟨⟨9063473377042, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9063473377042 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 960663 (mod 8388608): B = 9065955356434 (mod 79164837199872), clock 43, endpoint 97031472293 + 847288609443 z. -/
def route1604 : Chain :=
  ⟨⟨9065955356434, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9065955356434 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 960674 (mod 8388608): B = 9066059165458 (mod 79164837199872), clock 43, endpoint 32344194449 + 282429536481 z. -/
def route1605 : Chain :=
  ⟨⟨9066059165458, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9066059165458 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 960832 (mod 8388608): B = 9067550240530 (mod 79164837199872), clock 43, endpoint 10783171343 + 94143178827 z. -/
def route1606 : Chain :=
  ⟨⟨9067550240530, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9067550240530 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 961424 (mod 8388608): B = 9073137053458 (mod 79164837199872), clock 43, endpoint 10789815206 + 94143178827 z. -/
def route1607 : Chain :=
  ⟨⟨9073137053458, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9073137053458 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 961491 (mod 8388608): B = 9073769344786 (mod 79164837199872), clock 43, endpoint 97115104163 + 847288609443 z. -/
def route1608 : Chain :=
  ⟨⟨9073769344786, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9073769344786 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 961648 (mod 8388608): B = 9075250982674 (mod 79164837199872), clock 43, endpoint 32376987299 + 282429536481 z. -/
def route1609 : Chain :=
  ⟨⟨9075250982674, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9075250982674 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 961935 (mod 8388608): B = 9077959454482 (mod 79164837199872), clock 43, endpoint 3598516676 + 31381059609 z. -/
def route1610 : Chain :=
  ⟨⟨9077959454482, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9077959454482 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 961981 (mod 8388608): B = 9078393564946 (mod 79164837199872), clock 43, endpoint 10796066273 + 94143178827 z. -/
def route1611 : Chain :=
  ⟨⟨9078393564946, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9078393564946 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 962266 (mod 8388608): B = 9081083162386 (mod 79164837199872), clock 43, endpoint 10799264756 + 94143178827 z. -/
def route1612 : Chain :=
  ⟨⟨9081083162386, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9081083162386 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 962346 (mod 8388608): B = 9081838137106 (mod 79164837199872), clock 43, endpoint 32400487721 + 282429536481 z. -/
def route1613 : Chain :=
  ⟨⟨9081838137106, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9081838137106 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 962620 (mod 8388608): B = 9084423925522 (mod 79164837199872), clock 43, endpoint 97229138438 + 847288609443 z. -/
def route1614 : Chain :=
  ⟨⟨9084423925522, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9084423925522 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 962642 (mod 8388608): B = 9084631543570 (mod 79164837199872), clock 43, endpoint 10803484505 + 94143178827 z. -/
def route1615 : Chain :=
  ⟨⟨9084631543570, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9084631543570 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 962715 (mod 8388608): B = 9085320458002 (mod 79164837199872), clock 43, endpoint 10804303766 + 94143178827 z. -/
def route1616 : Chain :=
  ⟨⟨9085320458002, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9085320458002 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 962801 (mod 8388608): B = 9086132055826 (mod 79164837199872), clock 43, endpoint 32415806765 + 282429536481 z. -/
def route1617 : Chain :=
  ⟨⟨9086132055826, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9086132055826 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 962817 (mod 8388608): B = 9086283050770 (mod 79164837199872), clock 43, endpoint 10805448485 + 94143178827 z. -/
def route1618 : Chain :=
  ⟨⟨9086283050770, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9086283050770 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 962944 (mod 8388608): B = 9087481573138 (mod 79164837199872), clock 43, endpoint 3602291258 + 31381059609 z. -/
def route1619 : Chain :=
  ⟨⟨9087481573138, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9087481573138 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 963204 (mod 8388608): B = 9089935240978 (mod 79164837199872), clock 43, endpoint 97288125167 + 847288609443 z. -/
def route1620 : Chain :=
  ⟨⟨9089935240978, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9089935240978 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 963297 (mod 8388608): B = 9090812899090 (mod 79164837199872), clock 43, endpoint 3603611801 + 31381059609 z. -/
def route1621 : Chain :=
  ⟨⟨9090812899090, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9090812899090 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 963536 (mod 8388608): B = 9093068386066 (mod 79164837199872), clock 43, endpoint 3604505879 + 31381059609 z. -/
def route1622 : Chain :=
  ⟨⟨9093068386066, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9093068386066 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 963911 (mod 8388608): B = 9096607330066 (mod 79164837199872), clock 43, endpoint 32453178491 + 282429536481 z. -/
def route1623 : Chain :=
  ⟨⟨9096607330066, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9096607330066 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 964434 (mod 8388608): B = 9101542977298 (mod 79164837199872), clock 43, endpoint 32470786973 + 282429536481 z. -/
def route1624 : Chain :=
  ⟨⟨9101542977298, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9101542977298 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 964758 (mod 8388608): B = 9104600624914 (mod 79164837199872), clock 43, endpoint 3609077276 + 31381059609 z. -/
def route1625 : Chain :=
  ⟨⟨9104600624914, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9104600624914 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 964767 (mod 8388608): B = 9104685559570 (mod 79164837199872), clock 43, endpoint 3609110945 + 31381059609 z. -/
def route1626 : Chain :=
  ⟨⟨9104685559570, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9104685559570 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 964833 (mod 8388608): B = 9105308413714 (mod 79164837199872), clock 43, endpoint 97452661781 + 847288609443 z. -/
def route1627 : Chain :=
  ⟨⟨9105308413714, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9105308413714 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 964846 (mod 8388608): B = 9105431097106 (mod 79164837199872), clock 43, endpoint 292361924522 + 2541865828329 z. -/
def route1628 : Chain :=
  ⟨⟨9105431097106, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9105431097106 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 965106 (mod 8388608): B = 9107884764946 (mod 79164837199872), clock 43, endpoint 32493412019 + 282429536481 z. -/
def route1629 : Chain :=
  ⟨⟨9107884764946, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9107884764946 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 965626 (mod 8388608): B = 9112792100626 (mod 79164837199872), clock 43, endpoint 1204108130 + 10460353203 z. -/
def route1630 : Chain :=
  ⟨⟨9112792100626, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9112792100626 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 965998 (mod 8388608): B = 9116302733074 (mod 79164837199872), clock 43, endpoint 97570332224 + 847288609443 z. -/
def route1631 : Chain :=
  ⟨⟨9116302733074, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9116302733074 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 966369 (mod 8388608): B = 9119803928338 (mod 79164837199872), clock 43, endpoint 10845311663 + 94143178827 z. -/
def route1632 : Chain :=
  ⟨⟨9119803928338, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9119803928338 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 966382 (mod 8388608): B = 9119926611730 (mod 79164837199872), clock 43, endpoint 292827354059 + 2541865828329 z. -/
def route1633 : Chain :=
  ⟨⟨9119926611730, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9119926611730 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 966487 (mod 8388608): B = 9120917516050 (mod 79164837199872), clock 43, endpoint 32539907837 + 282429536481 z. -/
def route1634 : Chain :=
  ⟨⟨9120917516050, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9120917516050 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 967063 (mod 8388608): B = 9126353334034 (mod 79164837199872), clock 43, endpoint 10853100245 + 94143178827 z. -/
def route1635 : Chain :=
  ⟨⟨9126353334034, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9126353334034 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 967369 (mod 8388608): B = 9129241112338 (mod 79164837199872), clock 43, endpoint 32569603211 + 282429536481 z. -/
def route1636 : Chain :=
  ⟨⟨9129241112338, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9129241112338 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 967424 (mod 8388608): B = 9129760157458 (mod 79164837199872), clock 43, endpoint 97714364888 + 847288609443 z. -/
def route1637 : Chain :=
  ⟨⟨9129760157458, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9129760157458 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 967516 (mod 8388608): B = 9130628378386 (mod 79164837199872), clock 43, endpoint 10858184147 + 94143178827 z. -/
def route1638 : Chain :=
  ⟨⟨9130628378386, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9130628378386 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 967645 (mod 8388608): B = 9131845775122 (mod 79164837199872), clock 43, endpoint 3619877294 + 31381059609 z. -/
def route1639 : Chain :=
  ⟨⟨9131845775122, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9131845775122 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 967931 (mod 8388608): B = 9134544809746 (mod 79164837199872), clock 43, endpoint 97765574258 + 847288609443 z. -/
def route1640 : Chain :=
  ⟨⟨9134544809746, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9134544809746 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 968043 (mod 8388608): B = 9135601774354 (mod 79164837199872), clock 43, endpoint 10864098533 + 94143178827 z. -/
def route1641 : Chain :=
  ⟨⟨9135601774354, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9135601774354 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 968664 (mod 8388608): B = 9141462265618 (mod 79164837199872), clock 43, endpoint 97839610688 + 847288609443 z. -/
def route1642 : Chain :=
  ⟨⟨9141462265618, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9141462265618 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 968797 (mod 8388608): B = 9142717411090 (mod 79164837199872), clock 43, endpoint 3624186827 + 31381059609 z. -/
def route1643 : Chain :=
  ⟨⟨9142717411090, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9142717411090 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 968980 (mod 8388608): B = 9144444415762 (mod 79164837199872), clock 43, endpoint 97871528159 + 847288609443 z. -/
def route1644 : Chain :=
  ⟨⟨9144444415762, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9144444415762 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 969421 (mod 8388608): B = 9148606213906 (mod 79164837199872), clock 43, endpoint 3626521157 + 31381059609 z. -/
def route1645 : Chain :=
  ⟨⟨9148606213906, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9148606213906 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 969606 (mod 8388608): B = 9150352092946 (mod 79164837199872), clock 43, endpoint 10881639677 + 94143178827 z. -/
def route1646 : Chain :=
  ⟨⟨9150352092946, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9150352092946 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 970124 (mod 8388608): B = 9155240554258 (mod 79164837199872), clock 43, endpoint 97987077506 + 847288609443 z. -/
def route1647 : Chain :=
  ⟨⟨9155240554258, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9155240554258 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 970475 (mod 8388608): B = 9158553005842 (mod 79164837199872), clock 43, endpoint 10891392239 + 94143178827 z. -/
def route1648 : Chain :=
  ⟨⟨9158553005842, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9158553005842 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 970560 (mod 8388608): B = 9159355166482 (mod 79164837199872), clock 43, endpoint 32677038515 + 282429536481 z. -/
def route1649 : Chain :=
  ⟨⟨9159355166482, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9159355166482 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 971058 (mod 8388608): B = 9164054884114 (mod 79164837199872), clock 43, endpoint 294244247612 + 2541865828329 z. -/
def route1650 : Chain :=
  ⟨⟨9164054884114, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9164054884114 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 971823 (mod 8388608): B = 9171274329874 (mod 79164837199872), clock 43, endpoint 1211835611 + 10460353203 z. -/
def route1651 : Chain :=
  ⟨⟨9171274329874, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9171274329874 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 972004 (mod 8388608): B = 9172982460178 (mod 79164837199872), clock 43, endpoint 98176966292 + 847288609443 z. -/
def route1652 : Chain :=
  ⟨⟨9172982460178, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9172982460178 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 972009 (mod 8388608): B = 9173029646098 (mod 79164837199872), clock 43, endpoint 10908607925 + 94143178827 z. -/
def route1653 : Chain :=
  ⟨⟨9173029646098, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9173029646098 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 972482 (mod 8388608): B = 9177493434130 (mod 79164837199872), clock 43, endpoint 1212657365 + 10460353203 z. -/
def route1654 : Chain :=
  ⟨⟨9177493434130, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9177493434130 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 972765 (mod 8388608): B = 9180164157202 (mod 79164837199872), clock 43, endpoint 32751276950 + 282429536481 z. -/
def route1655 : Chain :=
  ⟨⟨9180164157202, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9180164157202 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 972770 (mod 8388608): B = 9180211343122 (mod 79164837199872), clock 43, endpoint 884289022850 + 7625597484987 z. -/
def route1656 : Chain :=
  ⟨⟨9180211343122, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9180211343122 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 972932 (mod 8388608): B = 9181740166930 (mod 79164837199872), clock 43, endpoint 98270698628 + 847288609443 z. -/
def route1657 : Chain :=
  ⟨⟨9181740166930, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9181740166930 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 973043 (mod 8388608): B = 9182787694354 (mod 79164837199872), clock 43, endpoint 32760636716 + 282429536481 z. -/
def route1658 : Chain :=
  ⟨⟨9182787694354, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9182787694354 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 973085 (mod 8388608): B = 9183184056082 (mod 79164837199872), clock 43, endpoint 98286152348 + 847288609443 z. -/
def route1659 : Chain :=
  ⟨⟨9183184056082, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9183184056082 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 973538 (mod 8388608): B = 9187459100434 (mod 79164837199872), clock 43, endpoint 10925767496 + 94143178827 z. -/
def route1660 : Chain :=
  ⟨⟨9187459100434, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9187459100434 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 974598 (mod 8388608): B = 9197462515474 (mod 79164837199872), clock 43, endpoint 32812990805 + 282429536481 z. -/
def route1661 : Chain :=
  ⟨⟨9197462515474, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9197462515474 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 974711 (mod 8388608): B = 9198528917266 (mod 79164837199872), clock 43, endpoint 3646310591 + 31381059609 z. -/
def route1662 : Chain :=
  ⟨⟨9198528917266, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9198528917266 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 975155 (mod 8388608): B = 9202719026962 (mod 79164837199872), clock 43, endpoint 32831744006 + 282429536481 z. -/
def route1663 : Chain :=
  ⟨⟨9202719026962, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9202719026962 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 975233 (mod 8388608): B = 9203455127314 (mod 79164837199872), clock 43, endpoint 3648263348 + 31381059609 z. -/
def route1664 : Chain :=
  ⟨⟨9203455127314, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9203455127314 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 975508 (mod 8388608): B = 9206050352914 (mod 79164837199872), clock 43, endpoint 98530886666 + 847288609443 z. -/
def route1665 : Chain :=
  ⟨⟨9206050352914, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9206050352914 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 975698 (mod 8388608): B = 9207843417874 (mod 79164837199872), clock 43, endpoint 10950008618 + 94143178827 z. -/
def route1666 : Chain :=
  ⟨⟨9207843417874, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9207843417874 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 975766 (mod 8388608): B = 9208485146386 (mod 79164837199872), clock 43, endpoint 10950771764 + 94143178827 z. -/
def route1667 : Chain :=
  ⟨⟨9208485146386, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9208485146386 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 975929 (mod 8388608): B = 9210023407378 (mod 79164837199872), clock 43, endpoint 1216955675 + 10460353203 z. -/
def route1668 : Chain :=
  ⟨⟨9210023407378, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9210023407378 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 976112 (mod 8388608): B = 9211750412050 (mod 79164837199872), clock 43, endpoint 98591893490 + 847288609443 z. -/
def route1669 : Chain :=
  ⟨⟨9211750412050, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9211750412050 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 976354 (mod 8388608): B = 9214034210578 (mod 79164837199872), clock 43, endpoint 32872112207 + 282429536481 z. -/
def route1670 : Chain :=
  ⟨⟨9214034210578, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9214034210578 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 976395 (mod 8388608): B = 9214421135122 (mod 79164837199872), clock 43, endpoint 10957830869 + 94143178827 z. -/
def route1671 : Chain :=
  ⟨⟨9214421135122, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9214421135122 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 976594 (mod 8388608): B = 9216299134738 (mod 79164837199872), clock 43, endpoint 32880192581 + 282429536481 z. -/
def route1672 : Chain :=
  ⟨⟨9216299134738, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9216299134738 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 976722 (mod 8388608): B = 9217507094290 (mod 79164837199872), clock 43, endpoint 32884502114 + 282429536481 z. -/
def route1673 : Chain :=
  ⟨⟨9217507094290, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9217507094290 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 977113 (mod 8388608): B = 9221197033234 (mod 79164837199872), clock 43, endpoint 1218432089 + 10460353203 z. -/
def route1674 : Chain :=
  ⟨⟨9221197033234, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9221197033234 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 977539 (mod 8388608): B = 9225217273618 (mod 79164837199872), clock 43, endpoint 98736027158 + 847288609443 z. -/
def route1675 : Chain :=
  ⟨⟨9225217273618, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9225217273618 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 977907 (mod 8388608): B = 9228690157330 (mod 79164837199872), clock 43, endpoint 32924398961 + 282429536481 z. -/
def route1676 : Chain :=
  ⟨⟨9228690157330, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9228690157330 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 978098 (mod 8388608): B = 9230492659474 (mod 79164837199872), clock 43, endpoint 98792488775 + 847288609443 z. -/
def route1677 : Chain :=
  ⟨⟨9230492659474, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9230492659474 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 978323 (mod 8388608): B = 9232616025874 (mod 79164837199872), clock 43, endpoint 32938404941 + 282429536481 z. -/
def route1678 : Chain :=
  ⟨⟨9232616025874, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9232616025874 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 978343 (mod 8388608): B = 9232804769554 (mod 79164837199872), clock 43, endpoint 10979692769 + 94143178827 z. -/
def route1679 : Chain :=
  ⟨⟨9232804769554, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9232804769554 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 978551 (mod 8388608): B = 9234767703826 (mod 79164837199872), clock 43, endpoint 10982027099 + 94143178827 z. -/
def route1680 : Chain :=
  ⟨⟨9234767703826, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9234767703826 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 978927 (mod 8388608): B = 9238316085010 (mod 79164837199872), clock 43, endpoint 1220694095 + 10460353203 z. -/
def route1681 : Chain :=
  ⟨⟨9238316085010, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9238316085010 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 979489 (mod 8388608): B = 9243619782418 (mod 79164837199872), clock 43, endpoint 98932986272 + 847288609443 z. -/
def route1682 : Chain :=
  ⟨⟨9243619782418, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9243619782418 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 979819 (mod 8388608): B = 9246734053138 (mod 79164837199872), clock 43, endpoint 296898953438 + 2541865828329 z. -/
def route1683 : Chain :=
  ⟨⟨9246734053138, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9246734053138 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 979956 (mod 8388608): B = 9248026947346 (mod 79164837199872), clock 43, endpoint 98980155452 + 847288609443 z. -/
def route1684 : Chain :=
  ⟨⟨9248026947346, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9248026947346 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 980329 (mod 8388608): B = 9251547016978 (mod 79164837199872), clock 43, endpoint 11001981134 + 94143178827 z. -/
def route1685 : Chain :=
  ⟨⟨9251547016978, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9251547016978 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 980446 (mod 8388608): B = 9252651167506 (mod 79164837199872), clock 43, endpoint 33009882581 + 282429536481 z. -/
def route1686 : Chain :=
  ⟨⟨9252651167506, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9252651167506 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 980775 (mod 8388608): B = 9255756001042 (mod 79164837199872), clock 43, endpoint 33020959427 + 282429536481 z. -/
def route1687 : Chain :=
  ⟨⟨9255756001042, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9255756001042 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 981927 (mod 8388608): B = 9266627637010 (mod 79164837199872), clock 43, endpoint 99179235668 + 847288609443 z. -/
def route1688 : Chain :=
  ⟨⟨9266627637010, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9266627637010 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 982308 (mod 8388608): B = 9270223204114 (mod 79164837199872), clock 43, endpoint 99217718444 + 847288609443 z. -/
def route1689 : Chain :=
  ⟨⟨9270223204114, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9270223204114 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 982441 (mod 8388608): B = 9271478349586 (mod 79164837199872), clock 43, endpoint 1225075952 + 10460353203 z. -/
def route1690 : Chain :=
  ⟨⟨9271478349586, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9271478349586 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 982743 (mod 8388608): B = 9274328379154 (mod 79164837199872), clock 43, endpoint 297784966430 + 2541865828329 z. -/
def route1691 : Chain :=
  ⟨⟨9274328379154, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9274328379154 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 982924 (mod 8388608): B = 9276036509458 (mod 79164837199872), clock 43, endpoint 99279937322 + 847288609443 z. -/
def route1692 : Chain :=
  ⟨⟨9276036509458, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9276036509458 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 984906 (mod 8388608): B = 9294741008146 (mod 79164837199872), clock 43, endpoint 33160042865 + 282429536481 z. -/
def route1693 : Chain :=
  ⟨⟨9294741008146, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9294741008146 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 984972 (mod 8388608): B = 9295363862290 (mod 79164837199872), clock 43, endpoint 33162264965 + 282429536481 z. -/
def route1694 : Chain :=
  ⟨⟨9295363862290, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9295363862290 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 985059 (mod 8388608): B = 9296184897298 (mod 79164837199872), clock 43, endpoint 99495582302 + 847288609443 z. -/
def route1695 : Chain :=
  ⟨⟨9296184897298, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9296184897298 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 985366 (mod 8388608): B = 9299082112786 (mod 79164837199872), clock 43, endpoint 33175530245 + 282429536481 z. -/
def route1696 : Chain :=
  ⟨⟨9299082112786, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9299082112786 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 985792 (mod 8388608): B = 9303102353170 (mod 79164837199872), clock 43, endpoint 11063290970 + 94143178827 z. -/
def route1697 : Chain :=
  ⟨⟨9303102353170, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9303102353170 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 986095 (mod 8388608): B = 9305961819922 (mod 79164837199872), clock 43, endpoint 409877462 + 3486784401 z. -/
def route1698 : Chain :=
  ⟨⟨9305961819922, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9305961819922 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 986259 (mod 8388608): B = 9307509518098 (mod 79164837199872), clock 43, endpoint 298850363723 + 2541865828329 z. -/
def route1699 : Chain :=
  ⟨⟨9307509518098, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9307509518098 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 986825 (mod 8388608): B = 9312850964242 (mod 79164837199872), clock 43, endpoint 3691628021 + 31381059609 z. -/
def route1700 : Chain :=
  ⟨⟨9312850964242, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9312850964242 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 987083 (mod 8388608): B = 9315285757714 (mod 79164837199872), clock 43, endpoint 11077779530 + 94143178827 z. -/
def route1701 : Chain :=
  ⟨⟨9315285757714, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9315285757714 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 987289 (mod 8388608): B = 9317229817618 (mod 79164837199872), clock 43, endpoint 11080091414 + 94143178827 z. -/
def route1702 : Chain :=
  ⟨⟨9317229817618, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9317229817618 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 987393 (mod 8388608): B = 9318211284754 (mod 79164837199872), clock 43, endpoint 11081258579 + 94143178827 z. -/
def route1703 : Chain :=
  ⟨⟨9318211284754, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9318211284754 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 987487 (mod 8388608): B = 9319098380050 (mod 79164837199872), clock 43, endpoint 3694104506 + 31381059609 z. -/
def route1704 : Chain :=
  ⟨⟨9319098380050, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9319098380050 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 987518 (mod 8388608): B = 9319390932754 (mod 79164837199872), clock 43, endpoint 99743952791 + 847288609443 z. -/
def route1705 : Chain :=
  ⟨⟨9319390932754, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9319390932754 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 987880 (mod 8388608): B = 9322807193362 (mod 79164837199872), clock 43, endpoint 11086724054 + 94143178827 z. -/
def route1706 : Chain :=
  ⟨⟨9322807193362, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9322807193362 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 988052 (mod 8388608): B = 9324430389010 (mod 79164837199872), clock 43, endpoint 99797889287 + 847288609443 z. -/
def route1707 : Chain :=
  ⟨⟨9324430389010, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9324430389010 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 988265 (mod 8388608): B = 9326440509202 (mod 79164837199872), clock 43, endpoint 1232338313 + 10460353203 z. -/
def route1708 : Chain :=
  ⟨⟨9326440509202, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9326440509202 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 988463 (mod 8388608): B = 9328309071634 (mod 79164837199872), clock 43, endpoint 410861738 + 3486784401 z. -/
def route1709 : Chain :=
  ⟨⟨9328309071634, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9328309071634 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 988649 (mod 8388608): B = 9330064387858 (mod 79164837199872), clock 43, endpoint 11095354343 + 94143178827 z. -/
def route1710 : Chain :=
  ⟨⟨9330064387858, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9330064387858 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 988751 (mod 8388608): B = 9331026980626 (mod 79164837199872), clock 43, endpoint 11096499062 + 94143178827 z. -/
def route1711 : Chain :=
  ⟨⟨9331026980626, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9331026980626 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 988926 (mod 8388608): B = 9332678487826 (mod 79164837199872), clock 43, endpoint 11098463042 + 94143178827 z. -/
def route1712 : Chain :=
  ⟨⟨9332678487826, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9332678487826 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 988983 (mod 8388608): B = 9333216407314 (mod 79164837199872), clock 43, endpoint 3699700913 + 31381059609 z. -/
def route1713 : Chain :=
  ⟨⟨9333216407314, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9333216407314 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 988998 (mod 8388608): B = 9333357965074 (mod 79164837199872), clock 43, endpoint 33297813236 + 282429536481 z. -/
def route1714 : Chain :=
  ⟨⟨9333357965074, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9333357965074 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 989427 (mod 8388608): B = 9337406517010 (mod 79164837199872), clock 43, endpoint 299810312138 + 2541865828329 z. -/
def route1715 : Chain :=
  ⟨⟨9337406517010, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9337406517010 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 989518 (mod 8388608): B = 9338265300754 (mod 79164837199872), clock 43, endpoint 11105106905 + 94143178827 z. -/
def route1716 : Chain :=
  ⟨⟨9338265300754, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9338265300754 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 989760 (mod 8388608): B = 9340549099282 (mod 79164837199872), clock 43, endpoint 11107822808 + 94143178827 z. -/
def route1717 : Chain :=
  ⟨⟨9340549099282, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9340549099282 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 989827 (mod 8388608): B = 9341181390610 (mod 79164837199872), clock 43, endpoint 899794553231 + 7625597484987 z. -/
def route1718 : Chain :=
  ⟨⟨9341181390610, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9341181390610 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 990301 (mod 8388608): B = 9345654615826 (mod 79164837199872), clock 43, endpoint 33341682935 + 282429536481 z. -/
def route1719 : Chain :=
  ⟨⟨9345654615826, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9345654615826 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 990355 (mod 8388608): B = 9346164223762 (mod 79164837199872), clock 43, endpoint 300091509146 + 2541865828329 z. -/
def route1720 : Chain :=
  ⟨⟨9346164223762, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9346164223762 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 990852 (mod 8388608): B = 9350854504210 (mod 79164837199872), clock 43, endpoint 100080702371 + 847288609443 z. -/
def route1721 : Chain :=
  ⟨⟨9350854504210, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9350854504210 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 991284 (mod 8388608): B = 9354931367698 (mod 79164837199872), clock 43, endpoint 33374778797 + 282429536481 z. -/
def route1722 : Chain :=
  ⟨⟨9354931367698, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9354931367698 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 991288 (mod 8388608): B = 9354969116434 (mod 79164837199872), clock 43, endpoint 33374913470 + 282429536481 z. -/
def route1723 : Chain :=
  ⟨⟨9354969116434, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9354969116434 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 991396 (mod 8388608): B = 9355988332306 (mod 79164837199872), clock 43, endpoint 11126183213 + 94143178827 z. -/
def route1724 : Chain :=
  ⟨⟨9355988332306, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9355988332306 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 991471 (mod 8388608): B = 9356696121106 (mod 79164837199872), clock 43, endpoint 33381074756 + 282429536481 z. -/
def route1725 : Chain :=
  ⟨⟨9356696121106, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9356696121106 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 991609 (mod 8388608): B = 9357998452498 (mod 79164837199872), clock 43, endpoint 11128573658 + 94143178827 z. -/
def route1726 : Chain :=
  ⟨⟨9357998452498, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9357998452498 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 991779 (mod 8388608): B = 9359602773778 (mod 79164837199872), clock 43, endpoint 11130481523 + 94143178827 z. -/
def route1727 : Chain :=
  ⟨⟨9359602773778, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9359602773778 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 992004 (mod 8388608): B = 9361726140178 (mod 79164837199872), clock 43, endpoint 33399019919 + 282429536481 z. -/
def route1728 : Chain :=
  ⟨⟨9361726140178, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9361726140178 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 992752 (mod 8388608): B = 9368785153810 (mod 79164837199872), clock 43, endpoint 100272611252 + 847288609443 z. -/
def route1729 : Chain :=
  ⟨⟨9368785153810, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9368785153810 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 992895 (mod 8388608): B = 9370134671122 (mod 79164837199872), clock 43, endpoint 11143006103 + 94143178827 z. -/
def route1730 : Chain :=
  ⟨⟨9370134671122, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9370134671122 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 993487 (mod 8388608): B = 9375721484050 (mod 79164837199872), clock 43, endpoint 11149649966 + 94143178827 z. -/
def route1731 : Chain :=
  ⟨⟨9375721484050, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9375721484050 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 993604 (mod 8388608): B = 9376825634578 (mod 79164837199872), clock 43, endpoint 301076001695 + 2541865828329 z. -/
def route1732 : Chain :=
  ⟨⟨9376825634578, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9376825634578 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 993805 (mod 8388608): B = 9378722508562 (mod 79164837199872), clock 43, endpoint 11153218799 + 94143178827 z. -/
def route1733 : Chain :=
  ⟨⟨9378722508562, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9378722508562 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 993856 (mod 8388608): B = 9379203804946 (mod 79164837199872), clock 43, endpoint 3717930386 + 31381059609 z. -/
def route1734 : Chain :=
  ⟨⟨9379203804946, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9379203804946 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 993938 (mod 8388608): B = 9379977654034 (mod 79164837199872), clock 43, endpoint 3718237142 + 31381059609 z. -/
def route1735 : Chain :=
  ⟨⟨9379977654034, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9379977654034 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 994077 (mod 8388608): B = 9381289422610 (mod 79164837199872), clock 43, endpoint 11156271383 + 94143178827 z. -/
def route1736 : Chain :=
  ⟨⟨9381289422610, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9381289422610 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 994441 (mod 8388608): B = 9384724557586 (mod 79164837199872), clock 43, endpoint 33481069382 + 282429536481 z. -/
def route1737 : Chain :=
  ⟨⟨9384724557586, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384724557586 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 994462 (mod 8388608): B = 9384922738450 (mod 79164837199872), clock 43, endpoint 100445329241 + 847288609443 z. -/
def route1738 : Chain :=
  ⟨⟨9384922738450, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9384922738450 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 994569 (mod 8388608): B = 9385932517138 (mod 79164837199872), clock 43, endpoint 11161792973 + 94143178827 z. -/
def route1739 : Chain :=
  ⟨⟨9385932517138, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9385932517138 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 994587 (mod 8388608): B = 9386102386450 (mod 79164837199872), clock 43, endpoint 1240221665 + 10460353203 z. -/
def route1740 : Chain :=
  ⟨⟨9386102386450, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9386102386450 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 994630 (mod 8388608): B = 9386508185362 (mod 79164837199872), clock 43, endpoint 33487432676 + 282429536481 z. -/
def route1741 : Chain :=
  ⟨⟨9386508185362, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9386508185362 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 994724 (mod 8388608): B = 9387395280658 (mod 79164837199872), clock 43, endpoint 100471792466 + 847288609443 z. -/
def route1742 : Chain :=
  ⟨⟨9387395280658, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9387395280658 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 994782 (mod 8388608): B = 9387942637330 (mod 79164837199872), clock 43, endpoint 100477650737 + 847288609443 z. -/
def route1743 : Chain :=
  ⟨⟨9387942637330, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9387942637330 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 995158 (mod 8388608): B = 9391491018514 (mod 79164837199872), clock 43, endpoint 11168403167 + 94143178827 z. -/
def route1744 : Chain :=
  ⟨⟨9391491018514, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9391491018514 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 995451 (mod 8388608): B = 9394256113426 (mod 79164837199872), clock 43, endpoint 33515074289 + 282429536481 z. -/
def route1745 : Chain :=
  ⟨⟨9394256113426, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9394256113426 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 995645 (mod 8388608): B = 9396086927122 (mod 79164837199872), clock 43, endpoint 11173868642 + 94143178827 z. -/
def route1746 : Chain :=
  ⟨⟨9396086927122, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9396086927122 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 995677 (mod 8388608): B = 9396388917010 (mod 79164837199872), clock 43, endpoint 100568049923 + 847288609443 z. -/
def route1747 : Chain :=
  ⟨⟨9396388917010, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9396388917010 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 996274 (mod 8388608): B = 9402022915858 (mod 79164837199872), clock 43, endpoint 33542783237 + 282429536481 z. -/
def route1748 : Chain :=
  ⟨⟨9402022915858, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9402022915858 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 996363 (mod 8388608): B = 9402862825234 (mod 79164837199872), clock 43, endpoint 1242436286 + 10460353203 z. -/
def route1749 : Chain :=
  ⟨⟨9402862825234, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9402862825234 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 996775 (mod 8388608): B = 9406750945042 (mod 79164837199872), clock 43, endpoint 33559651019 + 282429536481 z. -/
def route1750 : Chain :=
  ⟨⟨9406750945042, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9406750945042 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 996819 (mod 8388608): B = 9407166181138 (mod 79164837199872), clock 43, endpoint 33561132419 + 282429536481 z. -/
def route1751 : Chain :=
  ⟨⟨9407166181138, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9407166181138 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 997376 (mod 8388608): B = 9412422692626 (mod 79164837199872), clock 43, endpoint 33579885620 + 282429536481 z. -/
def route1752 : Chain :=
  ⟨⟨9412422692626, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9412422692626 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 997956 (mod 8388608): B = 9417896259346 (mod 79164837199872), clock 43, endpoint 33599413190 + 282429536481 z. -/
def route1753 : Chain :=
  ⟨⟨9417896259346, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9417896259346 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 997963 (mod 8388608): B = 9417962319634 (mod 79164837199872), clock 43, endpoint 100798946603 + 847288609443 z. -/
def route1754 : Chain :=
  ⟨⟨9417962319634, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9417962319634 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 997976 (mod 8388608): B = 9418085003026 (mod 79164837199872), clock 43, endpoint 11200028852 + 94143178827 z. -/
def route1755 : Chain :=
  ⟨⟨9418085003026, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9418085003026 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 998169 (mod 8388608): B = 9419906379538 (mod 79164837199872), clock 43, endpoint 33606584525 + 282429536481 z. -/
def route1756 : Chain :=
  ⟨⟨9419906379538, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9419906379538 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 998177 (mod 8388608): B = 9419981877010 (mod 79164837199872), clock 43, endpoint 33606853868 + 282429536481 z. -/
def route1757 : Chain :=
  ⟨⟨9419981877010, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9419981877010 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 998349 (mod 8388608): B = 9421605072658 (mod 79164837199872), clock 43, endpoint 1244912771 + 10460353203 z. -/
def route1758 : Chain :=
  ⟨⟨9421605072658, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9421605072658 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 998382 (mod 8388608): B = 9421916499730 (mod 79164837199872), clock 43, endpoint 3734861762 + 31381059609 z. -/
def route1759 : Chain :=
  ⟨⟨9421916499730, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9421916499730 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 998665 (mod 8388608): B = 9424587222802 (mod 79164837199872), clock 43, endpoint 3735920441 + 31381059609 z. -/
def route1760 : Chain :=
  ⟨⟨9424587222802, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9424587222802 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 998792 (mod 8388608): B = 9425785745170 (mod 79164837199872), clock 43, endpoint 33627559826 + 282429536481 z. -/
def route1761 : Chain :=
  ⟨⟨9425785745170, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9425785745170 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 998990 (mod 8388608): B = 9427654307602 (mod 79164837199872), clock 43, endpoint 11211408713 + 94143178827 z. -/
def route1762 : Chain :=
  ⟨⟨9427654307602, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9427654307602 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 999020 (mod 8388608): B = 9427937423122 (mod 79164837199872), clock 43, endpoint 11211745394 + 94143178827 z. -/
def route1763 : Chain :=
  ⟨⟨9427937423122, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9427937423122 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 999172 (mod 8388608): B = 9429371875090 (mod 79164837199872), clock 43, endpoint 100921061252 + 847288609443 z. -/
def route1764 : Chain :=
  ⟨⟨9429371875090, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9429371875090 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 999350 (mod 8388608): B = 9431051693842 (mod 79164837199872), clock 43, endpoint 33646346696 + 282429536481 z. -/
def route1765 : Chain :=
  ⟨⟨9431051693842, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9431051693842 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 999876 (mod 8388608): B = 9436015652626 (mod 79164837199872), clock 43, endpoint 100992168542 + 847288609443 z. -/
def route1766 : Chain :=
  ⟨⟨9436015652626, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9436015652626 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 1000125 (mod 8388608): B = 9438365511442 (mod 79164837199872), clock 43, endpoint 1247127392 + 10460353203 z. -/
def route1767 : Chain :=
  ⟨⟨9438365511442, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9438365511442 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 1000656 (mod 8388608): B = 9443376656146 (mod 79164837199872), clock 43, endpoint 11230105799 + 94143178827 z. -/
def route1768 : Chain :=
  ⟨⟨9443376656146, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9443376656146 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 1000971 (mod 8388608): B = 9446349369106 (mod 79164837199872), clock 43, endpoint 11233640963 + 94143178827 z. -/
def route1769 : Chain :=
  ⟨⟨9446349369106, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9446349369106 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 1001071 (mod 8388608): B = 9447293087506 (mod 79164837199872), clock 43, endpoint 3744921080 + 31381059609 z. -/
def route1770 : Chain :=
  ⟨⟨9447293087506, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9447293087506 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 1001433 (mod 8388608): B = 9450709348114 (mod 79164837199872), clock 43, endpoint 3746275292 + 31381059609 z. -/
def route1771 : Chain :=
  ⟨⟨9450709348114, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9450709348114 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 1001623 (mod 8388608): B = 9452502413074 (mod 79164837199872), clock 43, endpoint 33722874569 + 282429536481 z. -/
def route1772 : Chain :=
  ⟨⟨9452502413074, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9452502413074 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 1001704 (mod 8388608): B = 9453266824978 (mod 79164837199872), clock 43, endpoint 33725601695 + 282429536481 z. -/
def route1773 : Chain :=
  ⟨⟨9453266824978, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9453266824978 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 1002393 (mod 8388608): B = 9459769044754 (mod 79164837199872), clock 43, endpoint 33748799102 + 282429536481 z. -/
def route1774 : Chain :=
  ⟨⟨9459769044754, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9459769044754 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 1002537 (mod 8388608): B = 9461127999250 (mod 79164837199872), clock 43, endpoint 11251215776 + 94143178827 z. -/
def route1775 : Chain :=
  ⟨⟨9461127999250, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9461127999250 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 1002727 (mod 8388608): B = 9462921064210 (mod 79164837199872), clock 43, endpoint 33760044290 + 282429536481 z. -/
def route1776 : Chain :=
  ⟨⟨9462921064210, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9462921064210 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 1002862 (mod 8388608): B = 9464195084050 (mod 79164837199872), clock 43, endpoint 101293768496 + 847288609443 z. -/
def route1777 : Chain :=
  ⟨⟨9464195084050, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464195084050 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 1002919 (mod 8388608): B = 9464733003538 (mod 79164837199872), clock 43, endpoint 11255502863 + 94143178827 z. -/
def route1778 : Chain :=
  ⟨⟨9464733003538, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9464733003538 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 1003086 (mod 8388608): B = 9466309013266 (mod 79164837199872), clock 43, endpoint 3752459021 + 31381059609 z. -/
def route1779 : Chain :=
  ⟨⟨9466309013266, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9466309013266 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 1003329 (mod 8388608): B = 9468602248978 (mod 79164837199872), clock 43, endpoint 33780312560 + 282429536481 z. -/
def route1780 : Chain :=
  ⟨⟨9468602248978, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9468602248978 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 1003677 (mod 8388608): B = 9471886389010 (mod 79164837199872), clock 43, endpoint 1251556634 + 10460353203 z. -/
def route1781 : Chain :=
  ⟨⟨9471886389010, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9471886389010 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 1004048 (mod 8388608): B = 9475387584274 (mod 79164837199872), clock 43, endpoint 33804520013 + 282429536481 z. -/
def route1782 : Chain :=
  ⟨⟨9475387584274, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9475387584274 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 1004100 (mod 8388608): B = 9475878317842 (mod 79164837199872), clock 43, endpoint 101418812282 + 847288609443 z. -/
def route1783 : Chain :=
  ⟨⟨9475878317842, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9475878317842 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 1004663 (mod 8388608): B = 9481191452434 (mod 79164837199872), clock 43, endpoint 33825225971 + 282429536481 z. -/
def route1784 : Chain :=
  ⟨⟨9481191452434, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9481191452434 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 1004765 (mod 8388608): B = 9482154045202 (mod 79164837199872), clock 43, endpoint 11276220044 + 94143178827 z. -/
def route1785 : Chain :=
  ⟨⟨9482154045202, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9482154045202 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 1004777 (mod 8388608): B = 9482267291410 (mod 79164837199872), clock 43, endpoint 11276354717 + 94143178827 z. -/
def route1786 : Chain :=
  ⟨⟨9482267291410, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9482267291410 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 1005406 (mod 8388608): B = 9488203280146 (mod 79164837199872), clock 43, endpoint 33850241462 + 282429536481 z. -/
def route1787 : Chain :=
  ⟨⟨9488203280146, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9488203280146 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 1005671 (mod 8388608): B = 9490704133906 (mod 79164837199872), clock 43, endpoint 11286387848 + 94143178827 z. -/
def route1788 : Chain :=
  ⟨⟨9490704133906, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9490704133906 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 1006079 (mod 8388608): B = 9494554504978 (mod 79164837199872), clock 43, endpoint 33872900177 + 282429536481 z. -/
def route1789 : Chain :=
  ⟨⟨9494554504978, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9494554504978 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 1006590 (mod 8388608): B = 9499376906002 (mod 79164837199872), clock 43, endpoint 33890104640 + 282429536481 z. -/
def route1790 : Chain :=
  ⟨⟨9499376906002, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9499376906002 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 1006744 (mod 8388608): B = 9500830232338 (mod 79164837199872), clock 43, endpoint 33895289546 + 282429536481 z. -/
def route1791 : Chain :=
  ⟨⟨9500830232338, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9500830232338 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 1006842 (mod 8388608): B = 9501755076370 (mod 79164837199872), clock 43, endpoint 3766509893 + 31381059609 z. -/
def route1792 : Chain :=
  ⟨⟨9501755076370, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9501755076370 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 1006855 (mod 8388608): B = 9501877759762 (mod 79164837199872), clock 43, endpoint 11299675574 + 94143178827 z. -/
def route1793 : Chain :=
  ⟨⟨9501877759762, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9501877759762 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 1007127 (mod 8388608): B = 9504444673810 (mod 79164837199872), clock 43, endpoint 33908184476 + 282429536481 z. -/
def route1794 : Chain :=
  ⟨⟨9504444673810, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9504444673810 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 1007410 (mod 8388608): B = 9507115396882 (mod 79164837199872), clock 43, endpoint 11305904195 + 94143178827 z. -/
def route1795 : Chain :=
  ⟨⟨9507115396882, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9507115396882 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 1007746 (mod 8388608): B = 9510286290706 (mod 79164837199872), clock 43, endpoint 3769891679 + 31381059609 z. -/
def route1796 : Chain :=
  ⟨⟨9510286290706, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9510286290706 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 1008895 (mod 8388608): B = 9521129615122 (mod 79164837199872), clock 43, endpoint 3774189989 + 31381059609 z. -/
def route1797 : Chain :=
  ⟨⟨9521129615122, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9521129615122 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 1009102 (mod 8388608): B = 9523083112210 (mod 79164837199872), clock 43, endpoint 33974679224 + 282429536481 z. -/
def route1798 : Chain :=
  ⟨⟨9523083112210, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9523083112210 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 1009522 (mod 8388608): B = 9527046729490 (mod 79164837199872), clock 43, endpoint 3776535542 + 31381059609 z. -/
def route1799 : Chain :=
  ⟨⟨9527046729490, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527046729490 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 1009570 (mod 8388608): B = 9527499714322 (mod 79164837199872), clock 43, endpoint 11330145317 + 94143178827 z. -/
def route1800 : Chain :=
  ⟨⟨9527499714322, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527499714322 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 1009592 (mod 8388608): B = 9527707332370 (mod 79164837199872), clock 43, endpoint 3776797406 + 31381059609 z. -/
def route1801 : Chain :=
  ⟨⟨9527707332370, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9527707332370 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 1009716 (mod 8388608): B = 9528877543186 (mod 79164837199872), clock 43, endpoint 101986054526 + 847288609443 z. -/
def route1802 : Chain :=
  ⟨⟨9528877543186, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9528877543186 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 1009902 (mod 8388608): B = 9530632859410 (mod 79164837199872), clock 43, endpoint 102004841396 + 847288609443 z. -/
def route1803 : Chain :=
  ⟨⟨9530632859410, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9530632859410 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 1010578 (mod 8388608): B = 9537012395794 (mod 79164837199872), clock 43, endpoint 11341457840 + 94143178827 z. -/
def route1804 : Chain :=
  ⟨⟨9537012395794, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9537012395794 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 1010706 (mod 8388608): B = 9538220355346 (mod 79164837199872), clock 43, endpoint 3780964784 + 31381059609 z. -/
def route1805 : Chain :=
  ⟨⟨9538220355346, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9538220355346 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 1011088 (mod 8388608): B = 9541825359634 (mod 79164837199872), clock 43, endpoint 3782393813 + 31381059609 z. -/
def route1806 : Chain :=
  ⟨⟨9541825359634, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9541825359634 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 1011548 (mod 8388608): B = 9546166464274 (mod 79164837199872), clock 43, endpoint 34057031696 + 282429536481 z. -/
def route1807 : Chain :=
  ⟨⟨9546166464274, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9546166464274 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 1011661 (mod 8388608): B = 9547232866066 (mod 79164837199872), clock 43, endpoint 11353612070 + 94143178827 z. -/
def route1808 : Chain :=
  ⟨⟨9547232866066, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9547232866066 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 1011712 (mod 8388608): B = 9547714162450 (mod 79164837199872), clock 43, endpoint 102187659854 + 847288609443 z. -/
def route1809 : Chain :=
  ⟨⟨9547714162450, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9547714162450 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 1012250 (mod 8388608): B = 9552791367442 (mod 79164837199872), clock 43, endpoint 11360222264 + 94143178827 z. -/
def route1810 : Chain :=
  ⟨⟨9552791367442, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9552791367442 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 1012491 (mod 8388608): B = 9555065728786 (mod 79164837199872), clock 43, endpoint 3787642316 + 31381059609 z. -/
def route1811 : Chain :=
  ⟨⟨9555065728786, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9555065728786 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 1012749 (mod 8388608): B = 9557500522258 (mod 79164837199872), clock 43, endpoint 11365822415 + 94143178827 z. -/
def route1812 : Chain :=
  ⟨⟨9557500522258, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9557500522258 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 1012797 (mod 8388608): B = 9557953507090 (mod 79164837199872), clock 43, endpoint 3788787035 + 31381059609 z. -/
def route1813 : Chain :=
  ⟨⟨9557953507090, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9557953507090 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 1013014 (mod 8388608): B = 9560001376018 (mod 79164837199872), clock 43, endpoint 11368796438 + 94143178827 z. -/
def route1814 : Chain :=
  ⟨⟨9560001376018, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9560001376018 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 1013203 (mod 8388608): B = 9561785003794 (mod 79164837199872), clock 43, endpoint 307014773465 + 2541865828329 z. -/
def route1815 : Chain :=
  ⟨⟨9561785003794, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9561785003794 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 1013208 (mod 8388608): B = 9561832189714 (mod 79164837199872), clock 43, endpoint 34112920952 + 282429536481 z. -/
def route1816 : Chain :=
  ⟨⟨9561832189714, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9561832189714 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 1013426 (mod 8388608): B = 9563889495826 (mod 79164837199872), clock 43, endpoint 1263713357 + 10460353203 z. -/
def route1817 : Chain :=
  ⟨⟨9563889495826, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9563889495826 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 1013437 (mod 8388608): B = 9563993304850 (mod 79164837199872), clock 43, endpoint 11373543659 + 94143178827 z. -/
def route1818 : Chain :=
  ⟨⟨9563993304850, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9563993304850 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 1013502 (mod 8388608): B = 9564606721810 (mod 79164837199872), clock 43, endpoint 11374273136 + 94143178827 z. -/
def route1819 : Chain :=
  ⟨⟨9564606721810, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9564606721810 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 1013536 (mod 8388608): B = 9564927586066 (mod 79164837199872), clock 43, endpoint 11374654709 + 94143178827 z. -/
def route1820 : Chain :=
  ⟨⟨9564927586066, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9564927586066 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 1013727 (mod 8388608): B = 9566730088210 (mod 79164837199872), clock 43, endpoint 34130394758 + 282429536481 z. -/
def route1821 : Chain :=
  ⟨⟨9566730088210, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9566730088210 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 1014094 (mod 8388608): B = 9570193534738 (mod 79164837199872), clock 43, endpoint 11380916999 + 94143178827 z. -/
def route1822 : Chain :=
  ⟨⟨9570193534738, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9570193534738 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 1014203 (mod 8388608): B = 9571222187794 (mod 79164837199872), clock 43, endpoint 102439262495 + 847288609443 z. -/
def route1823 : Chain :=
  ⟨⟨9571222187794, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9571222187794 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 1014546 (mod 8388608): B = 9574459141906 (mod 79164837199872), clock 43, endpoint 11385989678 + 94143178827 z. -/
def route1824 : Chain :=
  ⟨⟨9574459141906, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9574459141906 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 1014887 (mod 8388608): B = 9577677221650 (mod 79164837199872), clock 43, endpoint 1265535182 + 10460353203 z. -/
def route1825 : Chain :=
  ⟨⟨9577677221650, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9577677221650 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 1014898 (mod 8388608): B = 9577781030674 (mod 79164837199872), clock 43, endpoint 11389940084 + 94143178827 z. -/
def route1826 : Chain :=
  ⟨⟨9577781030674, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9577781030674 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 1014910 (mod 8388608): B = 9577894276882 (mod 79164837199872), clock 43, endpoint 34170224267 + 282429536481 z. -/
def route1827 : Chain :=
  ⟨⟨9577894276882, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9577894276882 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 1014954 (mod 8388608): B = 9578309512978 (mod 79164837199872), clock 43, endpoint 1265618729 + 10460353203 z. -/
def route1828 : Chain :=
  ⟨⟨9578309512978, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9578309512978 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 1015118 (mod 8388608): B = 9579857211154 (mod 79164837199872), clock 43, endpoint 307595045315 + 2541865828329 z. -/
def route1829 : Chain :=
  ⟨⟨9579857211154, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9579857211154 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 1015165 (mod 8388608): B = 9580300758802 (mod 79164837199872), clock 43, endpoint 3797645519 + 31381059609 z. -/
def route1830 : Chain :=
  ⟨⟨9580300758802, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9580300758802 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 1015467 (mod 8388608): B = 9583150788370 (mod 79164837199872), clock 43, endpoint 34188977468 + 282429536481 z. -/
def route1831 : Chain :=
  ⟨⟨9583150788370, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9583150788370 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 1015734 (mod 8388608): B = 9585670516498 (mod 79164837199872), clock 43, endpoint 34197966884 + 282429536481 z. -/
def route1832 : Chain :=
  ⟨⟨9585670516498, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9585670516498 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 1015853 (mod 8388608): B = 9586793541394 (mod 79164837199872), clock 43, endpoint 34201973405 + 282429536481 z. -/
def route1833 : Chain :=
  ⟨⟨9586793541394, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9586793541394 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 1016082 (mod 8388608): B = 9588954656530 (mod 79164837199872), clock 43, endpoint 11403227810 + 94143178827 z. -/
def route1834 : Chain :=
  ⟨⟨9588954656530, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9588954656530 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 1016173 (mod 8388608): B = 9589813440274 (mod 79164837199872), clock 43, endpoint 422379596 + 3486784401 z. -/
def route1835 : Chain :=
  ⟨⟨9589813440274, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9589813440274 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 1016342 (mod 8388608): B = 9591408324370 (mod 79164837199872), clock 43, endpoint 102655311491 + 847288609443 z. -/
def route1836 : Chain :=
  ⟨⟨9591408324370, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9591408324370 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 1016563 (mod 8388608): B = 9593493942034 (mod 79164837199872), clock 43, endpoint 102677633525 + 847288609443 z. -/
def route1837 : Chain :=
  ⟨⟨9593493942034, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9593493942034 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 1016658 (mod 8388608): B = 9594390474514 (mod 79164837199872), clock 43, endpoint 3803230703 + 31381059609 z. -/
def route1838 : Chain :=
  ⟨⟨9594390474514, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9594390474514 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 1016671 (mod 8388608): B = 9594513157906 (mod 79164837199872), clock 43, endpoint 11409838004 + 94143178827 z. -/
def route1839 : Chain :=
  ⟨⟨9594513157906, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9594513157906 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 1017799 (mod 8388608): B = 9605158301458 (mod 79164837199872), clock 43, endpoint 34267491767 + 282429536481 z. -/
def route1840 : Chain :=
  ⟨⟨9605158301458, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9605158301458 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 1017972 (mod 8388608): B = 9606790934290 (mod 79164837199872), clock 43, endpoint 308459847323 + 2541865828329 z. -/
def route1841 : Chain :=
  ⟨⟨9606790934290, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9606790934290 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 1018032 (mod 8388608): B = 9607357165330 (mod 79164837199872), clock 43, endpoint 102826009388 + 847288609443 z. -/
def route1842 : Chain :=
  ⟨⟨9607357165330, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9607357165330 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 1018240 (mod 8388608): B = 9609320099602 (mod 79164837199872), clock 43, endpoint 11427446486 + 94143178827 z. -/
def route1843 : Chain :=
  ⟨⟨9609320099602, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9609320099602 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 1018512 (mod 8388608): B = 9611887013650 (mod 79164837199872), clock 43, endpoint 102874491632 + 847288609443 z. -/
def route1844 : Chain :=
  ⟨⟨9611887013650, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9611887013650 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 1018785 (mod 8388608): B = 9614463364882 (mod 79164837199872), clock 43, endpoint 34300688636 + 282429536481 z. -/
def route1845 : Chain :=
  ⟨⟨9614463364882, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9614463364882 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 1019026 (mod 8388608): B = 9616737726226 (mod 79164837199872), clock 43, endpoint 3812089187 + 31381059609 z. -/
def route1846 : Chain :=
  ⟨⟨9616737726226, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9616737726226 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 1019586 (mod 8388608): B = 9622022549266 (mod 79164837199872), clock 43, endpoint 3814184099 + 31381059609 z. -/
def route1847 : Chain :=
  ⟨⟨9622022549266, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9622022549266 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 1020594 (mod 8388608): B = 9631535230738 (mod 79164837199872), clock 43, endpoint 424217216 + 3486784401 z. -/
def route1848 : Chain :=
  ⟨⟨9631535230738, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9631535230738 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 1020770 (mod 8388608): B = 9633196175122 (mod 79164837199872), clock 43, endpoint 3818613341 + 31381059609 z. -/
def route1849 : Chain :=
  ⟨⟨9633196175122, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9633196175122 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 1021320 (mod 8388608): B = 9638386626322 (mod 79164837199872), clock 43, endpoint 103158112754 + 847288609443 z. -/
def route1850 : Chain :=
  ⟨⟨9638386626322, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9638386626322 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 1021970 (mod 8388608): B = 9644520795922 (mod 79164837199872), clock 43, endpoint 103223765792 + 847288609443 z. -/
def route1851 : Chain :=
  ⟨⟨9644520795922, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9644520795922 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 1022241 (mod 8388608): B = 9647078272786 (mod 79164837199872), clock 43, endpoint 11472348674 + 94143178827 z. -/
def route1852 : Chain :=
  ⟨⟨9647078272786, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9647078272786 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 1022464 (mod 8388608): B = 9649182764818 (mod 79164837199872), clock 43, endpoint 34424554034 + 282429536481 z. -/
def route1853 : Chain :=
  ⟨⟨9649182764818, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9649182764818 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 1022800 (mod 8388608): B = 9652353658642 (mod 79164837199872), clock 43, endpoint 34435866557 + 282429536481 z. -/
def route1854 : Chain :=
  ⟨⟨9652353658642, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9652353658642 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 1022936 (mod 8388608): B = 9653637115666 (mod 79164837199872), clock 43, endpoint 11480148479 + 94143178827 z. -/
def route1855 : Chain :=
  ⟨⟨9653637115666, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9653637115666 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 1023177 (mod 8388608): B = 9655911477010 (mod 79164837199872), clock 43, endpoint 930111105899 + 7625597484987 z. -/
def route1856 : Chain :=
  ⟨⟨9655911477010, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9655911477010 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 1023215 (mod 8388608): B = 9656270090002 (mod 79164837199872), clock 43, endpoint 103349516618 + 847288609443 z. -/
def route1857 : Chain :=
  ⟨⟨9656270090002, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9656270090002 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 1023798 (mod 8388608): B = 9661771968274 (mod 79164837199872), clock 43, endpoint 34469467445 + 282429536481 z. -/
def route1858 : Chain :=
  ⟨⟨9661771968274, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9661771968274 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 1023842 (mod 8388608): B = 9662187204370 (mod 79164837199872), clock 43, endpoint 11490316283 + 94143178827 z. -/
def route1859 : Chain :=
  ⟨⟨9662187204370, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9662187204370 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 1024082 (mod 8388608): B = 9664452128530 (mod 79164837199872), clock 43, endpoint 103437087662 + 847288609443 z. -/
def route1860 : Chain :=
  ⟨⟨9664452128530, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9664452128530 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 1024755 (mod 8388608): B = 9670803353362 (mod 79164837199872), clock 43, endpoint 103505063807 + 847288609443 z. -/
def route1861 : Chain :=
  ⟨⟨9670803353362, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9670803353362 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 1025424 (mod 8388608): B = 9677116829458 (mod 79164837199872), clock 43, endpoint 34524211979 + 282429536481 z. -/
def route1862 : Chain :=
  ⟨⟨9677116829458, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9677116829458 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 1025790 (mod 8388608): B = 9680570838802 (mod 79164837199872), clock 43, endpoint 11512178183 + 94143178827 z. -/
def route1863 : Chain :=
  ⟨⟨9680570838802, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9680570838802 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 1025865 (mod 8388608): B = 9681278627602 (mod 79164837199872), clock 43, endpoint 103617178994 + 847288609443 z. -/
def route1864 : Chain :=
  ⟨⟨9681278627602, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9681278627602 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 1025991 (mod 8388608): B = 9682467712786 (mod 79164837199872), clock 43, endpoint 34543301861 + 282429536481 z. -/
def route1865 : Chain :=
  ⟨⟨9682467712786, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9682467712786 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 1026502 (mod 8388608): B = 9687290113810 (mod 79164837199872), clock 43, endpoint 34560506324 + 282429536481 z. -/
def route1866 : Chain :=
  ⟨⟨9687290113810, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9687290113810 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 1026761 (mod 8388608): B = 9689734344466 (mod 79164837199872), clock 43, endpoint 34569226394 + 282429536481 z. -/
def route1867 : Chain :=
  ⟨⟨9689734344466, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9689734344466 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 1027217 (mod 8388608): B = 9694037700370 (mod 79164837199872), clock 43, endpoint 11528193035 + 94143178827 z. -/
def route1868 : Chain :=
  ⟨⟨9694037700370, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9694037700370 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 1027582 (mod 8388608): B = 9697482272530 (mod 79164837199872), clock 43, endpoint 34596868007 + 282429536481 z. -/
def route1869 : Chain :=
  ⟨⟨9697482272530, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9697482272530 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 1027760 (mod 8388608): B = 9699162091282 (mod 79164837199872), clock 43, endpoint 103808582849 + 847288609443 z. -/
def route1870 : Chain :=
  ⟨⟨9699162091282, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9699162091282 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 1028361 (mod 8388608): B = 9704833838866 (mod 79164837199872), clock 43, endpoint 3847010618 + 31381059609 z. -/
def route1871 : Chain :=
  ⟨⟨9704833838866, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9704833838866 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 1028503 (mod 8388608): B = 9706173918994 (mod 79164837199872), clock 43, endpoint 103883629322 + 847288609443 z. -/
def route1872 : Chain :=
  ⟨⟨9706173918994, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9706173918994 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 1028743 (mod 8388608): B = 9708438843154 (mod 79164837199872), clock 43, endpoint 3848439647 + 31381059609 z. -/
def route1873 : Chain :=
  ⟨⟨9708438843154, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9708438843154 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 1028906 (mod 8388608): B = 9709977104146 (mod 79164837199872), clock 43, endpoint 34641444737 + 282429536481 z. -/
def route1874 : Chain :=
  ⟨⟨9709977104146, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9709977104146 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 1028910 (mod 8388608): B = 9710014852882 (mod 79164837199872), clock 43, endpoint 103924738223 + 847288609443 z. -/
def route1875 : Chain :=
  ⟨⟨9710014852882, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9710014852882 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 1028950 (mod 8388608): B = 9710392340242 (mod 79164837199872), clock 43, endpoint 34642926137 + 282429536481 z. -/
def route1876 : Chain :=
  ⟨⟨9710392340242, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9710392340242 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 1029668 (mod 8388608): B = 9717168238354 (mod 79164837199872), clock 43, endpoint 104001299765 + 847288609443 z. -/
def route1877 : Chain :=
  ⟨⟨9717168238354, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9717168238354 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 1030142 (mod 8388608): B = 9721641463570 (mod 79164837199872), clock 43, endpoint 11561019554 + 94143178827 z. -/
def route1878 : Chain :=
  ⟨⟨9721641463570, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9721641463570 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 1030800 (mod 8388608): B = 9727851130642 (mod 79164837199872), clock 43, endpoint 937040733497 + 7625597484987 z. -/
def route1879 : Chain :=
  ⟨⟨9727851130642, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9727851130642 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 1030958 (mod 8388608): B = 9729342205714 (mod 79164837199872), clock 43, endpoint 34710531932 + 282429536481 z. -/
def route1880 : Chain :=
  ⟨⟨9729342205714, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9729342205714 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 1031168 (mod 8388608): B = 9731324014354 (mod 79164837199872), clock 43, endpoint 312458420324 + 2541865828329 z. -/
def route1881 : Chain :=
  ⟨⟨9731324014354, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9731324014354 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 1031759 (mod 8388608): B = 9736901390098 (mod 79164837199872), clock 43, endpoint 34737500180 + 282429536481 z. -/
def route1882 : Chain :=
  ⟨⟨9736901390098, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9736901390098 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 1031769 (mod 8388608): B = 9736995761938 (mod 79164837199872), clock 43, endpoint 1286586551 + 10460353203 z. -/
def route1883 : Chain :=
  ⟨⟨9736995761938, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9736995761938 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 1032289 (mod 8388608): B = 9741903097618 (mod 79164837199872), clock 43, endpoint 3861704927 + 31381059609 z. -/
def route1884 : Chain :=
  ⟨⟨9741903097618, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9741903097618 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 1032292 (mod 8388608): B = 9741931409170 (mod 79164837199872), clock 43, endpoint 34755445343 + 282429536481 z. -/
def route1885 : Chain :=
  ⟨⟨9741931409170, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9741931409170 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 1032498 (mod 8388608): B = 9743875469074 (mod 79164837199872), clock 43, endpoint 938584286912 + 7625597484987 z. -/
def route1886 : Chain :=
  ⟨⟨9743875469074, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9743875469074 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 1032595 (mod 8388608): B = 9744790875922 (mod 79164837199872), clock 43, endpoint 34765646816 + 282429536481 z. -/
def route1887 : Chain :=
  ⟨⟨9744790875922, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9744790875922 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 1032810 (mod 8388608): B = 9746819870482 (mod 79164837199872), clock 43, endpoint 1287884648 + 10460353203 z. -/
def route1888 : Chain :=
  ⟨⟨9746819870482, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9746819870482 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 1033069 (mod 8388608): B = 9749264101138 (mod 79164837199872), clock 43, endpoint 11593868519 + 94143178827 z. -/
def route1889 : Chain :=
  ⟨⟨9749264101138, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9749264101138 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 1033785 (mod 8388608): B = 9756021124882 (mod 79164837199872), clock 43, endpoint 3867301334 + 31381059609 z. -/
def route1890 : Chain :=
  ⟨⟨9756021124882, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9756021124882 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 1034404 (mod 8388608): B = 9761862741778 (mod 79164837199872), clock 43, endpoint 34826552633 + 282429536481 z. -/
def route1891 : Chain :=
  ⟨⟨9761862741778, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9761862741778 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 1035050 (mod 8388608): B = 9767959162642 (mod 79164837199872), clock 43, endpoint 11616100769 + 94143178827 z. -/
def route1892 : Chain :=
  ⟨⟨9767959162642, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9767959162642 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 1035203 (mod 8388608): B = 9769403051794 (mod 79164837199872), clock 43, endpoint 104560360631 + 847288609443 z. -/
def route1893 : Chain :=
  ⟨⟨9769403051794, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9769403051794 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 1035746 (mod 8388608): B = 9774527442706 (mod 79164837199872), clock 43, endpoint 11623911797 + 94143178827 z. -/
def route1894 : Chain :=
  ⟨⟨9774527442706, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9774527442706 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 1036026 (mod 8388608): B = 9777169854226 (mod 79164837199872), clock 43, endpoint 11627054165 + 94143178827 z. -/
def route1895 : Chain :=
  ⟨⟨9777169854226, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9777169854226 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 1036308 (mod 8388608): B = 9779831140114 (mod 79164837199872), clock 43, endpoint 104671970795 + 847288609443 z. -/
def route1896 : Chain :=
  ⟨⟨9779831140114, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9779831140114 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 1036900 (mod 8388608): B = 9785417953042 (mod 79164837199872), clock 43, endpoint 104731765562 + 847288609443 z. -/
def route1897 : Chain :=
  ⟨⟨9785417953042, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9785417953042 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 1037085 (mod 8388608): B = 9787163832082 (mod 79164837199872), clock 43, endpoint 34916817143 + 282429536481 z. -/
def route1898 : Chain :=
  ⟨⟨9787163832082, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9787163832082 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 1037156 (mod 8388608): B = 9787833872146 (mod 79164837199872), clock 43, endpoint 34919207588 + 282429536481 z. -/
def route1899 : Chain :=
  ⟨⟨9787833872146, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9787833872146 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 1037208 (mod 8388608): B = 9788324605714 (mod 79164837199872), clock 43, endpoint 11640319445 + 94143178827 z. -/
def route1900 : Chain :=
  ⟨⟨9788324605714, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9788324605714 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 1038452 (mod 8388608): B = 9800064462610 (mod 79164837199872), clock 43, endpoint 104888524814 + 847288609443 z. -/
def route1901 : Chain :=
  ⟨⟨9800064462610, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9800064462610 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 1038459 (mod 8388608): B = 9800130522898 (mod 79164837199872), clock 43, endpoint 104889231848 + 847288609443 z. -/
def route1902 : Chain :=
  ⟨⟨9800130522898, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9800130522898 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 1038798 (mod 8388608): B = 9803329728274 (mod 79164837199872), clock 43, endpoint 3886054535 + 31381059609 z. -/
def route1903 : Chain :=
  ⟨⟨9803329728274, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9803329728274 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 1038827 (mod 8388608): B = 9803603406610 (mod 79164837199872), clock 43, endpoint 34975467191 + 282429536481 z. -/
def route1904 : Chain :=
  ⟨⟨9803603406610, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9803603406610 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 1039102 (mod 8388608): B = 9806198632210 (mod 79164837199872), clock 43, endpoint 104954177852 + 847288609443 z. -/
def route1905 : Chain :=
  ⟨⟨9806198632210, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9806198632210 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 1039565 (mod 8388608): B = 9810568048402 (mod 79164837199872), clock 43, endpoint 3888923816 + 31381059609 z. -/
def route1906 : Chain :=
  ⟨⟨9810568048402, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9810568048402 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 1040515 (mod 8388608): B = 9819533373202 (mod 79164837199872), clock 43, endpoint 11677433051 + 94143178827 z. -/
def route1907 : Chain :=
  ⟨⟨9819533373202, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9819533373202 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 1040761 (mod 8388608): B = 9821854920466 (mod 79164837199872), clock 43, endpoint 11680193846 + 94143178827 z. -/
def route1908 : Chain :=
  ⟨⟨9821854920466, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9821854920466 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 1040783 (mod 8388608): B = 9822062538514 (mod 79164837199872), clock 43, endpoint 1297826750 + 10460353203 z. -/
def route1909 : Chain :=
  ⟨⟨9822062538514, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9822062538514 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 1041341 (mod 8388608): B = 9827328487186 (mod 79164837199872), clock 43, endpoint 3895567679 + 31381059609 z. -/
def route1910 : Chain :=
  ⟨⟨9827328487186, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9827328487186 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 1042013 (mod 8388608): B = 9833670274834 (mod 79164837199872), clock 43, endpoint 11694244718 + 94143178827 z. -/
def route1911 : Chain :=
  ⟨⟨9833670274834, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9833670274834 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 1042164 (mod 8388608): B = 9835095289618 (mod 79164837199872), clock 43, endpoint 105263454161 + 847288609443 z. -/
def route1912 : Chain :=
  ⟨⟨9835095289618, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9835095289618 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 1042182 (mod 8388608): B = 9835265158930 (mod 79164837199872), clock 43, endpoint 35088424082 + 282429536481 z. -/
def route1913 : Chain :=
  ⟨⟨9835265158930, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9835265158930 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 1043151 (mod 8388608): B = 9844409790226 (mod 79164837199872), clock 43, endpoint 1300779578 + 10460353203 z. -/
def route1914 : Chain :=
  ⟨⟨9844409790226, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9844409790226 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 1044125 (mod 8388608): B = 9853601607442 (mod 79164837199872), clock 43, endpoint 1301994128 + 10460353203 z. -/
def route1915 : Chain :=
  ⟨⟨9853601607442, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9853601607442 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 1044222 (mod 8388608): B = 9854517014290 (mod 79164837199872), clock 43, endpoint 35157107261 + 282429536481 z. -/
def route1916 : Chain :=
  ⟨⟨9854517014290, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9854517014290 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 1044238 (mod 8388608): B = 9854668009234 (mod 79164837199872), clock 43, endpoint 105472937855 + 847288609443 z. -/
def route1917 : Chain :=
  ⟨⟨9854668009234, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9854668009234 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 1044414 (mod 8388608): B = 9856328953618 (mod 79164837199872), clock 43, endpoint 11721190520 + 94143178827 z. -/
def route1918 : Chain :=
  ⟨⟨9856328953618, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9856328953618 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 1044824 (mod 8388608): B = 9860198199058 (mod 79164837199872), clock 43, endpoint 35177375531 + 282429536481 z. -/
def route1919 : Chain :=
  ⟨⟨9860198199058, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9860198199058 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 1045110 (mod 8388608): B = 9862897233682 (mod 79164837199872), clock 43, endpoint 11729001548 + 94143178827 z. -/
def route1920 : Chain :=
  ⟨⟨9862897233682, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9862897233682 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 1045508 (mod 8388608): B = 9866653232914 (mod 79164837199872), clock 43, endpoint 316803641366 + 2541865828329 z. -/
def route1921 : Chain :=
  ⟨⟨9866653232914, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9866653232914 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 1046111 (mod 8388608): B = 9872343854866 (mod 79164837199872), clock 43, endpoint 1304470613 + 10460353203 z. -/
def route1922 : Chain :=
  ⟨⟨9872343854866, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9872343854866 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 1046190 (mod 8388608): B = 9873089392402 (mod 79164837199872), clock 43, endpoint 11741122109 + 94143178827 z. -/
def route1923 : Chain :=
  ⟨⟨9873089392402, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9873089392402 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 1046259 (mod 8388608): B = 9873740558098 (mod 79164837199872), clock 43, endpoint 11741896478 + 94143178827 z. -/
def route1924 : Chain :=
  ⟨⟨9873740558098, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9873740558098 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 1046268 (mod 8388608): B = 9873825492754 (mod 79164837199872), clock 43, endpoint 105677977340 + 847288609443 z. -/
def route1925 : Chain :=
  ⟨⟨9873825492754, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9873825492754 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 1046345 (mod 8388608): B = 9874552155922 (mod 79164837199872), clock 43, endpoint 35228584901 + 282429536481 z. -/
def route1926 : Chain :=
  ⟨⟨9874552155922, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9874552155922 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 1046450 (mod 8388608): B = 9875543060242 (mod 79164837199872), clock 43, endpoint 35232120065 + 282429536481 z. -/
def route1927 : Chain :=
  ⟨⟨9875543060242, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9875543060242 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 1046622 (mod 8388608): B = 9877166255890 (mod 79164837199872), clock 43, endpoint 317141198984 + 2541865828329 z. -/
def route1928 : Chain :=
  ⟨⟨9877166255890, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9877166255890 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 1047150 (mod 8388608): B = 9882149089042 (mod 79164837199872), clock 43, endpoint 105767063462 + 847288609443 z. -/
def route1929 : Chain :=
  ⟨⟨9882149089042, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9882149089042 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 1047574 (mod 8388608): B = 9886150455058 (mod 79164837199872), clock 43, endpoint 35269963148 + 282429536481 z. -/
def route1930 : Chain :=
  ⟨⟨9886150455058, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9886150455058 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 1047858 (mod 8388608): B = 9888830615314 (mod 79164837199872), clock 43, endpoint 105838574771 + 847288609443 z. -/
def route1931 : Chain :=
  ⟨⟨9888830615314, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9888830615314 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 1047887 (mod 8388608): B = 9889104293650 (mod 79164837199872), clock 43, endpoint 1306685234 + 10460353203 z. -/
def route1932 : Chain :=
  ⟨⟨9889104293650, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9889104293650 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 1048432 (mod 8388608): B = 9894247558930 (mod 79164837199872), clock 43, endpoint 317689654358 + 2541865828329 z. -/
def route1933 : Chain :=
  ⟨⟨9894247558930, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9894247558930 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 1048479 (mod 8388608): B = 9894691106578 (mod 79164837199872), clock 43, endpoint 1307423441 + 10460353203 z. -/
def route1934 : Chain :=
  ⟨⟨9894691106578, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9894691106578 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 1048835 (mod 8388608): B = 9898050744082 (mod 79164837199872), clock 43, endpoint 11770806260 + 94143178827 z. -/
def route1935 : Chain :=
  ⟨⟨9898050744082, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9898050744082 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 1048844 (mod 8388608): B = 9898135678738 (mod 79164837199872), clock 43, endpoint 105938165378 + 847288609443 z. -/
def route1936 : Chain :=
  ⟨⟨9898135678738, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9898135678738 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 1048862 (mod 8388608): B = 9898305548050 (mod 79164837199872), clock 43, endpoint 35313327821 + 282429536481 z. -/
def route1937 : Chain :=
  ⟨⟨9898305548050, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9898305548050 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 1049604 (mod 8388608): B = 9905307938578 (mod 79164837199872), clock 43, endpoint 318044786789 + 2541865828329 z. -/
def route1938 : Chain :=
  ⟨⟨9905307938578, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9905307938578 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 1049625 (mod 8388608): B = 9905506119442 (mod 79164837199872), clock 43, endpoint 1308852470 + 10460353203 z. -/
def route1939 : Chain :=
  ⟨⟨9905506119442, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9905506119442 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 1049664 (mod 8388608): B = 9905874169618 (mod 79164837199872), clock 43, endpoint 3926703305 + 31381059609 z. -/
def route1940 : Chain :=
  ⟨⟨9905874169618, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9905874169618 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 1049726 (mod 8388608): B = 9906459275026 (mod 79164837199872), clock 43, endpoint 106027251500 + 847288609443 z. -/
def route1941 : Chain :=
  ⟨⟨9906459275026, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9906459275026 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 1049817 (mod 8388608): B = 9907318058770 (mod 79164837199872), clock 43, endpoint 11781826994 + 94143178827 z. -/
def route1942 : Chain :=
  ⟨⟨9907318058770, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9907318058770 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 1049984 (mod 8388608): B = 9908894068498 (mod 79164837199872), clock 43, endpoint 11783701190 + 94143178827 z. -/
def route1943 : Chain :=
  ⟨⟨9908894068498, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9908894068498 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 1050078 (mod 8388608): B = 9909781163794 (mod 79164837199872), clock 43, endpoint 106062805145 + 847288609443 z. -/
def route1944 : Chain :=
  ⟨⟨9909781163794, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9909781163794 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 1050158 (mod 8388608): B = 9910536138514 (mod 79164837199872), clock 43, endpoint 11785653947 + 94143178827 z. -/
def route1945 : Chain :=
  ⟨⟨9910536138514, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9910536138514 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 1050420 (mod 8388608): B = 9913008680722 (mod 79164837199872), clock 43, endpoint 318292046228 + 2541865828329 z. -/
def route1946 : Chain :=
  ⟨⟨9913008680722, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9913008680722 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 1050578 (mod 8388608): B = 9914499755794 (mod 79164837199872), clock 43, endpoint 11790367499 + 94143178827 z. -/
def route1947 : Chain :=
  ⟨⟨9914499755794, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9914499755794 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 1050643 (mod 8388608): B = 9915113172754 (mod 79164837199872), clock 43, endpoint 106119872786 + 847288609443 z. -/
def route1948 : Chain :=
  ⟨⟨9915113172754, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9915113172754 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 1050959 (mod 8388608): B = 9918095322898 (mod 79164837199872), clock 43, endpoint 11794643363 + 94143178827 z. -/
def route1949 : Chain :=
  ⟨⟨9918095322898, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9918095322898 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 1051028 (mod 8388608): B = 9918746488594 (mod 79164837199872), clock 43, endpoint 11795417732 + 94143178827 z. -/
def route1950 : Chain :=
  ⟨⟨9918746488594, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9918746488594 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 1051063 (mod 8388608): B = 9919076790034 (mod 79164837199872), clock 43, endpoint 11795810528 + 94143178827 z. -/
def route1951 : Chain :=
  ⟨⟨9919076790034, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9919076790034 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 1051086 (mod 8388608): B = 9919293845266 (mod 79164837199872), clock 43, endpoint 1310674295 + 10460353203 z. -/
def route1952 : Chain :=
  ⟨⟨9919293845266, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9919293845266 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 1051343 (mod 8388608): B = 9921719201554 (mod 79164837199872), clock 43, endpoint 11798952896 + 94143178827 z. -/
def route1953 : Chain :=
  ⟨⟨9921719201554, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9921719201554 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 1051774 (mod 8388608): B = 9925786627858 (mod 79164837199872), clock 43, endpoint 318702327212 + 2541865828329 z. -/
def route1954 : Chain :=
  ⟨⟨9925786627858, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9925786627858 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 1051794 (mod 8388608): B = 9925975371538 (mod 79164837199872), clock 43, endpoint 106236129170 + 847288609443 z. -/
def route1955 : Chain :=
  ⟨⟨9925975371538, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9925975371538 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 1052143 (mod 8388608): B = 9929268948754 (mod 79164837199872), clock 43, endpoint 11807931089 + 94143178827 z. -/
def route1956 : Chain :=
  ⟨⟨9929268948754, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9929268948754 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 1052249 (mod 8388608): B = 9930269290258 (mod 79164837199872), clock 43, endpoint 11809120700 + 94143178827 z. -/
def route1957 : Chain :=
  ⟨⟨9930269290258, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9930269290258 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 1052476 (mod 8388608): B = 9932411531026 (mod 79164837199872), clock 43, endpoint 106305014351 + 847288609443 z. -/
def route1958 : Chain :=
  ⟨⟨9932411531026, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9932411531026 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 1052777 (mod 8388608): B = 9935252123410 (mod 79164837199872), clock 43, endpoint 11815046309 + 94143178827 z. -/
def route1959 : Chain :=
  ⟨⟨9935252123410, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9935252123410 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 1053111 (mod 8388608): B = 9938404142866 (mod 79164837199872), clock 43, endpoint 3939598235 + 31381059609 z. -/
def route1960 : Chain :=
  ⟨⟨9938404142866, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9938404142866 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 1053883 (mod 8388608): B = 9945689648914 (mod 79164837199872), clock 43, endpoint 11827458659 + 94143178827 z. -/
def route1961 : Chain :=
  ⟨⟨9945689648914, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9945689648914 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 1054267 (mod 8388608): B = 9949313527570 (mod 79164837199872), clock 43, endpoint 11831768192 + 94143178827 z. -/
def route1962 : Chain :=
  ⟨⟨9949313527570, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9949313527570 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 1054407 (mod 8388608): B = 9950634733330 (mod 79164837199872), clock 43, endpoint 11833339376 + 94143178827 z. -/
def route1963 : Chain :=
  ⟨⟨9950634733330, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9950634733330 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 1054704 (mod 8388608): B = 9953437576978 (mod 79164837199872), clock 43, endpoint 106530052763 + 847288609443 z. -/
def route1964 : Chain :=
  ⟨⟨9953437576978, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9953437576978 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 1054736 (mod 8388608): B = 9953739566866 (mod 79164837199872), clock 43, endpoint 106533284912 + 847288609443 z. -/
def route1965 : Chain :=
  ⟨⟨9953739566866, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9953739566866 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 1055342 (mod 8388608): B = 9959458500370 (mod 79164837199872), clock 43, endpoint 959350443698 + 7625597484987 z. -/
def route1966 : Chain :=
  ⟨⟨9959458500370, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9959458500370 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 1056006 (mod 8388608): B = 9965724790546 (mod 79164837199872), clock 43, endpoint 11851284539 + 94143178827 z. -/
def route1967 : Chain :=
  ⟨⟨9965724790546, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9965724790546 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 1056170 (mod 8388608): B = 9967272488722 (mod 79164837199872), clock 43, endpoint 3951041690 + 31381059609 z. -/
def route1968 : Chain :=
  ⟨⟨9967272488722, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9967272488722 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 1056729 (mod 8388608): B = 9972547874578 (mod 79164837199872), clock 43, endpoint 1317710954 + 10460353203 z. -/
def route1969 : Chain :=
  ⟨⟨9972547874578, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9972547874578 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 1057322 (mod 8388608): B = 9978144124690 (mod 79164837199872), clock 43, endpoint 3955351223 + 31381059609 z. -/
def route1970 : Chain :=
  ⟨⟨9978144124690, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9978144124690 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 1057747 (mod 8388608): B = 9982154927890 (mod 79164837199872), clock 43, endpoint 11870823332 + 94143178827 z. -/
def route1971 : Chain :=
  ⟨⟨9982154927890, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9982154927890 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 1057868 (mod 8388608): B = 9983296827154 (mod 79164837199872), clock 43, endpoint 106849631549 + 847288609443 z. -/
def route1972 : Chain :=
  ⟨⟨9983296827154, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9983296827154 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 1058132 (mod 8388608): B = 9985788243730 (mod 79164837199872), clock 43, endpoint 106876296782 + 847288609443 z. -/
def route1973 : Chain :=
  ⟨⟨9985788243730, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9985788243730 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 1058401 (mod 8388608): B = 9988326846226 (mod 79164837199872), clock 43, endpoint 3959387669 + 31381059609 z. -/
def route1974 : Chain :=
  ⟨⟨9988326846226, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9988326846226 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 1059375 (mod 8388608): B = 9997518663442 (mod 79164837199872), clock 43, endpoint 3963031319 + 31381059609 z. -/
def route1975 : Chain :=
  ⟨⟨9997518663442, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9997518663442 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 1059802 (mod 8388608): B = 10001548341010 (mod 79164837199872), clock 43, endpoint 11893886066 + 94143178827 z. -/
def route1976 : Chain :=
  ⟨⟨10001548341010, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10001548341010 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 1059999 (mod 8388608): B = 10003407466258 (mod 79164837199872), clock 43, endpoint 3965365649 + 31381059609 z. -/
def route1977 : Chain :=
  ⟨⟨10003407466258, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10003407466258 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 1060304 (mod 8388608): B = 10006285807378 (mod 79164837199872), clock 43, endpoint 35698559645 + 282429536481 z. -/
def route1978 : Chain :=
  ⟨⟨10006285807378, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10006285807378 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 1060591 (mod 8388608): B = 10008994279186 (mod 79164837199872), clock 43, endpoint 3967580270 + 31381059609 z. -/
def route1979 : Chain :=
  ⟨⟨10008994279186, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10008994279186 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 1061904 (mod 8388608): B = 10021385301778 (mod 79164837199872), clock 43, endpoint 321771859229 + 2541865828329 z. -/
def route1980 : Chain :=
  ⟨⟨10021385301778, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10021385301778 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 1061906 (mod 8388608): B = 10021404176146 (mod 79164837199872), clock 43, endpoint 35752496141 + 282429536481 z. -/
def route1981 : Chain :=
  ⟨⟨10021404176146, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10021404176146 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 1061999 (mod 8388608): B = 10022281834258 (mod 79164837199872), clock 43, endpoint 1324282493 + 10460353203 z. -/
def route1982 : Chain :=
  ⟨⟨10022281834258, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10022281834258 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 1062574 (mod 8388608): B = 10027708215058 (mod 79164837199872), clock 43, endpoint 3974998502 + 31381059609 z. -/
def route1983 : Chain :=
  ⟨⟨10027708215058, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10027708215058 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 1062721 (mod 8388608): B = 10029095481106 (mod 79164837199872), clock 43, endpoint 35779935743 + 282429536481 z. -/
def route1984 : Chain :=
  ⟨⟨10029095481106, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10029095481106 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 1062830 (mod 8388608): B = 10030124134162 (mod 79164837199872), clock 43, endpoint 11927868527 + 94143178827 z. -/
def route1985 : Chain :=
  ⟨⟨10030124134162, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10030124134162 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 1062960 (mod 8388608): B = 10031350968082 (mod 79164837199872), clock 43, endpoint 322091842034 + 2541865828329 z. -/
def route1986 : Chain :=
  ⟨⟨10031350968082, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10031350968082 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 1063386 (mod 8388608): B = 10035371208466 (mod 79164837199872), clock 43, endpoint 11934108371 + 94143178827 z. -/
def route1987 : Chain :=
  ⟨⟨10035371208466, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10035371208466 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 1063631 (mod 8388608): B = 10037683318546 (mod 79164837199872), clock 43, endpoint 11936857943 + 94143178827 z. -/
def route1988 : Chain :=
  ⟨⟨10037683318546, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10037683318546 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 1063680 (mod 8388608): B = 10038145740562 (mod 79164837199872), clock 43, endpoint 35812223570 + 282429536481 z. -/
def route1989 : Chain :=
  ⟨⟨10038145740562, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10038145740562 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 1063930 (mod 8388608): B = 10040505036562 (mod 79164837199872), clock 43, endpoint 35820640631 + 282429536481 z. -/
def route1990 : Chain :=
  ⟨⟨10040505036562, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10040505036562 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 1064110 (mod 8388608): B = 10042203729682 (mod 79164837199872), clock 43, endpoint 35826700907 + 282429536481 z. -/
def route1991 : Chain :=
  ⟨⟨10042203729682, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10042203729682 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 1064134 (mod 8388608): B = 10042430222098 (mod 79164837199872), clock 43, endpoint 35827508945 + 282429536481 z. -/
def route1992 : Chain :=
  ⟨⟨10042430222098, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10042430222098 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 1064656 (mod 8388608): B = 10047356432146 (mod 79164837199872), clock 43, endpoint 35845083758 + 282429536481 z. -/
def route1993 : Chain :=
  ⟨⟨10047356432146, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10047356432146 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 1064713 (mod 8388608): B = 10047894351634 (mod 79164837199872), clock 43, endpoint 11949000950 + 94143178827 z. -/
def route1994 : Chain :=
  ⟨⟨10047894351634, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10047894351634 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 1064918 (mod 8388608): B = 10049828974354 (mod 79164837199872), clock 43, endpoint 11951301611 + 94143178827 z. -/
def route1995 : Chain :=
  ⟨⟨10049828974354, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10049828974354 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 1064942 (mod 8388608): B = 10050055466770 (mod 79164837199872), clock 43, endpoint 3983856986 + 31381059609 z. -/
def route1996 : Chain :=
  ⟨⟨10050055466770, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10050055466770 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 1065057 (mod 8388608): B = 10051140742930 (mod 79164837199872), clock 43, endpoint 107575754150 + 847288609443 z. -/
def route1997 : Chain :=
  ⟨⟨10051140742930, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10051140742930 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 1065070 (mod 8388608): B = 10051263426322 (mod 79164837199872), clock 43, endpoint 107577067205 + 847288609443 z. -/
def route1998 : Chain :=
  ⟨⟨10051263426322, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10051263426322 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 1065084 (mod 8388608): B = 10051395546898 (mod 79164837199872), clock 43, endpoint 35859493757 + 282429536481 z. -/
def route1999 : Chain :=
  ⟨⟨10051395546898, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10051395546898 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 1065856 (mod 8388608): B = 10058681052946 (mod 79164837199872), clock 43, endpoint 107656456880 + 847288609443 z. -/
def route2000 : Chain :=
  ⟨⟨10058681052946, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10058681052946 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 1066198 (mod 8388608): B = 10061908569874 (mod 79164837199872), clock 43, endpoint 35897000159 + 282429536481 z. -/
def route2001 : Chain :=
  ⟨⟨10061908569874, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10061908569874 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 1066207 (mod 8388608): B = 10061993504530 (mod 79164837199872), clock 43, endpoint 11965767725 + 94143178827 z. -/
def route2002 : Chain :=
  ⟨⟨10061993504530, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10061993504530 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 1066279 (mod 8388608): B = 10062672981778 (mod 79164837199872), clock 43, endpoint 11966575763 + 94143178827 z. -/
def route2003 : Chain :=
  ⟨⟨10062672981778, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10062672981778 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 1066479 (mod 8388608): B = 10064560418578 (mod 79164837199872), clock 43, endpoint 3989606771 + 31381059609 z. -/
def route2004 : Chain :=
  ⟨⟨10064560418578, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10064560418578 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 1066710 (mod 8388608): B = 10066740408082 (mod 79164837199872), clock 43, endpoint 107742714869 + 847288609443 z. -/
def route2005 : Chain :=
  ⟨⟨10066740408082, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10066740408082 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 1066768 (mod 8388608): B = 10067287764754 (mod 79164837199872), clock 43, endpoint 107748573140 + 847288609443 z. -/
def route2006 : Chain :=
  ⟨⟨10067287764754, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10067287764754 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 1067901 (mod 8388608): B = 10077980094226 (mod 79164837199872), clock 43, endpoint 1331642117 + 10460353203 z. -/
def route2007 : Chain :=
  ⟨⟨10077980094226, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10077980094226 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 1067998 (mod 8388608): B = 10078895501074 (mod 79164837199872), clock 43, endpoint 35957602964 + 282429536481 z. -/
def route2008 : Chain :=
  ⟨⟨10078895501074, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10078895501074 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 1068228 (mod 8388608): B = 10081066053394 (mod 79164837199872), clock 43, endpoint 323688119888 + 2541865828329 z. -/
def route2009 : Chain :=
  ⟨⟨10081066053394, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10081066053394 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 1068484 (mod 8388608): B = 10083481972498 (mod 79164837199872), clock 43, endpoint 35973965720 + 282429536481 z. -/
def route2010 : Chain :=
  ⟨⟨10083481972498, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10083481972498 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 1068666 (mod 8388608): B = 10085199539986 (mod 79164837199872), clock 43, endpoint 3997788149 + 31381059609 z. -/
def route2011 : Chain :=
  ⟨⟨10085199539986, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10085199539986 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 1069103 (mod 8388608): B = 10089323589394 (mod 79164837199872), clock 43, endpoint 1333140977 + 10460353203 z. -/
def route2012 : Chain :=
  ⟨⟨10089323589394, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10089323589394 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 1069134 (mod 8388608): B = 10089616142098 (mod 79164837199872), clock 43, endpoint 11998616690 + 94143178827 z. -/
def route2013 : Chain :=
  ⟨⟨10089616142098, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10089616142098 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 1069433 (mod 8388608): B = 10092437860114 (mod 79164837199872), clock 43, endpoint 4000657430 + 31381059609 z. -/
def route2014 : Chain :=
  ⟨⟨10092437860114, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10092437860114 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 1069739 (mod 8388608): B = 10095325638418 (mod 79164837199872), clock 43, endpoint 36016219343 + 282429536481 z. -/
def route2015 : Chain :=
  ⟨⟨10095325638418, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10095325638418 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 1070127 (mod 8388608): B = 10098987265810 (mod 79164837199872), clock 43, endpoint 36029282618 + 282429536481 z. -/
def route2016 : Chain :=
  ⟨⟨10098987265810, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10098987265810 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 1070523 (mod 8388608): B = 10102724390674 (mod 79164837199872), clock 43, endpoint 12014205077 + 94143178827 z. -/
def route2017 : Chain :=
  ⟨⟨10102724390674, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10102724390674 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 1070818 (mod 8388608): B = 10105508359954 (mod 79164837199872), clock 43, endpoint 36052547357 + 282429536481 z. -/
def route2018 : Chain :=
  ⟨⟨10105508359954, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10105508359954 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 1070834 (mod 8388608): B = 10105659354898 (mod 79164837199872), clock 43, endpoint 108159258143 + 847288609443 z. -/
def route2019 : Chain :=
  ⟨⟨10105659354898, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10105659354898 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 1071602 (mod 8388608): B = 10112907112210 (mod 79164837199872), clock 43, endpoint 12026314415 + 94143178827 z. -/
def route2020 : Chain :=
  ⟨⟨10112907112210, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10112907112210 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 1072279 (mod 8388608): B = 10119296085778 (mod 79164837199872), clock 43, endpoint 36101736632 + 282429536481 z. -/
def route2021 : Chain :=
  ⟨⟨10119296085778, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10119296085778 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 1072322 (mod 8388608): B = 10119701884690 (mod 79164837199872), clock 43, endpoint 1337154977 + 10460353203 z. -/
def route2022 : Chain :=
  ⟨⟨10119701884690, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10119701884690 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 1072610 (mod 8388608): B = 10122419793682 (mod 79164837199872), clock 43, endpoint 108338642444 + 847288609443 z. -/
def route2023 : Chain :=
  ⟨⟨10122419793682, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10122419793682 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 1072976 (mod 8388608): B = 10125873803026 (mod 79164837199872), clock 43, endpoint 36125203385 + 282429536481 z. -/
def route2024 : Chain :=
  ⟨⟨10125873803026, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10125873803026 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 1073854 (mod 8388608): B = 10134159650578 (mod 79164837199872), clock 43, endpoint 4017196010 + 31381059609 z. -/
def route2025 : Chain :=
  ⟨⟨10134159650578, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10134159650578 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 1073915 (mod 8388608): B = 10134735318802 (mod 79164837199872), clock 43, endpoint 36156817847 + 282429536481 z. -/
def route2026 : Chain :=
  ⟨⟨10134735318802, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10134735318802 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 1074137 (mod 8388608): B = 10136830373650 (mod 79164837199872), clock 43, endpoint 4018254689 + 31381059609 z. -/
def route2027 : Chain :=
  ⟨⟨10136830373650, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10136830373650 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 1074194 (mod 8388608): B = 10137368293138 (mod 79164837199872), clock 43, endpoint 36166211282 + 282429536481 z. -/
def route2028 : Chain :=
  ⟨⟨10137368293138, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10137368293138 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 1075203 (mod 8388608): B = 10146890411794 (mod 79164837199872), clock 43, endpoint 36200182520 + 282429536481 z. -/
def route2029 : Chain :=
  ⟨⟨10146890411794, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10146890411794 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 1075321 (mod 8388608): B = 10148003999506 (mod 79164837199872), clock 43, endpoint 4022683931 + 31381059609 z. -/
def route2030 : Chain :=
  ⟨⟨10148003999506, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10148003999506 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 1075328 (mod 8388608): B = 10148070059794 (mod 79164837199872), clock 43, endpoint 12068130350 + 94143178827 z. -/
def route2031 : Chain :=
  ⟨⟨10148070059794, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10148070059794 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 1075614 (mod 8388608): B = 10150769094418 (mod 79164837199872), clock 43, endpoint 108642060479 + 847288609443 z. -/
def route2032 : Chain :=
  ⟨⟨10150769094418, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10150769094418 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 1075806 (mod 8388608): B = 10152581033746 (mod 79164837199872), clock 43, endpoint 36220484459 + 282429536481 z. -/
def route2033 : Chain :=
  ⟨⟨10152581033746, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10152581033746 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 1075920 (mod 8388608): B = 10153656872722 (mod 79164837199872), clock 43, endpoint 12074774213 + 94143178827 z. -/
def route2034 : Chain :=
  ⟨⟨10153656872722, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10153656872722 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 1076047 (mod 8388608): B = 10154855395090 (mod 79164837199872), clock 43, endpoint 4025399834 + 31381059609 z. -/
def route2035 : Chain :=
  ⟨⟨10154855395090, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10154855395090 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 1076505 (mod 8388608): B = 10159177625362 (mod 79164837199872), clock 43, endpoint 4027113173 + 31381059609 z. -/
def route2036 : Chain :=
  ⟨⟨10159177625362, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10159177625362 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 1076955 (mod 8388608): B = 10163424358162 (mod 79164837199872), clock 43, endpoint 36259169249 + 282429536481 z. -/
def route2037 : Chain :=
  ⟨⟨10163424358162, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10163424358162 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 1076986 (mod 8388608): B = 10163716910866 (mod 79164837199872), clock 43, endpoint 4028912552 + 31381059609 z. -/
def route2038 : Chain :=
  ⟨⟨10163716910866, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10163716910866 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 1077242 (mod 8388608): B = 10166132829970 (mod 79164837199872), clock 43, endpoint 12089610677 + 94143178827 z. -/
def route2039 : Chain :=
  ⟨⟨10166132829970, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10166132829970 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 1077448 (mod 8388608): B = 10168076889874 (mod 79164837199872), clock 43, endpoint 108827303051 + 847288609443 z. -/
def route2040 : Chain :=
  ⟨⟨10168076889874, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10168076889874 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 1078208 (mod 8388608): B = 10175249149714 (mod 79164837199872), clock 43, endpoint 36301355534 + 282429536481 z. -/
def route2041 : Chain :=
  ⟨⟨10175249149714, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10175249149714 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 1078286 (mod 8388608): B = 10175985250066 (mod 79164837199872), clock 43, endpoint 12101327219 + 94143178827 z. -/
def route2042 : Chain :=
  ⟨⟨10175985250066, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10175985250066 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 1078587 (mod 8388608): B = 10178825842450 (mod 79164837199872), clock 43, endpoint 4034901755 + 31381059609 z. -/
def route2043 : Chain :=
  ⟨⟨10178825842450, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10178825842450 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 1078913 (mod 8388608): B = 10181902364434 (mod 79164837199872), clock 43, endpoint 12108363878 + 94143178827 z. -/
def route2044 : Chain :=
  ⟨⟨10181902364434, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10181902364434 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 1079137 (mod 8388608): B = 10184016293650 (mod 79164837199872), clock 43, endpoint 36332633315 + 282429536481 z. -/
def route2045 : Chain :=
  ⟨⟨10184016293650, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10184016293650 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 1079313 (mod 8388608): B = 10185677238034 (mod 79164837199872), clock 43, endpoint 36338558924 + 282429536481 z. -/
def route2046 : Chain :=
  ⟨⟨10185677238034, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10185677238034 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 1079485 (mod 8388608): B = 10187300433682 (mod 79164837199872), clock 43, endpoint 327099148715 + 2541865828329 z. -/
def route2047 : Chain :=
  ⟨⟨10187300433682, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10187300433682 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 1079639 (mod 8388608): B = 10188753760018 (mod 79164837199872), clock 43, endpoint 36349534763 + 282429536481 z. -/
def route2048 : Chain :=
  ⟨⟨10188753760018, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10188753760018 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 1080436 (mod 8388608): B = 10196275195666 (mod 79164837199872), clock 43, endpoint 36376368338 + 282429536481 z. -/
def route2049 : Chain :=
  ⟨⟨10196275195666, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10196275195666 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 1080471 (mod 8388608): B = 10196605497106 (mod 79164837199872), clock 43, endpoint 36377546726 + 282429536481 z. -/
def route2050 : Chain :=
  ⟨⟨10196605497106, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10196605497106 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 1080506 (mod 8388608): B = 10196935798546 (mod 79164837199872), clock 43, endpoint 4042080569 + 31381059609 z. -/
def route2051 : Chain :=
  ⟨⟨10196935798546, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10196935798546 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 1080669 (mod 8388608): B = 10198474059538 (mod 79164837199872), clock 43, endpoint 327457917317 + 2541865828329 z. -/
def route2052 : Chain :=
  ⟨⟨10198474059538, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10198474059538 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 1080745 (mod 8388608): B = 10199191285522 (mod 79164837199872), clock 43, endpoint 36386771825 + 282429536481 z. -/
def route2053 : Chain :=
  ⟨⟨10199191285522, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10199191285522 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 1080790 (mod 8388608): B = 10199615958802 (mod 79164837199872), clock 43, endpoint 109164860669 + 847288609443 z. -/
def route2054 : Chain :=
  ⟨⟨10199615958802, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10199615958802 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 1081130 (mod 8388608): B = 10202824601362 (mod 79164837199872), clock 43, endpoint 4044414899 + 31381059609 z. -/
def route2055 : Chain :=
  ⟨⟨10202824601362, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10202824601362 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 1081138 (mod 8388608): B = 10202900098834 (mod 79164837199872), clock 43, endpoint 109200010295 + 847288609443 z. -/
def route2056 : Chain :=
  ⟨⟨10202900098834, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10202900098834 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 1081330 (mod 8388608): B = 10204712038162 (mod 79164837199872), clock 43, endpoint 36406467731 + 282429536481 z. -/
def route2057 : Chain :=
  ⟨⟨10204712038162, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10204712038162 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 1081488 (mod 8388608): B = 10206203113234 (mod 79164837199872), clock 43, endpoint 12137262437 + 94143178827 z. -/
def route2058 : Chain :=
  ⟨⟨10206203113234, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10206203113234 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 1081833 (mod 8388608): B = 10209458941714 (mod 79164837199872), clock 43, endpoint 4047044762 + 31381059609 z. -/
def route2059 : Chain :=
  ⟨⟨10209458941714, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10209458941714 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 1081894 (mod 8388608): B = 10210034609938 (mod 79164837199872), clock 43, endpoint 4047272957 + 31381059609 z. -/
def route2060 : Chain :=
  ⟨⟨10210034609938, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10210034609938 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 1082082 (mod 8388608): B = 10211808800530 (mod 79164837199872), clock 43, endpoint 12143928746 + 94143178827 z. -/
def route2061 : Chain :=
  ⟨⟨10211808800530, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10211808800530 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 1082356 (mod 8388608): B = 10214394588946 (mod 79164837199872), clock 43, endpoint 109323033986 + 847288609443 z. -/
def route2062 : Chain :=
  ⟨⟨10214394588946, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10214394588946 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 1082386 (mod 8388608): B = 10214677704466 (mod 79164837199872), clock 43, endpoint 36442021376 + 282429536481 z. -/
def route2063 : Chain :=
  ⟨⟨10214677704466, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10214677704466 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 1082499 (mod 8388608): B = 10215744106258 (mod 79164837199872), clock 43, endpoint 12148608629 + 94143178827 z. -/
def route2064 : Chain :=
  ⟨⟨10215744106258, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10215744106258 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 1082820 (mod 8388608): B = 10218773442322 (mod 79164837199872), clock 43, endpoint 109369900154 + 847288609443 z. -/
def route2065 : Chain :=
  ⟨⟨10218773442322, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10218773442322 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 1083218 (mod 8388608): B = 10222529441554 (mod 79164837199872), clock 43, endpoint 4052225927 + 31381059609 z. -/
def route2066 : Chain :=
  ⟨⟨10222529441554, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10222529441554 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 1083323 (mod 8388608): B = 10223520345874 (mod 79164837199872), clock 43, endpoint 109420705505 + 847288609443 z. -/
def route2067 : Chain :=
  ⟨⟨10223520345874, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10223520345874 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 1083344 (mod 8388608): B = 10223718526738 (mod 79164837199872), clock 43, endpoint 328268479808 + 2541865828329 z. -/
def route2068 : Chain :=
  ⟨⟨10223718526738, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10223718526738 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 1083939 (mod 8388608): B = 10229333651218 (mod 79164837199872), clock 43, endpoint 109482924383 + 847288609443 z. -/
def route2069 : Chain :=
  ⟨⟨10229333651218, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10229333651218 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 1084115 (mod 8388608): B = 10230994595602 (mod 79164837199872), clock 43, endpoint 36500233736 + 282429536481 z. -/
def route2070 : Chain :=
  ⟨⟨10230994595602, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10230994595602 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 1084765 (mod 8388608): B = 10237128765202 (mod 79164837199872), clock 43, endpoint 12174039362 + 94143178827 z. -/
def route2071 : Chain :=
  ⟨⟨10237128765202, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10237128765202 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 1084880 (mod 8388608): B = 10238214041362 (mod 79164837199872), clock 43, endpoint 328733909345 + 2541865828329 z. -/
def route2072 : Chain :=
  ⟨⟨10238214041362, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10238214041362 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 1085640 (mod 8388608): B = 10245386301202 (mod 79164837199872), clock 43, endpoint 109654733333 + 847288609443 z. -/
def route2073 : Chain :=
  ⟨⟨10245386301202, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10245386301202 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 1085752 (mod 8388608): B = 10246443265810 (mod 79164837199872), clock 43, endpoint 36555348620 + 282429536481 z. -/
def route2074 : Chain :=
  ⟨⟨10246443265810, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10246443265810 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 1085867 (mod 8388608): B = 10247528541970 (mod 79164837199872), clock 43, endpoint 36559220465 + 282429536481 z. -/
def route2075 : Chain :=
  ⟨⟨10247528541970, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10247528541970 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 1086099 (mod 8388608): B = 10249717968658 (mod 79164837199872), clock 43, endpoint 36567031493 + 282429536481 z. -/
def route2076 : Chain :=
  ⟨⟨10249717968658, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10249717968658 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 1086153 (mod 8388608): B = 10250227576594 (mod 79164837199872), clock 43, endpoint 12189616526 + 94143178827 z. -/
def route2077 : Chain :=
  ⟨⟨10250227576594, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10250227576594 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 1086525 (mod 8388608): B = 10253738209042 (mod 79164837199872), clock 43, endpoint 4064597129 + 31381059609 z. -/
def route2078 : Chain :=
  ⟨⟨10253738209042, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10253738209042 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 1086876 (mod 8388608): B = 10257050660626 (mod 79164837199872), clock 43, endpoint 36593191703 + 282429536481 z. -/
def route2079 : Chain :=
  ⟨⟨10257050660626, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10257050660626 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 1087089 (mod 8388608): B = 10259060780818 (mod 79164837199872), clock 43, endpoint 36600363035 + 282429536481 z. -/
def route2080 : Chain :=
  ⟨⟨10259060780818, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10259060780818 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 1087179 (mod 8388608): B = 10259910127378 (mod 79164837199872), clock 43, endpoint 36603393176 + 282429536481 z. -/
def route2081 : Chain :=
  ⟨⟨10259910127378, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10259910127378 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 1087740 (mod 8388608): B = 10265204387602 (mod 79164837199872), clock 43, endpoint 109866843146 + 847288609443 z. -/
def route2082 : Chain :=
  ⟨⟨10265204387602, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10265204387602 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 1088123 (mod 8388608): B = 10268818829074 (mod 79164837199872), clock 43, endpoint 109905527936 + 847288609443 z. -/
def route2083 : Chain :=
  ⟨⟨10268818829074, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10268818829074 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 1088547 (mod 8388608): B = 10272820195090 (mod 79164837199872), clock 43, endpoint 36649451306 + 282429536481 z. -/
def route2084 : Chain :=
  ⟨⟨10272820195090, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10272820195090 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 1088834 (mod 8388608): B = 10275528666898 (mod 79164837199872), clock 43, endpoint 12219704696 + 94143178827 z. -/
def route2085 : Chain :=
  ⟨⟨10275528666898, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10275528666898 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 1089321 (mod 8388608): B = 10280124575506 (mod 79164837199872), clock 43, endpoint 12225170171 + 94143178827 z. -/
def route2086 : Chain :=
  ⟨⟨10280124575506, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10280124575506 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 1089391 (mod 8388608): B = 10280785178386 (mod 79164837199872), clock 43, endpoint 452813177 + 3486784401 z. -/
def route2087 : Chain :=
  ⟨⟨10280785178386, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10280785178386 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 1089458 (mod 8388608): B = 10281417469714 (mod 79164837199872), clock 43, endpoint 110040369176 + 847288609443 z. -/
def route2088 : Chain :=
  ⟨⟨10281417469714, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10281417469714 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 1089535 (mod 8388608): B = 10282144132882 (mod 79164837199872), clock 43, endpoint 110048146535 + 847288609443 z. -/
def route2089 : Chain :=
  ⟨⟨10282144132882, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10282144132882 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 1090171 (mod 8388608): B = 10288146181906 (mod 79164837199872), clock 43, endpoint 330337156520 + 2541865828329 z. -/
def route2090 : Chain :=
  ⟨⟨10288146181906, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10288146181906 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 1090224 (mod 8388608): B = 10288646352658 (mod 79164837199872), clock 43, endpoint 110117738756 + 847288609443 z. -/
def route2091 : Chain :=
  ⟨⟨10288646352658, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10288646352658 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 1090255 (mod 8388608): B = 10288938905362 (mod 79164837199872), clock 43, endpoint 4078550738 + 31381059609 z. -/
def route2092 : Chain :=
  ⟨⟨10288938905362, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10288938905362 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 1090431 (mod 8388608): B = 10290599849746 (mod 79164837199872), clock 43, endpoint 36712882241 + 282429536481 z. -/
def route2093 : Chain :=
  ⟨⟨10290599849746, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10290599849746 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 1090502 (mod 8388608): B = 10291269889810 (mod 79164837199872), clock 43, endpoint 110145818054 + 847288609443 z. -/
def route2094 : Chain :=
  ⟨⟨10291269889810, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10291269889810 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 1091132 (mod 8388608): B = 10297215315730 (mod 79164837199872), clock 43, endpoint 110209450997 + 847288609443 z. -/
def route2095 : Chain :=
  ⟨⟨10297215315730, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10297215315730 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 1091229 (mod 8388608): B = 10298130722578 (mod 79164837199872), clock 43, endpoint 4082194388 + 31381059609 z. -/
def route2096 : Chain :=
  ⟨⟨10298130722578, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10298130722578 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 1091239 (mod 8388608): B = 10298225094418 (mod 79164837199872), clock 43, endpoint 12246695390 + 94143178827 z. -/
def route2097 : Chain :=
  ⟨⟨10298225094418, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10298225094418 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 1091367 (mod 8388608): B = 10299433053970 (mod 79164837199872), clock 43, endpoint 36744395699 + 282429536481 z. -/
def route2098 : Chain :=
  ⟨⟨10299433053970, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10299433053970 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 1091459 (mod 8388608): B = 10300301274898 (mod 79164837199872), clock 43, endpoint 330727438577 + 2541865828329 z. -/
def route2099 : Chain :=
  ⟨⟨10300301274898, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10300301274898 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 1091774 (mod 8388608): B = 10303273987858 (mod 79164837199872), clock 43, endpoint 36758098667 + 282429536481 z. -/
def route2100 : Chain :=
  ⟨⟨10303273987858, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10303273987858 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 1091844 (mod 8388608): B = 10303934590738 (mod 79164837199872), clock 43, endpoint 36760455443 + 282429536481 z. -/
def route2101 : Chain :=
  ⟨⟨10303934590738, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10303934590738 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 1091984 (mod 8388608): B = 10305255796498 (mod 79164837199872), clock 43, endpoint 36765168995 + 282429536481 z. -/
def route2102 : Chain :=
  ⟨⟨10305255796498, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10305255796498 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 1092417 (mod 8388608): B = 10309342097170 (mod 79164837199872), clock 43, endpoint 110339242004 + 847288609443 z. -/
def route2103 : Chain :=
  ⟨⟨10309342097170, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10309342097170 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 1093220 (mod 8388608): B = 10316920155922 (mod 79164837199872), clock 43, endpoint 12268927640 + 94143178827 z. -/
def route2104 : Chain :=
  ⟨⟨10316920155922, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10316920155922 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 1093626 (mod 8388608): B = 10320751652626 (mod 79164837199872), clock 43, endpoint 4091161358 + 31381059609 z. -/
def route2105 : Chain :=
  ⟨⟨10320751652626, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10320751652626 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 1093688 (mod 8388608): B = 10321336758034 (mod 79164837199872), clock 43, endpoint 36822539648 + 282429536481 z. -/
def route2106 : Chain :=
  ⟨⟨10321336758034, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10321336758034 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 1093917 (mod 8388608): B = 10323497873170 (mod 79164837199872), clock 43, endpoint 12276749891 + 94143178827 z. -/
def route2107 : Chain :=
  ⟨⟨10323497873170, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10323497873170 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 1094403 (mod 8388608): B = 10328084344594 (mod 79164837199872), clock 43, endpoint 12282204143 + 94143178827 z. -/
def route2108 : Chain :=
  ⟨⟨10328084344594, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10328084344594 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 1094592 (mod 8388608): B = 10329867972370 (mod 79164837199872), clock 43, endpoint 331676781500 + 2541865828329 z. -/
def route2109 : Chain :=
  ⟨⟨10329867972370, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10329867972370 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 1094942 (mod 8388608): B = 10333170986770 (mod 79164837199872), clock 43, endpoint 110594278802 + 847288609443 z. -/
def route2110 : Chain :=
  ⟨⟨10333170986770, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10333170986770 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 1095297 (mod 8388608): B = 10336521187090 (mod 79164837199872), clock 43, endpoint 4097412425 + 31381059609 z. -/
def route2111 : Chain :=
  ⟨⟨10336521187090, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10336521187090 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 1095555 (mod 8388608): B = 10338955980562 (mod 79164837199872), clock 43, endpoint 331968584000 + 2541865828329 z. -/
def route2112 : Chain :=
  ⟨⟨10338955980562, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10338955980562 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 1095854 (mod 8388608): B = 10341777698578 (mod 79164837199872), clock 43, endpoint 4099496114 + 31381059609 z. -/
def route2113 : Chain :=
  ⟨⟨10341777698578, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10341777698578 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 1096137 (mod 8388608): B = 10344448421650 (mod 79164837199872), clock 43, endpoint 4100554793 + 31381059609 z. -/
def route2114 : Chain :=
  ⟨⟨10344448421650, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10344448421650 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 1096338 (mod 8388608): B = 10346345295634 (mod 79164837199872), clock 43, endpoint 36911760446 + 282429536481 z. -/
def route2115 : Chain :=
  ⟨⟨10346345295634, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10346345295634 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 1096653 (mod 8388608): B = 10349318008594 (mod 79164837199872), clock 43, endpoint 36922365938 + 282429536481 z. -/
def route2116 : Chain :=
  ⟨⟨10349318008594, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10349318008594 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 1096761 (mod 8388608): B = 10350337224466 (mod 79164837199872), clock 43, endpoint 4102889123 + 31381059609 z. -/
def route2117 : Chain :=
  ⟨⟨10350337224466, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10350337224466 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 1096891 (mod 8388608): B = 10351564058386 (mod 79164837199872), clock 43, endpoint 36930378971 + 282429536481 z. -/
def route2118 : Chain :=
  ⟨⟨10351564058386, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10351564058386 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 1097598 (mod 8388608): B = 10358236147474 (mod 79164837199872), clock 43, endpoint 36954182405 + 282429536481 z. -/
def route2119 : Chain :=
  ⟨⟨10358236147474, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10358236147474 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 1098128 (mod 8388608): B = 10363237854994 (mod 79164837199872), clock 43, endpoint 12324008855 + 94143178827 z. -/
def route2120 : Chain :=
  ⟨⟨10363237854994, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10363237854994 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 1098198 (mod 8388608): B = 10363898457874 (mod 79164837199872), clock 43, endpoint 12324794447 + 94143178827 z. -/
def route2121 : Chain :=
  ⟨⟨10363898457874, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10363898457874 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 1098429 (mod 8388608): B = 10366078447378 (mod 79164837199872), clock 43, endpoint 36982160705 + 282429536481 z. -/
def route2122 : Chain :=
  ⟨⟨10366078447378, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10366078447378 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 1099020 (mod 8388608): B = 10371655823122 (mod 79164837199872), clock 43, endpoint 111006175859 + 847288609443 z. -/
def route2123 : Chain :=
  ⟨⟨10371655823122, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10371655823122 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 1099518 (mod 8388608): B = 10376355540754 (mod 79164837199872), clock 43, endpoint 999508285685 + 7625597484987 z. -/
def route2124 : Chain :=
  ⟨⟨10376355540754, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10376355540754 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 1099606 (mod 8388608): B = 10377186012946 (mod 79164837199872), clock 43, endpoint 37021788200 + 282429536481 z. -/
def route2125 : Chain :=
  ⟨⟨10377186012946, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10377186012946 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 1100110 (mod 8388608): B = 10381942353682 (mod 79164837199872), clock 43, endpoint 1000046438588 + 7625597484987 z. -/
def route2126 : Chain :=
  ⟨⟨10381942353682, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10381942353682 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 1100609 (mod 8388608): B = 10386651508498 (mod 79164837199872), clock 43, endpoint 111166672286 + 847288609443 z. -/
def route2127 : Chain :=
  ⟨⟨10386651508498, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10386651508498 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 1101742 (mod 8388608): B = 10397343837970 (mod 79164837199872), clock 43, endpoint 4121522615 + 31381059609 z. -/
def route2128 : Chain :=
  ⟨⟨10397343837970, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10397343837970 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 1103450 (mod 8388608): B = 10413462548242 (mod 79164837199872), clock 43, endpoint 37151208854 + 282429536481 z. -/
def route2129 : Chain :=
  ⟨⟨10413462548242, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10413462548242 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 1103505 (mod 8388608): B = 10413981593362 (mod 79164837199872), clock 43, endpoint 37153060607 + 282429536481 z. -/
def route2130 : Chain :=
  ⟨⟨10413981593362, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10413981593362 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 1103595 (mod 8388608): B = 10414830939922 (mod 79164837199872), clock 43, endpoint 12385363583 + 94143178827 z. -/
def route2131 : Chain :=
  ⟨⟨10414830939922, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10414830939922 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 1104027 (mod 8388608): B = 10418907803410 (mod 79164837199872), clock 43, endpoint 37170635420 + 282429536481 z. -/
def route2132 : Chain :=
  ⟨⟨10418907803410, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10418907803410 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 1104290 (mod 8388608): B = 10421389782802 (mod 79164837199872), clock 43, endpoint 12393163388 + 94143178827 z. -/
def route2133 : Chain :=
  ⟨⟨10421389782802, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10421389782802 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 1104372 (mod 8388608): B = 10422163631890 (mod 79164837199872), clock 43, endpoint 111546752870 + 847288609443 z. -/
def route2134 : Chain :=
  ⟨⟨10422163631890, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10422163631890 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 1104431 (mod 8388608): B = 10422720425746 (mod 79164837199872), clock 43, endpoint 12394745795 + 94143178827 z. -/
def route2135 : Chain :=
  ⟨⟨10422720425746, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10422720425746 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 1104674 (mod 8388608): B = 10425013661458 (mod 79164837199872), clock 43, endpoint 12397472921 + 94143178827 z. -/
def route2136 : Chain :=
  ⟨⟨10425013661458, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10425013661458 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 1105107 (mod 8388608): B = 10429099962130 (mod 79164837199872), clock 43, endpoint 37206997103 + 282429536481 z. -/
def route2137 : Chain :=
  ⟨⟨10429099962130, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10429099962130 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 1105266 (mod 8388608): B = 10430600474386 (mod 79164837199872), clock 43, endpoint 12404116784 + 94143178827 z. -/
def route2138 : Chain :=
  ⟨⟨10430600474386, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10430600474386 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 1105914 (mod 8388608): B = 10436715769618 (mod 79164837199872), clock 43, endpoint 1379043236 + 10460353203 z. -/
def route2139 : Chain :=
  ⟨⟨10436715769618, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10436715769618 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 1105961 (mod 8388608): B = 10437159317266 (mod 79164837199872), clock 43, endpoint 12411916589 + 94143178827 z. -/
def route2140 : Chain :=
  ⟨⟨10437159317266, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10437159317266 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 1106046 (mod 8388608): B = 10437961477906 (mod 79164837199872), clock 43, endpoint 37238611565 + 282429536481 z. -/
def route2141 : Chain :=
  ⟨⟨10437961477906, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10437961477906 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 1106899 (mod 8388608): B = 10446011395858 (mod 79164837199872), clock 43, endpoint 111801991682 + 847288609443 z. -/
def route2142 : Chain :=
  ⟨⟨10446011395858, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10446011395858 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 1107322 (mod 8388608): B = 10450003324690 (mod 79164837199872), clock 43, endpoint 12427190741 + 94143178827 z. -/
def route2143 : Chain :=
  ⟨⟨10450003324690, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10450003324690 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 1107542 (mod 8388608): B = 10452079505170 (mod 79164837199872), clock 43, endpoint 335600813054 + 2541865828329 z. -/
def route2144 : Chain :=
  ⟨⟨10452079505170, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10452079505170 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 1107856 (mod 8388608): B = 10455042780946 (mod 79164837199872), clock 43, endpoint 37299551051 + 282429536481 z. -/
def route2145 : Chain :=
  ⟨⟨10455042780946, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10455042780946 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 1108207 (mod 8388608): B = 10458355232530 (mod 79164837199872), clock 43, endpoint 37311368600 + 282429536481 z. -/
def route2146 : Chain :=
  ⟨⟨10458355232530, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10458355232530 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 1108474 (mod 8388608): B = 10460874960658 (mod 79164837199872), clock 43, endpoint 12440119340 + 94143178827 z. -/
def route2147 : Chain :=
  ⟨⟨10460874960658, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10460874960658 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 1108864 (mod 8388608): B = 10464555462418 (mod 79164837199872), clock 43, endpoint 112000465862 + 847288609443 z. -/
def route2148 : Chain :=
  ⟨⟨10464555462418, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10464555462418 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 1109358 (mod 8388608): B = 10469217431314 (mod 79164837199872), clock 43, endpoint 112050362171 + 847288609443 z. -/
def route2149 : Chain :=
  ⟨⟨10469217431314, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10469217431314 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 1109515 (mod 8388608): B = 10470699069202 (mod 79164837199872), clock 43, endpoint 12451802213 + 94143178827 z. -/
def route2150 : Chain :=
  ⟨⟨10470699069202, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10470699069202 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 1109633 (mod 8388608): B = 10471812656914 (mod 79164837199872), clock 43, endpoint 37359379487 + 282429536481 z. -/
def route2151 : Chain :=
  ⟨⟨10471812656914, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10471812656914 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 1109892 (mod 8388608): B = 10474256887570 (mod 79164837199872), clock 43, endpoint 112104298667 + 847288609443 z. -/
def route2152 : Chain :=
  ⟨⟨10474256887570, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10474256887570 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 1109956 (mod 8388608): B = 10474860867346 (mod 79164837199872), clock 43, endpoint 37370254322 + 282429536481 z. -/
def route2153 : Chain :=
  ⟨⟨10474860867346, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10474860867346 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 1110015 (mod 8388608): B = 10475417661202 (mod 79164837199872), clock 43, endpoint 37372240748 + 282429536481 z. -/
def route2154 : Chain :=
  ⟨⟨10475417661202, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10475417661202 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 1110838 (mod 8388608): B = 10483184463634 (mod 79164837199872), clock 43, endpoint 37399949696 + 282429536481 z. -/
def route2155 : Chain :=
  ⟨⟨10483184463634, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10483184463634 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 1110896 (mod 8388608): B = 10483731820306 (mod 79164837199872), clock 43, endpoint 37401902453 + 282429536481 z. -/
def route2156 : Chain :=
  ⟨⟨10483731820306, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10483731820306 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 1111052 (mod 8388608): B = 10485204021010 (mod 79164837199872), clock 43, endpoint 112221464087 + 847288609443 z. -/
def route2157 : Chain :=
  ⟨⟨10485204021010, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10485204021010 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 1111598 (mod 8388608): B = 10490356723474 (mod 79164837199872), clock 43, endpoint 112276612640 + 847288609443 z. -/
def route2158 : Chain :=
  ⟨⟨10490356723474, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10490356723474 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 1111790 (mod 8388608): B = 10492168662802 (mod 79164837199872), clock 43, endpoint 37432001846 + 282429536481 z. -/
def route2159 : Chain :=
  ⟨⟨10492168662802, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10492168662802 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 1112262 (mod 8388608): B = 10496623013650 (mod 79164837199872), clock 43, endpoint 12482631083 + 94143178827 z. -/
def route2160 : Chain :=
  ⟨⟨10496623013650, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10496623013650 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 1113067 (mod 8388608): B = 10504219946770 (mod 79164837199872), clock 43, endpoint 12491665391 + 94143178827 z. -/
def route2161 : Chain :=
  ⟨⟨10504219946770, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10504219946770 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 1113298 (mod 8388608): B = 10506399936274 (mod 79164837199872), clock 43, endpoint 37482773528 + 282429536481 z. -/
def route2162 : Chain :=
  ⟨⟨10506399936274, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10506399936274 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 1113396 (mod 8388608): B = 10507324780306 (mod 79164837199872), clock 43, endpoint 112458219041 + 847288609443 z. -/
def route2163 : Chain :=
  ⟨⟨10507324780306, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10507324780306 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 1113487 (mod 8388608): B = 10508183564050 (mod 79164837199872), clock 43, endpoint 12496378943 + 94143178827 z. -/
def route2164 : Chain :=
  ⟨⟨10508183564050, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10508183564050 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 1113643 (mod 8388608): B = 10509655764754 (mod 79164837199872), clock 43, endpoint 4166043230 + 31381059609 z. -/
def route2165 : Chain :=
  ⟨⟨10509655764754, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10509655764754 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 1113949 (mod 8388608): B = 10512543543058 (mod 79164837199872), clock 43, endpoint 37504691543 + 282429536481 z. -/
def route2166 : Chain :=
  ⟨⟨10512543543058, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10512543543058 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 1114000 (mod 8388608): B = 10513024839442 (mod 79164837199872), clock 43, endpoint 112519225865 + 847288609443 z. -/
def route2167 : Chain :=
  ⟨⟨10513024839442, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10513024839442 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 1114123 (mod 8388608): B = 10514185613074 (mod 79164837199872), clock 43, endpoint 37510549814 + 282429536481 z. -/
def route2168 : Chain :=
  ⟨⟨10514185613074, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10514185613074 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 1114396 (mod 8388608): B = 10516761964306 (mod 79164837199872), clock 43, endpoint 337677671141 + 2541865828329 z. -/
def route2169 : Chain :=
  ⟨⟨10516761964306, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10516761964306 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 1114671 (mod 8388608): B = 10519357189906 (mod 79164837199872), clock 43, endpoint 12509666669 + 94143178827 z. -/
def route2170 : Chain :=
  ⟨⟨10519357189906, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10519357189906 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 1115028 (mod 8388608): B = 10522726264594 (mod 79164837199872), clock 43, endpoint 37541019557 + 282429536481 z. -/
def route2171 : Chain :=
  ⟨⟨10522726264594, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10522726264594 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 1115259 (mod 8388608): B = 10524906254098 (mod 79164837199872), clock 43, endpoint 37548796916 + 282429536481 z. -/
def route2172 : Chain :=
  ⟨⟨10524906254098, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10524906254098 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 1115731 (mod 8388608): B = 10529360604946 (mod 79164837199872), clock 43, endpoint 4173854258 + 31381059609 z. -/
def route2173 : Chain :=
  ⟨⟨10529360604946, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10529360604946 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 1115984 (mod 8388608): B = 10531748212498 (mod 79164837199872), clock 43, endpoint 112719619136 + 847288609443 z. -/
def route2174 : Chain :=
  ⟨⟨10531748212498, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10531748212498 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 1116048 (mod 8388608): B = 10532352192274 (mod 79164837199872), clock 43, endpoint 37575361145 + 282429536481 z. -/
def route2175 : Chain :=
  ⟨⟨10532352192274, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10532352192274 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 1116142 (mod 8388608): B = 10533239287570 (mod 79164837199872), clock 43, endpoint 37578525959 + 282429536481 z. -/
def route2176 : Chain :=
  ⟨⟨10533239287570, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10533239287570 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 1116211 (mod 8388608): B = 10533890453266 (mod 79164837199872), clock 43, endpoint 37580849066 + 282429536481 z. -/
def route2177 : Chain :=
  ⟨⟨10533890453266, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10533890453266 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 1116222 (mod 8388608): B = 10533994262290 (mod 79164837199872), clock 43, endpoint 37581219416 + 282429536481 z. -/
def route2178 : Chain :=
  ⟨⟨10533994262290, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10533994262290 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 1116265 (mod 8388608): B = 10534400061202 (mod 79164837199872), clock 43, endpoint 4175851907 + 31381059609 z. -/
def route2179 : Chain :=
  ⟨⟨10534400061202, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10534400061202 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 1116637 (mod 8388608): B = 10537910693650 (mod 79164837199872), clock 43, endpoint 1392414509 + 10460353203 z. -/
def route2180 : Chain :=
  ⟨⟨10537910693650, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10537910693650 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 1116880 (mod 8388608): B = 10540203929362 (mod 79164837199872), clock 43, endpoint 4178152568 + 31381059609 z. -/
def route2181 : Chain :=
  ⟨⟨10540203929362, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10540203929362 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 1117100 (mod 8388608): B = 10542280109842 (mod 79164837199872), clock 43, endpoint 12536926706 + 94143178827 z. -/
def route2182 : Chain :=
  ⟨⟨10542280109842, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10542280109842 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 1117163 (mod 8388608): B = 10542874652434 (mod 79164837199872), clock 43, endpoint 4179211247 + 31381059609 z. -/
def route2183 : Chain :=
  ⟨⟨10542874652434, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10542874652434 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 1117371 (mod 8388608): B = 10544837586706 (mod 79164837199872), clock 43, endpoint 37619904206 + 282429536481 z. -/
def route2184 : Chain :=
  ⟨⟨10544837586706, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10544837586706 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 1117485 (mod 8388608): B = 10545913425682 (mod 79164837199872), clock 43, endpoint 12541247462 + 94143178827 z. -/
def route2185 : Chain :=
  ⟨⟨10545913425682, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10545913425682 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 1117501 (mod 8388608): B = 10546064420626 (mod 79164837199872), clock 43, endpoint 37624281077 + 282429536481 z. -/
def route2186 : Chain :=
  ⟨⟨10546064420626, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10546064420626 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 1117620 (mod 8388608): B = 10547187445522 (mod 79164837199872), clock 43, endpoint 112884862781 + 847288609443 z. -/
def route2187 : Chain :=
  ⟨⟨10547187445522, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10547187445522 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 1117641 (mod 8388608): B = 10547385626386 (mod 79164837199872), clock 43, endpoint 37628994629 + 282429536481 z. -/
def route2188 : Chain :=
  ⟨⟨10547385626386, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10547385626386 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 1118040 (mod 8388608): B = 10551151062802 (mod 79164837199872), clock 43, endpoint 12547476083 + 94143178827 z. -/
def route2189 : Chain :=
  ⟨⟨10551151062802, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10551151062802 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 1118274 (mod 8388608): B = 10553359363858 (mod 79164837199872), clock 43, endpoint 4183367402 + 31381059609 z. -/
def route2190 : Chain :=
  ⟨⟨10553359363858, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10553359363858 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 1118413 (mod 8388608): B = 10554671132434 (mod 79164837199872), clock 43, endpoint 1394629130 + 10460353203 z. -/
def route2191 : Chain :=
  ⟨⟨10554671132434, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10554671132434 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 1118427 (mod 8388608): B = 10554803253010 (mod 79164837199872), clock 43, endpoint 37655457851 + 282429536481 z. -/
def route2192 : Chain :=
  ⟨⟨10554803253010, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10554803253010 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 1118623 (mod 8388608): B = 10556652941074 (mod 79164837199872), clock 43, endpoint 1394890994 + 10460353203 z. -/
def route2193 : Chain :=
  ⟨⟨10556652941074, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10556652941074 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 1118962 (mod 8388608): B = 10559852146450 (mod 79164837199872), clock 43, endpoint 37673470352 + 282429536481 z. -/
def route2194 : Chain :=
  ⟨⟨10559852146450, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10559852146450 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 1119713 (mod 8388608): B = 10566939471634 (mod 79164837199872), clock 43, endpoint 12566251730 + 94143178827 z. -/
def route2195 : Chain :=
  ⟨⟨10566939471634, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10566939471634 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 1119726 (mod 8388608): B = 10567062155026 (mod 79164837199872), clock 43, endpoint 339292735868 + 2541865828329 z. -/
def route2196 : Chain :=
  ⟨⟨10567062155026, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10567062155026 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 1119808 (mod 8388608): B = 10567836004114 (mod 79164837199872), clock 43, endpoint 4189105964 + 31381059609 z. -/
def route2197 : Chain :=
  ⟨⟨10567836004114, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10567836004114 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 1120667 (mod 8388608): B = 10575942545170 (mod 79164837199872), clock 43, endpoint 37730874674 + 282429536481 z. -/
def route2198 : Chain :=
  ⟨⟨10575942545170, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10575942545170 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 1120737 (mod 8388608): B = 10576603148050 (mod 79164837199872), clock 43, endpoint 37733231450 + 282429536481 z. -/
def route2199 : Chain :=
  ⟨⟨10576603148050, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10576603148050 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 1120754 (mod 8388608): B = 10576763580178 (mod 79164837199872), clock 43, endpoint 113201411429 + 847288609443 z. -/
def route2200 : Chain :=
  ⟨⟨10576763580178, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10576763580178 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 1120930 (mod 8388608): B = 10578424524562 (mod 79164837199872), clock 43, endpoint 12579909806 + 94143178827 z. -/
def route2201 : Chain :=
  ⟨⟨10578424524562, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10578424524562 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 1121145 (mod 8388608): B = 10580453519122 (mod 79164837199872), clock 43, endpoint 12582322697 + 94143178827 z. -/
def route2202 : Chain :=
  ⟨⟨10580453519122, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10580453519122 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 1121351 (mod 8388608): B = 10582397579026 (mod 79164837199872), clock 43, endpoint 37753903739 + 282429536481 z. -/
def route2203 : Chain :=
  ⟨⟨10582397579026, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10582397579026 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 1121417 (mod 8388608): B = 10583020433170 (mod 79164837199872), clock 43, endpoint 12585375281 + 94143178827 z. -/
def route2204 : Chain :=
  ⟨⟨10583020433170, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10583020433170 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 1121511 (mod 8388608): B = 10583907528466 (mod 79164837199872), clock 43, endpoint 4195476740 + 31381059609 z. -/
def route2205 : Chain :=
  ⟨⟨10583907528466, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10583907528466 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 1121871 (mod 8388608): B = 10587304914706 (mod 79164837199872), clock 43, endpoint 12590470406 + 94143178827 z. -/
def route2206 : Chain :=
  ⟨⟨10587304914706, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10587304914706 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 1121937 (mod 8388608): B = 10587927768850 (mod 79164837199872), clock 43, endpoint 113320899956 + 847288609443 z. -/
def route2207 : Chain :=
  ⟨⟨10587927768850, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10587927768850 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 1122113 (mod 8388608): B = 10589588713234 (mod 79164837199872), clock 43, endpoint 12593186309 + 94143178827 z. -/
def route2208 : Chain :=
  ⟨⟨10589588713234, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10589588713234 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 1122268 (mod 8388608): B = 10591051476754 (mod 79164837199872), clock 43, endpoint 37784777501 + 282429536481 z. -/
def route2209 : Chain :=
  ⟨⟨10591051476754, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10591051476754 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 1122338 (mod 8388608): B = 10591712079634 (mod 79164837199872), clock 43, endpoint 37787134277 + 282429536481 z. -/
def route2210 : Chain :=
  ⟨⟨10591712079634, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10591712079634 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 1122372 (mod 8388608): B = 10592032943890 (mod 79164837199872), clock 43, endpoint 37788278996 + 282429536481 z. -/
def route2211 : Chain :=
  ⟨⟨10592032943890, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10592032943890 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 1123017 (mod 8388608): B = 10598119927570 (mod 79164837199872), clock 43, endpoint 113429985005 + 847288609443 z. -/
def route2212 : Chain :=
  ⟨⟨10598119927570, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10598119927570 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 1123312 (mod 8388608): B = 10600903896850 (mod 79164837199872), clock 43, endpoint 37819927127 + 282429536481 z. -/
def route2213 : Chain :=
  ⟨⟨10600903896850, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10600903896850 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 1123347 (mod 8388608): B = 10601234198290 (mod 79164837199872), clock 43, endpoint 37821105515 + 282429536481 z. -/
def route2214 : Chain :=
  ⟨⟨10601234198290, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10601234198290 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 1124113 (mod 8388608): B = 10608463081234 (mod 79164837199872), clock 43, endpoint 37846895375 + 282429536481 z. -/
def route2215 : Chain :=
  ⟨⟨10608463081234, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10608463081234 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 1124538 (mod 8388608): B = 10612473884434 (mod 79164837199872), clock 43, endpoint 4206800486 + 31381059609 z. -/
def route2216 : Chain :=
  ⟨⟨10612473884434, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10612473884434 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 1125165 (mod 8388608): B = 10618390998802 (mod 79164837199872), clock 43, endpoint 4209146039 + 31381059609 z. -/
def route2217 : Chain :=
  ⟨⟨10618390998802, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10618390998802 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 1125406 (mod 8388608): B = 10620665360146 (mod 79164837199872), clock 43, endpoint 113671285166 + 847288609443 z. -/
def route2218 : Chain :=
  ⟨⟨10620665360146, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10620665360146 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 1126244 (mod 8388608): B = 10628573720338 (mod 79164837199872), clock 43, endpoint 4213182485 + 31381059609 z. -/
def route2219 : Chain :=
  ⟨⟨10628573720338, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10628573720338 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 1126314 (mod 8388608): B = 10629234323218 (mod 79164837199872), clock 43, endpoint 4213444349 + 31381059609 z. -/
def route2220 : Chain :=
  ⟨⟨10629234323218, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10629234323218 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 1126327 (mod 8388608): B = 10629357006610 (mod 79164837199872), clock 43, endpoint 12640478942 + 94143178827 z. -/
def route2221 : Chain :=
  ⟨⟨10629357006610, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10629357006610 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 1126330 (mod 8388608): B = 10629385318162 (mod 79164837199872), clock 43, endpoint 12640512611 + 94143178827 z. -/
def route2222 : Chain :=
  ⟨⟨10629385318162, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10629385318162 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 1126663 (mod 8388608): B = 10632527900434 (mod 79164837199872), clock 43, endpoint 1404916643 + 10460353203 z. -/
def route2223 : Chain :=
  ⟨⟨10632527900434, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10632527900434 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 1126674 (mod 8388608): B = 10632631709458 (mod 79164837199872), clock 43, endpoint 113799359099 + 847288609443 z. -/
def route2224 : Chain :=
  ⟨⟨10632631709458, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10632631709458 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 1126779 (mod 8388608): B = 10633622613778 (mod 79164837199872), clock 43, endpoint 12645551621 + 94143178827 z. -/
def route2225 : Chain :=
  ⟨⟨10633622613778, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10633622613778 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 1126873 (mod 8388608): B = 10634509709074 (mod 79164837199872), clock 43, endpoint 1405178507 + 10460353203 z. -/
def route2226 : Chain :=
  ⟨⟨10634509709074, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10634509709074 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 1127581 (mod 8388608): B = 10641191235346 (mod 79164837199872), clock 43, endpoint 113890970342 + 847288609443 z. -/
def route2227 : Chain :=
  ⟨⟨10641191235346, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10641191235346 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 1127699 (mod 8388608): B = 10642304823058 (mod 79164837199872), clock 43, endpoint 37967629628 + 282429536481 z. -/
def route2228 : Chain :=
  ⟨⟨10642304823058, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10642304823058 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 1128171 (mod 8388608): B = 10646759173906 (mod 79164837199872), clock 43, endpoint 12661173677 + 94143178827 z. -/
def route2229 : Chain :=
  ⟨⟨10646759173906, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10646759173906 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 1128303 (mod 8388608): B = 10648004882194 (mod 79164837199872), clock 43, endpoint 1406961677 + 10460353203 z. -/
def route2230 : Chain :=
  ⟨⟨10648004882194, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10648004882194 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 1128360 (mod 8388608): B = 10648542801682 (mod 79164837199872), clock 43, endpoint 37989884324 + 282429536481 z. -/
def route2231 : Chain :=
  ⟨⟨10648542801682, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10648542801682 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 1128400 (mod 8388608): B = 10648920289042 (mod 79164837199872), clock 43, endpoint 113973693158 + 847288609443 z. -/
def route2232 : Chain :=
  ⟨⟨10648920289042, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10648920289042 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 1128430 (mod 8388608): B = 10649203404562 (mod 79164837199872), clock 43, endpoint 37992241100 + 282429536481 z. -/
def route2233 : Chain :=
  ⟨⟨10649203404562, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10649203404562 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 1128588 (mod 8388608): B = 10650694479634 (mod 79164837199872), clock 43, endpoint 12665853560 + 94143178827 z. -/
def route2234 : Chain :=
  ⟨⟨10650694479634, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10650694479634 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 1128682 (mod 8388608): B = 10651581574930 (mod 79164837199872), clock 43, endpoint 4222302833 + 31381059609 z. -/
def route2235 : Chain :=
  ⟨⟨10651581574930, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10651581574930 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 1128740 (mod 8388608): B = 10652128931602 (mod 79164837199872), clock 43, endpoint 114008034746 + 847288609443 z. -/
def route2236 : Chain :=
  ⟨⟨10652128931602, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10652128931602 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 1128797 (mod 8388608): B = 10652666851090 (mod 79164837199872), clock 43, endpoint 12668199113 + 94143178827 z. -/
def route2237 : Chain :=
  ⟨⟨10652666851090, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10652666851090 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 1128963 (mod 8388608): B = 10654233423634 (mod 79164837199872), clock 43, endpoint 38010186263 + 282429536481 z. -/
def route2238 : Chain :=
  ⟨⟨10654233423634, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10654233423634 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 1128994 (mod 8388608): B = 10654525976338 (mod 79164837199872), clock 43, endpoint 4223469998 + 31381059609 z. -/
def route2239 : Chain :=
  ⟨⟨10654525976338, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10654525976338 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 1129033 (mod 8388608): B = 10654894026514 (mod 79164837199872), clock 43, endpoint 38012543039 + 282429536481 z. -/
def route2240 : Chain :=
  ⟨⟨10654894026514, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10654894026514 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 1129195 (mod 8388608): B = 10656422850322 (mod 79164837199872), clock 43, endpoint 342161975621 + 2541865828329 z. -/
def route2241 : Chain :=
  ⟨⟨10656422850322, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10656422850322 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 1130259 (mod 8388608): B = 10666464014098 (mod 79164837199872), clock 43, endpoint 12684606761 + 94143178827 z. -/
def route2242 : Chain :=
  ⟨⟨10666464014098, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10666464014098 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 1130380 (mod 8388608): B = 10667605913362 (mod 79164837199872), clock 43, endpoint 114173682410 + 847288609443 z. -/
def route2243 : Chain :=
  ⟨⟨10667605913362, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10667605913362 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 1130426 (mod 8388608): B = 10668040023826 (mod 79164837199872), clock 43, endpoint 4228826987 + 31381059609 z. -/
def route2244 : Chain :=
  ⟨⟨10668040023826, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10668040023826 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 1130541 (mod 8388608): B = 10669125299986 (mod 79164837199872), clock 43, endpoint 12687771575 + 94143178827 z. -/
def route2245 : Chain :=
  ⟨⟨10669125299986, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10669125299986 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 1130770 (mod 8388608): B = 10671286415122 (mod 79164837199872), clock 43, endpoint 4230113861 + 31381059609 z. -/
def route2246 : Chain :=
  ⟨⟨10671286415122, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10671286415122 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 1130779 (mod 8388608): B = 10671371349778 (mod 79164837199872), clock 43, endpoint 114213983276 + 847288609443 z. -/
def route2247 : Chain :=
  ⟨⟨10671371349778, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10671371349778 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 1130874 (mod 8388608): B = 10672267882258 (mod 79164837199872), clock 43, endpoint 1410167639 + 10460353203 z. -/
def route2248 : Chain :=
  ⟨⟨10672267882258, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10672267882258 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 1131537 (mod 8388608): B = 10678524735250 (mod 79164837199872), clock 43, endpoint 4232983142 + 31381059609 z. -/
def route2249 : Chain :=
  ⟨⟨10678524735250, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10678524735250 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 1131725 (mod 8388608): B = 10680298925842 (mod 79164837199872), clock 43, endpoint 12701059301 + 94143178827 z. -/
def route2250 : Chain :=
  ⟨⟨10680298925842, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10680298925842 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 1132105 (mod 8388608): B = 10683885055762 (mod 79164837199872), clock 43, endpoint 12705323942 + 94143178827 z. -/
def route2251 : Chain :=
  ⟨⟨10683885055762, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10683885055762 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 1132129 (mod 8388608): B = 10684111548178 (mod 79164837199872), clock 43, endpoint 4235197763 + 31381059609 z. -/
def route2252 : Chain :=
  ⟨⟨10684111548178, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10684111548178 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 1132862 (mod 8388608): B = 10691029004050 (mod 79164837199872), clock 43, endpoint 38141458670 + 282429536481 z. -/
def route2253 : Chain :=
  ⟨⟨10691029004050, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10691029004050 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 1133103 (mod 8388608): B = 10693303365394 (mod 79164837199872), clock 43, endpoint 4238841413 + 31381059609 z. -/
def route2254 : Chain :=
  ⟨⟨10693303365394, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10693303365394 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 1133423 (mod 8388608): B = 10696323264274 (mod 79164837199872), clock 43, endpoint 1413346169 + 10460353203 z. -/
def route2255 : Chain :=
  ⟨⟨10696323264274, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10696323264274 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 1133730 (mod 8388608): B = 10699220479762 (mod 79164837199872), clock 43, endpoint 114512048066 + 847288609443 z. -/
def route2256 : Chain :=
  ⟨⟨10699220479762, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10699220479762 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 1133810 (mod 8388608): B = 10699975454482 (mod 79164837199872), clock 43, endpoint 12724458716 + 94143178827 z. -/
def route2257 : Chain :=
  ⟨⟨10699975454482, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10699975454482 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 1133892 (mod 8388608): B = 10700749303570 (mod 79164837199872), clock 43, endpoint 114528410822 + 847288609443 z. -/
def route2258 : Chain :=
  ⟨⟨10700749303570, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10700749303570 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 1134182 (mod 8388608): B = 10703486086930 (mod 79164837199872), clock 43, endpoint 4242877859 + 31381059609 z. -/
def route2259 : Chain :=
  ⟨⟨10703486086930, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10703486086930 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 1134324 (mod 8388608): B = 10704826167058 (mod 79164837199872), clock 43, endpoint 38190681614 + 282429536481 z. -/
def route2260 : Chain :=
  ⟨⟨10704826167058, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10704826167058 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 1134488 (mod 8388608): B = 10706373865234 (mod 79164837199872), clock 43, endpoint 38196203204 + 282429536481 z. -/
def route2261 : Chain :=
  ⟨⟨10706373865234, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10706373865234 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 1134570 (mod 8388608): B = 10707147714322 (mod 79164837199872), clock 43, endpoint 4244329334 + 31381059609 z. -/
def route2262 : Chain :=
  ⟨⟨10707147714322, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10707147714322 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 1134660 (mod 8388608): B = 10707997060882 (mod 79164837199872), clock 43, endpoint 343817947235 + 2541865828329 z. -/
def route2263 : Chain :=
  ⟨⟨10707997060882, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10707997060882 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 1134719 (mod 8388608): B = 10708553854738 (mod 79164837199872), clock 43, endpoint 38203980563 + 282429536481 z. -/
def route2264 : Chain :=
  ⟨⟨10708553854738, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10708553854738 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 1135065 (mod 8388608): B = 10711819120402 (mod 79164837199872), clock 43, endpoint 1415393696 + 10460353203 z. -/
def route2265 : Chain :=
  ⟨⟨10711819120402, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10711819120402 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 1135169 (mod 8388608): B = 10712800587538 (mod 79164837199872), clock 43, endpoint 12739710422 + 94143178827 z. -/
def route2266 : Chain :=
  ⟨⟨10712800587538, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10712800587538 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 1135202 (mod 8388608): B = 10713112014610 (mod 79164837199872), clock 43, endpoint 12740080772 + 94143178827 z. -/
def route2267 : Chain :=
  ⟨⟨10713112014610, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10713112014610 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 1135279 (mod 8388608): B = 10713838677778 (mod 79164837199872), clock 43, endpoint 471886850 + 3486784401 z. -/
def route2268 : Chain :=
  ⟨⟨10713838677778, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10713838677778 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 1135342 (mod 8388608): B = 10714433220370 (mod 79164837199872), clock 43, endpoint 12741651956 + 94143178827 z. -/
def route2269 : Chain :=
  ⟨⟨10714433220370, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10714433220370 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 1135543 (mod 8388608): B = 10716330094354 (mod 79164837199872), clock 43, endpoint 38231723180 + 282429536481 z. -/
def route2270 : Chain :=
  ⟨⟨10716330094354, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10716330094354 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 1136249 (mod 8388608): B = 10722992746258 (mod 79164837199872), clock 43, endpoint 1416870110 + 10460353203 z. -/
def route2271 : Chain :=
  ⟨⟨10722992746258, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10722992746258 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 1136353 (mod 8388608): B = 10723974213394 (mod 79164837199872), clock 43, endpoint 12752998148 + 94143178827 z. -/
def route2272 : Chain :=
  ⟨⟨10723974213394, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10723974213394 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 1136468 (mod 8388608): B = 10725059489554 (mod 79164837199872), clock 43, endpoint 114788598860 + 847288609443 z. -/
def route2273 : Chain :=
  ⟨⟨10725059489554, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10725059489554 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 1136750 (mod 8388608): B = 10727720775442 (mod 79164837199872), clock 43, endpoint 38272360727 + 282429536481 z. -/
def route2274 : Chain :=
  ⟨⟨10727720775442, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10727720775442 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 1136802 (mod 8388608): B = 10728211509010 (mod 79164837199872), clock 43, endpoint 114822334424 + 847288609443 z. -/
def route2275 : Chain :=
  ⟨⟨10728211509010, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10728211509010 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 1137648 (mod 8388608): B = 10736195366674 (mod 79164837199872), clock 43, endpoint 114907784375 + 847288609443 z. -/
def route2276 : Chain :=
  ⟨⟨10736195366674, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10736195366674 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 1137776 (mod 8388608): B = 10737403326226 (mod 79164837199872), clock 43, endpoint 114920712974 + 847288609443 z. -/
def route2277 : Chain :=
  ⟨⟨10737403326226, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10737403326226 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23B
