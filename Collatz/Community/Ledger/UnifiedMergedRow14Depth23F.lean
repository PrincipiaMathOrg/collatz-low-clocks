import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14) depth 23 F: 2278 of 34173 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow14Depth23F
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 2797214 (mod 8388608): B = 26397825068818 (mod 79164837199872), clock 43, endpoint 847595117456 + 2541865828329 z. -/
def route0 : Chain :=
  ⟨⟨26397825068818, 79164837199872⟩, 43, [], 43⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26397825068818 79164837199872 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 2797404 (mod 8388608): B = 26399618133778 (mod 79164837199872), clock 43, endpoint 94183632236 + 282429536481 z. -/
def route1 : Chain :=
  ⟨⟨26399618133778, 79164837199872⟩, 43, [], 43⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26399618133778 79164837199872 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2797586 (mod 8388608): B = 26401335701266 (mod 79164837199872), clock 43, endpoint 31396586618 + 94143178827 z. -/
def route2 : Chain :=
  ⟨⟨26401335701266, 79164837199872⟩, 43, [], 43⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26401335701266 79164837199872 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2797680 (mod 8388608): B = 26402222796562 (mod 79164837199872), clock 43, endpoint 282578773997 + 847288609443 z. -/
def route3 : Chain :=
  ⟨⟨26402222796562, 79164837199872⟩, 43, [], 43⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26402222796562 79164837199872 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2797714 (mod 8388608): B = 26402543660818 (mod 79164837199872), clock 43, endpoint 3488669237 + 10460353203 z. -/
def route4 : Chain :=
  ⟨⟨26402543660818, 79164837199872⟩, 43, [], 43⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26402543660818 79164837199872 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2798472 (mod 8388608): B = 26409697046290 (mod 79164837199872), clock 43, endpoint 94219589900 + 282429536481 z. -/
def route5 : Chain :=
  ⟨⟨26409697046290, 79164837199872⟩, 43, [], 43⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26409697046290 79164837199872 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2798820 (mod 8388608): B = 26412981186322 (mod 79164837199872), clock 43, endpoint 94231306442 + 282429536481 z. -/
def route6 : Chain :=
  ⟨⟨26412981186322, 79164837199872⟩, 43, [], 43⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26412981186322 79164837199872 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2799011 (mod 8388608): B = 26414783688466 (mod 79164837199872), clock 43, endpoint 282713211218 + 847288609443 z. -/
def route7 : Chain :=
  ⟨⟨26414783688466, 79164837199872⟩, 43, [], 43⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26414783688466 79164837199872 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2799257 (mod 8388608): B = 26417105235730 (mod 79164837199872), clock 43, endpoint 31415339819 + 94143178827 z. -/
def route8 : Chain :=
  ⟨⟨26417105235730, 79164837199872⟩, 43, [], 43⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26417105235730 79164837199872 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2799841 (mod 8388608): B = 26422616551186 (mod 79164837199872), clock 43, endpoint 94265681699 + 282429536481 z. -/
def route9 : Chain :=
  ⟨⟨26422616551186, 79164837199872⟩, 43, [], 43⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26422616551186 79164837199872 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2800175 (mod 8388608): B = 26425768570642 (mod 79164837199872), clock 43, endpoint 31425642296 + 94143178827 z. -/
def route10 : Chain :=
  ⟨⟨26425768570642, 79164837199872⟩, 43, [], 43⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26425768570642 79164837199872 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2800255 (mod 8388608): B = 26426523545362 (mod 79164837199872), clock 43, endpoint 10475513372 + 31381059609 z. -/
def route11 : Chain :=
  ⟨⟨26426523545362, 79164837199872⟩, 43, [], 43⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26426523545362 79164837199872 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2800316 (mod 8388608): B = 26427099213586 (mod 79164837199872), clock 43, endpoint 848535066947 + 2541865828329 z. -/
def route12 : Chain :=
  ⟨⟨26427099213586, 79164837199872⟩, 43, [], 43⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26427099213586 79164837199872 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2800402 (mod 8388608): B = 26427910811410 (mod 79164837199872), clock 43, endpoint 94284569573 + 282429536481 z. -/
def route13 : Chain :=
  ⟨⟨26427910811410, 79164837199872⟩, 43, [], 43⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26427910811410 79164837199872 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2800711 (mod 8388608): B = 26430826901266 (mod 79164837199872), clock 43, endpoint 94294973054 + 282429536481 z. -/
def route14 : Chain :=
  ⟨⟨26430826901266, 79164837199872⟩, 43, [], 43⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26430826901266 79164837199872 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2800962 (mod 8388608): B = 26433195634450 (mod 79164837199872), clock 43, endpoint 282910271339 + 847288609443 z. -/
def route15 : Chain :=
  ⟨⟨26433195634450, 79164837199872⟩, 43, [], 43⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26433195634450 79164837199872 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2801032 (mod 8388608): B = 26433856237330 (mod 79164837199872), clock 43, endpoint 31435260185 + 94143178827 z. -/
def route16 : Chain :=
  ⟨⟨26433856237330, 79164837199872⟩, 43, [], 43⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26433856237330 79164837199872 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2801107 (mod 8388608): B = 26434564026130 (mod 79164837199872), clock 43, endpoint 282924917012 + 847288609443 z. -/
def route17 : Chain :=
  ⟨⟨26434564026130, 79164837199872⟩, 43, [], 43⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26434564026130 79164837199872 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2801312 (mod 8388608): B = 26436498648850 (mod 79164837199872), clock 43, endpoint 31438402553 + 94143178827 z. -/
def route18 : Chain :=
  ⟨⟨26436498648850, 79164837199872⟩, 43, [], 43⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26436498648850 79164837199872 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2801522 (mod 8388608): B = 26438480457490 (mod 79164837199872), clock 43, endpoint 31440759329 + 94143178827 z. -/
def route19 : Chain :=
  ⟨⟨26438480457490, 79164837199872⟩, 43, [], 43⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26438480457490 79164837199872 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2801552 (mod 8388608): B = 26438763573010 (mod 79164837199872), clock 43, endpoint 282969864092 + 847288609443 z. -/
def route20 : Chain :=
  ⟨⟨26438763573010, 79164837199872⟩, 43, [], 43⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26438763573010 79164837199872 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2801624 (mod 8388608): B = 26439443050258 (mod 79164837199872), clock 43, endpoint 31441904048 + 94143178827 z. -/
def route21 : Chain :=
  ⟨⟨26439443050258, 79164837199872⟩, 43, [], 43⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26439443050258 79164837199872 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2801903 (mod 8388608): B = 26442076024594 (mod 79164837199872), clock 43, endpoint 31445035193 + 94143178827 z. -/
def route22 : Chain :=
  ⟨⟨26442076024594, 79164837199872⟩, 43, [], 43⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26442076024594 79164837199872 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2802162 (mod 8388608): B = 26444520255250 (mod 79164837199872), clock 43, endpoint 94343825648 + 282429536481 z. -/
def route23 : Chain :=
  ⟨⟨26444520255250, 79164837199872⟩, 43, [], 43⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26444520255250 79164837199872 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2802302 (mod 8388608): B = 26445841461010 (mod 79164837199872), clock 43, endpoint 283045617596 + 847288609443 z. -/
def route24 : Chain :=
  ⟨⟨26445841461010, 79164837199872⟩, 43, [], 43⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26445841461010 79164837199872 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2802394 (mod 8388608): B = 26446709681938 (mod 79164837199872), clock 43, endpoint 31450545560 + 94143178827 z. -/
def route25 : Chain :=
  ⟨⟨26446709681938, 79164837199872⟩, 43, [], 43⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26446709681938 79164837199872 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2802939 (mod 8388608): B = 26451852947218 (mod 79164837199872), clock 43, endpoint 94369985858 + 282429536481 z. -/
def route26 : Chain :=
  ⟨⟨26451852947218, 79164837199872⟩, 43, [], 43⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26451852947218 79164837199872 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2802983 (mod 8388608): B = 26452268183314 (mod 79164837199872), clock 43, endpoint 31457155754 + 94143178827 z. -/
def route27 : Chain :=
  ⟨⟨26452268183314, 79164837199872⟩, 43, [], 43⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26452268183314 79164837199872 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 2802986 (mod 8388608): B = 26452296494866 (mod 79164837199872), clock 43, endpoint 31457189423 + 94143178827 z. -/
def route28 : Chain :=
  ⟨⟨26452296494866, 79164837199872⟩, 43, [], 43⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26452296494866 79164837199872 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 2803034 (mod 8388608): B = 26452749479698 (mod 79164837199872), clock 43, endpoint 94373184341 + 282429536481 z. -/
def route29 : Chain :=
  ⟨⟨26452749479698, 79164837199872⟩, 43, [], 43⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26452749479698 79164837199872 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 2803088 (mod 8388608): B = 26453259087634 (mod 79164837199872), clock 43, endpoint 31458334142 + 94143178827 z. -/
def route30 : Chain :=
  ⟨⟨26453259087634, 79164837199872⟩, 43, [], 43⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26453259087634 79164837199872 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 2803588 (mod 8388608): B = 26457977679634 (mod 79164837199872), clock 43, endpoint 7645738759355 + 22876792454961 z. -/
def route31 : Chain :=
  ⟨⟨26457977679634, 79164837199872⟩, 43, [], 43⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26457977679634 79164837199872 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 2803626 (mod 8388608): B = 26458336292626 (mod 79164837199872), clock 43, endpoint 94393115930 + 282429536481 z. -/
def route32 : Chain :=
  ⟨⟨26458336292626, 79164837199872⟩, 43, [], 43⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26458336292626 79164837199872 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 2803674 (mod 8388608): B = 26458789277458 (mod 79164837199872), clock 43, endpoint 94394732003 + 282429536481 z. -/
def route33 : Chain :=
  ⟨⟨26458789277458, 79164837199872⟩, 43, [], 43⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26458789277458 79164837199872 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 2804041 (mod 8388608): B = 26462252723986 (mod 79164837199872), clock 43, endpoint 849663794171 + 2541865828329 z. -/
def route34 : Chain :=
  ⟨⟨26462252723986, 79164837199872⟩, 43, [], 43⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26462252723986 79164837199872 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 2804355 (mod 8388608): B = 26465215999762 (mod 79164837199872), clock 43, endpoint 94417660064 + 282429536481 z. -/
def route35 : Chain :=
  ⟨⟨26465215999762, 79164837199872⟩, 43, [], 43⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26465215999762 79164837199872 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 2804713 (mod 8388608): B = 26468594511634 (mod 79164837199872), clock 43, endpoint 3497396789 + 10460353203 z. -/
def route36 : Chain :=
  ⟨⟨26468594511634, 79164837199872⟩, 43, [], 43⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26468594511634 79164837199872 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 2804967 (mod 8388608): B = 26470991556370 (mod 79164837199872), clock 43, endpoint 31479421673 + 94143178827 z. -/
def route37 : Chain :=
  ⟨⟨26470991556370, 79164837199872⟩, 43, [], 43⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26470991556370 79164837199872 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 2805132 (mod 8388608): B = 26472548691730 (mod 79164837199872), clock 43, endpoint 94443820274 + 282429536481 z. -/
def route38 : Chain :=
  ⟨⟨26472548691730, 79164837199872⟩, 43, [], 43⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26472548691730 79164837199872 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 2805419 (mod 8388608): B = 26475257163538 (mod 79164837199872), clock 43, endpoint 31484494352 + 94143178827 z. -/
def route39 : Chain :=
  ⟨⟨26475257163538, 79164837199872⟩, 43, [], 43⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26475257163538 79164837199872 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 2805523 (mod 8388608): B = 26476238630674 (mod 79164837199872), clock 43, endpoint 31485661517 + 94143178827 z. -/
def route40 : Chain :=
  ⟨⟨26476238630674, 79164837199872⟩, 43, [], 43⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26476238630674 79164837199872 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 2805930 (mod 8388608): B = 26480079564562 (mod 79164837199872), clock 43, endpoint 10496743058 + 31381059609 z. -/
def route41 : Chain :=
  ⟨⟨26480079564562, 79164837199872⟩, 43, [], 43⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26480079564562 79164837199872 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 2806127 (mod 8388608): B = 26481938689810 (mod 79164837199872), clock 43, endpoint 31492440056 + 94143178827 z. -/
def route42 : Chain :=
  ⟨⟨26481938689810, 79164837199872⟩, 43, [], 43⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26481938689810 79164837199872 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 2806223 (mod 8388608): B = 26482844659474 (mod 79164837199872), clock 43, endpoint 31493517437 + 94143178827 z. -/
def route43 : Chain :=
  ⟨⟨26482844659474, 79164837199872⟩, 43, [], 43⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26482844659474 79164837199872 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 2806270 (mod 8388608): B = 26483288207122 (mod 79164837199872), clock 43, endpoint 94482134714 + 282429536481 z. -/
def route44 : Chain :=
  ⟨⟨26483288207122, 79164837199872⟩, 43, [], 43⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26483288207122 79164837199872 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 2806498 (mod 8388608): B = 26485439885074 (mod 79164837199872), clock 43, endpoint 31496603690 + 94143178827 z. -/
def route45 : Chain :=
  ⟨⟨26485439885074, 79164837199872⟩, 43, [], 43⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26485439885074 79164837199872 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 2806646 (mod 8388608): B = 26486836588306 (mod 79164837199872), clock 43, endpoint 283484381897 + 847288609443 z. -/
def route46 : Chain :=
  ⟨⟨26486836588306, 79164837199872⟩, 43, [], 43⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26486836588306 79164837199872 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 2807012 (mod 8388608): B = 26490290597650 (mod 79164837199872), clock 43, endpoint 94507116536 + 282429536481 z. -/
def route47 : Chain :=
  ⟨⟨26490290597650, 79164837199872⟩, 43, [], 43⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26490290597650 79164837199872 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 2807315 (mod 8388608): B = 26493150064402 (mod 79164837199872), clock 43, endpoint 94517318009 + 282429536481 z. -/
def route48 : Chain :=
  ⟨⟨26493150064402, 79164837199872⟩, 43, [], 43⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26493150064402 79164837199872 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 2807870 (mod 8388608): B = 26498387701522 (mod 79164837199872), clock 43, endpoint 850824034850 + 2541865828329 z. -/
def route49 : Chain :=
  ⟨⟨26498387701522, 79164837199872⟩, 43, [], 43⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26498387701522 79164837199872 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 2808114 (mod 8388608): B = 26500690374418 (mod 79164837199872), clock 43, endpoint 850897970273 + 2541865828329 z. -/
def route50 : Chain :=
  ⟨⟨26500690374418, 79164837199872⟩, 43, [], 43⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26500690374418 79164837199872 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 2808575 (mod 8388608): B = 26505040916242 (mod 79164837199872), clock 43, endpoint 10506637775 + 31381059609 z. -/
def route51 : Chain :=
  ⟨⟨26505040916242, 79164837199872⟩, 43, [], 43⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26505040916242 79164837199872 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 2808822 (mod 8388608): B = 26507371900690 (mod 79164837199872), clock 43, endpoint 94568056022 + 282429536481 z. -/
def route52 : Chain :=
  ⟨⟨26507371900690, 79164837199872⟩, 43, [], 43⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26507371900690 79164837199872 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 2809055 (mod 8388608): B = 26509570764562 (mod 79164837199872), clock 43, endpoint 94575900719 + 282429536481 z. -/
def route53 : Chain :=
  ⟨⟨26509570764562, 79164837199872⟩, 43, [], 43⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26509570764562 79164837199872 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 2809097 (mod 8388608): B = 26509967126290 (mod 79164837199872), clock 43, endpoint 10508590532 + 31381059609 z. -/
def route54 : Chain :=
  ⟨⟨26509967126290, 79164837199872⟩, 43, [], 43⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26509967126290 79164837199872 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 2809183 (mod 8388608): B = 26510778724114 (mod 79164837199872), clock 43, endpoint 31526736752 + 94143178827 z. -/
def route55 : Chain :=
  ⟨⟨26510778724114, 79164837199872⟩, 43, [], 43⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26510778724114 79164837199872 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 2809248 (mod 8388608): B = 26511392141074 (mod 79164837199872), clock 43, endpoint 31527466229 + 94143178827 z. -/
def route56 : Chain :=
  ⟨⟨26511392141074, 79164837199872⟩, 43, [], 43⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26511392141074 79164837199872 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 2809345 (mod 8388608): B = 26512307547922 (mod 79164837199872), clock 43, endpoint 10509518279 + 31381059609 z. -/
def route57 : Chain :=
  ⟨⟨26512307547922, 79164837199872⟩, 43, [], 43⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26512307547922 79164837199872 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 2809759 (mod 8388608): B = 26516214542098 (mod 79164837199872), clock 43, endpoint 10511067017 + 31381059609 z. -/
def route58 : Chain :=
  ⟨⟨26516214542098, 79164837199872⟩, 43, [], 43⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26516214542098 79164837199872 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 2810587 (mod 8388608): B = 26524028530450 (mod 79164837199872), clock 43, endpoint 94627480439 + 282429536481 z. -/
def route59 : Chain :=
  ⟨⟨26524028530450, 79164837199872⟩, 43, [], 43⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26524028530450 79164837199872 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 2810692 (mod 8388608): B = 26525019434770 (mod 79164837199872), clock 43, endpoint 851679140411 + 2541865828329 z. -/
def route60 : Chain :=
  ⟨⟨26525019434770, 79164837199872⟩, 43, [], 43⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26525019434770 79164837199872 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 2810814 (mod 8388608): B = 26526170771218 (mod 79164837199872), clock 43, endpoint 31545041042 + 94143178827 z. -/
def route61 : Chain :=
  ⟨⟨26526170771218, 79164837199872⟩, 43, [], 43⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26526170771218 79164837199872 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 2810977 (mod 8388608): B = 26527709032210 (mod 79164837199872), clock 43, endpoint 3505207817 + 10460353203 z. -/
def route62 : Chain :=
  ⟨⟨26527709032210, 79164837199872⟩, 43, [], 43⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26527709032210 79164837199872 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 2811503 (mod 8388608): B = 26532672990994 (mod 79164837199872), clock 43, endpoint 10517591171 + 31381059609 z. -/
def route63 : Chain :=
  ⟨⟨26532672990994, 79164837199872⟩, 43, [], 43⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26532672990994 79164837199872 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 2811735 (mod 8388608): B = 26534862417682 (mod 79164837199872), clock 43, endpoint 94666131560 + 282429536481 z. -/
def route64 : Chain :=
  ⟨⟨26534862417682, 79164837199872⟩, 43, [], 43⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26534862417682 79164837199872 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 2811736 (mod 8388608): B = 26534871854866 (mod 79164837199872), clock 43, endpoint 94666165229 + 282429536481 z. -/
def route65 : Chain :=
  ⟨⟨26534871854866, 79164837199872⟩, 43, [], 43⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26534871854866 79164837199872 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 2811759 (mod 8388608): B = 26535088910098 (mod 79164837199872), clock 43, endpoint 3506182949 + 10460353203 z. -/
def route66 : Chain :=
  ⟨⟨26535088910098, 79164837199872⟩, 43, [], 43⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26535088910098 79164837199872 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 2811998 (mod 8388608): B = 26537344397074 (mod 79164837199872), clock 43, endpoint 31558328768 + 94143178827 z. -/
def route67 : Chain :=
  ⟨⟨26537344397074, 79164837199872⟩, 43, [], 43⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26537344397074 79164837199872 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 2812410 (mod 8388608): B = 26541232516882 (mod 79164837199872), clock 43, endpoint 10520984180 + 31381059609 z. -/
def route68 : Chain :=
  ⟨⟨26541232516882, 79164837199872⟩, 43, [], 43⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26541232516882 79164837199872 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 2812547 (mod 8388608): B = 26542525411090 (mod 79164837199872), clock 43, endpoint 94693470158 + 282429536481 z. -/
def route69 : Chain :=
  ⟨⟨26542525411090, 79164837199872⟩, 43, [], 43⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26542525411090 79164837199872 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 2812590 (mod 8388608): B = 26542931210002 (mod 79164837199872), clock 43, endpoint 31564972631 + 94143178827 z. -/
def route70 : Chain :=
  ⟨⟨26542931210002, 79164837199872⟩, 43, [], 43⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26542931210002 79164837199872 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 2812672 (mod 8388608): B = 26543705059090 (mod 79164837199872), clock 43, endpoint 284093036057 + 847288609443 z. -/
def route71 : Chain :=
  ⟨⟨26543705059090, 79164837199872⟩, 43, [], 43⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26543705059090 79164837199872 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 2812769 (mod 8388608): B = 26544620465938 (mod 79164837199872), clock 43, endpoint 284102833511 + 847288609443 z. -/
def route72 : Chain :=
  ⟨⟨26544620465938, 79164837199872⟩, 43, [], 43⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26544620465938 79164837199872 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 2812926 (mod 8388608): B = 26546102103826 (mod 79164837199872), clock 43, endpoint 10522914491 + 31381059609 z. -/
def route73 : Chain :=
  ⟨⟨26546102103826, 79164837199872⟩, 43, [], 43⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26546102103826 79164837199872 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 2813182 (mod 8388608): B = 26548518022930 (mod 79164837199872), clock 43, endpoint 31571616494 + 94143178827 z. -/
def route74 : Chain :=
  ⟨⟨26548518022930, 79164837199872⟩, 43, [], 43⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26548518022930 79164837199872 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 2813279 (mod 8388608): B = 26549433429778 (mod 79164837199872), clock 43, endpoint 10524235034 + 31381059609 z. -/
def route75 : Chain :=
  ⟨⟨26549433429778, 79164837199872⟩, 43, [], 43⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26549433429778 79164837199872 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 2813518 (mod 8388608): B = 26551688916754 (mod 79164837199872), clock 43, endpoint 10525129112 + 31381059609 z. -/
def route76 : Chain :=
  ⟨⟨26551688916754, 79164837199872⟩, 43, [], 43⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26551688916754 79164837199872 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 2813657 (mod 8388608): B = 26553000685330 (mod 79164837199872), clock 43, endpoint 1169516567 + 3486784401 z. -/
def route77 : Chain :=
  ⟨⟨26553000685330, 79164837199872⟩, 43, [], 43⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26553000685330 79164837199872 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 2813822 (mod 8388608): B = 26554557820690 (mod 79164837199872), clock 43, endpoint 284209191431 + 847288609443 z. -/
def route78 : Chain :=
  ⟨⟨26554557820690, 79164837199872⟩, 43, [], 43⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26554557820690 79164837199872 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 2813928 (mod 8388608): B = 26555558162194 (mod 79164837199872), clock 43, endpoint 94739965976 + 282429536481 z. -/
def route79 : Chain :=
  ⟨⟨26555558162194, 79164837199872⟩, 43, [], 43⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26555558162194 79164837199872 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 2813998 (mod 8388608): B = 26556218765074 (mod 79164837199872), clock 43, endpoint 94742322752 + 282429536481 z. -/
def route80 : Chain :=
  ⟨⟨26556218765074, 79164837199872⟩, 43, [], 43⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26556218765074 79164837199872 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 2814177 (mod 8388608): B = 26557908021010 (mod 79164837199872), clock 43, endpoint 284245048091 + 847288609443 z. -/
def route81 : Chain :=
  ⟨⟨26557908021010, 79164837199872⟩, 43, [], 43⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26557908021010 79164837199872 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 2814486 (mod 8388608): B = 26560824110866 (mod 79164837199872), clock 43, endpoint 94758752846 + 282429536481 z. -/
def route82 : Chain :=
  ⟨⟨26560824110866, 79164837199872⟩, 43, [], 43⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26560824110866 79164837199872 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 2814567 (mod 8388608): B = 26561588522770 (mod 79164837199872), clock 43, endpoint 3509684444 + 10460353203 z. -/
def route83 : Chain :=
  ⟨⟨26561588522770, 79164837199872⟩, 43, [], 43⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26561588522770 79164837199872 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 2814660 (mod 8388608): B = 26562466180882 (mod 79164837199872), clock 43, endpoint 284293833347 + 847288609443 z. -/
def route84 : Chain :=
  ⟨⟨26562466180882, 79164837199872⟩, 43, [], 43⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26562466180882 79164837199872 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 2814868 (mod 8388608): B = 26564429115154 (mod 79164837199872), clock 43, endpoint 94771614107 + 282429536481 z. -/
def route85 : Chain :=
  ⟨⟨26564429115154, 79164837199872⟩, 43, [], 43⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26564429115154 79164837199872 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 2815055 (mod 8388608): B = 26566193868562 (mod 79164837199872), clock 43, endpoint 10530878897 + 31381059609 z. -/
def route86 : Chain :=
  ⟨⟨26566193868562, 79164837199872⟩, 43, [], 43⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26566193868562 79164837199872 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 2815442 (mod 8388608): B = 26569846058770 (mod 79164837199872), clock 43, endpoint 284372819003 + 847288609443 z. -/
def route87 : Chain :=
  ⟨⟨26569846058770, 79164837199872⟩, 43, [], 43⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26569846058770 79164837199872 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 2815616 (mod 8388608): B = 26571488128786 (mod 79164837199872), clock 43, endpoint 284390393816 + 847288609443 z. -/
def route88 : Chain :=
  ⟨⟨26571488128786, 79164837199872⟩, 43, [], 43⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26571488128786 79164837199872 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 2815657 (mod 8388608): B = 26571875053330 (mod 79164837199872), clock 43, endpoint 31599392780 + 94143178827 z. -/
def route89 : Chain :=
  ⟨⟨26571875053330, 79164837199872⟩, 43, [], 43⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26571875053330 79164837199872 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 2815810 (mod 8388608): B = 26573318942482 (mod 79164837199872), clock 43, endpoint 94803329576 + 282429536481 z. -/
def route90 : Chain :=
  ⟨⟨26573318942482, 79164837199872⟩, 43, [], 43⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26573318942482 79164837199872 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 2815933 (mod 8388608): B = 26574479716114 (mod 79164837199872), clock 43, endpoint 10534163420 + 31381059609 z. -/
def route91 : Chain :=
  ⟨⟨26574479716114, 79164837199872⟩, 43, [], 43⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26574479716114 79164837199872 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 2816047 (mod 8388608): B = 26575555555090 (mod 79164837199872), clock 43, endpoint 10534589885 + 31381059609 z. -/
def route92 : Chain :=
  ⟨⟨26575555555090, 79164837199872⟩, 43, [], 43⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26575555555090 79164837199872 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 2816994 (mod 8388608): B = 26584492568338 (mod 79164837199872), clock 43, endpoint 94843192754 + 282429536481 z. -/
def route93 : Chain :=
  ⟨⟨26584492568338, 79164837199872⟩, 43, [], 43⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26584492568338 79164837199872 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 2817011 (mod 8388608): B = 26584653000466 (mod 79164837199872), clock 43, endpoint 31614588371 + 94143178827 z. -/
def route94 : Chain :=
  ⟨⟨26584653000466, 79164837199872⟩, 43, [], 43⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26584653000466 79164837199872 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 2817316 (mod 8388608): B = 26587531341586 (mod 79164837199872), clock 43, endpoint 94854033920 + 282429536481 z. -/
def route95 : Chain :=
  ⟨⟨26587531341586, 79164837199872⟩, 43, [], 43⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26587531341586 79164837199872 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 2817341 (mod 8388608): B = 26587767271186 (mod 79164837199872), clock 43, endpoint 94854875627 + 282429536481 z. -/
def route96 : Chain :=
  ⟨⟨26587767271186, 79164837199872⟩, 43, [], 43⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26587767271186 79164837199872 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 2817351 (mod 8388608): B = 26587861643026 (mod 79164837199872), clock 43, endpoint 94855212308 + 282429536481 z. -/
def route97 : Chain :=
  ⟨⟨26587861643026, 79164837199872⟩, 43, [], 43⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26587861643026 79164837199872 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 2817423 (mod 8388608): B = 26588541120274 (mod 79164837199872), clock 43, endpoint 10539737381 + 31381059609 z. -/
def route98 : Chain :=
  ⟨⟨26588541120274, 79164837199872⟩, 43, [], 43⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26588541120274 79164837199872 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 2817862 (mod 8388608): B = 26592684044050 (mod 79164837199872), clock 43, endpoint 94872416771 + 282429536481 z. -/
def route99 : Chain :=
  ⟨⟨26592684044050, 79164837199872⟩, 43, [], 43⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26592684044050 79164837199872 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 2818114 (mod 8388608): B = 26595062214418 (mod 79164837199872), clock 43, endpoint 10542322352 + 31381059609 z. -/
def route100 : Chain :=
  ⟨⟨26595062214418, 79164837199872⟩, 43, [], 43⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26595062214418 79164837199872 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 2818601 (mod 8388608): B = 26599658123026 (mod 79164837199872), clock 43, endpoint 10544144177 + 31381059609 z. -/
def route101 : Chain :=
  ⟨⟨26599658123026, 79164837199872⟩, 43, [], 43⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26599658123026 79164837199872 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 2818607 (mod 8388608): B = 26599714746130 (mod 79164837199872), clock 43, endpoint 10544166623 + 31381059609 z. -/
def route102 : Chain :=
  ⟨⟨26599714746130, 79164837199872⟩, 43, [], 43⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26599714746130 79164837199872 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 2818830 (mod 8388608): B = 26601819238162 (mod 79164837199872), clock 43, endpoint 284715022835 + 847288609443 z. -/
def route103 : Chain :=
  ⟨⟨26601819238162, 79164837199872⟩, 43, [], 43⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26601819238162 79164837199872 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 2818872 (mod 8388608): B = 26602215599890 (mod 79164837199872), clock 43, endpoint 94906421678 + 282429536481 z. -/
def route104 : Chain :=
  ⟨⟨26602215599890, 79164837199872⟩, 43, [], 43⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26602215599890 79164837199872 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 2818894 (mod 8388608): B = 26602423217938 (mod 79164837199872), clock 43, endpoint 31635720794 + 94143178827 z. -/
def route105 : Chain :=
  ⟨⟨26602423217938, 79164837199872⟩, 43, [], 43⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26602423217938 79164837199872 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 2818921 (mod 8388608): B = 26602678021906 (mod 79164837199872), clock 43, endpoint 3515113757 + 10460353203 z. -/
def route106 : Chain :=
  ⟨⟨26602678021906, 79164837199872⟩, 43, [], 43⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26602678021906 79164837199872 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 2819033 (mod 8388608): B = 26603734986514 (mod 79164837199872), clock 43, endpoint 31637280755 + 94143178827 z. -/
def route107 : Chain :=
  ⟨⟨26603734986514, 79164837199872⟩, 43, [], 43⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26603734986514 79164837199872 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 2819101 (mod 8388608): B = 26604376715026 (mod 79164837199872), clock 43, endpoint 31638043901 + 94143178827 z. -/
def route108 : Chain :=
  ⟨⟨26604376715026, 79164837199872⟩, 43, [], 43⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26604376715026 79164837199872 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 2819151 (mod 8388608): B = 26604848574226 (mod 79164837199872), clock 43, endpoint 94915815113 + 282429536481 z. -/
def route109 : Chain :=
  ⟨⟨26604848574226, 79164837199872⟩, 43, [], 43⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26604848574226 79164837199872 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 2819311 (mod 8388608): B = 26606358523666 (mod 79164837199872), clock 43, endpoint 31640400677 + 94143178827 z. -/
def route110 : Chain :=
  ⟨⟨26606358523666, 79164837199872⟩, 43, [], 43⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26606358523666 79164837199872 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 2819378 (mod 8388608): B = 26606990814994 (mod 79164837199872), clock 43, endpoint 31641152600 + 94143178827 z. -/
def route111 : Chain :=
  ⟨⟨26606990814994, 79164837199872⟩, 43, [], 43⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26606990814994 79164837199872 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 2819499 (mod 8388608): B = 26608132714258 (mod 79164837199872), clock 43, endpoint 94927531655 + 282429536481 z. -/
def route112 : Chain :=
  ⟨⟨26608132714258, 79164837199872⟩, 43, [], 43⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26608132714258 79164837199872 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 2819588 (mod 8388608): B = 26608972623634 (mod 79164837199872), clock 43, endpoint 31643509376 + 94143178827 z. -/
def route113 : Chain :=
  ⟨⟨26608972623634, 79164837199872⟩, 43, [], 43⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26608972623634 79164837199872 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 2820029 (mod 8388608): B = 26613134421778 (mod 79164837199872), clock 43, endpoint 3516495401 + 10460353203 z. -/
def route114 : Chain :=
  ⟨⟨26613134421778, 79164837199872⟩, 43, [], 43⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26613134421778 79164837199872 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 2820055 (mod 8388608): B = 26613379788562 (mod 79164837199872), clock 43, endpoint 94946251187 + 282429536481 z. -/
def route115 : Chain :=
  ⟨⟨26613379788562, 79164837199872⟩, 43, [], 43⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26613379788562 79164837199872 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 2820283 (mod 8388608): B = 26615531466514 (mod 79164837199872), clock 43, endpoint 31651309181 + 94143178827 z. -/
def route116 : Chain :=
  ⟨⟨26615531466514, 79164837199872⟩, 43, [], 43⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26615531466514 79164837199872 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 2820377 (mod 8388608): B = 26616418561810 (mod 79164837199872), clock 43, endpoint 10550788040 + 31381059609 z. -/
def route117 : Chain :=
  ⟨⟨26616418561810, 79164837199872⟩, 43, [], 43⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26616418561810 79164837199872 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 2820689 (mod 8388608): B = 26619362963218 (mod 79164837199872), clock 43, endpoint 10551955205 + 31381059609 z. -/
def route118 : Chain :=
  ⟨⟨26619362963218, 79164837199872⟩, 43, [], 43⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26619362963218 79164837199872 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 2821223 (mod 8388608): B = 26624402419474 (mod 79164837199872), clock 43, endpoint 10553952854 + 31381059609 z. -/
def route119 : Chain :=
  ⟨⟨26624402419474, 79164837199872⟩, 43, [], 43⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26624402419474 79164837199872 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 2821310 (mod 8388608): B = 26625223454482 (mod 79164837199872), clock 43, endpoint 94988504810 + 282429536481 z. -/
def route120 : Chain :=
  ⟨⟨26625223454482, 79164837199872⟩, 43, [], 43⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26625223454482 79164837199872 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 2822075 (mod 8388608): B = 26632442900242 (mod 79164837199872), clock 43, endpoint 285042782999 + 847288609443 z. -/
def route121 : Chain :=
  ⟨⟨26632442900242, 79164837199872⟩, 43, [], 43⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26632442900242 79164837199872 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 2822120 (mod 8388608): B = 26632867573522 (mod 79164837199872), clock 43, endpoint 95015776070 + 282429536481 z. -/
def route122 : Chain :=
  ⟨⟨26632867573522, 79164837199872⟩, 43, [], 43⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26632867573522 79164837199872 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 2822360 (mod 8388608): B = 26635132497682 (mod 79164837199872), clock 43, endpoint 10558206272 + 31381059609 z. -/
def route123 : Chain :=
  ⟨⟨26635132497682, 79164837199872⟩, 43, [], 43⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26635132497682 79164837199872 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 2822875 (mod 8388608): B = 26639992647442 (mod 79164837199872), clock 43, endpoint 95041195580 + 282429536481 z. -/
def route124 : Chain :=
  ⟨⟨26639992647442, 79164837199872⟩, 43, [], 43⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26639992647442 79164837199872 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 2823019 (mod 8388608): B = 26641351601938 (mod 79164837199872), clock 43, endpoint 285138131411 + 847288609443 z. -/
def route125 : Chain :=
  ⟨⟨26641351601938, 79164837199872⟩, 43, [], 43⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26641351601938 79164837199872 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 2823060 (mod 8388608): B = 26641738526482 (mod 79164837199872), clock 43, endpoint 95047424201 + 282429536481 z. -/
def route126 : Chain :=
  ⟨⟨26641738526482, 79164837199872⟩, 43, [], 43⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26641738526482 79164837199872 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 2823232 (mod 8388608): B = 26643361722130 (mod 79164837199872), clock 43, endpoint 10561468349 + 31381059609 z. -/
def route127 : Chain :=
  ⟨⟨26643361722130, 79164837199872⟩, 43, [], 43⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26643361722130 79164837199872 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 2823401 (mod 8388608): B = 26644956606226 (mod 79164837199872), clock 43, endpoint 95058905069 + 282429536481 z. -/
def route128 : Chain :=
  ⟨⟨26644956606226, 79164837199872⟩, 43, [], 43⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26644956606226 79164837199872 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 2823408 (mod 8388608): B = 26645022666514 (mod 79164837199872), clock 43, endpoint 95059140743 + 282429536481 z. -/
def route129 : Chain :=
  ⟨⟨26645022666514, 79164837199872⟩, 43, [], 43⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26645022666514 79164837199872 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 2823433 (mod 8388608): B = 26645258596114 (mod 79164837199872), clock 43, endpoint 95059982450 + 282429536481 z. -/
def route130 : Chain :=
  ⟨⟨26645258596114, 79164837199872⟩, 43, [], 43⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26645258596114 79164837199872 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 2823659 (mod 8388608): B = 26647391399698 (mod 79164837199872), clock 43, endpoint 285202774406 + 847288609443 z. -/
def route131 : Chain :=
  ⟨⟨26647391399698, 79164837199872⟩, 43, [], 43⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26647391399698 79164837199872 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 2823715 (mod 8388608): B = 26647919882002 (mod 79164837199872), clock 43, endpoint 285208430663 + 847288609443 z. -/
def route132 : Chain :=
  ⟨⟨26647919882002, 79164837199872⟩, 43, [], 43⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26647919882002 79164837199872 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 2823920 (mod 8388608): B = 26649854504722 (mod 79164837199872), clock 43, endpoint 95076378875 + 282429536481 z. -/
def route133 : Chain :=
  ⟨⟨26649854504722, 79164837199872⟩, 43, [], 43⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26649854504722 79164837199872 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 2823936 (mod 8388608): B = 26650005499666 (mod 79164837199872), clock 43, endpoint 285230752697 + 847288609443 z. -/
def route134 : Chain :=
  ⟨⟨26650005499666, 79164837199872⟩, 43, [], 43⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26650005499666 79164837199872 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 2824394 (mod 8388608): B = 26654327729938 (mod 79164837199872), clock 43, endpoint 31697445872 + 94143178827 z. -/
def route135 : Chain :=
  ⟨⟨26654327729938, 79164837199872⟩, 43, [], 43⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26654327729938 79164837199872 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 2824999 (mod 8388608): B = 26660037226258 (mod 79164837199872), clock 43, endpoint 95112706889 + 282429536481 z. -/
def route136 : Chain :=
  ⟨⟨26660037226258, 79164837199872⟩, 43, [], 43⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26660037226258 79164837199872 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 2825081 (mod 8388608): B = 26660811075346 (mod 79164837199872), clock 43, endpoint 10568385299 + 31381059609 z. -/
def route137 : Chain :=
  ⟨⟨26660811075346, 79164837199872⟩, 43, [], 43⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26660811075346 79164837199872 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 2825591 (mod 8388608): B = 26665624039186 (mod 79164837199872), clock 43, endpoint 95132638478 + 282429536481 z. -/
def route138 : Chain :=
  ⟨⟨26665624039186, 79164837199872⟩, 43, [], 43⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26665624039186 79164837199872 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 2826087 (mod 8388608): B = 26670304882450 (mod 79164837199872), clock 43, endpoint 10572148658 + 31381059609 z. -/
def route139 : Chain :=
  ⟨⟨26670304882450, 79164837199872⟩, 43, [], 43⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26670304882450 79164837199872 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 2826496 (mod 8388608): B = 26674164690706 (mod 79164837199872), clock 43, endpoint 285489324659 + 847288609443 z. -/
def route140 : Chain :=
  ⟨⟨26674164690706, 79164837199872⟩, 43, [], 43⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26674164690706 79164837199872 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 2826750 (mod 8388608): B = 26676561735442 (mod 79164837199872), clock 43, endpoint 95171659949 + 282429536481 z. -/
def route141 : Chain :=
  ⟨⟨26676561735442, 79164837199872⟩, 43, [], 43⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26676561735442 79164837199872 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 2826897 (mod 8388608): B = 26677949001490 (mod 79164837199872), clock 43, endpoint 31725536393 + 94143178827 z. -/
def route142 : Chain :=
  ⟨⟨26677949001490, 79164837199872⟩, 43, [], 43⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26677949001490 79164837199872 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 2827975 (mod 8388608): B = 26688122285842 (mod 79164837199872), clock 43, endpoint 285638710574 + 847288609443 z. -/
def route143 : Chain :=
  ⟨⟨26688122285842, 79164837199872⟩, 43, [], 43⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26688122285842 79164837199872 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 2828220 (mod 8388608): B = 26690434395922 (mod 79164837199872), clock 43, endpoint 31740384080 + 94143178827 z. -/
def route144 : Chain :=
  ⟨⟨26690434395922, 79164837199872⟩, 43, [], 43⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26690434395922 79164837199872 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 2828253 (mod 8388608): B = 26690745822994 (mod 79164837199872), clock 43, endpoint 285666789872 + 847288609443 z. -/
def route145 : Chain :=
  ⟨⟨26690745822994, 79164837199872⟩, 43, [], 43⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26690745822994 79164837199872 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 2828531 (mod 8388608): B = 26693369360146 (mod 79164837199872), clock 43, endpoint 285694869170 + 847288609443 z. -/
def route146 : Chain :=
  ⟨⟨26693369360146, 79164837199872⟩, 43, [], 43⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26693369360146 79164837199872 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 2828932 (mod 8388608): B = 26697153670930 (mod 79164837199872), clock 43, endpoint 95245124015 + 282429536481 z. -/
def route147 : Chain :=
  ⟨⟨26697153670930, 79164837199872⟩, 43, [], 43⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26697153670930 79164837199872 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 2829652 (mod 8388608): B = 26703948443410 (mod 79164837199872), clock 43, endpoint 285808095407 + 847288609443 z. -/
def route148 : Chain :=
  ⟨⟨26703948443410, 79164837199872⟩, 43, [], 43⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26703948443410 79164837199872 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 2830152 (mod 8388608): B = 26708667035410 (mod 79164837199872), clock 43, endpoint 95286199250 + 282429536481 z. -/
def route149 : Chain :=
  ⟨⟨26708667035410, 79164837199872⟩, 43, [], 43⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26708667035410 79164837199872 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 2830247 (mod 8388608): B = 26709563567890 (mod 79164837199872), clock 43, endpoint 31763132579 + 94143178827 z. -/
def route150 : Chain :=
  ⟨⟨26709563567890, 79164837199872⟩, 43, [], 43⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26709563567890 79164837199872 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 2830486 (mod 8388608): B = 26711819054866 (mod 79164837199872), clock 43, endpoint 31765814813 + 94143178827 z. -/
def route151 : Chain :=
  ⟨⟨26711819054866, 79164837199872⟩, 43, [], 43⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26711819054866 79164837199872 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 2830534 (mod 8388608): B = 26712272039698 (mod 79164837199872), clock 43, endpoint 95299060511 + 282429536481 z. -/
def route152 : Chain :=
  ⟨⟨26712272039698, 79164837199872⟩, 43, [], 43⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26712272039698 79164837199872 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 2830726 (mod 8388608): B = 26714083979026 (mod 79164837199872), clock 43, endpoint 31768508270 + 94143178827 z. -/
def route153 : Chain :=
  ⟨⟨26714083979026, 79164837199872⟩, 43, [], 43⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26714083979026 79164837199872 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 2831091 (mod 8388608): B = 26717528551186 (mod 79164837199872), clock 43, endpoint 95317813712 + 282429536481 z. -/
def route154 : Chain :=
  ⟨⟨26717528551186, 79164837199872⟩, 43, [], 43⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26717528551186 79164837199872 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 2831177 (mod 8388608): B = 26718340149010 (mod 79164837199872), clock 43, endpoint 285962127536 + 847288609443 z. -/
def route155 : Chain :=
  ⟨⟨26718340149010, 79164837199872⟩, 43, [], 43⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26718340149010 79164837199872 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 2831804 (mod 8388608): B = 26724257263378 (mod 79164837199872), clock 43, endpoint 286025457467 + 847288609443 z. -/
def route156 : Chain :=
  ⟨⟨26724257263378, 79164837199872⟩, 43, [], 43⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26724257263378 79164837199872 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 2831844 (mod 8388608): B = 26724634750738 (mod 79164837199872), clock 43, endpoint 95343165884 + 282429536481 z. -/
def route157 : Chain :=
  ⟨⟨26724634750738, 79164837199872⟩, 43, [], 43⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26724634750738 79164837199872 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 2832004 (mod 8388608): B = 26726144700178 (mod 79164837199872), clock 43, endpoint 286045658399 + 847288609443 z. -/
def route158 : Chain :=
  ⟨⟨26726144700178, 79164837199872⟩, 43, [], 43⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26726144700178 79164837199872 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 2832082 (mod 8388608): B = 26726880800530 (mod 79164837199872), clock 43, endpoint 286053536765 + 847288609443 z. -/
def route159 : Chain :=
  ⟨⟨26726880800530, 79164837199872⟩, 43, [], 43⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26726880800530 79164837199872 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 2832351 (mod 8388608): B = 26729419403026 (mod 79164837199872), clock 43, endpoint 10595581742 + 31381059609 z. -/
def route160 : Chain :=
  ⟨⟨26729419403026, 79164837199872⟩, 43, [], 43⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26729419403026 79164837199872 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 2832419 (mod 8388608): B = 26730061131538 (mod 79164837199872), clock 43, endpoint 286087575338 + 847288609443 z. -/
def route161 : Chain :=
  ⟨⟨26730061131538, 79164837199872⟩, 43, [], 43⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26730061131538 79164837199872 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 2832494 (mod 8388608): B = 26730768920338 (mod 79164837199872), clock 43, endpoint 95365050230 + 282429536481 z. -/
def route162 : Chain :=
  ⟨⟨26730768920338, 79164837199872⟩, 43, [], 43⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26730768920338 79164837199872 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 2832993 (mod 8388608): B = 26735478075154 (mod 79164837199872), clock 43, endpoint 95381850674 + 282429536481 z. -/
def route163 : Chain :=
  ⟨⟨26735478075154, 79164837199872⟩, 43, [], 43⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26735478075154 79164837199872 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 2833236 (mod 8388608): B = 26737771310866 (mod 79164837199872), clock 43, endpoint 858510288467 + 2541865828329 z. -/
def route164 : Chain :=
  ⟨⟨26737771310866, 79164837199872⟩, 43, [], 43⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26737771310866 79164837199872 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 2833399 (mod 8388608): B = 26739309571858 (mod 79164837199872), clock 43, endpoint 95395519973 + 282429536481 z. -/
def route165 : Chain :=
  ⟨⟨26739309571858, 79164837199872⟩, 43, [], 43⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26739309571858 79164837199872 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 2833524 (mod 8388608): B = 26740489219858 (mod 79164837199872), clock 43, endpoint 286199185502 + 847288609443 z. -/
def route166 : Chain :=
  ⟨⟨26740489219858, 79164837199872⟩, 43, [], 43⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26740489219858 79164837199872 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 2833683 (mod 8388608): B = 26741989732114 (mod 79164837199872), clock 43, endpoint 286215245246 + 847288609443 z. -/
def route167 : Chain :=
  ⟨⟨26741989732114, 79164837199872⟩, 43, [], 43⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26741989732114 79164837199872 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 2833840 (mod 8388608): B = 26743471370002 (mod 79164837199872), clock 43, endpoint 95410367660 + 282429536481 z. -/
def route168 : Chain :=
  ⟨⟨26743471370002, 79164837199872⟩, 43, [], 43⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26743471370002 79164837199872 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 2834228 (mod 8388608): B = 26747132997394 (mod 79164837199872), clock 43, endpoint 286270292792 + 847288609443 z. -/
def route169 : Chain :=
  ⟨⟨26747132997394, 79164837199872⟩, 43, [], 43⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26747132997394 79164837199872 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 2834467 (mod 8388608): B = 26749388484370 (mod 79164837199872), clock 43, endpoint 95431477637 + 282429536481 z. -/
def route170 : Chain :=
  ⟨⟨26749388484370, 79164837199872⟩, 43, [], 43⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26749388484370 79164837199872 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 2834754 (mod 8388608): B = 26752096956178 (mod 79164837199872), clock 43, endpoint 10604571158 + 31381059609 z. -/
def route171 : Chain :=
  ⟨⟨26752096956178, 79164837199872⟩, 43, [], 43⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26752096956178 79164837199872 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 2834858 (mod 8388608): B = 26753078423314 (mod 79164837199872), clock 43, endpoint 3534986738 + 10460353203 z. -/
def route172 : Chain :=
  ⟨⟨26753078423314, 79164837199872⟩, 43, [], 43⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26753078423314 79164837199872 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 2834907 (mod 8388608): B = 26753540845330 (mod 79164837199872), clock 43, endpoint 31815430553 + 94143178827 z. -/
def route173 : Chain :=
  ⟨⟨26753540845330, 79164837199872⟩, 43, [], 43⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26753540845330 79164837199872 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 2835357 (mod 8388608): B = 26757787578130 (mod 79164837199872), clock 43, endpoint 31820480786 + 94143178827 z. -/
def route174 : Chain :=
  ⟨⟨26757787578130, 79164837199872⟩, 43, [], 43⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26757787578130 79164837199872 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 2835693 (mod 8388608): B = 26760958471954 (mod 79164837199872), clock 43, endpoint 10608083876 + 31381059609 z. -/
def route175 : Chain :=
  ⟨⟨26760958471954, 79164837199872⟩, 43, [], 43⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26760958471954 79164837199872 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 2835809 (mod 8388608): B = 26762053185298 (mod 79164837199872), clock 43, endpoint 31825553465 + 94143178827 z. -/
def route176 : Chain :=
  ⟨⟨26762053185298, 79164837199872⟩, 43, [], 43⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26762053185298 79164837199872 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 2836456 (mod 8388608): B = 26768159043346 (mod 79164837199872), clock 43, endpoint 286495331204 + 847288609443 z. -/
def route177 : Chain :=
  ⟨⟨26768159043346, 79164837199872⟩, 43, [], 43⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26768159043346 79164837199872 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 2836578 (mod 8388608): B = 26769310379794 (mod 79164837199872), clock 43, endpoint 31834183754 + 94143178827 z. -/
def route178 : Chain :=
  ⟨⟨26769310379794, 79164837199872⟩, 43, [], 43⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26769310379794 79164837199872 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 2836750 (mod 8388608): B = 26770933575442 (mod 79164837199872), clock 43, endpoint 31836114065 + 94143178827 z. -/
def route179 : Chain :=
  ⟨⟨26770933575442, 79164837199872⟩, 43, [], 43⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26770933575442 79164837199872 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 2836760 (mod 8388608): B = 26771027947282 (mod 79164837199872), clock 43, endpoint 31836226292 + 94143178827 z. -/
def route180 : Chain :=
  ⟨⟨26771027947282, 79164837199872⟩, 43, [], 43⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26771027947282 79164837199872 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 2836765 (mod 8388608): B = 26771075133202 (mod 79164837199872), clock 43, endpoint 95508847217 + 282429536481 z. -/
def route181 : Chain :=
  ⟨⟨26771075133202, 79164837199872⟩, 43, [], 43⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26771075133202 79164837199872 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 2836990 (mod 8388608): B = 26773198499602 (mod 79164837199872), clock 43, endpoint 286549267700 + 847288609443 z. -/
def route182 : Chain :=
  ⟨⟨26773198499602, 79164837199872⟩, 43, [], 43⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26773198499602 79164837199872 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 2837078 (mod 8388608): B = 26774028971794 (mod 79164837199872), clock 43, endpoint 95519385371 + 282429536481 z. -/
def route183 : Chain :=
  ⟨⟨26774028971794, 79164837199872⟩, 43, [], 43⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26774028971794 79164837199872 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 2837272 (mod 8388608): B = 26775859785490 (mod 79164837199872), clock 43, endpoint 31841972336 + 94143178827 z. -/
def route184 : Chain :=
  ⟨⟨26775859785490, 79164837199872⟩, 43, [], 43⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26775859785490 79164837199872 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 2837659 (mod 8388608): B = 26779511975698 (mod 79164837199872), clock 43, endpoint 286616839826 + 847288609443 z. -/
def route185 : Chain :=
  ⟨⟨26779511975698, 79164837199872⟩, 43, [], 43⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26779511975698 79164837199872 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 2838033 (mod 8388608): B = 26783041482514 (mod 79164837199872), clock 43, endpoint 95551538525 + 282429536481 z. -/
def route186 : Chain :=
  ⟨⟨26783041482514, 79164837199872⟩, 43, [], 43⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26783041482514 79164837199872 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 2838271 (mod 8388608): B = 26785287532306 (mod 79164837199872), clock 43, endpoint 10617727952 + 31381059609 z. -/
def route187 : Chain :=
  ⟨⟨26785287532306, 79164837199872⟩, 43, [], 43⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26785287532306 79164837199872 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 2838331 (mod 8388608): B = 26785853763346 (mod 79164837199872), clock 43, endpoint 95561571656 + 282429536481 z. -/
def route188 : Chain :=
  ⟨⟨26785853763346, 79164837199872⟩, 43, [], 43⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26785853763346 79164837199872 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 2838863 (mod 8388608): B = 26790874345234 (mod 79164837199872), clock 43, endpoint 10619942573 + 31381059609 z. -/
def route189 : Chain :=
  ⟨⟨26790874345234, 79164837199872⟩, 43, [], 43⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26790874345234 79164837199872 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 2838888 (mod 8388608): B = 26791110274834 (mod 79164837199872), clock 43, endpoint 95580324857 + 282429536481 z. -/
def route190 : Chain :=
  ⟨⟨26791110274834, 79164837199872⟩, 43, [], 43⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26791110274834 79164837199872 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 2839099 (mod 8388608): B = 26793101520658 (mod 79164837199872), clock 43, endpoint 95587428854 + 282429536481 z. -/
def route191 : Chain :=
  ⟨⟨26793101520658, 79164837199872⟩, 43, [], 43⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26793101520658 79164837199872 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 2839108 (mod 8388608): B = 26793186455314 (mod 79164837199872), clock 43, endpoint 95587731866 + 282429536481 z. -/
def route192 : Chain :=
  ⟨⟨26793186455314, 79164837199872⟩, 43, [], 43⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26793186455314 79164837199872 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 2839245 (mod 8388608): B = 26794479349522 (mod 79164837199872), clock 43, endpoint 10621371602 + 31381059609 z. -/
def route193 : Chain :=
  ⟨⟨26794479349522, 79164837199872⟩, 43, [], 43⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26794479349522 79164837199872 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 2839325 (mod 8388608): B = 26795234324242 (mod 79164837199872), clock 43, endpoint 31865012624 + 94143178827 z. -/
def route194 : Chain :=
  ⟨⟨26795234324242, 79164837199872⟩, 43, [], 43⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26795234324242 79164837199872 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 2839369 (mod 8388608): B = 26795649560338 (mod 79164837199872), clock 43, endpoint 286789557818 + 847288609443 z. -/
def route195 : Chain :=
  ⟨⟨26795649560338, 79164837199872⟩, 43, [], 43⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26795649560338 79164837199872 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 2839376 (mod 8388608): B = 26795715620626 (mod 79164837199872), clock 43, endpoint 95596754951 + 282429536481 z. -/
def route196 : Chain :=
  ⟨⟨26795715620626, 79164837199872⟩, 43, [], 43⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26795715620626 79164837199872 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 2839634 (mod 8388608): B = 26798150414098 (mod 79164837199872), clock 43, endpoint 95605441352 + 282429536481 z. -/
def route197 : Chain :=
  ⟨⟨26798150414098, 79164837199872⟩, 43, [], 43⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26798150414098 79164837199872 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 2839812 (mod 8388608): B = 26799830232850 (mod 79164837199872), clock 43, endpoint 31870478099 + 94143178827 z. -/
def route198 : Chain :=
  ⟨⟨26799830232850, 79164837199872⟩, 43, [], 43⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26799830232850 79164837199872 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 2840334 (mod 8388608): B = 26804756442898 (mod 79164837199872), clock 43, endpoint 31876336370 + 94143178827 z. -/
def route199 : Chain :=
  ⟨⟨26804756442898, 79164837199872⟩, 43, [], 43⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26804756442898 79164837199872 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 2841311 (mod 8388608): B = 26813976571666 (mod 79164837199872), clock 43, endpoint 31887300989 + 94143178827 z. -/
def route200 : Chain :=
  ⟨⟨26813976571666, 79164837199872⟩, 43, [], 43⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26813976571666 79164837199872 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 2841778 (mod 8388608): B = 26818383736594 (mod 79164837199872), clock 43, endpoint 95677626026 + 282429536481 z. -/
def route201 : Chain :=
  ⟨⟨26818383736594, 79164837199872⟩, 43, [], 43⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26818383736594 79164837199872 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 2841835 (mod 8388608): B = 26818921656082 (mod 79164837199872), clock 43, endpoint 95679545114 + 282429536481 z. -/
def route202 : Chain :=
  ⟨⟨26818921656082, 79164837199872⟩, 43, [], 43⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26818921656082 79164837199872 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 2841890 (mod 8388608): B = 26819440701202 (mod 79164837199872), clock 43, endpoint 10631266319 + 31381059609 z. -/
def route203 : Chain :=
  ⟨⟨26819440701202, 79164837199872⟩, 43, [], 43⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26819440701202 79164837199872 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 2842438 (mod 8388608): B = 26824612278034 (mod 79164837199872), clock 43, endpoint 861298623479 + 2541865828329 z. -/
def route204 : Chain :=
  ⟨⟨26824612278034, 79164837199872⟩, 43, [], 43⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26824612278034 79164837199872 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 2842822 (mod 8388608): B = 26828236156690 (mod 79164837199872), clock 43, endpoint 95712775652 + 282429536481 z. -/
def route205 : Chain :=
  ⟨⟨26828236156690, 79164837199872⟩, 43, [], 43⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26828236156690 79164837199872 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 2842975 (mod 8388608): B = 26829680045842 (mod 79164837199872), clock 43, endpoint 10635325211 + 31381059609 z. -/
def route206 : Chain :=
  ⟨⟨26829680045842, 79164837199872⟩, 43, [], 43⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26829680045842 79164837199872 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 2843364 (mod 8388608): B = 26833351110418 (mod 79164837199872), clock 43, endpoint 31910341277 + 94143178827 z. -/
def route207 : Chain :=
  ⟨⟨26833351110418, 79164837199872⟩, 43, [], 43⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26833351110418 79164837199872 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 2843887 (mod 8388608): B = 26838286757650 (mod 79164837199872), clock 43, endpoint 31916210771 + 94143178827 z. -/
def route208 : Chain :=
  ⟨⟨26838286757650, 79164837199872⟩, 43, [], 43⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26838286757650 79164837199872 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 2843978 (mod 8388608): B = 26839145541394 (mod 79164837199872), clock 43, endpoint 10639077347 + 31381059609 z. -/
def route209 : Chain :=
  ⟨⟨26839145541394, 79164837199872⟩, 43, [], 43⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26839145541394 79164837199872 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 2844055 (mod 8388608): B = 26839872204562 (mod 79164837199872), clock 43, endpoint 95754288572 + 282429536481 z. -/
def route210 : Chain :=
  ⟨⟨26839872204562, 79164837199872⟩, 43, [], 43⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26839872204562 79164837199872 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 2844861 (mod 8388608): B = 26847478574866 (mod 79164837199872), clock 43, endpoint 31927141721 + 94143178827 z. -/
def route211 : Chain :=
  ⟨⟨26847478574866, 79164837199872⟩, 43, [], 43⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26847478574866 79164837199872 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 2845162 (mod 8388608): B = 26850319167250 (mod 79164837199872), clock 43, endpoint 10643506589 + 31381059609 z. -/
def route212 : Chain :=
  ⟨⟨26850319167250, 79164837199872⟩, 43, [], 43⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26850319167250 79164837199872 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 2845328 (mod 8388608): B = 26851885739794 (mod 79164837199872), clock 43, endpoint 95797148222 + 282429536481 z. -/
def route213 : Chain :=
  ⟨⟨26851885739794, 79164837199872⟩, 43, [], 43⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26851885739794 79164837199872 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 2845780 (mod 8388608): B = 26856151346962 (mod 79164837199872), clock 43, endpoint 95812366259 + 282429536481 z. -/
def route214 : Chain :=
  ⟨⟨26856151346962, 79164837199872⟩, 43, [], 43⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26856151346962 79164837199872 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 2846219 (mod 8388608): B = 26860294270738 (mod 79164837199872), clock 43, endpoint 31942382204 + 94143178827 z. -/
def route215 : Chain :=
  ⟨⟨26860294270738, 79164837199872⟩, 43, [], 43⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26860294270738 79164837199872 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 2846256 (mod 8388608): B = 26860643446546 (mod 79164837199872), clock 43, endpoint 95828392334 + 282429536481 z. -/
def route216 : Chain :=
  ⟨⟨26860643446546, 79164837199872⟩, 43, [], 43⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26860643446546 79164837199872 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 2846345 (mod 8388608): B = 26861483355922 (mod 79164837199872), clock 43, endpoint 3549310697 + 10460353203 z. -/
def route217 : Chain :=
  ⟨⟨26861483355922, 79164837199872⟩, 43, [], 43⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26861483355922 79164837199872 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 2846429 (mod 8388608): B = 26862276079378 (mod 79164837199872), clock 43, endpoint 31944738980 + 94143178827 z. -/
def route218 : Chain :=
  ⟨⟨26862276079378, 79164837199872⟩, 43, [], 43⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26862276079378 79164837199872 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 2846836 (mod 8388608): B = 26866117013266 (mod 79164837199872), clock 43, endpoint 95847919904 + 282429536481 z. -/
def route219 : Chain :=
  ⟨⟨26866117013266, 79164837199872⟩, 43, [], 43⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26866117013266 79164837199872 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 2847081 (mod 8388608): B = 26868429123346 (mod 79164837199872), clock 43, endpoint 10650685403 + 31381059609 z. -/
def route220 : Chain :=
  ⟨⟨26868429123346, 79164837199872⟩, 43, [], 43⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26868429123346 79164837199872 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 2847495 (mod 8388608): B = 26872336117522 (mod 79164837199872), clock 43, endpoint 10652234141 + 31381059609 z. -/
def route221 : Chain :=
  ⟨⟨26872336117522, 79164837199872⟩, 43, [], 43⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26872336117522 79164837199872 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 2848121 (mod 8388608): B = 26878243794706 (mod 79164837199872), clock 43, endpoint 3551525318 + 10460353203 z. -/
def route222 : Chain :=
  ⟨⟨26878243794706, 79164837199872⟩, 43, [], 43⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26878243794706 79164837199872 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 2848124 (mod 8388608): B = 26878272106258 (mod 79164837199872), clock 43, endpoint 95891284577 + 282429536481 z. -/
def route223 : Chain :=
  ⟨⟨26878272106258, 79164837199872⟩, 43, [], 43⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26878272106258 79164837199872 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 2848482 (mod 8388608): B = 26881650618130 (mod 79164837199872), clock 43, endpoint 31967779268 + 94143178827 z. -/
def route224 : Chain :=
  ⟨⟨26881650618130, 79164837199872⟩, 43, [], 43⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26881650618130 79164837199872 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 2849373 (mod 8388608): B = 26890059149074 (mod 79164837199872), clock 43, endpoint 95933336195 + 282429536481 z. -/
def route225 : Chain :=
  ⟨⟨26890059149074, 79164837199872⟩, 43, [], 43⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26890059149074 79164837199872 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 2849795 (mod 8388608): B = 26894041640722 (mod 79164837199872), clock 43, endpoint 95947544180 + 282429536481 z. -/
def route226 : Chain :=
  ⟨⟨26894041640722, 79164837199872⟩, 43, [], 43⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26894041640722 79164837199872 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 2849838 (mod 8388608): B = 26894447439634 (mod 79164837199872), clock 43, endpoint 31982997305 + 94143178827 z. -/
def route227 : Chain :=
  ⟨⟨26894447439634, 79164837199872⟩, 43, [], 43⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26894447439634 79164837199872 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 2850288 (mod 8388608): B = 26898694172434 (mod 79164837199872), clock 43, endpoint 287892427844 + 847288609443 z. -/
def route228 : Chain :=
  ⟨⟨26898694172434, 79164837199872⟩, 43, [], 43⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26898694172434 79164837199872 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 2850766 (mod 8388608): B = 26903205146386 (mod 79164837199872), clock 43, endpoint 3554823557 + 10460353203 z. -/
def route229 : Chain :=
  ⟨⟨26903205146386, 79164837199872⟩, 43, [], 43⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26903205146386 79164837199872 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 2851014 (mod 8388608): B = 26905545568018 (mod 79164837199872), clock 43, endpoint 95988585746 + 282429536481 z. -/
def route230 : Chain :=
  ⟨⟨26905545568018, 79164837199872⟩, 43, [], 43⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26905545568018 79164837199872 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 2851219 (mod 8388608): B = 26907480190738 (mod 79164837199872), clock 43, endpoint 10666165304 + 31381059609 z. -/
def route231 : Chain :=
  ⟨⟨26907480190738, 79164837199872⟩, 43, [], 43⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26907480190738 79164837199872 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 2851296 (mod 8388608): B = 26908206853906 (mod 79164837199872), clock 43, endpoint 95998080185 + 282429536481 z. -/
def route232 : Chain :=
  ⟨⟨26908206853906, 79164837199872⟩, 43, [], 43⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26908206853906 79164837199872 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 2851369 (mod 8388608): B = 26908895768338 (mod 79164837199872), clock 43, endpoint 288001613900 + 847288609443 z. -/
def route233 : Chain :=
  ⟨⟨26908895768338, 79164837199872⟩, 43, [], 43⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26908895768338 79164837199872 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 2851386 (mod 8388608): B = 26909056200466 (mod 79164837199872), clock 43, endpoint 96001110326 + 282429536481 z. -/
def route234 : Chain :=
  ⟨⟨26909056200466, 79164837199872⟩, 43, [], 43⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26909056200466 79164837199872 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 2851664 (mod 8388608): B = 26911679737618 (mod 79164837199872), clock 43, endpoint 96010470092 + 282429536481 z. -/
def route235 : Chain :=
  ⟨⟨26911679737618, 79164837199872⟩, 43, [], 43⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26911679737618 79164837199872 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 2851681 (mod 8388608): B = 26911840169746 (mod 79164837199872), clock 43, endpoint 288033127355 + 847288609443 z. -/
def route236 : Chain :=
  ⟨⟨26911840169746, 79164837199872⟩, 43, [], 43⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26911840169746 79164837199872 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 2851972 (mod 8388608): B = 26914586390290 (mod 79164837199872), clock 43, endpoint 864187559138 + 2541865828329 z. -/
def route237 : Chain :=
  ⟨⟨26914586390290, 79164837199872⟩, 43, [], 43⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26914586390290 79164837199872 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 2852366 (mod 8388608): B = 26918304640786 (mod 79164837199872), clock 43, endpoint 288102315554 + 847288609443 z. -/
def route238 : Chain :=
  ⟨⟨26918304640786, 79164837199872⟩, 43, [], 43⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26918304640786 79164837199872 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 2853265 (mod 8388608): B = 26926788669202 (mod 79164837199872), clock 43, endpoint 96064372919 + 282429536481 z. -/
def route239 : Chain :=
  ⟨⟨26926788669202, 79164837199872⟩, 43, [], 43⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26926788669202 79164837199872 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 2853441 (mod 8388608): B = 26928449613586 (mod 79164837199872), clock 43, endpoint 96070298528 + 282429536481 z. -/
def route240 : Chain :=
  ⟨⟨26928449613586, 79164837199872⟩, 43, [], 43⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26928449613586 79164837199872 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 2853520 (mod 8388608): B = 26929195151122 (mod 79164837199872), clock 43, endpoint 96072958316 + 282429536481 z. -/
def route241 : Chain :=
  ⟨⟨26929195151122, 79164837199872⟩, 43, [], 43⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26929195151122 79164837199872 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 2853546 (mod 8388608): B = 26929440517906 (mod 79164837199872), clock 43, endpoint 96073833692 + 282429536481 z. -/
def route242 : Chain :=
  ⟨⟨26929440517906, 79164837199872⟩, 43, [], 43⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26929440517906 79164837199872 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 2853563 (mod 8388608): B = 26929600950034 (mod 79164837199872), clock 43, endpoint 32024802017 + 94143178827 z. -/
def route243 : Chain :=
  ⟨⟨26929600950034, 79164837199872⟩, 43, [], 43⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26929600950034 79164837199872 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 2853682 (mod 8388608): B = 26930723974930 (mod 79164837199872), clock 43, endpoint 864705713114 + 2541865828329 z. -/
def route244 : Chain :=
  ⟨⟨26930723974930, 79164837199872⟩, 43, [], 43⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26930723974930 79164837199872 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 2854196 (mod 8388608): B = 26935574687506 (mod 79164837199872), clock 43, endpoint 864861462317 + 2541865828329 z. -/
def route245 : Chain :=
  ⟨⟨26935574687506, 79164837199872⟩, 43, [], 43⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26935574687506 79164837199872 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 2854367 (mod 8388608): B = 26937188445970 (mod 79164837199872), clock 43, endpoint 32033825102 + 94143178827 z. -/
def route246 : Chain :=
  ⟨⟨26937188445970, 79164837199872⟩, 43, [], 43⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26937188445970 79164837199872 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 2854414 (mod 8388608): B = 26937631993618 (mod 79164837199872), clock 43, endpoint 96103057709 + 282429536481 z. -/
def route247 : Chain :=
  ⟨⟨26937631993618, 79164837199872⟩, 43, [], 43⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26937631993618 79164837199872 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 2854587 (mod 8388608): B = 26939264626450 (mod 79164837199872), clock 43, endpoint 7784819467211 + 22876792454961 z. -/
def route248 : Chain :=
  ⟨⟨26939264626450, 79164837199872⟩, 43, [], 43⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26939264626450 79164837199872 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 2854589 (mod 8388608): B = 26939283500818 (mod 79164837199872), clock 43, endpoint 96108949649 + 282429536481 z. -/
def route249 : Chain :=
  ⟨⟨26939283500818, 79164837199872⟩, 43, [], 43⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26939283500818 79164837199872 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 2855083 (mod 8388608): B = 26943945469714 (mod 79164837199872), clock 43, endpoint 10680620195 + 31381059609 z. -/
def route250 : Chain :=
  ⟨⟨26943945469714, 79164837199872⟩, 43, [], 43⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26943945469714 79164837199872 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 2855150 (mod 8388608): B = 26944577761042 (mod 79164837199872), clock 43, endpoint 288383512565 + 847288609443 z. -/
def route251 : Chain :=
  ⟨⟨26944577761042, 79164837199872⟩, 43, [], 43⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26944577761042 79164837199872 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 2855153 (mod 8388608): B = 26944606072594 (mod 79164837199872), clock 43, endpoint 10680882059 + 31381059609 z. -/
def route252 : Chain :=
  ⟨⟨26944606072594, 79164837199872⟩, 43, [], 43⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26944606072594 79164837199872 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 2855303 (mod 8388608): B = 26946021650194 (mod 79164837199872), clock 43, endpoint 32044329587 + 94143178827 z. -/
def route253 : Chain :=
  ⟨⟨26946021650194, 79164837199872⟩, 43, [], 43⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26946021650194 79164837199872 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 2855686 (mod 8388608): B = 26949636091666 (mod 79164837199872), clock 43, endpoint 32048627897 + 94143178827 z. -/
def route254 : Chain :=
  ⟨⟨26949636091666, 79164837199872⟩, 43, [], 43⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26949636091666 79164837199872 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 2856096 (mod 8388608): B = 26953505337106 (mod 79164837199872), clock 43, endpoint 96159687662 + 282429536481 z. -/
def route255 : Chain :=
  ⟨⟨26953505337106, 79164837199872⟩, 43, [], 43⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26953505337106 79164837199872 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 2856403 (mod 8388608): B = 26956402552594 (mod 79164837199872), clock 43, endpoint 288510071420 + 847288609443 z. -/
def route256 : Chain :=
  ⟨⟨26956402552594, 79164837199872⟩, 43, [], 43⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26956402552594 79164837199872 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 2856783 (mod 8388608): B = 26959988682514 (mod 79164837199872), clock 43, endpoint 96182817734 + 282429536481 z. -/
def route257 : Chain :=
  ⟨⟨26959988682514, 79164837199872⟩, 43, [], 43⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26959988682514 79164837199872 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 2857130 (mod 8388608): B = 26963263385362 (mod 79164837199872), clock 43, endpoint 96194500607 + 282429536481 z. -/
def route258 : Chain :=
  ⟨⟨26963263385362, 79164837199872⟩, 43, [], 43⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26963263385362 79164837199872 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 2857192 (mod 8388608): B = 26963848490770 (mod 79164837199872), clock 43, endpoint 288589764107 + 847288609443 z. -/
def route259 : Chain :=
  ⟨⟨26963848490770, 79164837199872⟩, 43, [], 43⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26963848490770 79164837199872 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 2857494 (mod 8388608): B = 26966698520338 (mod 79164837199872), clock 43, endpoint 288620267519 + 847288609443 z. -/
def route260 : Chain :=
  ⟨⟨26966698520338, 79164837199872⟩, 43, [], 43⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26966698520338 79164837199872 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 2857633 (mod 8388608): B = 26968010288914 (mod 79164837199872), clock 43, endpoint 2597708764514 + 7625597484987 z. -/
def route261 : Chain :=
  ⟨⟨26968010288914, 79164837199872⟩, 43, [], 43⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26968010288914 79164837199872 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 2857914 (mod 8388608): B = 26970662137618 (mod 79164837199872), clock 43, endpoint 32073632165 + 94143178827 z. -/
def route262 : Chain :=
  ⟨⟨26970662137618, 79164837199872⟩, 43, [], 43⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26970662137618 79164837199872 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 2858234 (mod 8388608): B = 26973682036498 (mod 79164837199872), clock 43, endpoint 32077223444 + 94143178827 z. -/
def route263 : Chain :=
  ⟨⟨26973682036498, 79164837199872⟩, 43, [], 43⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26973682036498 79164837199872 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 2858244 (mod 8388608): B = 26973776408338 (mod 79164837199872), clock 43, endpoint 96232007009 + 282429536481 z. -/
def route264 : Chain :=
  ⟨⟨26973776408338, 79164837199872⟩, 43, [], 43⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26973776408338 79164837199872 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 2858368 (mod 8388608): B = 26974946619154 (mod 79164837199872), clock 43, endpoint 32078727290 + 94143178827 z. -/
def route265 : Chain :=
  ⟨⟨26974946619154, 79164837199872⟩, 43, [], 43⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26974946619154 79164837199872 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 2858541 (mod 8388608): B = 26976579251986 (mod 79164837199872), clock 43, endpoint 32080668824 + 94143178827 z. -/
def route266 : Chain :=
  ⟨⟨26976579251986, 79164837199872⟩, 43, [], 43⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26976579251986 79164837199872 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 2858654 (mod 8388608): B = 26977645653778 (mod 79164837199872), clock 43, endpoint 288737432939 + 847288609443 z. -/
def route267 : Chain :=
  ⟨⟨26977645653778, 79164837199872⟩, 43, [], 43⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26977645653778 79164837199872 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 2859090 (mod 8388608): B = 26981760266002 (mod 79164837199872), clock 43, endpoint 96260490326 + 282429536481 z. -/
def route268 : Chain :=
  ⟨⟨26981760266002, 79164837199872⟩, 43, [], 43⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26981760266002 79164837199872 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 2859314 (mod 8388608): B = 26983874195218 (mod 79164837199872), clock 43, endpoint 2599236864209 + 7625597484987 z. -/
def route269 : Chain :=
  ⟨⟨26983874195218, 79164837199872⟩, 43, [], 43⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26983874195218 79164837199872 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 2859393 (mod 8388608): B = 26984619732754 (mod 79164837199872), clock 43, endpoint 96270691799 + 282429536481 z. -/
def route270 : Chain :=
  ⟨⟨26984619732754, 79164837199872⟩, 43, [], 43⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26984619732754 79164837199872 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 2859818 (mod 8388608): B = 26988630535954 (mod 79164837199872), clock 43, endpoint 3566111141 + 10460353203 z. -/
def route271 : Chain :=
  ⟨⟨26988630535954, 79164837199872⟩, 43, [], 43⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26988630535954 79164837199872 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 2859984 (mod 8388608): B = 26990197108498 (mod 79164837199872), clock 43, endpoint 96290589719 + 282429536481 z. -/
def route272 : Chain :=
  ⟨⟨26990197108498, 79164837199872⟩, 43, [], 43⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26990197108498 79164837199872 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 2860039 (mod 8388608): B = 26990716153618 (mod 79164837199872), clock 43, endpoint 32097480491 + 94143178827 z. -/
def route273 : Chain :=
  ⟨⟨26990716153618, 79164837199872⟩, 43, [], 43⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26990716153618 79164837199872 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 2860561 (mod 8388608): B = 26995642363666 (mod 79164837199872), clock 43, endpoint 32103338762 + 94143178827 z. -/
def route274 : Chain :=
  ⟨⟨26995642363666, 79164837199872⟩, 43, [], 43⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26995642363666 79164837199872 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 2860734 (mod 8388608): B = 26997274996498 (mod 79164837199872), clock 43, endpoint 32105280296 + 94143178827 z. -/
def route275 : Chain :=
  ⟨⟨26997274996498, 79164837199872⟩, 43, [], 43⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26997274996498 79164837199872 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 2860784 (mod 8388608): B = 26997746855698 (mod 79164837199872), clock 43, endpoint 866857718684 + 2541865828329 z. -/
def route276 : Chain :=
  ⟨⟨26997746855698, 79164837199872⟩, 43, [], 43⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26997746855698 79164837199872 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 2861256 (mod 8388608): B = 27002201206546 (mod 79164837199872), clock 43, endpoint 32111138567 + 94143178827 z. -/
def route277 : Chain :=
  ⟨⟨27002201206546, 79164837199872⟩, 43, [], 43⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27002201206546 79164837199872 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 2862472 (mod 8388608): B = 27013676822290 (mod 79164837199872), clock 43, endpoint 289123068782 + 847288609443 z. -/
def route278 : Chain :=
  ⟨⟨27013676822290, 79164837199872⟩, 43, [], 43⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27013676822290 79164837199872 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 2862558 (mod 8388608): B = 27014488420114 (mod 79164837199872), clock 43, endpoint 289131755183 + 847288609443 z. -/
def route279 : Chain :=
  ⟨⟨27014488420114, 79164837199872⟩, 43, [], 43⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27014488420114 79164837199872 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 2862639 (mod 8388608): B = 27015252832018 (mod 79164837199872), clock 43, endpoint 10708886540 + 31381059609 z. -/
def route280 : Chain :=
  ⟨⟨27015252832018, 79164837199872⟩, 43, [], 43⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27015252832018 79164837199872 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 2862927 (mod 8388608): B = 27017970741010 (mod 79164837199872), clock 43, endpoint 32129891768 + 94143178827 z. -/
def route281 : Chain :=
  ⟨⟨27017970741010, 79164837199872⟩, 43, [], 43⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27017970741010 79164837199872 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 2863222 (mod 8388608): B = 27020754710290 (mod 79164837199872), clock 43, endpoint 96399607430 + 282429536481 z. -/
def route282 : Chain :=
  ⟨⟨27020754710290, 79164837199872⟩, 43, [], 43⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27020754710290 79164837199872 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 2863267 (mod 8388608): B = 27021179383570 (mod 79164837199872), clock 43, endpoint 96401122499 + 282429536481 z. -/
def route283 : Chain :=
  ⟨⟨27021179383570, 79164837199872⟩, 43, [], 43⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27021179383570 79164837199872 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 2863310 (mod 8388608): B = 27021585182482 (mod 79164837199872), clock 43, endpoint 32134190078 + 94143178827 z. -/
def route284 : Chain :=
  ⟨⟨27021585182482, 79164837199872⟩, 43, [], 43⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27021585182482 79164837199872 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 2863511 (mod 8388608): B = 27023482056466 (mod 79164837199872), clock 43, endpoint 96409337546 + 282429536481 z. -/
def route285 : Chain :=
  ⟨⟨27023482056466, 79164837199872⟩, 43, [], 43⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27023482056466 79164837199872 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 2863984 (mod 8388608): B = 27027945844498 (mod 79164837199872), clock 43, endpoint 289275787847 + 847288609443 z. -/
def route286 : Chain :=
  ⟨⟨27027945844498, 79164837199872⟩, 43, [], 43⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27027945844498 79164837199872 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 2864598 (mod 8388608): B = 27033740275474 (mod 79164837199872), clock 43, endpoint 32148644969 + 94143178827 z. -/
def route287 : Chain :=
  ⟨⟨27033740275474, 79164837199872⟩, 43, [], 43⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27033740275474 79164837199872 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 2864797 (mod 8388608): B = 27035618275090 (mod 79164837199872), clock 43, endpoint 10716959432 + 31381059609 z. -/
def route288 : Chain :=
  ⟨⟨27035618275090, 79164837199872⟩, 43, [], 43⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27035618275090 79164837199872 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 2865281 (mod 8388608): B = 27040185872146 (mod 79164837199872), clock 43, endpoint 96468930308 + 282429536481 z. -/
def route289 : Chain :=
  ⟨⟨27040185872146, 79164837199872⟩, 43, [], 43⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27040185872146 79164837199872 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 2865988 (mod 8388608): B = 27046857961234 (mod 79164837199872), clock 43, endpoint 289478201213 + 847288609443 z. -/
def route290 : Chain :=
  ⟨⟨27046857961234, 79164837199872⟩, 43, [], 43⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27046857961234 79164837199872 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 2866201 (mod 8388608): B = 27048868081426 (mod 79164837199872), clock 43, endpoint 32166635024 + 94143178827 z. -/
def route291 : Chain :=
  ⟨⟨27048868081426, 79164837199872⟩, 43, [], 43⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27048868081426 79164837199872 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 2866258 (mod 8388608): B = 27049406000914 (mod 79164837199872), clock 43, endpoint 10722424907 + 31381059609 z. -/
def route292 : Chain :=
  ⟨⟨27049406000914, 79164837199872⟩, 43, [], 43⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27049406000914 79164837199872 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 2866684 (mod 8388608): B = 27053426241298 (mod 79164837199872), clock 43, endpoint 289548500465 + 847288609443 z. -/
def route293 : Chain :=
  ⟨⟨27053426241298, 79164837199872⟩, 43, [], 43⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27053426241298 79164837199872 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 2867245 (mod 8388608): B = 27058720501522 (mod 79164837199872), clock 43, endpoint 32178351566 + 94143178827 z. -/
def route294 : Chain :=
  ⟨⟨27058720501522, 79164837199872⟩, 43, [], 43⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27058720501522 79164837199872 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 2867401 (mod 8388608): B = 27060192702226 (mod 79164837199872), clock 43, endpoint 96540306941 + 282429536481 z. -/
def route295 : Chain :=
  ⟨⟨27060192702226, 79164837199872⟩, 43, [], 43⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27060192702226 79164837199872 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 2867627 (mod 8388608): B = 27062325505810 (mod 79164837199872), clock 43, endpoint 32182638653 + 94143178827 z. -/
def route296 : Chain :=
  ⟨⟨27062325505810, 79164837199872⟩, 43, [], 43⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27062325505810 79164837199872 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 2867694 (mod 8388608): B = 27062957797138 (mod 79164837199872), clock 43, endpoint 289650515186 + 847288609443 z. -/
def route297 : Chain :=
  ⟨⟨27062957797138, 79164837199872⟩, 43, [], 43⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27062957797138 79164837199872 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 2867711 (mod 8388608): B = 27063118229266 (mod 79164837199872), clock 43, endpoint 868956696794 + 2541865828329 z. -/
def route298 : Chain :=
  ⟨⟨27063118229266, 79164837199872⟩, 43, [], 43⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27063118229266 79164837199872 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 2867719 (mod 8388608): B = 27063193726738 (mod 79164837199872), clock 43, endpoint 10727890382 + 31381059609 z. -/
def route299 : Chain :=
  ⟨⟨27063193726738, 79164837199872⟩, 43, [], 43⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27063193726738 79164837199872 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 2867801 (mod 8388608): B = 27063967575826 (mod 79164837199872), clock 43, endpoint 10728197138 + 31381059609 z. -/
def route300 : Chain :=
  ⟨⟨27063967575826, 79164837199872⟩, 43, [], 43⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27063967575826 79164837199872 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 2867869 (mod 8388608): B = 27064609304338 (mod 79164837199872), clock 43, endpoint 2607013719056 + 7625597484987 z. -/
def route301 : Chain :=
  ⟨⟨27064609304338, 79164837199872⟩, 43, [], 43⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27064609304338 79164837199872 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 2867975 (mod 8388608): B = 27065609645842 (mod 79164837199872), clock 43, endpoint 32186544167 + 94143178827 z. -/
def route302 : Chain :=
  ⟨⟨27065609645842, 79164837199872⟩, 43, [], 43⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27065609645842 79164837199872 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 2868304 (mod 8388608): B = 27068714479378 (mod 79164837199872), clock 43, endpoint 96570709346 + 282429536481 z. -/
def route303 : Chain :=
  ⟨⟨27068714479378, 79164837199872⟩, 43, [], 43⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27068714479378 79164837199872 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 2868429 (mod 8388608): B = 27069894127378 (mod 79164837199872), clock 43, endpoint 32191639292 + 94143178827 z. -/
def route304 : Chain :=
  ⟨⟨27069894127378, 79164837199872⟩, 43, [], 43⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27069894127378 79164837199872 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 2868594 (mod 8388608): B = 27071451262738 (mod 79164837199872), clock 43, endpoint 10731163682 + 31381059609 z. -/
def route305 : Chain :=
  ⟨⟨27071451262738, 79164837199872⟩, 43, [], 43⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27071451262738 79164837199872 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 2868881 (mod 8388608): B = 27074159734546 (mod 79164837199872), clock 43, endpoint 32196711971 + 94143178827 z. -/
def route306 : Chain :=
  ⟨⟨27074159734546, 79164837199872⟩, 43, [], 43⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27074159734546 79164837199872 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 2869089 (mod 8388608): B = 27076122668818 (mod 79164837199872), clock 43, endpoint 32199046301 + 94143178827 z. -/
def route307 : Chain :=
  ⟨⟨27076122668818, 79164837199872⟩, 43, [], 43⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27076122668818 79164837199872 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 2869418 (mod 8388608): B = 27079227502354 (mod 79164837199872), clock 43, endpoint 96608215748 + 282429536481 z. -/
def route308 : Chain :=
  ⟨⟨27079227502354, 79164837199872⟩, 43, [], 43⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27079227502354 79164837199872 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 2869742 (mod 8388608): B = 27082285149970 (mod 79164837199872), clock 43, endpoint 96619124252 + 282429536481 z. -/
def route309 : Chain :=
  ⟨⟨27082285149970, 79164837199872⟩, 43, [], 43⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27082285149970 79164837199872 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 2869810 (mod 8388608): B = 27082926878482 (mod 79164837199872), clock 43, endpoint 10735712633 + 31381059609 z. -/
def route310 : Chain :=
  ⟨⟨27082926878482, 79164837199872⟩, 43, [], 43⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27082926878482 79164837199872 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 2869995 (mod 8388608): B = 27084672757522 (mod 79164837199872), clock 43, endpoint 32209214105 + 94143178827 z. -/
def route311 : Chain :=
  ⟨⟨27084672757522, 79164837199872⟩, 43, [], 43⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27084672757522 79164837199872 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 2870098 (mod 8388608): B = 27085644787474 (mod 79164837199872), clock 43, endpoint 32210370047 + 94143178827 z. -/
def route312 : Chain :=
  ⟨⟨27085644787474, 79164837199872⟩, 43, [], 43⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27085644787474 79164837199872 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 2870168 (mod 8388608): B = 27086305390354 (mod 79164837199872), clock 43, endpoint 32211155639 + 94143178827 z. -/
def route313 : Chain :=
  ⟨⟨27086305390354, 79164837199872⟩, 43, [], 43⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27086305390354 79164837199872 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 2870288 (mod 8388608): B = 27087437852434 (mod 79164837199872), clock 43, endpoint 96637507103 + 282429536481 z. -/
def route314 : Chain :=
  ⟨⟨27087437852434, 79164837199872⟩, 43, [], 43⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27087437852434 79164837199872 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 2870679 (mod 8388608): B = 27091127791378 (mod 79164837199872), clock 43, endpoint 10738963487 + 31381059609 z. -/
def route315 : Chain :=
  ⟨⟨27091127791378, 79164837199872⟩, 43, [], 43⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27091127791378 79164837199872 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 2870690 (mod 8388608): B = 27091231600402 (mod 79164837199872), clock 43, endpoint 32217013910 + 94143178827 z. -/
def route316 : Chain :=
  ⟨⟨27091231600402, 79164837199872⟩, 43, [], 43⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27091231600402 79164837199872 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 2870962 (mod 8388608): B = 27093798514450 (mod 79164837199872), clock 43, endpoint 10740022166 + 31381059609 z. -/
def route317 : Chain :=
  ⟨⟨27093798514450, 79164837199872⟩, 43, [], 43⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27093798514450 79164837199872 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 2871019 (mod 8388608): B = 27094336433938 (mod 79164837199872), clock 43, endpoint 96662118575 + 282429536481 z. -/
def route318 : Chain :=
  ⟨⟨27094336433938, 79164837199872⟩, 43, [], 43⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27094336433938 79164837199872 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 2871069 (mod 8388608): B = 27094808293138 (mod 79164837199872), clock 43, endpoint 96663801986 + 282429536481 z. -/
def route319 : Chain :=
  ⟨⟨27094808293138, 79164837199872⟩, 43, [], 43⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27094808293138 79164837199872 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 2871158 (mod 8388608): B = 27095648202514 (mod 79164837199872), clock 43, endpoint 96666798458 + 282429536481 z. -/
def route320 : Chain :=
  ⟨⟨27095648202514, 79164837199872⟩, 43, [], 43⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27095648202514 79164837199872 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 2871262 (mod 8388608): B = 27096629669650 (mod 79164837199872), clock 43, endpoint 96670299953 + 282429536481 z. -/
def route321 : Chain :=
  ⟨⟨27096629669650, 79164837199872⟩, 43, [], 43⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27096629669650 79164837199872 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 2871343 (mod 8388608): B = 27097394081554 (mod 79164837199872), clock 43, endpoint 3580482485 + 10460353203 z. -/
def route322 : Chain :=
  ⟨⟨27097394081554, 79164837199872⟩, 43, [], 43⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27097394081554 79164837199872 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 2871935 (mod 8388608): B = 27102980894482 (mod 79164837199872), clock 43, endpoint 3581220692 + 10460353203 z. -/
def route323 : Chain :=
  ⟨⟨27102980894482, 79164837199872⟩, 43, [], 43⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27102980894482 79164837199872 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 2872146 (mod 8388608): B = 27104972140306 (mod 79164837199872), clock 43, endpoint 10744451408 + 31381059609 z. -/
def route324 : Chain :=
  ⟨⟨27104972140306, 79164837199872⟩, 43, [], 43⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27104972140306 79164837199872 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 2872361 (mod 8388608): B = 27107001134866 (mod 79164837199872), clock 43, endpoint 32235767111 + 94143178827 z. -/
def route325 : Chain :=
  ⟨⟨27107001134866, 79164837199872⟩, 43, [], 43⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27107001134866 79164837199872 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 2872639 (mod 8388608): B = 27109624672018 (mod 79164837199872), clock 43, endpoint 32238887033 + 94143178827 z. -/
def route326 : Chain :=
  ⟨⟨27109624672018, 79164837199872⟩, 43, [], 43⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27109624672018 79164837199872 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 2872710 (mod 8388608): B = 27110294712082 (mod 79164837199872), clock 43, endpoint 32239683848 + 94143178827 z. -/
def route327 : Chain :=
  ⟨⟨27110294712082, 79164837199872⟩, 43, [], 43⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27110294712082 79164837199872 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 2872850 (mod 8388608): B = 27111615917842 (mod 79164837199872), clock 43, endpoint 32241255032 + 94143178827 z. -/
def route328 : Chain :=
  ⟨⟨27111615917842, 79164837199872⟩, 43, [], 43⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27111615917842 79164837199872 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 2872883 (mod 8388608): B = 27111927344914 (mod 79164837199872), clock 43, endpoint 32241625382 + 94143178827 z. -/
def route329 : Chain :=
  ⟨⟨27111927344914, 79164837199872⟩, 43, [], 43⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27111927344914 79164837199872 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 2872954 (mod 8388608): B = 27112597384978 (mod 79164837199872), clock 43, endpoint 32242422197 + 94143178827 z. -/
def route330 : Chain :=
  ⟨⟨27112597384978, 79164837199872⟩, 43, [], 43⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27112597384978 79164837199872 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 2874519 (mod 8388608): B = 27127366577938 (mod 79164837199872), clock 43, endpoint 32259985787 + 94143178827 z. -/
def route331 : Chain :=
  ⟨⟨27127366577938, 79164837199872⟩, 43, [], 43⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27127366577938 79164837199872 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 2874814 (mod 8388608): B = 27130150547218 (mod 79164837199872), clock 43, endpoint 96789889487 + 282429536481 z. -/
def route332 : Chain :=
  ⟨⟨27130150547218, 79164837199872⟩, 43, [], 43⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27130150547218 79164837199872 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 2875008 (mod 8388608): B = 27131981360914 (mod 79164837199872), clock 43, endpoint 32265473708 + 94143178827 z. -/
def route333 : Chain :=
  ⟨⟨27131981360914, 79164837199872⟩, 43, [], 43⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27131981360914 79164837199872 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 2875312 (mod 8388608): B = 27134850264850 (mod 79164837199872), clock 43, endpoint 96806656262 + 282429536481 z. -/
def route334 : Chain :=
  ⟨⟨27134850264850, 79164837199872⟩, 43, [], 43⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27134850264850 79164837199872 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 2875440 (mod 8388608): B = 27136058224402 (mod 79164837199872), clock 43, endpoint 871298692148 + 2541865828329 z. -/
def route335 : Chain :=
  ⟨⟨27136058224402, 79164837199872⟩, 43, [], 43⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27136058224402 79164837199872 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 2876260 (mod 8388608): B = 27143796715282 (mod 79164837199872), clock 43, endpoint 32279524580 + 94143178827 z. -/
def route336 : Chain :=
  ⟨⟨27143796715282, 79164837199872⟩, 43, [], 43⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27143796715282 79164837199872 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 2876292 (mod 8388608): B = 27144098705170 (mod 79164837199872), clock 43, endpoint 290518953365 + 847288609443 z. -/
def route337 : Chain :=
  ⟨⟨27144098705170, 79164837199872⟩, 43, [], 43⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27144098705170 79164837199872 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 2876633 (mod 8388608): B = 27147316784914 (mod 79164837199872), clock 43, endpoint 3587078963 + 10460353203 z. -/
def route338 : Chain :=
  ⟨⟨27147316784914, 79164837199872⟩, 43, [], 43⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27147316784914 79164837199872 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 2877258 (mod 8388608): B = 27153215024914 (mod 79164837199872), clock 43, endpoint 10763574959 + 31381059609 z. -/
def route339 : Chain :=
  ⟨⟨27153215024914, 79164837199872⟩, 43, [], 43⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27153215024914 79164837199872 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 2877327 (mod 8388608): B = 27153866190610 (mod 79164837199872), clock 43, endpoint 1195981454 + 3486784401 z. -/
def route340 : Chain :=
  ⟨⟨27153866190610, 79164837199872⟩, 43, [], 43⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27153866190610 79164837199872 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 2877339 (mod 8388608): B = 27153979436818 (mod 79164837199872), clock 43, endpoint 32291633918 + 94143178827 z. -/
def route341 : Chain :=
  ⟨⟨27153979436818, 79164837199872⟩, 43, [], 43⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27153979436818 79164837199872 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 2877443 (mod 8388608): B = 27154960903954 (mod 79164837199872), clock 43, endpoint 32292801083 + 94143178827 z. -/
def route342 : Chain :=
  ⟨⟨27154960903954, 79164837199872⟩, 43, [], 43⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27154960903954 79164837199872 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 2877456 (mod 8388608): B = 27155083587346 (mod 79164837199872), clock 43, endpoint 290636522804 + 847288609443 z. -/
def route343 : Chain :=
  ⟨⟨27155083587346, 79164837199872⟩, 43, [], 43⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27155083587346 79164837199872 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 2877459 (mod 8388608): B = 27155111898898 (mod 79164837199872), clock 43, endpoint 96878941940 + 282429536481 z. -/
def route344 : Chain :=
  ⟨⟨27155111898898, 79164837199872⟩, 43, [], 43⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27155111898898 79164837199872 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 2877492 (mod 8388608): B = 27155423325970 (mod 79164837199872), clock 43, endpoint 290640158972 + 847288609443 z. -/
def route345 : Chain :=
  ⟨⟨27155423325970, 79164837199872⟩, 43, [], 43⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27155423325970 79164837199872 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 2878294 (mod 8388608): B = 27162991947538 (mod 79164837199872), clock 43, endpoint 96907054907 + 282429536481 z. -/
def route346 : Chain :=
  ⟨⟨27162991947538, 79164837199872⟩, 43, [], 43⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27162991947538 79164837199872 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 2878409 (mod 8388608): B = 27164077223698 (mod 79164837199872), clock 43, endpoint 3589293584 + 10460353203 z. -/
def route347 : Chain :=
  ⟨⟨27164077223698, 79164837199872⟩, 43, [], 43⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27164077223698 79164837199872 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 2878433 (mod 8388608): B = 27164303716114 (mod 79164837199872), clock 43, endpoint 872205613112 + 2541865828329 z. -/
def route348 : Chain :=
  ⟨⟨27164303716114, 79164837199872⟩, 43, [], 43⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27164303716114 79164837199872 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 2878512 (mod 8388608): B = 27165049253650 (mod 79164837199872), clock 43, endpoint 290743183739 + 847288609443 z. -/
def route349 : Chain :=
  ⟨⟨27165049253650, 79164837199872⟩, 43, [], 43⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27165049253650 79164837199872 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 2878868 (mod 8388608): B = 27168408891154 (mod 79164837199872), clock 43, endpoint 290779141403 + 847288609443 z. -/
def route350 : Chain :=
  ⟨⟨27168408891154, 79164837199872⟩, 43, [], 43⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27168408891154 79164837199872 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 2878938 (mod 8388608): B = 27169069494034 (mod 79164837199872), clock 43, endpoint 290786211731 + 847288609443 z. -/
def route351 : Chain :=
  ⟨⟨27169069494034, 79164837199872⟩, 43, [], 43⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27169069494034 79164837199872 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 2879327 (mod 8388608): B = 27172740558610 (mod 79164837199872), clock 43, endpoint 32313944729 + 94143178827 z. -/
def route352 : Chain :=
  ⟨⟨27172740558610, 79164837199872⟩, 43, [], 43⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27172740558610 79164837199872 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 2879594 (mod 8388608): B = 27175260286738 (mod 79164837199872), clock 43, endpoint 10772313734 + 31381059609 z. -/
def route353 : Chain :=
  ⟨⟨27175260286738, 79164837199872⟩, 43, [], 43⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27175260286738 79164837199872 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 2880054 (mod 8388608): B = 27179601391378 (mod 79164837199872), clock 43, endpoint 32322103661 + 94143178827 z. -/
def route354 : Chain :=
  ⟨⟨27179601391378, 79164837199872⟩, 43, [], 43⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27179601391378 79164837199872 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 2880244 (mod 8388608): B = 27181394456338 (mod 79164837199872), clock 43, endpoint 96972707945 + 282429536481 z. -/
def route355 : Chain :=
  ⟨⟨27181394456338, 79164837199872⟩, 43, [], 43⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27181394456338 79164837199872 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 2880470 (mod 8388608): B = 27183527259922 (mod 79164837199872), clock 43, endpoint 290940950891 + 847288609443 z. -/
def route356 : Chain :=
  ⟨⟨27183527259922, 79164837199872⟩, 43, [], 43⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27183527259922 79164837199872 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 2880810 (mod 8388608): B = 27186735902482 (mod 79164837199872), clock 43, endpoint 10776862685 + 31381059609 z. -/
def route357 : Chain :=
  ⟨⟨27186735902482, 79164837199872⟩, 43, [], 43⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27186735902482 79164837199872 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 2881010 (mod 8388608): B = 27188623339282 (mod 79164837199872), clock 43, endpoint 96998497805 + 282429536481 z. -/
def route358 : Chain :=
  ⟨⟨27188623339282, 79164837199872⟩, 43, [], 43⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27188623339282 79164837199872 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 2881498 (mod 8388608): B = 27193228685074 (mod 79164837199872), clock 43, endpoint 97014927899 + 282429536481 z. -/
def route359 : Chain :=
  ⟨⟨27193228685074, 79164837199872⟩, 43, [], 43⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27193228685074 79164837199872 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 2881532 (mod 8388608): B = 27193549549330 (mod 79164837199872), clock 43, endpoint 97016072618 + 282429536481 z. -/
def route360 : Chain :=
  ⟨⟨27193549549330, 79164837199872⟩, 43, [], 43⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27193549549330 79164837199872 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 2881714 (mod 8388608): B = 27195267116818 (mod 79164837199872), clock 43, endpoint 10780244471 + 31381059609 z. -/
def route361 : Chain :=
  ⟨⟨27195267116818, 79164837199872⟩, 43, [], 43⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27195267116818 79164837199872 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 2881961 (mod 8388608): B = 27197598101266 (mod 79164837199872), clock 43, endpoint 3593722826 + 10460353203 z. -/
def route362 : Chain :=
  ⟨⟨27197598101266, 79164837199872⟩, 43, [], 43⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27197598101266 79164837199872 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 2881962 (mod 8388608): B = 27197607538450 (mod 79164837199872), clock 43, endpoint 10781172218 + 31381059609 z. -/
def route363 : Chain :=
  ⟨⟨27197607538450, 79164837199872⟩, 43, [], 43⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27197607538450 79164837199872 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 2882271 (mod 8388608): B = 27200523628306 (mod 79164837199872), clock 43, endpoint 10782328160 + 31381059609 z. -/
def route364 : Chain :=
  ⟨⟨27200523628306, 79164837199872⟩, 43, [], 43⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27200523628306 79164837199872 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 2882332 (mod 8388608): B = 27201099296530 (mod 79164837199872), clock 43, endpoint 97043007197 + 282429536481 z. -/
def route365 : Chain :=
  ⟨⟨27201099296530, 79164837199872⟩, 43, [], 43⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27201099296530 79164837199872 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 2882333 (mod 8388608): B = 27201108733714 (mod 79164837199872), clock 43, endpoint 97043040866 + 282429536481 z. -/
def route366 : Chain :=
  ⟨⟨27201108733714, 79164837199872⟩, 43, [], 43⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27201108733714 79164837199872 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 2882383 (mod 8388608): B = 27201580592914 (mod 79164837199872), clock 43, endpoint 97044724277 + 282429536481 z. -/
def route367 : Chain :=
  ⟨⟨27201580592914, 79164837199872⟩, 43, [], 43⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27201580592914 79164837199872 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 2882703 (mod 8388608): B = 27204600491794 (mod 79164837199872), clock 43, endpoint 32351832704 + 94143178827 z. -/
def route368 : Chain :=
  ⟨⟨27204600491794, 79164837199872⟩, 43, [], 43⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27204600491794 79164837199872 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 2882944 (mod 8388608): B = 27206874853138 (mod 79164837199872), clock 43, endpoint 32354537384 + 94143178827 z. -/
def route369 : Chain :=
  ⟨⟨27206874853138, 79164837199872⟩, 43, [], 43⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27206874853138 79164837199872 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 2883145 (mod 8388608): B = 27208771727122 (mod 79164837199872), clock 43, endpoint 97070379464 + 282429536481 z. -/
def route370 : Chain :=
  ⟨⟨27208771727122, 79164837199872⟩, 43, [], 43⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27208771727122 79164837199872 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 2883169 (mod 8388608): B = 27208998219538 (mod 79164837199872), clock 43, endpoint 97071187502 + 282429536481 z. -/
def route371 : Chain :=
  ⟨⟨27208998219538, 79164837199872⟩, 43, [], 43⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27208998219538 79164837199872 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 2883402 (mod 8388608): B = 27211197083410 (mod 79164837199872), clock 43, endpoint 3595519712 + 10460353203 z. -/
def route372 : Chain :=
  ⟨⟨27211197083410, 79164837199872⟩, 43, [], 43⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27211197083410 79164837199872 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 2883570 (mod 8388608): B = 27212782530322 (mod 79164837199872), clock 43, endpoint 32361562820 + 94143178827 z. -/
def route373 : Chain :=
  ⟨⟨27212782530322, 79164837199872⟩, 43, [], 43⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27212782530322 79164837199872 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 2883760 (mod 8388608): B = 27214575595282 (mod 79164837199872), clock 43, endpoint 97091085422 + 282429536481 z. -/
def route374 : Chain :=
  ⟨⟨27214575595282, 79164837199872⟩, 43, [], 43⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27214575595282 79164837199872 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 2884047 (mod 8388608): B = 27217284067090 (mod 79164837199872), clock 43, endpoint 10788972023 + 31381059609 z. -/
def route375 : Chain :=
  ⟨⟨27217284067090, 79164837199872⟩, 43, [], 43⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27217284067090 79164837199872 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 2884615 (mod 8388608): B = 27222644387602 (mod 79164837199872), clock 43, endpoint 32373290585 + 94143178827 z. -/
def route376 : Chain :=
  ⟨⟨27222644387602, 79164837199872⟩, 43, [], 43⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27222644387602 79164837199872 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 2885102 (mod 8388608): B = 27227240296210 (mod 79164837199872), clock 43, endpoint 32378756060 + 94143178827 z. -/
def route377 : Chain :=
  ⟨⟨27227240296210, 79164837199872⟩, 43, [], 43⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27227240296210 79164837199872 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 2885651 (mod 8388608): B = 27232421310226 (mod 79164837199872), clock 43, endpoint 97154752034 + 282429536481 z. -/
def route378 : Chain :=
  ⟨⟨27232421310226, 79164837199872⟩, 43, [], 43⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27232421310226 79164837199872 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 2885743 (mod 8388608): B = 27233289531154 (mod 79164837199872), clock 43, endpoint 32385949841 + 94143178827 z. -/
def route379 : Chain :=
  ⟨⟨27233289531154, 79164837199872⟩, 43, [], 43⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27233289531154 79164837199872 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 2885791 (mod 8388608): B = 27233742515986 (mod 79164837199872), clock 43, endpoint 10795496177 + 31381059609 z. -/
def route380 : Chain :=
  ⟨⟨27233742515986, 79164837199872⟩, 43, [], 43⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27233742515986 79164837199872 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 2886030 (mod 8388608): B = 27235998002962 (mod 79164837199872), clock 43, endpoint 10796390255 + 31381059609 z. -/
def route381 : Chain :=
  ⟨⟨27235998002962, 79164837199872⟩, 43, [], 43⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27235998002962 79164837199872 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 2886670 (mod 8388608): B = 27242037800722 (mod 79164837199872), clock 43, endpoint 32396353319 + 94143178827 z. -/
def route382 : Chain :=
  ⟨⟨27242037800722, 79164837199872⟩, 43, [], 43⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27242037800722 79164837199872 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 2887071 (mod 8388608): B = 27245822111506 (mod 79164837199872), clock 43, endpoint 97202560916 + 282429536481 z. -/
def route383 : Chain :=
  ⟨⟨27245822111506, 79164837199872⟩, 43, [], 43⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27245822111506 79164837199872 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 2887179 (mod 8388608): B = 27246841327378 (mod 79164837199872), clock 43, endpoint 10800688565 + 31381059609 z. -/
def route384 : Chain :=
  ⟨⟨27246841327378, 79164837199872⟩, 43, [], 43⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27246841327378 79164837199872 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 2887386 (mod 8388608): B = 27248794824466 (mod 79164837199872), clock 43, endpoint 97213166408 + 282429536481 z. -/
def route385 : Chain :=
  ⟨⟨27248794824466, 79164837199872⟩, 43, [], 43⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27248794824466 79164837199872 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 2887412 (mod 8388608): B = 27249040191250 (mod 79164837199872), clock 43, endpoint 291642125330 + 847288609443 z. -/
def route386 : Chain :=
  ⟨⟨27249040191250, 79164837199872⟩, 43, [], 43⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27249040191250 79164837199872 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 2887854 (mod 8388608): B = 27253211426578 (mod 79164837199872), clock 43, endpoint 32409641045 + 94143178827 z. -/
def route387 : Chain :=
  ⟨⟨27253211426578, 79164837199872⟩, 43, [], 43⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27253211426578 79164837199872 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 2887922 (mod 8388608): B = 27253853155090 (mod 79164837199872), clock 43, endpoint 875080913141 + 2541865828329 z. -/
def route388 : Chain :=
  ⟨⟨27253853155090, 79164837199872⟩, 43, [], 43⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27253853155090 79164837199872 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 2888258 (mod 8388608): B = 27257024048914 (mod 79164837199872), clock 43, endpoint 10804725011 + 31381059609 z. -/
def route389 : Chain :=
  ⟨⟨27257024048914, 79164837199872⟩, 43, [], 43⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27257024048914 79164837199872 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 2888363 (mod 8388608): B = 27258014953234 (mod 79164837199872), clock 43, endpoint 10805117807 + 31381059609 z. -/
def route390 : Chain :=
  ⟨⟨27258014953234, 79164837199872⟩, 43, [], 43⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27258014953234 79164837199872 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 2888738 (mod 8388608): B = 27261553897234 (mod 79164837199872), clock 43, endpoint 97258685843 + 282429536481 z. -/
def route391 : Chain :=
  ⟨⟨27261553897234, 79164837199872⟩, 43, [], 43⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27261553897234 79164837199872 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 2888751 (mod 8388608): B = 27261676580626 (mod 79164837199872), clock 43, endpoint 10806569282 + 31381059609 z. -/
def route392 : Chain :=
  ⟨⟨27261676580626, 79164837199872⟩, 43, [], 43⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27261676580626 79164837199872 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 2888865 (mod 8388608): B = 27262752419602 (mod 79164837199872), clock 43, endpoint 97262961707 + 282429536481 z. -/
def route393 : Chain :=
  ⟨⟨27262752419602, 79164837199872⟩, 43, [], 43⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27262752419602 79164837199872 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 2888898 (mod 8388608): B = 27263063846674 (mod 79164837199872), clock 43, endpoint 32421357587 + 94143178827 z. -/
def route394 : Chain :=
  ⟨⟨27263063846674, 79164837199872⟩, 43, [], 43⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27263063846674 79164837199872 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 2889007 (mod 8388608): B = 27264092499730 (mod 79164837199872), clock 43, endpoint 3602508986 + 10460353203 z. -/
def route395 : Chain :=
  ⟨⟨27264092499730, 79164837199872⟩, 43, [], 43⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27264092499730 79164837199872 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 2889037 (mod 8388608): B = 27264375615250 (mod 79164837199872), clock 43, endpoint 10807639184 + 31381059609 z. -/
def route396 : Chain :=
  ⟨⟨27264375615250, 79164837199872⟩, 43, [], 43⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27264375615250 79164837199872 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 2889506 (mod 8388608): B = 27268801654546 (mod 79164837199872), clock 43, endpoint 97284543041 + 282429536481 z. -/
def route397 : Chain :=
  ⟨⟨27268801654546, 79164837199872⟩, 43, [], 43⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27268801654546 79164837199872 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 2889558 (mod 8388608): B = 27269292388114 (mod 79164837199872), clock 43, endpoint 32428764596 + 94143178827 z. -/
def route398 : Chain :=
  ⟨⟨27269292388114, 79164837199872⟩, 43, [], 43⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27269292388114 79164837199872 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 2889942 (mod 8388608): B = 27272916266770 (mod 79164837199872), clock 43, endpoint 32433074129 + 94143178827 z. -/
def route399 : Chain :=
  ⟨⟨27272916266770, 79164837199872⟩, 43, [], 43⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27272916266770 79164837199872 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 2889945 (mod 8388608): B = 27272944578322 (mod 79164837199872), clock 43, endpoint 32433107798 + 94143178827 z. -/
def route400 : Chain :=
  ⟨⟨27272944578322, 79164837199872⟩, 43, [], 43⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27272944578322 79164837199872 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 2890391 (mod 8388608): B = 27277153562386 (mod 79164837199872), clock 43, endpoint 291943018253 + 847288609443 z. -/
def route401 : Chain :=
  ⟨⟨27277153562386, 79164837199872⟩, 43, [], 43⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27277153562386 79164837199872 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 2890521 (mod 8388608): B = 27278380396306 (mod 79164837199872), clock 43, endpoint 10813190699 + 31381059609 z. -/
def route402 : Chain :=
  ⟨⟨27278380396306, 79164837199872⟩, 43, [], 43⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27278380396306 79164837199872 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 2890957 (mod 8388608): B = 27282495008530 (mod 79164837199872), clock 43, endpoint 32444465213 + 94143178827 z. -/
def route403 : Chain :=
  ⟨⟨27282495008530, 79164837199872⟩, 43, [], 43⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27282495008530 79164837199872 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 2891033 (mod 8388608): B = 27283212234514 (mod 79164837199872), clock 43, endpoint 32445318143 + 94143178827 z. -/
def route404 : Chain :=
  ⟨⟨27283212234514, 79164837199872⟩, 43, [], 43⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27283212234514 79164837199872 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 2891175 (mod 8388608): B = 27284552314642 (mod 79164837199872), clock 43, endpoint 97340735306 + 282429536481 z. -/
def route405 : Chain :=
  ⟨⟨27284552314642, 79164837199872⟩, 43, [], 43⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27284552314642 79164837199872 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 2891375 (mod 8388608): B = 27286439751442 (mod 79164837199872), clock 43, endpoint 3605461814 + 10460353203 z. -/
def route406 : Chain :=
  ⟨⟨27286439751442, 79164837199872⟩, 43, [], 43⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27286439751442 79164837199872 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 2891395 (mod 8388608): B = 27286628495122 (mod 79164837199872), clock 43, endpoint 97348142315 + 282429536481 z. -/
def route407 : Chain :=
  ⟨⟨27286628495122, 79164837199872⟩, 43, [], 43⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27286628495122 79164837199872 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 2891721 (mod 8388608): B = 27289705017106 (mod 79164837199872), clock 43, endpoint 32453039387 + 94143178827 z. -/
def route408 : Chain :=
  ⟨⟨27289705017106, 79164837199872⟩, 43, [], 43⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27289705017106 79164837199872 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 2892011 (mod 8388608): B = 27292441800466 (mod 79164837199872), clock 43, endpoint 97368881942 + 282429536481 z. -/
def route409 : Chain :=
  ⟨⟨27292441800466, 79164837199872⟩, 43, [], 43⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27292441800466 79164837199872 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 2892242 (mod 8388608): B = 27294621789970 (mod 79164837199872), clock 43, endpoint 97376659301 + 282429536481 z. -/
def route410 : Chain :=
  ⟨⟨27294621789970, 79164837199872⟩, 43, [], 43⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27294621789970 79164837199872 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 2892521 (mod 8388608): B = 27297254764306 (mod 79164837199872), clock 43, endpoint 3606890843 + 10460353203 z. -/
def route411 : Chain :=
  ⟨⟨27297254764306, 79164837199872⟩, 43, [], 43⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27297254764306 79164837199872 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 2892791 (mod 8388608): B = 27299802803986 (mod 79164837199872), clock 43, endpoint 97395143156 + 282429536481 z. -/
def route412 : Chain :=
  ⟨⟨27299802803986, 79164837199872⟩, 43, [], 43⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27299802803986 79164837199872 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 2893449 (mod 8388608): B = 27306012471058 (mod 79164837199872), clock 43, endpoint 10824144095 + 31381059609 z. -/
def route413 : Chain :=
  ⟨⟨27306012471058, 79164837199872⟩, 43, [], 43⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27306012471058 79164837199872 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 2893751 (mod 8388608): B = 27308862500626 (mod 79164837199872), clock 43, endpoint 97427464652 + 282429536481 z. -/
def route414 : Chain :=
  ⟨⟨27308862500626, 79164837199872⟩, 43, [], 43⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27308862500626 79164837199872 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 2894002 (mod 8388608): B = 27311231233810 (mod 79164837199872), clock 43, endpoint 3608737607 + 10460353203 z. -/
def route415 : Chain :=
  ⟨⟨27311231233810, 79164837199872⟩, 43, [], 43⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27311231233810 79164837199872 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 2894110 (mod 8388608): B = 27312250449682 (mod 79164837199872), clock 43, endpoint 97439551544 + 282429536481 z. -/
def route416 : Chain :=
  ⟨⟨27312250449682, 79164837199872⟩, 43, [], 43⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27312250449682 79164837199872 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 2894612 (mod 8388608): B = 27316987916050 (mod 79164837199872), clock 43, endpoint 877108076930 + 2541865828329 z. -/
def route417 : Chain :=
  ⟨⟨27316987916050, 79164837199872⟩, 43, [], 43⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27316987916050 79164837199872 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 2894847 (mod 8388608): B = 27319205654290 (mod 79164837199872), clock 43, endpoint 292393095077 + 847288609443 z. -/
def route418 : Chain :=
  ⟨⟨27319205654290, 79164837199872⟩, 43, [], 43⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27319205654290 79164837199872 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 2894866 (mod 8388608): B = 27319384960786 (mod 79164837199872), clock 43, endpoint 97465004723 + 282429536481 z. -/
def route419 : Chain :=
  ⟨⟨27319384960786, 79164837199872⟩, 43, [], 43⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27319384960786 79164837199872 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 2894955 (mod 8388608): B = 27320224870162 (mod 79164837199872), clock 43, endpoint 32489333732 + 94143178827 z. -/
def route420 : Chain :=
  ⟨⟨27320224870162, 79164837199872⟩, 43, [], 43⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27320224870162 79164837199872 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 2894974 (mod 8388608): B = 27320404176658 (mod 79164837199872), clock 43, endpoint 292405922669 + 847288609443 z. -/
def route421 : Chain :=
  ⟨⟨27320404176658, 79164837199872⟩, 43, [], 43⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27320404176658 79164837199872 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 2895073 (mod 8388608): B = 27321338457874 (mod 79164837199872), clock 43, endpoint 877247766398 + 2541865828329 z. -/
def route422 : Chain :=
  ⟨⟨27321338457874, 79164837199872⟩, 43, [], 43⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27321338457874 79164837199872 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 2895186 (mod 8388608): B = 27322404859666 (mod 79164837199872), clock 43, endpoint 3610214021 + 10460353203 z. -/
def route423 : Chain :=
  ⟨⟨27322404859666, 79164837199872⟩, 43, [], 43⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27322404859666 79164837199872 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 2895661 (mod 8388608): B = 27326887522066 (mod 79164837199872), clock 43, endpoint 32497256987 + 94143178827 z. -/
def route424 : Chain :=
  ⟨⟨27326887522066, 79164837199872⟩, 43, [], 43⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27326887522066 79164837199872 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 2895979 (mod 8388608): B = 27329888546578 (mod 79164837199872), clock 43, endpoint 97502477456 + 282429536481 z. -/
def route425 : Chain :=
  ⟨⟨27329888546578, 79164837199872⟩, 43, [], 43⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27329888546578 79164837199872 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 2896083 (mod 8388608): B = 27330870013714 (mod 79164837199872), clock 43, endpoint 97505978951 + 282429536481 z. -/
def route426 : Chain :=
  ⟨⟨27330870013714, 79164837199872⟩, 43, [], 43⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27330870013714 79164837199872 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 2896126 (mod 8388608): B = 27331275812626 (mod 79164837199872), clock 43, endpoint 10834158521 + 31381059609 z. -/
def route427 : Chain :=
  ⟨⟨27331275812626, 79164837199872⟩, 43, [], 43⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27331275812626 79164837199872 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 2897028 (mod 8388608): B = 27339788152594 (mod 79164837199872), clock 43, endpoint 292613386268 + 847288609443 z. -/
def route428 : Chain :=
  ⟨⟨27339788152594, 79164837199872⟩, 43, [], 43⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27339788152594 79164837199872 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 2897282 (mod 8388608): B = 27342185197330 (mod 79164837199872), clock 43, endpoint 97546347152 + 282429536481 z. -/
def route429 : Chain :=
  ⟨⟨27342185197330, 79164837199872⟩, 43, [], 43⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27342185197330 79164837199872 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 2897650 (mod 8388608): B = 27345658081042 (mod 79164837199872), clock 43, endpoint 97558737059 + 282429536481 z. -/
def route430 : Chain :=
  ⟨⟨27345658081042, 79164837199872⟩, 43, [], 43⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27345658081042 79164837199872 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 2897673 (mod 8388608): B = 27345875136274 (mod 79164837199872), clock 43, endpoint 97559511428 + 282429536481 z. -/
def route431 : Chain :=
  ⟨⟨27345875136274, 79164837199872⟩, 43, [], 43⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27345875136274 79164837199872 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 2897870 (mod 8388608): B = 27347734261522 (mod 79164837199872), clock 43, endpoint 10840682675 + 31381059609 z. -/
def route432 : Chain :=
  ⟨⟨27347734261522, 79164837199872⟩, 43, [], 43⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27347734261522 79164837199872 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 2898659 (mod 8388608): B = 27355180199698 (mod 79164837199872), clock 43, endpoint 97592708297 + 282429536481 z. -/
def route433 : Chain :=
  ⟨⟨27355180199698, 79164837199872⟩, 43, [], 43⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27355180199698 79164837199872 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 2898694 (mod 8388608): B = 27355510501138 (mod 79164837199872), clock 43, endpoint 97593886685 + 282429536481 z. -/
def route434 : Chain :=
  ⟨⟨27355510501138, 79164837199872⟩, 43, [], 43⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27355510501138 79164837199872 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 2898887 (mod 8388608): B = 27357331877650 (mod 79164837199872), clock 43, endpoint 32533461551 + 94143178827 z. -/
def route435 : Chain :=
  ⟨⟨27357331877650, 79164837199872⟩, 43, [], 43⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27357331877650 79164837199872 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 2898969 (mod 8388608): B = 27358105726738 (mod 79164837199872), clock 43, endpoint 32534381816 + 94143178827 z. -/
def route436 : Chain :=
  ⟨⟨27358105726738, 79164837199872⟩, 43, [], 43⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27358105726738 79164837199872 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 2899216 (mod 8388608): B = 27360436711186 (mod 79164837199872), clock 43, endpoint 97611461498 + 282429536481 z. -/
def route437 : Chain :=
  ⟨⟨27360436711186, 79164837199872⟩, 43, [], 43⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27360436711186 79164837199872 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 2899481 (mod 8388608): B = 27362937564946 (mod 79164837199872), clock 43, endpoint 32540127860 + 94143178827 z. -/
def route438 : Chain :=
  ⟨⟨27362937564946, 79164837199872⟩, 43, [], 43⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27362937564946 79164837199872 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 2899984 (mod 8388608): B = 27367684468498 (mod 79164837199872), clock 43, endpoint 292911956081 + 847288609443 z. -/
def route439 : Chain :=
  ⟨⟨27367684468498, 79164837199872⟩, 43, [], 43⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27367684468498 79164837199872 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 2900248 (mod 8388608): B = 27370175885074 (mod 79164837199872), clock 43, endpoint 32548735703 + 94143178827 z. -/
def route440 : Chain :=
  ⟨⟨27370175885074, 79164837199872⟩, 43, [], 43⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27370175885074 79164837199872 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 2900318 (mod 8388608): B = 27370836487954 (mod 79164837199872), clock 43, endpoint 97648563881 + 282429536481 z. -/
def route441 : Chain :=
  ⟨⟨27370836487954, 79164837199872⟩, 43, [], 43⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27370836487954 79164837199872 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 2900904 (mod 8388608): B = 27376366677778 (mod 79164837199872), clock 43, endpoint 293004880382 + 847288609443 z. -/
def route442 : Chain :=
  ⟨⟨27376366677778, 79164837199872⟩, 43, [], 43⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27376366677778 79164837199872 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 2901737 (mod 8388608): B = 27384227852050 (mod 79164837199872), clock 43, endpoint 10855148789 + 31381059609 z. -/
def route443 : Chain :=
  ⟨⟨27384227852050, 79164837199872⟩, 43, [], 43⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27384227852050 79164837199872 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 2901742 (mod 8388608): B = 27384275037970 (mod 79164837199872), clock 43, endpoint 32565502478 + 94143178827 z. -/
def route444 : Chain :=
  ⟨⟨27384275037970, 79164837199872⟩, 43, [], 43⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27384275037970 79164837199872 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 2902769 (mod 8388608): B = 27393967025938 (mod 79164837199872), clock 43, endpoint 97731084701 + 282429536481 z. -/
def route445 : Chain :=
  ⟨⟨27393967025938, 79164837199872⟩, 43, [], 43⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27393967025938 79164837199872 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 2903039 (mod 8388608): B = 27396515065618 (mod 79164837199872), clock 43, endpoint 293220525359 + 847288609443 z. -/
def route446 : Chain :=
  ⟨⟨27396515065618, 79164837199872⟩, 43, [], 43⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27396515065618 79164837199872 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 2903099 (mod 8388608): B = 27397081296658 (mod 79164837199872), clock 43, endpoint 32580731738 + 94143178827 z. -/
def route447 : Chain :=
  ⟨⟨27397081296658, 79164837199872⟩, 43, [], 43⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27397081296658 79164837199872 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 2903304 (mod 8388608): B = 27399015919378 (mod 79164837199872), clock 43, endpoint 97749097199 + 282429536481 z. -/
def route448 : Chain :=
  ⟨⟨27399015919378, 79164837199872⟩, 43, [], 43⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27399015919378 79164837199872 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 2903345 (mod 8388608): B = 27399402843922 (mod 79164837199872), clock 43, endpoint 32583492533 + 94143178827 z. -/
def route449 : Chain :=
  ⟨⟨27399402843922, 79164837199872⟩, 43, [], 43⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27399402843922 79164837199872 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 2903900 (mod 8388608): B = 27404640481042 (mod 79164837199872), clock 43, endpoint 32589721154 + 94143178827 z. -/
def route450 : Chain :=
  ⟨⟨27404640481042, 79164837199872⟩, 43, [], 43⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27404640481042 79164837199872 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 2903970 (mod 8388608): B = 27405301083922 (mod 79164837199872), clock 43, endpoint 32590506746 + 94143178827 z. -/
def route451 : Chain :=
  ⟨⟨27405301083922, 79164837199872⟩, 43, [], 43⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27405301083922 79164837199872 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 2904124 (mod 8388608): B = 27406754410258 (mod 79164837199872), clock 43, endpoint 97776705143 + 282429536481 z. -/
def route452 : Chain :=
  ⟨⟨27406754410258, 79164837199872⟩, 43, [], 43⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27406754410258 79164837199872 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 2904376 (mod 8388608): B = 27409132580626 (mod 79164837199872), clock 43, endpoint 10865021060 + 31381059609 z. -/
def route453 : Chain :=
  ⟨⟨27409132580626, 79164837199872⟩, 43, [], 43⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27409132580626 79164837199872 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 2904786 (mod 8388608): B = 27413001826066 (mod 79164837199872), clock 43, endpoint 97798993508 + 282429536481 z. -/
def route454 : Chain :=
  ⟨⟨27413001826066, 79164837199872⟩, 43, [], 43⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27413001826066 79164837199872 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 2904877 (mod 8388608): B = 27413860609810 (mod 79164837199872), clock 43, endpoint 3622298420 + 10460353203 z. -/
def route455 : Chain :=
  ⟨⟨27413860609810, 79164837199872⟩, 43, [], 43⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27413860609810 79164837199872 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 2904946 (mod 8388608): B = 27414511775506 (mod 79164837199872), clock 43, endpoint 32601460142 + 94143178827 z. -/
def route456 : Chain :=
  ⟨⟨27414511775506, 79164837199872⟩, 43, [], 43⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27414511775506 79164837199872 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 2904994 (mod 8388608): B = 27414964760338 (mod 79164837199872), clock 43, endpoint 7922285716358 + 22876792454961 z. -/
def route457 : Chain :=
  ⟨⟨27414964760338, 79164837199872⟩, 43, [], 43⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27414964760338 79164837199872 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 2905412 (mod 8388608): B = 27418909503250 (mod 79164837199872), clock 43, endpoint 97820069816 + 282429536481 z. -/
def route458 : Chain :=
  ⟨⟨27418909503250, 79164837199872⟩, 43, [], 43⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27418909503250 79164837199872 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 2905560 (mod 8388608): B = 27420306206482 (mod 79164837199872), clock 43, endpoint 10869450302 + 31381059609 z. -/
def route459 : Chain :=
  ⟨⟨27420306206482, 79164837199872⟩, 43, [], 43⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27420306206482 79164837199872 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 2905746 (mod 8388608): B = 27422061522706 (mod 79164837199872), clock 43, endpoint 32610438335 + 94143178827 z. -/
def route460 : Chain :=
  ⟨⟨27422061522706, 79164837199872⟩, 43, [], 43⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27422061522706 79164837199872 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 2905805 (mod 8388608): B = 27422618316562 (mod 79164837199872), clock 43, endpoint 10870366826 + 31381059609 z. -/
def route461 : Chain :=
  ⟨⟨27422618316562, 79164837199872⟩, 43, [], 43⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27422618316562 79164837199872 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 2906044 (mod 8388608): B = 27424873803538 (mod 79164837199872), clock 43, endpoint 293524044401 + 847288609443 z. -/
def route462 : Chain :=
  ⟨⟨27424873803538, 79164837199872⟩, 43, [], 43⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27424873803538 79164837199872 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 2906337 (mod 8388608): B = 27427638898450 (mod 79164837199872), clock 43, endpoint 32617070975 + 94143178827 z. -/
def route463 : Chain :=
  ⟨⟨27427638898450, 79164837199872⟩, 43, [], 43⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27427638898450 79164837199872 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 2906673 (mod 8388608): B = 27430809792274 (mod 79164837199872), clock 43, endpoint 3624537980 + 10460353203 z. -/
def route464 : Chain :=
  ⟨⟨27430809792274, 79164837199872⟩, 43, [], 43⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27430809792274 79164837199872 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 2906674 (mod 8388608): B = 27430819229458 (mod 79164837199872), clock 43, endpoint 10873617680 + 31381059609 z. -/
def route465 : Chain :=
  ⟨⟨27430819229458, 79164837199872⟩, 43, [], 43⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27430819229458 79164837199872 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 2906800 (mod 8388608): B = 27432008314642 (mod 79164837199872), clock 43, endpoint 880801211801 + 2541865828329 z. -/
def route466 : Chain :=
  ⟨⟨27432008314642, 79164837199872⟩, 43, [], 43⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27432008314642 79164837199872 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 2906954 (mod 8388608): B = 27433461640978 (mod 79164837199872), clock 43, endpoint 10874665136 + 31381059609 z. -/
def route467 : Chain :=
  ⟨⟨27433461640978, 79164837199872⟩, 43, [], 43⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27433461640978 79164837199872 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 2907158 (mod 8388608): B = 27435386826514 (mod 79164837199872), clock 43, endpoint 293636563607 + 847288609443 z. -/
def route468 : Chain :=
  ⟨⟨27435386826514, 79164837199872⟩, 43, [], 43⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27435386826514 79164837199872 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 2907332 (mod 8388608): B = 27437028896530 (mod 79164837199872), clock 43, endpoint 293654138420 + 847288609443 z. -/
def route469 : Chain :=
  ⟨⟨27437028896530, 79164837199872⟩, 43, [], 43⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27437028896530 79164837199872 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 2908129 (mod 8388608): B = 27444550332178 (mod 79164837199872), clock 43, endpoint 97911546383 + 282429536481 z. -/
def route470 : Chain :=
  ⟨⟨27444550332178, 79164837199872⟩, 43, [], 43⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27444550332178 79164837199872 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 2908272 (mod 8388608): B = 27445899849490 (mod 79164837199872), clock 43, endpoint 293749082813 + 847288609443 z. -/
def route471 : Chain :=
  ⟨⟨27445899849490, 79164837199872⟩, 43, [], 43⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27445899849490 79164837199872 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 2908286 (mod 8388608): B = 27446031970066 (mod 79164837199872), clock 43, endpoint 32638944098 + 94143178827 z. -/
def route472 : Chain :=
  ⟨⟨27446031970066, 79164837199872⟩, 43, [], 43⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27446031970066 79164837199872 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 2908321 (mod 8388608): B = 27446362271506 (mod 79164837199872), clock 43, endpoint 32639336894 + 94143178827 z. -/
def route473 : Chain :=
  ⟨⟨27446362271506, 79164837199872⟩, 43, [], 43⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27446362271506 79164837199872 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 2908450 (mod 8388608): B = 27447579668242 (mod 79164837199872), clock 43, endpoint 10880261543 + 31381059609 z. -/
def route474 : Chain :=
  ⟨⟨27447579668242, 79164837199872⟩, 43, [], 43⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27447579668242 79164837199872 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 2908732 (mod 8388608): B = 27450240954130 (mod 79164837199872), clock 43, endpoint 293795544962 + 847288609443 z. -/
def route475 : Chain :=
  ⟨⟨27450240954130, 79164837199872⟩, 43, [], 43⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27450240954130 79164837199872 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 2909007 (mod 8388608): B = 27452836179730 (mod 79164837199872), clock 43, endpoint 10882345232 + 31381059609 z. -/
def route476 : Chain :=
  ⟨⟨27452836179730, 79164837199872⟩, 43, [], 43⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27452836179730 79164837199872 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 2909195 (mod 8388608): B = 27454610370322 (mod 79164837199872), clock 43, endpoint 32649145571 + 94143178827 z. -/
def route477 : Chain :=
  ⟨⟨27454610370322, 79164837199872⟩, 43, [], 43⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27454610370322 79164837199872 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 2909206 (mod 8388608): B = 27454714179346 (mod 79164837199872), clock 43, endpoint 881530263533 + 2541865828329 z. -/
def route478 : Chain :=
  ⟨⟨27454714179346, 79164837199872⟩, 43, [], 43⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27454714179346 79164837199872 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 2910015 (mod 8388608): B = 27462348861202 (mod 79164837199872), clock 43, endpoint 3628705358 + 10460353203 z. -/
def route479 : Chain :=
  ⟨⟨27462348861202, 79164837199872⟩, 43, [], 43⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27462348861202 79164837199872 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 2910045 (mod 8388608): B = 27462631976722 (mod 79164837199872), clock 43, endpoint 97976054702 + 282429536481 z. -/
def route480 : Chain :=
  ⟨⟨27462631976722, 79164837199872⟩, 43, [], 43⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27462631976722 79164837199872 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 2910112 (mod 8388608): B = 27463264268050 (mod 79164837199872), clock 43, endpoint 97978310471 + 282429536481 z. -/
def route481 : Chain :=
  ⟨⟨27463264268050, 79164837199872⟩, 43, [], 43⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27463264268050 79164837199872 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 2910468 (mod 8388608): B = 27466623905554 (mod 79164837199872), clock 43, endpoint 10887810707 + 31381059609 z. -/
def route482 : Chain :=
  ⟨⟨27466623905554, 79164837199872⟩, 43, [], 43⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27466623905554 79164837199872 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 2910688 (mod 8388608): B = 27468700086034 (mod 79164837199872), clock 43, endpoint 32665901123 + 94143178827 z. -/
def route483 : Chain :=
  ⟨⟨27468700086034, 79164837199872⟩, 43, [], 43⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27468700086034 79164837199872 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 2911026 (mod 8388608): B = 27471889854226 (mod 79164837199872), clock 43, endpoint 294027249683 + 847288609443 z. -/
def route484 : Chain :=
  ⟨⟨27471889854226, 79164837199872⟩, 43, [], 43⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27471889854226 79164837199872 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 2911165 (mod 8388608): B = 27473201622802 (mod 79164837199872), clock 43, endpoint 10890418124 + 31381059609 z. -/
def route485 : Chain :=
  ⟨⟨27473201622802, 79164837199872⟩, 43, [], 43⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27473201622802 79164837199872 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 2911211 (mod 8388608): B = 27473635733266 (mod 79164837199872), clock 43, endpoint 32671770617 + 94143178827 z. -/
def route486 : Chain :=
  ⟨⟨27473635733266, 79164837199872⟩, 43, [], 43⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27473635733266 79164837199872 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 2911470 (mod 8388608): B = 27476079963922 (mod 79164837199872), clock 43, endpoint 98024031920 + 282429536481 z. -/
def route487 : Chain :=
  ⟨⟨27476079963922, 79164837199872⟩, 43, [], 43⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27476079963922 79164837199872 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 2911791 (mod 8388608): B = 27479109299986 (mod 79164837199872), clock 43, endpoint 3630919979 + 10460353203 z. -/
def route488 : Chain :=
  ⟨⟨27479109299986, 79164837199872⟩, 43, [], 43⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27479109299986 79164837199872 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 2912049 (mod 8388608): B = 27481544093458 (mod 79164837199872), clock 43, endpoint 10893725093 + 31381059609 z. -/
def route489 : Chain :=
  ⟨⟨27481544093458, 79164837199872⟩, 43, [], 43⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27481544093458 79164837199872 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 2912073 (mod 8388608): B = 27481770585874 (mod 79164837199872), clock 43, endpoint 98044333859 + 282429536481 z. -/
def route490 : Chain :=
  ⟨⟨27481770585874, 79164837199872⟩, 43, [], 43⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27481770585874 79164837199872 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 2912139 (mod 8388608): B = 27482393440018 (mod 79164837199872), clock 43, endpoint 10894061774 + 31381059609 z. -/
def route491 : Chain :=
  ⟨⟨27482393440018, 79164837199872⟩, 43, [], 43⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27482393440018 79164837199872 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 2912150 (mod 8388608): B = 27482497249042 (mod 79164837199872), clock 43, endpoint 32682308771 + 94143178827 z. -/
def route492 : Chain :=
  ⟨⟨27482497249042, 79164837199872⟩, 43, [], 43⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27482497249042 79164837199872 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 2912152 (mod 8388608): B = 27482516123410 (mod 79164837199872), clock 43, endpoint 32682331217 + 94143178827 z. -/
def route493 : Chain :=
  ⟨⟨27482516123410, 79164837199872⟩, 43, [], 43⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27482516123410 79164837199872 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 2912349 (mod 8388608): B = 27484375248658 (mod 79164837199872), clock 43, endpoint 10894847366 + 31381059609 z. -/
def route494 : Chain :=
  ⟨⟨27484375248658, 79164837199872⟩, 43, [], 43⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27484375248658 79164837199872 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 2913072 (mod 8388608): B = 27491198332690 (mod 79164837199872), clock 43, endpoint 98077968416 + 282429536481 z. -/
def route495 : Chain :=
  ⟨⟨27491198332690, 79164837199872⟩, 43, [], 43⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27491198332690 79164837199872 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 2913476 (mod 8388608): B = 27495010955026 (mod 79164837199872), clock 43, endpoint 882824133395 + 2541865828329 z. -/
def route496 : Chain :=
  ⟨⟨27495010955026, 79164837199872⟩, 43, [], 43⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27495010955026 79164837199872 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 2913750 (mod 8388608): B = 27497596743442 (mod 79164837199872), clock 43, endpoint 294302386415 + 847288609443 z. -/
def route497 : Chain :=
  ⟨⟨27497596743442, 79164837199872⟩, 43, [], 43⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27497596743442 79164837199872 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 2913810 (mod 8388608): B = 27498162974482 (mod 79164837199872), clock 43, endpoint 10900312841 + 31381059609 z. -/
def route498 : Chain :=
  ⟨⟨27498162974482, 79164837199872⟩, 43, [], 43⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27498162974482 79164837199872 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 2914044 (mod 8388608): B = 27500371275538 (mod 79164837199872), clock 43, endpoint 294332081786 + 847288609443 z. -/
def route499 : Chain :=
  ⟨⟨27500371275538, 79164837199872⟩, 43, [], 43⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27500371275538 79164837199872 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 2915039 (mod 8388608): B = 27509761273618 (mod 79164837199872), clock 43, endpoint 294432581441 + 847288609443 z. -/
def route500 : Chain :=
  ⟨⟨27509761273618, 79164837199872⟩, 43, [], 43⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27509761273618 79164837199872 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 2915072 (mod 8388608): B = 27510072700690 (mod 79164837199872), clock 43, endpoint 294435914591 + 847288609443 z. -/
def route501 : Chain :=
  ⟨⟨27510072700690, 79164837199872⟩, 43, [], 43⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27510072700690 79164837199872 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 2915179 (mod 8388608): B = 27511082479378 (mod 79164837199872), clock 43, endpoint 32716302455 + 94143178827 z. -/
def route502 : Chain :=
  ⟨⟨27511082479378, 79164837199872⟩, 43, [], 43⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27511082479378 79164837199872 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 2915369 (mod 8388608): B = 27512875544338 (mod 79164837199872), clock 43, endpoint 98155304327 + 282429536481 z. -/
def route503 : Chain :=
  ⟨⟨27512875544338, 79164837199872⟩, 43, [], 43⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27512875544338 79164837199872 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 2915898 (mod 8388608): B = 27517867814674 (mod 79164837199872), clock 43, endpoint 10908123869 + 31381059609 z. -/
def route504 : Chain :=
  ⟨⟨27517867814674, 79164837199872⟩, 43, [], 43⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27517867814674 79164837199872 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 2916146 (mod 8388608): B = 27520208236306 (mod 79164837199872), clock 43, endpoint 98181464537 + 282429536481 z. -/
def route505 : Chain :=
  ⟨⟨27520208236306, 79164837199872⟩, 43, [], 43⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27520208236306 79164837199872 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 2916189 (mod 8388608): B = 27520614035218 (mod 79164837199872), clock 43, endpoint 32727637424 + 94143178827 z. -/
def route506 : Chain :=
  ⟨⟨27520614035218, 79164837199872⟩, 43, [], 43⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27520614035218 79164837199872 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 2916274 (mod 8388608): B = 27521416195858 (mod 79164837199872), clock 43, endpoint 98185774070 + 282429536481 z. -/
def route507 : Chain :=
  ⟨⟨27521416195858, 79164837199872⟩, 43, [], 43⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27521416195858 79164837199872 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 2916620 (mod 8388608): B = 27524681461522 (mod 79164837199872), clock 43, endpoint 294592269824 + 847288609443 z. -/
def route508 : Chain :=
  ⟨⟨27524681461522, 79164837199872⟩, 43, [], 43⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27524681461522 79164837199872 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 2916676 (mod 8388608): B = 27525209943826 (mod 79164837199872), clock 43, endpoint 32733102899 + 94143178827 z. -/
def route509 : Chain :=
  ⟨⟨27525209943826, 79164837199872⟩, 43, [], 43⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27525209943826 79164837199872 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 2917082 (mod 8388608): B = 27529041440530 (mod 79164837199872), clock 43, endpoint 10912553111 + 31381059609 z. -/
def route510 : Chain :=
  ⟨⟨27529041440530, 79164837199872⟩, 43, [], 43⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27529041440530 79164837199872 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 2917362 (mod 8388608): B = 27531683852050 (mod 79164837199872), clock 43, endpoint 10913600567 + 31381059609 z. -/
def route511 : Chain :=
  ⟨⟨27531683852050, 79164837199872⟩, 43, [], 43⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27531683852050 79164837199872 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 2917364 (mod 8388608): B = 27531702726418 (mod 79164837199872), clock 43, endpoint 98222472434 + 282429536481 z. -/
def route512 : Chain :=
  ⟨⟨27531702726418, 79164837199872⟩, 43, [], 43⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27531702726418 79164837199872 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 2917674 (mod 8388608): B = 27534628253458 (mod 79164837199872), clock 43, endpoint 10914767732 + 31381059609 z. -/
def route513 : Chain :=
  ⟨⟨27534628253458, 79164837199872⟩, 43, [], 43⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27534628253458 79164837199872 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 2917755 (mod 8388608): B = 27535392665362 (mod 79164837199872), clock 43, endpoint 32745212237 + 94143178827 z. -/
def route514 : Chain :=
  ⟨⟨27535392665362, 79164837199872⟩, 43, [], 43⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27535392665362 79164837199872 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 2918049 (mod 8388608): B = 27538167197458 (mod 79164837199872), clock 43, endpoint 98245535168 + 282429536481 z. -/
def route515 : Chain :=
  ⟨⟨27538167197458, 79164837199872⟩, 43, [], 43⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27538167197458 79164837199872 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 2918130 (mod 8388608): B = 27538931609362 (mod 79164837199872), clock 43, endpoint 98248262294 + 282429536481 z. -/
def route516 : Chain :=
  ⟨⟨27538931609362, 79164837199872⟩, 43, [], 43⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27538931609362 79164837199872 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 2918138 (mod 8388608): B = 27539007106834 (mod 79164837199872), clock 43, endpoint 32749510547 + 94143178827 z. -/
def route517 : Chain :=
  ⟨⟨27539007106834, 79164837199872⟩, 43, [], 43⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27539007106834 79164837199872 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 2918460 (mod 8388608): B = 27542045880082 (mod 79164837199872), clock 43, endpoint 294778118423 + 847288609443 z. -/
def route518 : Chain :=
  ⟨⟨27542045880082, 79164837199872⟩, 43, [], 43⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27542045880082 79164837199872 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 2918753 (mod 8388608): B = 27544810974994 (mod 79164837199872), clock 43, endpoint 10918804178 + 31381059609 z. -/
def route519 : Chain :=
  ⟨⟨27544810974994, 79164837199872⟩, 43, [], 43⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27544810974994 79164837199872 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 2919001 (mod 8388608): B = 27547151396626 (mod 79164837199872), clock 43, endpoint 10919731925 + 31381059609 z. -/
def route520 : Chain :=
  ⟨⟨27547151396626, 79164837199872⟩, 43, [], 43⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27547151396626 79164837199872 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 2919163 (mod 8388608): B = 27548680220434 (mod 79164837199872), clock 43, endpoint 98283041570 + 282429536481 z. -/
def route521 : Chain :=
  ⟨⟨27548680220434, 79164837199872⟩, 43, [], 43⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27548680220434 79164837199872 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 2919651 (mod 8388608): B = 27553285566226 (mod 79164837199872), clock 43, endpoint 98299471664 + 282429536481 z. -/
def route522 : Chain :=
  ⟨⟨27553285566226, 79164837199872⟩, 43, [], 43⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27553285566226 79164837199872 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 2919810 (mod 8388608): B = 27554786078482 (mod 79164837199872), clock 43, endpoint 32768274971 + 94143178827 z. -/
def route523 : Chain :=
  ⟨⟨27554786078482, 79164837199872⟩, 43, [], 43⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27554786078482 79164837199872 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 2920087 (mod 8388608): B = 27557400178450 (mod 79164837199872), clock 43, endpoint 32771383670 + 94143178827 z. -/
def route524 : Chain :=
  ⟨⟨27557400178450, 79164837199872⟩, 43, [], 43⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27557400178450 79164837199872 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 2920610 (mod 8388608): B = 27562335825682 (mod 79164837199872), clock 43, endpoint 32777253164 + 94143178827 z. -/
def route525 : Chain :=
  ⟨⟨27562335825682, 79164837199872⟩, 43, [], 43⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27562335825682 79164837199872 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 2920816 (mod 8388608): B = 27564279885586 (mod 79164837199872), clock 43, endpoint 295016085434 + 847288609443 z. -/
def route526 : Chain :=
  ⟨⟨27564279885586, 79164837199872⟩, 43, [], 43⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27564279885586 79164837199872 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 2920851 (mod 8388608): B = 27564610187026 (mod 79164837199872), clock 43, endpoint 295019620598 + 847288609443 z. -/
def route527 : Chain :=
  ⟨⟨27564610187026, 79164837199872⟩, 43, [], 43⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27564610187026 79164837199872 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 2920955 (mod 8388608): B = 27565591654162 (mod 79164837199872), clock 43, endpoint 295030125083 + 847288609443 z. -/
def route528 : Chain :=
  ⟨⟨27565591654162, 79164837199872⟩, 43, [], 43⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27565591654162 79164837199872 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 2921167 (mod 8388608): B = 27567592337170 (mod 79164837199872), clock 43, endpoint 32783504231 + 94143178827 z. -/
def route529 : Chain :=
  ⟨⟨27567592337170, 79164837199872⟩, 43, [], 43⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27567592337170 79164837199872 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 2921666 (mod 8388608): B = 27572301491986 (mod 79164837199872), clock 43, endpoint 32789104379 + 94143178827 z. -/
def route530 : Chain :=
  ⟨⟨27572301491986, 79164837199872⟩, 43, [], 43⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27572301491986 79164837199872 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 2922038 (mod 8388608): B = 27575812124434 (mod 79164837199872), clock 43, endpoint 32793279239 + 94143178827 z. -/
def route531 : Chain :=
  ⟨⟨27575812124434, 79164837199872⟩, 43, [], 43⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27575812124434 79164837199872 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 2922128 (mod 8388608): B = 27576661470994 (mod 79164837199872), clock 43, endpoint 295148603564 + 847288609443 z. -/
def route532 : Chain :=
  ⟨⟨27576661470994, 79164837199872⟩, 43, [], 43⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27576661470994 79164837199872 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 2922176 (mod 8388608): B = 27577114455826 (mod 79164837199872), clock 43, endpoint 32794827977 + 94143178827 z. -/
def route533 : Chain :=
  ⟨⟨27577114455826, 79164837199872⟩, 43, [], 43⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27577114455826 79164837199872 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 2922313 (mod 8388608): B = 27578407350034 (mod 79164837199872), clock 43, endpoint 295167289430 + 847288609443 z. -/
def route534 : Chain :=
  ⟨⟨27578407350034, 79164837199872⟩, 43, [], 43⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27578407350034 79164837199872 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 2922409 (mod 8388608): B = 27579313319698 (mod 79164837199872), clock 43, endpoint 3644160320 + 10460353203 z. -/
def route535 : Chain :=
  ⟨⟨27579313319698, 79164837199872⟩, 43, [], 43⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27579313319698 79164837199872 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 2922516 (mod 8388608): B = 27580323098386 (mod 79164837199872), clock 43, endpoint 98395931126 + 282429536481 z. -/
def route536 : Chain :=
  ⟨⟨27580323098386, 79164837199872⟩, 43, [], 43⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27580323098386 79164837199872 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 2922610 (mod 8388608): B = 27581210193682 (mod 79164837199872), clock 43, endpoint 98399095940 + 282429536481 z. -/
def route537 : Chain :=
  ⟨⟨27581210193682, 79164837199872⟩, 43, [], 43⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27581210193682 79164837199872 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 2922612 (mod 8388608): B = 27581229068050 (mod 79164837199872), clock 43, endpoint 885592469477 + 2541865828329 z. -/
def route538 : Chain :=
  ⟨⟨27581229068050, 79164837199872⟩, 43, [], 43⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27581229068050 79164837199872 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 2922850 (mod 8388608): B = 27583475117842 (mod 79164837199872), clock 43, endpoint 32802392105 + 94143178827 z. -/
def route539 : Chain :=
  ⟨⟨27583475117842, 79164837199872⟩, 43, [], 43⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27583475117842 79164837199872 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 2923100 (mod 8388608): B = 27585834413842 (mod 79164837199872), clock 43, endpoint 98415593369 + 282429536481 z. -/
def route540 : Chain :=
  ⟨⟨27585834413842, 79164837199872⟩, 43, [], 43⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27585834413842 79164837199872 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 2923380 (mod 8388608): B = 27588476825362 (mod 79164837199872), clock 43, endpoint 295275061415 + 847288609443 z. -/
def route541 : Chain :=
  ⟨⟨27588476825362, 79164837199872⟩, 43, [], 43⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27588476825362 79164837199872 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 2923392 (mod 8388608): B = 27588590071570 (mod 79164837199872), clock 43, endpoint 295276273472 + 847288609443 z. -/
def route542 : Chain :=
  ⟨⟨27588590071570, 79164837199872⟩, 43, [], 43⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27588590071570 79164837199872 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 2923527 (mod 8388608): B = 27589864091410 (mod 79164837199872), clock 43, endpoint 10936663301 + 31381059609 z. -/
def route543 : Chain :=
  ⟨⟨27589864091410, 79164837199872⟩, 43, [], 43⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27589864091410 79164837199872 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 2924129 (mod 8388608): B = 27595545276178 (mod 79164837199872), clock 43, endpoint 32816745992 + 94143178827 z. -/
def route544 : Chain :=
  ⟨⟨27595545276178, 79164837199872⟩, 43, [], 43⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27595545276178 79164837199872 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 2924176 (mod 8388608): B = 27595988823826 (mod 79164837199872), clock 43, endpoint 98451820379 + 282429536481 z. -/
def route545 : Chain :=
  ⟨⟨27595988823826, 79164837199872⟩, 43, [], 43⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27595988823826 79164837199872 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 2924193 (mod 8388608): B = 27596149255954 (mod 79164837199872), clock 43, endpoint 295357178216 + 847288609443 z. -/
def route546 : Chain :=
  ⟨⟨27596149255954, 79164837199872⟩, 43, [], 43⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27596149255954 79164837199872 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 2924337 (mod 8388608): B = 27597508210450 (mod 79164837199872), clock 43, endpoint 3646564481 + 10460353203 z. -/
def route547 : Chain :=
  ⟨⟨27597508210450, 79164837199872⟩, 43, [], 43⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27597508210450 79164837199872 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 2924434 (mod 8388608): B = 27598423617298 (mod 79164837199872), clock 43, endpoint 10940056310 + 31381059609 z. -/
def route548 : Chain :=
  ⟨⟨27598423617298, 79164837199872⟩, 43, [], 43⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27598423617298 79164837199872 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 2924466 (mod 8388608): B = 27598725607186 (mod 79164837199872), clock 43, endpoint 98461584164 + 282429536481 z. -/
def route549 : Chain :=
  ⟨⟨27598725607186, 79164837199872⟩, 43, [], 43⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27598725607186 79164837199872 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 2924474 (mod 8388608): B = 27598801104658 (mod 79164837199872), clock 43, endpoint 32820617837 + 94143178827 z. -/
def route550 : Chain :=
  ⟨⟨27598801104658, 79164837199872⟩, 43, [], 43⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27598801104658 79164837199872 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 2924508 (mod 8388608): B = 27599121968914 (mod 79164837199872), clock 43, endpoint 32820999410 + 94143178827 z. -/
def route551 : Chain :=
  ⟨⟨27599121968914, 79164837199872⟩, 43, [], 43⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27599121968914 79164837199872 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 2925360 (mod 8388608): B = 27607162449682 (mod 79164837199872), clock 43, endpoint 98491683557 + 282429536481 z. -/
def route552 : Chain :=
  ⟨⟨27607162449682, 79164837199872⟩, 43, [], 43⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27607162449682 79164837199872 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 2925510 (mod 8388608): B = 27608578027282 (mod 79164837199872), clock 43, endpoint 98496733790 + 282429536481 z. -/
def route553 : Chain :=
  ⟨⟨27608578027282, 79164837199872⟩, 43, [], 43⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27608578027282 79164837199872 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 2926228 (mod 8388608): B = 27615353925394 (mod 79164837199872), clock 43, endpoint 295562722724 + 847288609443 z. -/
def route554 : Chain :=
  ⟨⟨27615353925394, 79164837199872⟩, 43, [], 43⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27615353925394 79164837199872 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 2927137 (mod 8388608): B = 27623932325650 (mod 79164837199872), clock 43, endpoint 98551511993 + 282429536481 z. -/
def route555 : Chain :=
  ⟨⟨27623932325650, 79164837199872⟩, 43, [], 43⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27623932325650 79164837199872 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 2927360 (mod 8388608): B = 27626036817682 (mod 79164837199872), clock 43, endpoint 2661093540128 + 7625597484987 z. -/
def route556 : Chain :=
  ⟨⟨27626036817682, 79164837199872⟩, 43, [], 43⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27626036817682 79164837199872 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 2927414 (mod 8388608): B = 27626546425618 (mod 79164837199872), clock 43, endpoint 98560838090 + 282429536481 z. -/
def route557 : Chain :=
  ⟨⟨27626546425618, 79164837199872⟩, 43, [], 43⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27626546425618 79164837199872 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 2927595 (mod 8388608): B = 27628254555922 (mod 79164837199872), clock 43, endpoint 10951881338 + 31381059609 z. -/
def route558 : Chain :=
  ⟨⟨27628254555922, 79164837199872⟩, 43, [], 43⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27628254555922 79164837199872 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 2927662 (mod 8388608): B = 27628886847250 (mod 79164837199872), clock 43, endpoint 295707563426 + 847288609443 z. -/
def route559 : Chain :=
  ⟨⟨27628886847250, 79164837199872⟩, 43, [], 43⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27628886847250 79164837199872 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 2927676 (mod 8388608): B = 27629018967826 (mod 79164837199872), clock 43, endpoint 32856553055 + 94143178827 z. -/
def route560 : Chain :=
  ⟨⟨27629018967826, 79164837199872⟩, 43, [], 43⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27629018967826 79164837199872 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 2928257 (mod 8388608): B = 27634501971730 (mod 79164837199872), clock 43, endpoint 10954357823 + 31381059609 z. -/
def route561 : Chain :=
  ⟨⟨27634501971730, 79164837199872⟩, 43, [], 43⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27634501971730 79164837199872 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 2928894 (mod 8388608): B = 27640513457938 (mod 79164837199872), clock 43, endpoint 295832001188 + 847288609443 z. -/
def route562 : Chain :=
  ⟨⟨27640513457938, 79164837199872⟩, 43, [], 43⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27640513457938 79164837199872 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 2929084 (mod 8388608): B = 27642306522898 (mod 79164837199872), clock 43, endpoint 98617064024 + 282429536481 z. -/
def route563 : Chain :=
  ⟨⟨27642306522898, 79164837199872⟩, 43, [], 43⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27642306522898 79164837199872 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 2929187 (mod 8388608): B = 27643278552850 (mod 79164837199872), clock 43, endpoint 295861595552 + 847288609443 z. -/
def route564 : Chain :=
  ⟨⟨27643278552850, 79164837199872⟩, 43, [], 43⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27643278552850 79164837199872 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 2929255 (mod 8388608): B = 27643920281362 (mod 79164837199872), clock 43, endpoint 10958091257 + 31381059609 z. -/
def route565 : Chain :=
  ⟨⟨27643920281362, 79164837199872⟩, 43, [], 43⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27643920281362 79164837199872 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 2929259 (mod 8388608): B = 27643958030098 (mod 79164837199872), clock 43, endpoint 98622955964 + 282429536481 z. -/
def route566 : Chain :=
  ⟨⟨27643958030098, 79164837199872⟩, 43, [], 43⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27643958030098 79164837199872 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 2929312 (mod 8388608): B = 27644458200850 (mod 79164837199872), clock 43, endpoint 32874913460 + 94143178827 z. -/
def route567 : Chain :=
  ⟨⟨27644458200850, 79164837199872⟩, 43, [], 43⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27644458200850 79164837199872 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 2929370 (mod 8388608): B = 27645005557522 (mod 79164837199872), clock 43, endpoint 3652840487 + 10460353203 z. -/
def route568 : Chain :=
  ⟨⟨27645005557522, 79164837199872⟩, 43, [], 43⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27645005557522 79164837199872 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 2929371 (mod 8388608): B = 27645014994706 (mod 79164837199872), clock 43, endpoint 10958525201 + 31381059609 z. -/
def route569 : Chain :=
  ⟨⟨27645014994706, 79164837199872⟩, 43, [], 43⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27645014994706 79164837199872 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 2929522 (mod 8388608): B = 27646440009490 (mod 79164837199872), clock 43, endpoint 32877270236 + 94143178827 z. -/
def route570 : Chain :=
  ⟨⟨27646440009490, 79164837199872⟩, 43, [], 43⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27646440009490 79164837199872 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 2929780 (mod 8388608): B = 27648874802962 (mod 79164837199872), clock 43, endpoint 98640497108 + 282429536481 z. -/
def route571 : Chain :=
  ⟨⟨27648874802962, 79164837199872⟩, 43, [], 43⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27648874802962 79164837199872 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 2930689 (mod 8388608): B = 27657453203218 (mod 79164837199872), clock 43, endpoint 98671101527 + 282429536481 z. -/
def route572 : Chain :=
  ⟨⟨27657453203218, 79164837199872⟩, 43, [], 43⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27657453203218 79164837199872 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 2930807 (mod 8388608): B = 27658566790930 (mod 79164837199872), clock 43, endpoint 296025223124 + 847288609443 z. -/
def route573 : Chain :=
  ⟨⟨27658566790930, 79164837199872⟩, 43, [], 43⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27658566790930 79164837199872 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 2930902 (mod 8388608): B = 27659463323410 (mod 79164837199872), clock 43, endpoint 10964252540 + 31381059609 z. -/
def route574 : Chain :=
  ⟨⟨27659463323410, 79164837199872⟩, 43, [], 43⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27659463323410 79164837199872 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 2931088 (mod 8388608): B = 27661218639634 (mod 79164837199872), clock 43, endpoint 32894845049 + 94143178827 z. -/
def route575 : Chain :=
  ⟨⟨27661218639634, 79164837199872⟩, 43, [], 43⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27661218639634 79164837199872 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 2931312 (mod 8388608): B = 27663332568850 (mod 79164837199872), clock 43, endpoint 98692076828 + 282429536481 z. -/
def route576 : Chain :=
  ⟨⟨27663332568850, 79164837199872⟩, 43, [], 43⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27663332568850 79164837199872 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 2931347 (mod 8388608): B = 27663662870290 (mod 79164837199872), clock 43, endpoint 98693255216 + 282429536481 z. -/
def route577 : Chain :=
  ⟨⟨27663662870290, 79164837199872⟩, 43, [], 43⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27663662870290 79164837199872 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 2931645 (mod 8388608): B = 27666475151122 (mod 79164837199872), clock 43, endpoint 32901096116 + 94143178827 z. -/
def route578 : Chain :=
  ⟨⟨27666475151122, 79164837199872⟩, 43, [], 43⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27666475151122 79164837199872 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 2931815 (mod 8388608): B = 27668079472402 (mod 79164837199872), clock 43, endpoint 10967667995 + 31381059609 z. -/
def route579 : Chain :=
  ⟨⟨27668079472402, 79164837199872⟩, 43, [], 43⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27668079472402 79164837199872 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 2932691 (mod 8388608): B = 27676346445586 (mod 79164837199872), clock 43, endpoint 32912835104 + 94143178827 z. -/
def route580 : Chain :=
  ⟨⟨27676346445586, 79164837199872⟩, 43, [], 43⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27676346445586 79164837199872 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 2932971 (mod 8388608): B = 27678988857106 (mod 79164837199872), clock 43, endpoint 32915977472 + 94143178827 z. -/
def route581 : Chain :=
  ⟨⟨27678988857106, 79164837199872⟩, 43, [], 43⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27678988857106 79164837199872 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 2933020 (mod 8388608): B = 27679451279122 (mod 79164837199872), clock 43, endpoint 296248746464 + 847288609443 z. -/
def route582 : Chain :=
  ⟨⟨27679451279122, 79164837199872⟩, 43, [], 43⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27679451279122 79164837199872 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 2933178 (mod 8388608): B = 27680942354194 (mod 79164837199872), clock 43, endpoint 32918300579 + 94143178827 z. -/
def route583 : Chain :=
  ⟨⟨27680942354194, 79164837199872⟩, 43, [], 43⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27680942354194 79164837199872 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 2933665 (mod 8388608): B = 27685538262802 (mod 79164837199872), clock 43, endpoint 32923766054 + 94143178827 z. -/
def route584 : Chain :=
  ⟨⟨27685538262802, 79164837199872⟩, 43, [], 43⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27685538262802 79164837199872 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 2933750 (mod 8388608): B = 27686340423442 (mod 79164837199872), clock 43, endpoint 296322479876 + 847288609443 z. -/
def route585 : Chain :=
  ⟨⟨27686340423442, 79164837199872⟩, 43, [], 43⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27686340423442 79164837199872 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 2933838 (mod 8388608): B = 27687170895634 (mod 79164837199872), clock 43, endpoint 32925707588 + 94143178827 z. -/
def route586 : Chain :=
  ⟨⟨27687170895634, 79164837199872⟩, 43, [], 43⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27687170895634 79164837199872 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 2934294 (mod 8388608): B = 27691474251538 (mod 79164837199872), clock 43, endpoint 98792475473 + 282429536481 z. -/
def route587 : Chain :=
  ⟨⟨27691474251538, 79164837199872⟩, 43, [], 43⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27691474251538 79164837199872 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 2934360 (mod 8388608): B = 27692097105682 (mod 79164837199872), clock 43, endpoint 32931565859 + 94143178827 z. -/
def route588 : Chain :=
  ⟨⟨27692097105682, 79164837199872⟩, 43, [], 43⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27692097105682 79164837199872 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 2934770 (mod 8388608): B = 27695966351122 (mod 79164837199872), clock 43, endpoint 98808501548 + 282429536481 z. -/
def route589 : Chain :=
  ⟨⟨27695966351122, 79164837199872⟩, 43, [], 43⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27695966351122 79164837199872 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 2935126 (mod 8388608): B = 27699325988626 (mod 79164837199872), clock 43, endpoint 32940162479 + 94143178827 z. -/
def route590 : Chain :=
  ⟨⟨27699325988626, 79164837199872⟩, 43, [], 43⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27699325988626 79164837199872 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 2935640 (mod 8388608): B = 27704176701202 (mod 79164837199872), clock 43, endpoint 98837792903 + 282429536481 z. -/
def route591 : Chain :=
  ⟨⟨27704176701202, 79164837199872⟩, 43, [], 43⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27704176701202 79164837199872 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 2935915 (mod 8388608): B = 27706771926802 (mod 79164837199872), clock 43, endpoint 10983005741 + 31381059609 z. -/
def route592 : Chain :=
  ⟨⟨27706771926802, 79164837199872⟩, 43, [], 43⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27706771926802 79164837199872 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 2936031 (mod 8388608): B = 27707866640146 (mod 79164837199872), clock 43, endpoint 32950319060 + 94143178827 z. -/
def route593 : Chain :=
  ⟨⟨27707866640146, 79164837199872⟩, 43, [], 43⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27707866640146 79164837199872 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 2936113 (mod 8388608): B = 27708640489234 (mod 79164837199872), clock 43, endpoint 32951239325 + 94143178827 z. -/
def route594 : Chain :=
  ⟨⟨27708640489234, 79164837199872⟩, 43, [], 43⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27708640489234 79164837199872 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 2936125 (mod 8388608): B = 27708753735442 (mod 79164837199872), clock 43, endpoint 10983791333 + 31381059609 z. -/
def route595 : Chain :=
  ⟨⟨27708753735442, 79164837199872⟩, 43, [], 43⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27708753735442 79164837199872 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 2937075 (mod 8388608): B = 27717719060242 (mod 79164837199872), clock 43, endpoint 32962035602 + 94143178827 z. -/
def route596 : Chain :=
  ⟨⟨27717719060242, 79164837199872⟩, 43, [], 43⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27717719060242 79164837199872 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 2937144 (mod 8388608): B = 27718370225938 (mod 79164837199872), clock 43, endpoint 296665289741 + 847288609443 z. -/
def route597 : Chain :=
  ⟨⟨27718370225938, 79164837199872⟩, 43, [], 43⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27718370225938 79164837199872 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 2937309 (mod 8388608): B = 27719927361298 (mod 79164837199872), clock 43, endpoint 10988220575 + 31381059609 z. -/
def route598 : Chain :=
  ⟨⟨27719927361298, 79164837199872⟩, 43, [], 43⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27719927361298 79164837199872 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 2937462 (mod 8388608): B = 27721371250450 (mod 79164837199872), clock 43, endpoint 98899136408 + 282429536481 z. -/
def route599 : Chain :=
  ⟨⟨27721371250450, 79164837199872⟩, 43, [], 43⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27721371250450 79164837199872 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 2937725 (mod 8388608): B = 27723853229842 (mod 79164837199872), clock 43, endpoint 3663258932 + 10460353203 z. -/
def route600 : Chain :=
  ⟨⟨27723853229842, 79164837199872⟩, 43, [], 43⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27723853229842 79164837199872 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 2939667 (mod 8388608): B = 27742180241170 (mod 79164837199872), clock 43, endpoint 98973374843 + 282429536481 z. -/
def route601 : Chain :=
  ⟨⟨27742180241170, 79164837199872⟩, 43, [], 43⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27742180241170 79164837199872 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 2939702 (mod 8388608): B = 27742510542610 (mod 79164837199872), clock 43, endpoint 98974553231 + 282429536481 z. -/
def route602 : Chain :=
  ⟨⟨27742510542610, 79164837199872⟩, 43, [], 43⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27742510542610 79164837199872 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 2940303 (mod 8388608): B = 27748182290194 (mod 79164837199872), clock 43, endpoint 3666473624 + 10460353203 z. -/
def route603 : Chain :=
  ⟨⟨27748182290194, 79164837199872⟩, 43, [], 43⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27748182290194 79164837199872 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 2940505 (mod 8388608): B = 27750088601362 (mod 79164837199872), clock 43, endpoint 99001588817 + 282429536481 z. -/
def route604 : Chain :=
  ⟨⟨27750088601362, 79164837199872⟩, 43, [], 43⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27750088601362 79164837199872 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 2940556 (mod 8388608): B = 27750569897746 (mod 79164837199872), clock 43, endpoint 33001101965 + 94143178827 z. -/
def route605 : Chain :=
  ⟨⟨27750569897746, 79164837199872⟩, 43, [], 43⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27750569897746 79164837199872 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 2940626 (mod 8388608): B = 27751230500626 (mod 79164837199872), clock 43, endpoint 33001887557 + 94143178827 z. -/
def route606 : Chain :=
  ⟨⟨27751230500626, 79164837199872⟩, 43, [], 43⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27751230500626 79164837199872 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 2940676 (mod 8388608): B = 27751702359826 (mod 79164837199872), clock 43, endpoint 99007346081 + 282429536481 z. -/
def route607 : Chain :=
  ⟨⟨27751702359826, 79164837199872⟩, 43, [], 43⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27751702359826 79164837199872 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 2940827 (mod 8388608): B = 27753127374610 (mod 79164837199872), clock 43, endpoint 99012429983 + 282429536481 z. -/
def route608 : Chain :=
  ⟨⟨27753127374610, 79164837199872⟩, 43, [], 43⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27753127374610 79164837199872 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 2940858 (mod 8388608): B = 27753419927314 (mod 79164837199872), clock 43, endpoint 11001497078 + 31381059609 z. -/
def route609 : Chain :=
  ⟨⟨27753419927314, 79164837199872⟩, 43, [], 43⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27753419927314 79164837199872 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 2941698 (mod 8388608): B = 27761347161874 (mod 79164837199872), clock 43, endpoint 11004639446 + 31381059609 z. -/
def route610 : Chain :=
  ⟨⟨27761347161874, 79164837199872⟩, 43, [], 43⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27761347161874 79164837199872 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 2941894 (mod 8388608): B = 27763196849938 (mod 79164837199872), clock 43, endpoint 891435185804 + 2541865828329 z. -/
def route611 : Chain :=
  ⟨⟨27763196849938, 79164837199872⟩, 43, [], 43⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27763196849938 79164837199872 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 2941895 (mod 8388608): B = 27763206287122 (mod 79164837199872), clock 43, endpoint 99048387647 + 282429536481 z. -/
def route612 : Chain :=
  ⟨⟨27763206287122, 79164837199872⟩, 43, [], 43⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27763206287122 79164837199872 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 2942322 (mod 8388608): B = 27767235964690 (mod 79164837199872), clock 43, endpoint 11006973776 + 31381059609 z. -/
def route613 : Chain :=
  ⟨⟨27767235964690, 79164837199872⟩, 43, [], 43⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27767235964690 79164837199872 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 2942418 (mod 8388608): B = 27768141934354 (mod 79164837199872), clock 43, endpoint 99065996129 + 282429536481 z. -/
def route614 : Chain :=
  ⟨⟨27768141934354, 79164837199872⟩, 43, [], 43⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27768141934354 79164837199872 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 2943390 (mod 8388608): B = 27777314877202 (mod 79164837199872), clock 43, endpoint 297296164925 + 847288609443 z. -/
def route615 : Chain :=
  ⟨⟨27777314877202, 79164837199872⟩, 43, [], 43⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27777314877202 79164837199872 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 2943536 (mod 8388608): B = 27778692706066 (mod 79164837199872), clock 43, endpoint 297310911608 + 847288609443 z. -/
def route616 : Chain :=
  ⟨⟨27778692706066, 79164837199872⟩, 43, [], 43⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27778692706066 79164837199872 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 2943602 (mod 8388608): B = 27779315560210 (mod 79164837199872), clock 43, endpoint 99105859307 + 282429536481 z. -/
def route617 : Chain :=
  ⟨⟨27779315560210, 79164837199872⟩, 43, [], 43⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27779315560210 79164837199872 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 2943645 (mod 8388608): B = 27779721359122 (mod 79164837199872), clock 43, endpoint 3670641002 + 10460353203 z. -/
def route618 : Chain :=
  ⟨⟨27779721359122, 79164837199872⟩, 43, [], 43⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27779721359122 79164837199872 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 2943855 (mod 8388608): B = 27781703167762 (mod 79164837199872), clock 43, endpoint 3670902866 + 10460353203 z. -/
def route619 : Chain :=
  ⟨⟨27781703167762, 79164837199872⟩, 43, [], 43⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27781703167762 79164837199872 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 2944123 (mod 8388608): B = 27784232333074 (mod 79164837199872), clock 43, endpoint 99123400451 + 282429536481 z. -/
def route620 : Chain :=
  ⟨⟨27784232333074, 79164837199872⟩, 43, [], 43⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27784232333074 79164837199872 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 2944900 (mod 8388608): B = 27791565025042 (mod 79164837199872), clock 43, endpoint 99149560661 + 282429536481 z. -/
def route621 : Chain :=
  ⟨⟨27791565025042, 79164837199872⟩, 43, [], 43⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27791565025042 79164837199872 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 2944978 (mod 8388608): B = 27792301125394 (mod 79164837199872), clock 43, endpoint 33050728928 + 94143178827 z. -/
def route622 : Chain :=
  ⟨⟨27792301125394, 79164837199872⟩, 43, [], 43⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27792301125394 79164837199872 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 2945010 (mod 8388608): B = 27792603115282 (mod 79164837199872), clock 43, endpoint 297459792497 + 847288609443 z. -/
def route623 : Chain :=
  ⟨⟨27792603115282, 79164837199872⟩, 43, [], 43⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27792603115282 79164837199872 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 2945631 (mod 8388608): B = 27798463606546 (mod 79164837199872), clock 43, endpoint 3673117487 + 10460353203 z. -/
def route624 : Chain :=
  ⟨⟨27798463606546, 79164837199872⟩, 43, [], 43⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27798463606546 79164837199872 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 2945655 (mod 8388608): B = 27798690098962 (mod 79164837199872), clock 43, endpoint 99174980171 + 282429536481 z. -/
def route625 : Chain :=
  ⟨⟨27798690098962, 79164837199872⟩, 43, [], 43⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27798690098962 79164837199872 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 2945814 (mod 8388608): B = 27800190611218 (mod 79164837199872), clock 43, endpoint 33060111140 + 94143178827 z. -/
def route626 : Chain :=
  ⟨⟨27800190611218, 79164837199872⟩, 43, [], 43⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27800190611218 79164837199872 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 2945828 (mod 8388608): B = 27800322731794 (mod 79164837199872), clock 43, endpoint 99180804773 + 282429536481 z. -/
def route627 : Chain :=
  ⟨⟨27800322731794, 79164837199872⟩, 43, [], 43⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27800322731794 79164837199872 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 2945886 (mod 8388608): B = 27800870088466 (mod 79164837199872), clock 43, endpoint 99182757530 + 282429536481 z. -/
def route628 : Chain :=
  ⟨⟨27800870088466, 79164837199872⟩, 43, [], 43⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27800870088466 79164837199872 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 2946151 (mod 8388608): B = 27803370942226 (mod 79164837199872), clock 43, endpoint 11021297735 + 31381059609 z. -/
def route629 : Chain :=
  ⟨⟨27803370942226, 79164837199872⟩, 43, [], 43⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27803370942226 79164837199872 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 2946578 (mod 8388608): B = 27807400619794 (mod 79164837199872), clock 43, endpoint 297618167828 + 847288609443 z. -/
def route630 : Chain :=
  ⟨⟨27807400619794, 79164837199872⟩, 43, [], 43⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27807400619794 79164837199872 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 2946606 (mod 8388608): B = 27807664860946 (mod 79164837199872), clock 43, endpoint 99206998652 + 282429536481 z. -/
def route631 : Chain :=
  ⟨⟨27807664860946, 79164837199872⟩, 43, [], 43⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27807664860946 79164837199872 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 2946614 (mod 8388608): B = 27807740358418 (mod 79164837199872), clock 43, endpoint 33069089333 + 94143178827 z. -/
def route632 : Chain :=
  ⟨⟨27807740358418, 79164837199872⟩, 43, [], 43⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27807740358418 79164837199872 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 2946815 (mod 8388608): B = 27809637232402 (mod 79164837199872), clock 43, endpoint 99214035311 + 282429536481 z. -/
def route633 : Chain :=
  ⟨⟨27809637232402, 79164837199872⟩, 43, [], 43⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27809637232402 79164837199872 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 2946839 (mod 8388608): B = 27809863724818 (mod 79164837199872), clock 43, endpoint 99214843349 + 282429536481 z. -/
def route634 : Chain :=
  ⟨⟨27809863724818, 79164837199872⟩, 43, [], 43⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27809863724818 79164837199872 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 2947196 (mod 8388608): B = 27813232799506 (mod 79164837199872), clock 43, endpoint 297680588711 + 847288609443 z. -/
def route635 : Chain :=
  ⟨⟨27813232799506, 79164837199872⟩, 43, [], 43⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27813232799506 79164837199872 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 2947203 (mod 8388608): B = 27813298859794 (mod 79164837199872), clock 43, endpoint 297681295745 + 847288609443 z. -/
def route636 : Chain :=
  ⟨⟨27813298859794, 79164837199872⟩, 43, [], 43⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27813298859794 79164837199872 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 2947303 (mod 8388608): B = 27814242578194 (mod 79164837199872), clock 43, endpoint 11025607268 + 31381059609 z. -/
def route637 : Chain :=
  ⟨⟨27814242578194, 79164837199872⟩, 43, [], 43⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27814242578194 79164837199872 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 2947730 (mod 8388608): B = 27818272255762 (mod 79164837199872), clock 43, endpoint 33081613913 + 94143178827 z. -/
def route638 : Chain :=
  ⟨⟨27818272255762, 79164837199872⟩, 43, [], 43⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27818272255762 79164837199872 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 2947835 (mod 8388608): B = 27819263160082 (mod 79164837199872), clock 43, endpoint 893235392093 + 2541865828329 z. -/
def route639 : Chain :=
  ⟨⟨27819263160082, 79164837199872⟩, 43, [], 43⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27819263160082 79164837199872 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 2947860 (mod 8388608): B = 27819499089682 (mod 79164837199872), clock 43, endpoint 297747655814 + 847288609443 z. -/
def route640 : Chain :=
  ⟨⟨27819499089682, 79164837199872⟩, 43, [], 43⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27819499089682 79164837199872 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 2947987 (mod 8388608): B = 27820697612050 (mod 79164837199872), clock 43, endpoint 99253494470 + 282429536481 z. -/
def route641 : Chain :=
  ⟨⟨27820697612050, 79164837199872⟩, 43, [], 43⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27820697612050 79164837199872 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 2948023 (mod 8388608): B = 27821037350674 (mod 79164837199872), clock 43, endpoint 99254706527 + 282429536481 z. -/
def route642 : Chain :=
  ⟨⟨27821037350674, 79164837199872⟩, 43, [], 43⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27821037350674 79164837199872 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 2948951 (mod 8388608): B = 27829795057426 (mod 79164837199872), clock 43, endpoint 297857851913 + 847288609443 z. -/
def route643 : Chain :=
  ⟨⟨27829795057426, 79164837199872⟩, 43, [], 43⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27829795057426 79164837199872 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 2949102 (mod 8388608): B = 27831220072210 (mod 79164837199872), clock 43, endpoint 99291034541 + 282429536481 z. -/
def route644 : Chain :=
  ⟨⟨27831220072210, 79164837199872⟩, 43, [], 43⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27831220072210 79164837199872 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 2949495 (mod 8388608): B = 27834928885522 (mod 79164837199872), clock 43, endpoint 99304266152 + 282429536481 z. -/
def route645 : Chain :=
  ⟨⟨27834928885522, 79164837199872⟩, 43, [], 43⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27834928885522 79164837199872 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 2949723 (mod 8388608): B = 27837080563474 (mod 79164837199872), clock 43, endpoint 33103980836 + 94143178827 z. -/
def route646 : Chain :=
  ⟨⟨27837080563474, 79164837199872⟩, 43, [], 43⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27837080563474 79164837199872 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 2950270 (mod 8388608): B = 27842242703122 (mod 79164837199872), clock 43, endpoint 297991077077 + 847288609443 z. -/
def route647 : Chain :=
  ⟨⟨27842242703122, 79164837199872⟩, 43, [], 43⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27842242703122 79164837199872 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 2950489 (mod 8388608): B = 27844309446418 (mod 79164837199872), clock 43, endpoint 33112577456 + 94143178827 z. -/
def route648 : Chain :=
  ⟨⟨27844309446418, 79164837199872⟩, 43, [], 43⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27844309446418 79164837199872 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 2950510 (mod 8388608): B = 27844507627282 (mod 79164837199872), clock 43, endpoint 298015318199 + 847288609443 z. -/
def route649 : Chain :=
  ⟨⟨27844507627282, 79164837199872⟩, 43, [], 43⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27844507627282 79164837199872 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 2950547 (mod 8388608): B = 27844856803090 (mod 79164837199872), clock 43, endpoint 33113228375 + 94143178827 z. -/
def route650 : Chain :=
  ⟨⟨27844856803090, 79164837199872⟩, 43, [], 43⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27844856803090 79164837199872 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 2950596 (mod 8388608): B = 27845319225106 (mod 79164837199872), clock 43, endpoint 298024004600 + 847288609443 z. -/
def route651 : Chain :=
  ⟨⟨27845319225106, 79164837199872⟩, 43, [], 43⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27845319225106 79164837199872 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 2950606 (mod 8388608): B = 27845413596946 (mod 79164837199872), clock 43, endpoint 3679321169 + 10460353203 z. -/
def route652 : Chain :=
  ⟨⟨27845413596946, 79164837199872⟩, 43, [], 43⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27845413596946 79164837199872 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 2950926 (mod 8388608): B = 27848433495826 (mod 79164837199872), clock 43, endpoint 99352445381 + 282429536481 z. -/
def route653 : Chain :=
  ⟨⟨27848433495826, 79164837199872⟩, 43, [], 43⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27848433495826 79164837199872 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 2951696 (mod 8388608): B = 27855700127506 (mod 79164837199872), clock 43, endpoint 33126123305 + 94143178827 z. -/
def route654 : Chain :=
  ⟨⟨27855700127506, 79164837199872⟩, 43, [], 43⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27855700127506 79164837199872 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 2951856 (mod 8388608): B = 27857210076946 (mod 79164837199872), clock 43, endpoint 298151270489 + 847288609443 z. -/
def route655 : Chain :=
  ⟨⟨27857210076946, 79164837199872⟩, 43, [], 43⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27857210076946 79164837199872 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 2952408 (mod 8388608): B = 27862419402514 (mod 79164837199872), clock 43, endpoint 99402341690 + 282429536481 z. -/
def route656 : Chain :=
  ⟨⟨27862419402514, 79164837199872⟩, 43, [], 43⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27862419402514 79164837199872 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 2952566 (mod 8388608): B = 27863910477586 (mod 79164837199872), clock 43, endpoint 33135887090 + 94143178827 z. -/
def route657 : Chain :=
  ⟨⟨27863910477586, 79164837199872⟩, 43, [], 43⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27863910477586 79164837199872 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 2952628 (mod 8388608): B = 27864495582994 (mod 79164837199872), clock 43, endpoint 99409748699 + 282429536481 z. -/
def route658 : Chain :=
  ⟨⟨27864495582994, 79164837199872⟩, 43, [], 43⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27864495582994 79164837199872 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 2952976 (mod 8388608): B = 27867779723026 (mod 79164837199872), clock 43, endpoint 99421465241 + 282429536481 z. -/
def route659 : Chain :=
  ⟨⟨27867779723026, 79164837199872⟩, 43, [], 43⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27867779723026 79164837199872 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 2953176 (mod 8388608): B = 27869667159826 (mod 79164837199872), clock 43, endpoint 99428198888 + 282429536481 z. -/
def route660 : Chain :=
  ⟨⟨27869667159826, 79164837199872⟩, 43, [], 43⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27869667159826 79164837199872 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 2953348 (mod 8388608): B = 27871290355474 (mod 79164837199872), clock 43, endpoint 99433989821 + 282429536481 z. -/
def route661 : Chain :=
  ⟨⟨27871290355474, 79164837199872⟩, 43, [], 43⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27871290355474 79164837199872 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 2953372 (mod 8388608): B = 27871516847890 (mod 79164837199872), clock 43, endpoint 298304393573 + 847288609443 z. -/
def route662 : Chain :=
  ⟨⟨27871516847890, 79164837199872⟩, 43, [], 43⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27871516847890 79164837199872 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 2953615 (mod 8388608): B = 27873810083602 (mod 79164837199872), clock 43, endpoint 33147659747 + 94143178827 z. -/
def route663 : Chain :=
  ⟨⟨27873810083602, 79164837199872⟩, 43, [], 43⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27873810083602 79164837199872 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 2955012 (mod 8388608): B = 27886993829650 (mod 79164837199872), clock 43, endpoint 298470041237 + 847288609443 z. -/
def route664 : Chain :=
  ⟨⟨27886993829650, 79164837199872⟩, 43, [], 43⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27886993829650 79164837199872 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 2955194 (mod 8388608): B = 27888711397138 (mod 79164837199872), clock 43, endpoint 99496141364 + 282429536481 z. -/
def route665 : Chain :=
  ⟨⟨27888711397138, 79164837199872⟩, 43, [], 43⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27888711397138 79164837199872 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 2955738 (mod 8388608): B = 27893845225234 (mod 79164837199872), clock 43, endpoint 99514456877 + 282429536481 z. -/
def route666 : Chain :=
  ⟨⟨27893845225234, 79164837199872⟩, 43, [], 43⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27893845225234 79164837199872 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 2955774 (mod 8388608): B = 27894184963858 (mod 79164837199872), clock 43, endpoint 298547006798 + 847288609443 z. -/
def route667 : Chain :=
  ⟨⟨27894184963858, 79164837199872⟩, 43, [], 43⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27894184963858 79164837199872 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 2956249 (mod 8388608): B = 27898667626258 (mod 79164837199872), clock 43, endpoint 3686357828 + 10460353203 z. -/
def route668 : Chain :=
  ⟨⟨27898667626258, 79164837199872⟩, 43, [], 43⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27898667626258 79164837199872 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 2957119 (mod 8388608): B = 27906877976338 (mod 79164837199872), clock 43, endpoint 11062328078 + 31381059609 z. -/
def route669 : Chain :=
  ⟨⟨27906877976338, 79164837199872⟩, 43, [], 43⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27906877976338 79164837199872 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 2957182 (mod 8388608): B = 27907472518930 (mod 79164837199872), clock 43, endpoint 298689221378 + 847288609443 z. -/
def route670 : Chain :=
  ⟨⟨27907472518930, 79164837199872⟩, 43, [], 43⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27907472518930 79164837199872 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 2957943 (mod 8388608): B = 27914654215954 (mod 79164837199872), clock 43, endpoint 99588695312 + 282429536481 z. -/
def route671 : Chain :=
  ⟨⟨27914654215954, 79164837199872⟩, 43, [], 43⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27914654215954 79164837199872 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 2957995 (mod 8388608): B = 27915144949522 (mod 79164837199872), clock 43, endpoint 298771338179 + 847288609443 z. -/
def route672 : Chain :=
  ⟨⟨27915144949522, 79164837199872⟩, 43, [], 43⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27915144949522 79164837199872 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 2958125 (mod 8388608): B = 27916371783442 (mod 79164837199872), clock 43, endpoint 11066091437 + 31381059609 z. -/
def route673 : Chain :=
  ⟨⟨27916371783442, 79164837199872⟩, 43, [], 43⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27916371783442 79164837199872 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 2958625 (mod 8388608): B = 27921090375442 (mod 79164837199872), clock 43, endpoint 33203885681 + 94143178827 z. -/
def route674 : Chain :=
  ⟨⟨27921090375442, 79164837199872⟩, 43, [], 43⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27921090375442 79164837199872 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 2958781 (mod 8388608): B = 27922562576146 (mod 79164837199872), clock 43, endpoint 99616909286 + 282429536481 z. -/
def route675 : Chain :=
  ⟨⟨27922562576146, 79164837199872⟩, 43, [], 43⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27922562576146 79164837199872 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 2958927 (mod 8388608): B = 27923940405010 (mod 79164837199872), clock 43, endpoint 11069091650 + 31381059609 z. -/
def route676 : Chain :=
  ⟨⟨27923940405010, 79164837199872⟩, 43, [], 43⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27923940405010 79164837199872 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 2959058 (mod 8388608): B = 27925176676114 (mod 79164837199872), clock 43, endpoint 99626235383 + 282429536481 z. -/
def route677 : Chain :=
  ⟨⟨27925176676114, 79164837199872⟩, 43, [], 43⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27925176676114 79164837199872 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 2959380 (mod 8388608): B = 27928215449362 (mod 79164837199872), clock 43, endpoint 298911229649 + 847288609443 z. -/
def route678 : Chain :=
  ⟨⟨27928215449362, 79164837199872⟩, 43, [], 43⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27928215449362 79164837199872 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 2959464 (mod 8388608): B = 27929008172818 (mod 79164837199872), clock 43, endpoint 298919714042 + 847288609443 z. -/
def route679 : Chain :=
  ⟨⟨27929008172818, 79164837199872⟩, 43, [], 43⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27929008172818 79164837199872 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 2959486 (mod 8388608): B = 27929215790866 (mod 79164837199872), clock 43, endpoint 99640645382 + 282429536481 z. -/
def route680 : Chain :=
  ⟨⟨27929215790866, 79164837199872⟩, 43, [], 43⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27929215790866 79164837199872 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 2959649 (mod 8388608): B = 27930754051858 (mod 79164837199872), clock 43, endpoint 99646133303 + 282429536481 z. -/
def route681 : Chain :=
  ⟨⟨27930754051858, 79164837199872⟩, 43, [], 43⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27930754051858 79164837199872 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 2960019 (mod 8388608): B = 27934245809938 (mod 79164837199872), clock 43, endpoint 896927314907 + 2541865828329 z. -/
def route682 : Chain :=
  ⟨⟨27934245809938, 79164837199872⟩, 43, [], 43⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27934245809938 79164837199872 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 2960207 (mod 8388608): B = 27936020000530 (mod 79164837199872), clock 43, endpoint 99664920173 + 282429536481 z. -/
def route683 : Chain :=
  ⟨⟨27936020000530, 79164837199872⟩, 43, [], 43⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27936020000530 79164837199872 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 2960240 (mod 8388608): B = 27936331427602 (mod 79164837199872), clock 43, endpoint 99666031223 + 282429536481 z. -/
def route684 : Chain :=
  ⟨⟨27936331427602, 79164837199872⟩, 43, [], 43⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27936331427602 79164837199872 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 2960366 (mod 8388608): B = 27937520512786 (mod 79164837199872), clock 43, endpoint 33223424474 + 94143178827 z. -/
def route685 : Chain :=
  ⟨⟨27937520512786, 79164837199872⟩, 43, [], 43⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27937520512786 79164837199872 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 2961025 (mod 8388608): B = 27943739617042 (mod 79164837199872), clock 43, endpoint 299077382342 + 847288609443 z. -/
def route686 : Chain :=
  ⟨⟨27943739617042, 79164837199872⟩, 43, [], 43⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27943739617042 79164837199872 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 2961095 (mod 8388608): B = 27944400219922 (mod 79164837199872), clock 43, endpoint 33231605852 + 94143178827 z. -/
def route687 : Chain :=
  ⟨⟨27944400219922, 79164837199872⟩, 43, [], 43⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27944400219922 79164837199872 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 2961888 (mod 8388608): B = 27951883906834 (mod 79164837199872), clock 43, endpoint 99721516457 + 282429536481 z. -/
def route688 : Chain :=
  ⟨⟨27951883906834, 79164837199872⟩, 43, [], 43⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27951883906834 79164837199872 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 2962097 (mod 8388608): B = 27953856278290 (mod 79164837199872), clock 43, endpoint 1231216706 + 3486784401 z. -/
def route689 : Chain :=
  ⟨⟨27953856278290, 79164837199872⟩, 43, [], 43⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27953856278290 79164837199872 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 2962457 (mod 8388608): B = 27957253664530 (mod 79164837199872), clock 43, endpoint 33246891227 + 94143178827 z. -/
def route690 : Chain :=
  ⟨⟨27957253664530, 79164837199872⟩, 43, [], 43⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27957253664530 79164837199872 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 2962697 (mod 8388608): B = 27959518588690 (mod 79164837199872), clock 43, endpoint 33249584684 + 94143178827 z. -/
def route691 : Chain :=
  ⟨⟨27959518588690, 79164837199872⟩, 43, [], 43⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27959518588690 79164837199872 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 2963151 (mod 8388608): B = 27963803070226 (mod 79164837199872), clock 43, endpoint 33254679809 + 94143178827 z. -/
def route692 : Chain :=
  ⟨⟨27963803070226, 79164837199872⟩, 43, [], 43⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27963803070226 79164837199872 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 2963741 (mod 8388608): B = 27969371008786 (mod 79164837199872), clock 43, endpoint 33261301226 + 94143178827 z. -/
def route693 : Chain :=
  ⟨⟨27969371008786, 79164837199872⟩, 43, [], 43⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27969371008786 79164837199872 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 2964151 (mod 8388608): B = 27973240254226 (mod 79164837199872), clock 43, endpoint 99797707649 + 282429536481 z. -/
def route694 : Chain :=
  ⟨⟨27973240254226, 79164837199872⟩, 43, [], 43⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27973240254226 79164837199872 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 2964175 (mod 8388608): B = 27973466746642 (mod 79164837199872), clock 43, endpoint 99798515687 + 282429536481 z. -/
def route695 : Chain :=
  ⟨⟨27973466746642, 79164837199872⟩, 43, [], 43⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27973466746642 79164837199872 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 2964228 (mod 8388608): B = 27973966917394 (mod 79164837199872), clock 43, endpoint 33266766701 + 94143178827 z. -/
def route696 : Chain :=
  ⟨⟨27973966917394, 79164837199872⟩, 43, [], 43⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27973966917394 79164837199872 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 2964717 (mod 8388608): B = 27978581700370 (mod 79164837199872), clock 43, endpoint 33272254622 + 94143178827 z. -/
def route697 : Chain :=
  ⟨⟨27978581700370, 79164837199872⟩, 43, [], 43⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27978581700370 79164837199872 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 2964788 (mod 8388608): B = 27979251740434 (mod 79164837199872), clock 43, endpoint 898372388765 + 2541865828329 z. -/
def route698 : Chain :=
  ⟨⟨27979251740434, 79164837199872⟩, 43, [], 43⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27979251740434 79164837199872 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 2965407 (mod 8388608): B = 27985093357330 (mod 79164837199872), clock 43, endpoint 11093332772 + 31381059609 z. -/
def route699 : Chain :=
  ⟨⟨27985093357330, 79164837199872⟩, 43, [], 43⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27985093357330 79164837199872 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 2965586 (mod 8388608): B = 27986782613266 (mod 79164837199872), clock 43, endpoint 33282007184 + 94143178827 z. -/
def route700 : Chain :=
  ⟨⟨27986782613266, 79164837199872⟩, 43, [], 43⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27986782613266 79164837199872 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 2966326 (mod 8388608): B = 27993766129426 (mod 79164837199872), clock 43, endpoint 299612808110 + 847288609443 z. -/
def route701 : Chain :=
  ⟨⟨27993766129426, 79164837199872⟩, 43, [], 43⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27993766129426 79164837199872 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 2966417 (mod 8388608): B = 27994624913170 (mod 79164837199872), clock 43, endpoint 99873999845 + 282429536481 z. -/
def route702 : Chain :=
  ⟨⟨27994624913170, 79164837199872⟩, 43, [], 43⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27994624913170 79164837199872 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 2966439 (mod 8388608): B = 27994832531218 (mod 79164837199872), clock 43, endpoint 99874740548 + 282429536481 z. -/
def route703 : Chain :=
  ⟨⟨27994832531218, 79164837199872⟩, 43, [], 43⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27994832531218 79164837199872 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 2966665 (mod 8388608): B = 27996965334802 (mod 79164837199872), clock 43, endpoint 33294116522 + 94143178827 z. -/
def route704 : Chain :=
  ⟨⟨27996965334802, 79164837199872⟩, 43, [], 43⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27996965334802 79164837199872 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 2967016 (mod 8388608): B = 28000277786386 (mod 79164837199872), clock 43, endpoint 899047504001 + 2541865828329 z. -/
def route705 : Chain :=
  ⟨⟨28000277786386, 79164837199872⟩, 43, [], 43⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28000277786386 79164837199872 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 2967378 (mod 8388608): B = 28003694046994 (mod 79164837199872), clock 43, endpoint 99906355010 + 282429536481 z. -/
def route706 : Chain :=
  ⟨⟨28003694046994, 79164837199872⟩, 43, [], 43⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28003694046994 79164837199872 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 2968754 (mod 8388608): B = 28016679612178 (mod 79164837199872), clock 43, endpoint 33317560829 + 94143178827 z. -/
def route707 : Chain :=
  ⟨⟨28016679612178, 79164837199872⟩, 43, [], 43⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28016679612178 79164837199872 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 2968786 (mod 8388608): B = 28016981602066 (mod 79164837199872), clock 43, endpoint 299861279606 + 847288609443 z. -/
def route708 : Chain :=
  ⟨⟨28016981602066, 79164837199872⟩, 43, [], 43⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28016981602066 79164837199872 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 2969513 (mod 8388608): B = 28023842434834 (mod 79164837199872), clock 43, endpoint 11108692964 + 31381059609 z. -/
def route709 : Chain :=
  ⟨⟨28023842434834, 79164837199872⟩, 43, [], 43⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28023842434834 79164837199872 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 2969762 (mod 8388608): B = 28026192293650 (mod 79164837199872), clock 43, endpoint 299959860170 + 847288609443 z. -/
def route710 : Chain :=
  ⟨⟨28026192293650, 79164837199872⟩, 43, [], 43⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28026192293650 79164837199872 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 2970007 (mod 8388608): B = 28028504403730 (mod 79164837199872), clock 43, endpoint 33331622924 + 94143178827 z. -/
def route711 : Chain :=
  ⟨⟨28028504403730, 79164837199872⟩, 43, [], 43⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28028504403730 79164837199872 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 2970300 (mod 8388608): B = 28031269498642 (mod 79164837199872), clock 43, endpoint 900042602042 + 2541865828329 z. -/
def route712 : Chain :=
  ⟨⟨28031269498642, 79164837199872⟩, 43, [], 43⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28031269498642 79164837199872 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 2970356 (mod 8388608): B = 28031797980946 (mod 79164837199872), clock 43, endpoint 300019856942 + 847288609443 z. -/
def route713 : Chain :=
  ⟨⟨28031797980946, 79164837199872⟩, 43, [], 43⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28031797980946 79164837199872 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 2970359 (mod 8388608): B = 28031826292498 (mod 79164837199872), clock 43, endpoint 100006719986 + 282429536481 z. -/
def route714 : Chain :=
  ⟨⟨28031826292498, 79164837199872⟩, 43, [], 43⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28031826292498 79164837199872 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 2970615 (mod 8388608): B = 28034242211602 (mod 79164837199872), clock 43, endpoint 100015339052 + 282429536481 z. -/
def route715 : Chain :=
  ⟨⟨28034242211602, 79164837199872⟩, 43, [], 43⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28034242211602 79164837199872 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 2970735 (mod 8388608): B = 28035374673682 (mod 79164837199872), clock 43, endpoint 11113264361 + 31381059609 z. -/
def route716 : Chain :=
  ⟨⟨28035374673682, 79164837199872⟩, 43, [], 43⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28035374673682 79164837199872 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 2970864 (mod 8388608): B = 28036592070418 (mod 79164837199872), clock 43, endpoint 300071167316 + 847288609443 z. -/
def route717 : Chain :=
  ⟨⟨28036592070418, 79164837199872⟩, 43, [], 43⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28036592070418 79164837199872 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 2971504 (mod 8388608): B = 28042631868178 (mod 79164837199872), clock 43, endpoint 33348423368 + 94143178827 z. -/
def route718 : Chain :=
  ⟨⟨28042631868178, 79164837199872⟩, 43, [], 43⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28042631868178 79164837199872 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 2971956 (mod 8388608): B = 28046897475346 (mod 79164837199872), clock 43, endpoint 33353496047 + 94143178827 z. -/
def route719 : Chain :=
  ⟨⟨28046897475346, 79164837199872⟩, 43, [], 43⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28046897475346 79164837199872 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 2971993 (mod 8388608): B = 28047246651154 (mod 79164837199872), clock 43, endpoint 33353911289 + 94143178827 z. -/
def route720 : Chain :=
  ⟨⟨28047246651154, 79164837199872⟩, 43, [], 43⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28047246651154 79164837199872 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 2972120 (mod 8388608): B = 28048445173522 (mod 79164837199872), clock 43, endpoint 11118445526 + 31381059609 z. -/
def route721 : Chain :=
  ⟨⟨28048445173522, 79164837199872⟩, 43, [], 43⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28048445173522 79164837199872 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 2972201 (mod 8388608): B = 28049209585426 (mod 79164837199872), clock 43, endpoint 33356245619 + 94143178827 z. -/
def route722 : Chain :=
  ⟨⟨28049209585426, 79164837199872⟩, 43, [], 43⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28049209585426 79164837199872 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 2972445 (mod 8388608): B = 28051512258322 (mod 79164837199872), clock 43, endpoint 33358983968 + 94143178827 z. -/
def route723 : Chain :=
  ⟨⟨28051512258322, 79164837199872⟩, 43, [], 43⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28051512258322 79164837199872 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 2972548 (mod 8388608): B = 28052484288274 (mod 79164837199872), clock 43, endpoint 33360139910 + 94143178827 z. -/
def route724 : Chain :=
  ⟨⟨28052484288274, 79164837199872⟩, 43, [], 43⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28052484288274 79164837199872 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 2972583 (mod 8388608): B = 28052814589714 (mod 79164837199872), clock 43, endpoint 33360532706 + 94143178827 z. -/
def route725 : Chain :=
  ⟨⟨28052814589714, 79164837199872⟩, 43, [], 43⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28052814589714 79164837199872 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 2972784 (mod 8388608): B = 28054711463698 (mod 79164837199872), clock 43, endpoint 100088365430 + 282429536481 z. -/
def route726 : Chain :=
  ⟨⟨28054711463698, 79164837199872⟩, 43, [], 43⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28054711463698 79164837199872 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 2972894 (mod 8388608): B = 28055749553938 (mod 79164837199872), clock 43, endpoint 300276206804 + 847288609443 z. -/
def route727 : Chain :=
  ⟨⟨28055749553938, 79164837199872⟩, 43, [], 43⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28055749553938 79164837199872 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 2972923 (mod 8388608): B = 28056023232274 (mod 79164837199872), clock 43, endpoint 100093045313 + 282429536481 z. -/
def route728 : Chain :=
  ⟨⟨28056023232274, 79164837199872⟩, 43, [], 43⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28056023232274 79164837199872 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 2973072 (mod 8388608): B = 28057429372690 (mod 79164837199872), clock 43, endpoint 33366020627 + 94143178827 z. -/
def route729 : Chain :=
  ⟨⟨28057429372690, 79164837199872⟩, 43, [], 43⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28057429372690 79164837199872 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 2973648 (mod 8388608): B = 28062865190674 (mod 79164837199872), clock 43, endpoint 300352364327 + 847288609443 z. -/
def route730 : Chain :=
  ⟨⟨28062865190674, 79164837199872⟩, 43, [], 43⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28062865190674 79164837199872 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 2974254 (mod 8388608): B = 28068584124178 (mod 79164837199872), clock 43, endpoint 33379285907 + 94143178827 z. -/
def route731 : Chain :=
  ⟨⟨28068584124178, 79164837199872⟩, 43, [], 43⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28068584124178 79164837199872 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 2974937 (mod 8388608): B = 28075029720850 (mod 79164837199872), clock 43, endpoint 100160853122 + 282429536481 z. -/
def route732 : Chain :=
  ⟨⟨28075029720850, 79164837199872⟩, 43, [], 43⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28075029720850 79164837199872 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 2975360 (mod 8388608): B = 28079021649682 (mod 79164837199872), clock 43, endpoint 100175094776 + 282429536481 z. -/
def route733 : Chain :=
  ⟨⟨28079021649682, 79164837199872⟩, 43, [], 43⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28079021649682 79164837199872 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 2975508 (mod 8388608): B = 28080418352914 (mod 79164837199872), clock 43, endpoint 300540233018 + 847288609443 z. -/
def route734 : Chain :=
  ⟨⟨28080418352914, 79164837199872⟩, 43, [], 43⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28080418352914 79164837199872 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 2975743 (mod 8388608): B = 28082636091154 (mod 79164837199872), clock 43, endpoint 100187989706 + 282429536481 z. -/
def route735 : Chain :=
  ⟨⟨28082636091154, 79164837199872⟩, 43, [], 43⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28082636091154 79164837199872 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 2975744 (mod 8388608): B = 28082645528338 (mod 79164837199872), clock 43, endpoint 300564070121 + 847288609443 z. -/
def route736 : Chain :=
  ⟨⟨28082645528338, 79164837199872⟩, 43, [], 43⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28082645528338 79164837199872 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 2975914 (mod 8388608): B = 28084249849618 (mod 79164837199872), clock 43, endpoint 11132638553 + 31381059609 z. -/
def route737 : Chain :=
  ⟨⟨28084249849618, 79164837199872⟩, 43, [], 43⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28084249849618 79164837199872 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 2976482 (mod 8388608): B = 28089610170130 (mod 79164837199872), clock 43, endpoint 33404290175 + 94143178827 z. -/
def route738 : Chain :=
  ⟨⟨28089610170130, 79164837199872⟩, 43, [], 43⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28089610170130 79164837199872 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 2976619 (mod 8388608): B = 28090903064338 (mod 79164837199872), clock 43, endpoint 300652449212 + 847288609443 z. -/
def route739 : Chain :=
  ⟨⟨28090903064338, 79164837199872⟩, 43, [], 43⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28090903064338 79164837199872 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 2976713 (mod 8388608): B = 28091790159634 (mod 79164837199872), clock 43, endpoint 100220647889 + 282429536481 z. -/
def route740 : Chain :=
  ⟨⟨28091790159634, 79164837199872⟩, 43, [], 43⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28091790159634 79164837199872 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 2976751 (mod 8388608): B = 28092148772626 (mod 79164837199872), clock 43, endpoint 100221927284 + 282429536481 z. -/
def route741 : Chain :=
  ⟨⟨28092148772626, 79164837199872⟩, 43, [], 43⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28092148772626 79164837199872 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 2976996 (mod 8388608): B = 28094460882706 (mod 79164837199872), clock 43, endpoint 100230175991 + 282429536481 z. -/
def route742 : Chain :=
  ⟨⟨28094460882706, 79164837199872⟩, 43, [], 43⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28094460882706 79164837199872 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 2977170 (mod 8388608): B = 28096102952722 (mod 79164837199872), clock 43, endpoint 3712445714 + 10460353203 z. -/
def route743 : Chain :=
  ⟨⟨28096102952722, 79164837199872⟩, 43, [], 43⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28096102952722 79164837199872 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 2977187 (mod 8388608): B = 28096263384850 (mod 79164837199872), clock 43, endpoint 300709819865 + 847288609443 z. -/
def route744 : Chain :=
  ⟨⟨28096263384850, 79164837199872⟩, 43, [], 43⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28096263384850 79164837199872 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 2977923 (mod 8388608): B = 28103209152274 (mod 79164837199872), clock 43, endpoint 300784159304 + 847288609443 z. -/
def route745 : Chain :=
  ⟨⟨28103209152274, 79164837199872⟩, 43, [], 43⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28103209152274 79164837199872 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 2978048 (mod 8388608): B = 28104388800274 (mod 79164837199872), clock 43, endpoint 33421864988 + 94143178827 z. -/
def route746 : Chain :=
  ⟨⟨28104388800274, 79164837199872⟩, 43, [], 43⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28104388800274 79164837199872 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 2978282 (mod 8388608): B = 28106597101330 (mod 79164837199872), clock 43, endpoint 11141497037 + 31381059609 z. -/
def route747 : Chain :=
  ⟨⟨28106597101330, 79164837199872⟩, 43, [], 43⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28106597101330 79164837199872 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 2978828 (mod 8388608): B = 28111749803794 (mod 79164837199872), clock 43, endpoint 300875568533 + 847288609443 z. -/
def route748 : Chain :=
  ⟨⟨28111749803794, 79164837199872⟩, 43, [], 43⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28111749803794 79164837199872 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 2978876 (mod 8388608): B = 28112202788626 (mod 79164837199872), clock 43, endpoint 100293472253 + 282429536481 z. -/
def route749 : Chain :=
  ⟨⟨28112202788626, 79164837199872⟩, 43, [], 43⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28112202788626 79164837199872 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 2978884 (mod 8388608): B = 28112278286098 (mod 79164837199872), clock 43, endpoint 902643674384 + 2541865828329 z. -/
def route750 : Chain :=
  ⟨⟨28112278286098, 79164837199872⟩, 43, [], 43⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28112278286098 79164837199872 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 2978978 (mod 8388608): B = 28113165381394 (mod 79164837199872), clock 43, endpoint 300890719235 + 847288609443 z. -/
def route751 : Chain :=
  ⟨⟨28113165381394, 79164837199872⟩, 43, [], 43⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28113165381394 79164837199872 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 2979039 (mod 8388608): B = 28113741049618 (mod 79164837199872), clock 43, endpoint 100298960174 + 282429536481 z. -/
def route752 : Chain :=
  ⟨⟨28113741049618, 79164837199872⟩, 43, [], 43⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28113741049618 79164837199872 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 2979162 (mod 8388608): B = 28114901823250 (mod 79164837199872), clock 43, endpoint 33434367122 + 94143178827 z. -/
def route753 : Chain :=
  ⟨⟨28114901823250, 79164837199872⟩, 43, [], 43⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28114901823250 79164837199872 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 2979186 (mod 8388608): B = 28115128315666 (mod 79164837199872), clock 43, endpoint 11144878823 + 31381059609 z. -/
def route754 : Chain :=
  ⟨⟨28115128315666, 79164837199872⟩, 43, [], 43⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28115128315666 79164837199872 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 2979613 (mod 8388608): B = 28119157993234 (mod 79164837199872), clock 43, endpoint 300954857204 + 847288609443 z. -/
def route755 : Chain :=
  ⟨⟨28119157993234, 79164837199872⟩, 43, [], 43⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28119157993234 79164837199872 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 2979650 (mod 8388608): B = 28119507169042 (mod 79164837199872), clock 43, endpoint 33439843820 + 94143178827 z. -/
def route756 : Chain :=
  ⟨⟨28119507169042, 79164837199872⟩, 43, [], 43⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28119507169042 79164837199872 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 2979815 (mod 8388608): B = 28121064304402 (mod 79164837199872), clock 43, endpoint 3715743953 + 10460353203 z. -/
def route757 : Chain :=
  ⟨⟨28121064304402, 79164837199872⟩, 43, [], 43⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28121064304402 79164837199872 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 2979874 (mod 8388608): B = 28121621098258 (mod 79164837199872), clock 43, endpoint 902943658271 + 2541865828329 z. -/
def route758 : Chain :=
  ⟨⟨28121621098258, 79164837199872⟩, 43, [], 43⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28121621098258 79164837199872 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 2979875 (mod 8388608): B = 28121630535442 (mod 79164837199872), clock 43, endpoint 300981320426 + 847288609443 z. -/
def route759 : Chain :=
  ⟨⟨28121630535442, 79164837199872⟩, 43, [], 43⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28121630535442 79164837199872 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 2980083 (mod 8388608): B = 28123593469714 (mod 79164837199872), clock 43, endpoint 100334109800 + 282429536481 z. -/
def route760 : Chain :=
  ⟨⟨28123593469714, 79164837199872⟩, 43, [], 43⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28123593469714 79164837199872 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 2980241 (mod 8388608): B = 28125084544786 (mod 79164837199872), clock 43, endpoint 33446476460 + 94143178827 z. -/
def route761 : Chain :=
  ⟨⟨28125084544786, 79164837199872⟩, 43, [], 43⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28125084544786 79164837199872 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 2981128 (mod 8388608): B = 28133455326994 (mod 79164837199872), clock 43, endpoint 100369293095 + 282429536481 z. -/
def route762 : Chain :=
  ⟨⟨28133455326994, 79164837199872⟩, 43, [], 43⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28133455326994 79164837199872 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 2981376 (mod 8388608): B = 28135795748626 (mod 79164837199872), clock 43, endpoint 301132928441 + 847288609443 z. -/
def route763 : Chain :=
  ⟨⟨28135795748626, 79164837199872⟩, 43, [], 43⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28135795748626 79164837199872 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 2981802 (mod 8388608): B = 28139815989010 (mod 79164837199872), clock 43, endpoint 11154665054 + 31381059609 z. -/
def route764 : Chain :=
  ⟨⟨28139815989010, 79164837199872⟩, 43, [], 43⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28139815989010 79164837199872 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 2981901 (mod 8388608): B = 28140750270226 (mod 79164837199872), clock 43, endpoint 11155035404 + 31381059609 z. -/
def route765 : Chain :=
  ⟨⟨28140750270226, 79164837199872⟩, 43, [], 43⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28140750270226 79164837199872 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 2982659 (mod 8388608): B = 28147903655698 (mod 79164837199872), clock 43, endpoint 100420839146 + 282429536481 z. -/
def route766 : Chain :=
  ⟨⟨28147903655698, 79164837199872⟩, 43, [], 43⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28147903655698 79164837199872 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 2982671 (mod 8388608): B = 28148016901906 (mod 79164837199872), clock 43, endpoint 11157915908 + 31381059609 z. -/
def route767 : Chain :=
  ⟨⟨28148016901906, 79164837199872⟩, 43, [], 43⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28148016901906 79164837199872 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 2983436 (mod 8388608): B = 28155236347666 (mod 79164837199872), clock 43, endpoint 100446999356 + 282429536481 z. -/
def route768 : Chain :=
  ⟨⟨28155236347666, 79164837199872⟩, 43, [], 43⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28155236347666 79164837199872 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 2984123 (mod 8388608): B = 28161719693074 (mod 79164837199872), clock 43, endpoint 100470129428 + 282429536481 z. -/
def route769 : Chain :=
  ⟨⟨28161719693074, 79164837199872⟩, 43, [], 43⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28161719693074 79164837199872 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 2984551 (mod 8388608): B = 28165758807826 (mod 79164837199872), clock 43, endpoint 3721649609 + 10460353203 z. -/
def route770 : Chain :=
  ⟨⟨28165758807826, 79164837199872⟩, 43, [], 43⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28165758807826 79164837199872 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 2984562 (mod 8388608): B = 28165862616850 (mod 79164837199872), clock 43, endpoint 33494969927 + 94143178827 z. -/
def route771 : Chain :=
  ⟨⟨28165862616850, 79164837199872⟩, 43, [], 43⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28165862616850 79164837199872 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 2984861 (mod 8388608): B = 28168684334866 (mod 79164837199872), clock 43, endpoint 11166108509 + 31381059609 z. -/
def route772 : Chain :=
  ⟨⟨28168684334866, 79164837199872⟩, 43, [], 43⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28168684334866 79164837199872 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 2985107 (mod 8388608): B = 28171005882130 (mod 79164837199872), clock 43, endpoint 100503258959 + 282429536481 z. -/
def route773 : Chain :=
  ⟨⟨28171005882130, 79164837199872⟩, 43, [], 43⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28171005882130 79164837199872 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 2985131 (mod 8388608): B = 28171232374546 (mod 79164837199872), clock 43, endpoint 100504066997 + 282429536481 z. -/
def route774 : Chain :=
  ⟨⟨28171232374546, 79164837199872⟩, 43, [], 43⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28171232374546 79164837199872 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 2985154 (mod 8388608): B = 28171449429778 (mod 79164837199872), clock 43, endpoint 33501613790 + 94143178827 z. -/
def route775 : Chain :=
  ⟨⟨28171449429778, 79164837199872⟩, 43, [], 43⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28171449429778 79164837199872 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 2985426 (mod 8388608): B = 28174016343826 (mod 79164837199872), clock 43, endpoint 301541997368 + 847288609443 z. -/
def route776 : Chain :=
  ⟨⟨28174016343826, 79164837199872⟩, 43, [], 43⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28174016343826 79164837199872 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 2985574 (mod 8388608): B = 28175413047058 (mod 79164837199872), clock 43, endpoint 33506327342 + 94143178827 z. -/
def route777 : Chain :=
  ⟨⟨28175413047058, 79164837199872⟩, 43, [], 43⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28175413047058 79164837199872 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 2985730 (mod 8388608): B = 28176885247762 (mod 79164837199872), clock 43, endpoint 11169359363 + 31381059609 z. -/
def route778 : Chain :=
  ⟨⟨28176885247762, 79164837199872⟩, 43, [], 43⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28176885247762 79164837199872 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 2985774 (mod 8388608): B = 28177300483858 (mod 79164837199872), clock 43, endpoint 301577146994 + 847288609443 z. -/
def route779 : Chain :=
  ⟨⟨28177300483858, 79164837199872⟩, 43, [], 43⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28177300483858 79164837199872 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 2985983 (mod 8388608): B = 28179272855314 (mod 79164837199872), clock 43, endpoint 301598256971 + 847288609443 z. -/
def route780 : Chain :=
  ⟨⟨28179272855314, 79164837199872⟩, 43, [], 43⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28179272855314 79164837199872 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 2986052 (mod 8388608): B = 28179924021010 (mod 79164837199872), clock 43, endpoint 2714447036630 + 7625597484987 z. -/
def route781 : Chain :=
  ⟨⟨28179924021010, 79164837199872⟩, 43, [], 43⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28179924021010 79164837199872 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 2986079 (mod 8388608): B = 28180178824978 (mod 79164837199872), clock 43, endpoint 3723554981 + 10460353203 z. -/
def route782 : Chain :=
  ⟨⟨28180178824978, 79164837199872⟩, 43, [], 43⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28180178824978 79164837199872 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 2986192 (mod 8388608): B = 28181245226770 (mod 79164837199872), clock 43, endpoint 301619366948 + 847288609443 z. -/
def route783 : Chain :=
  ⟨⟨28181245226770, 79164837199872⟩, 43, [], 43⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28181245226770 79164837199872 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 2986520 (mod 8388608): B = 28184340623122 (mod 79164837199872), clock 43, endpoint 33516944054 + 94143178827 z. -/
def route784 : Chain :=
  ⟨⟨28184340623122, 79164837199872⟩, 43, [], 43⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28184340623122 79164837199872 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 2986844 (mod 8388608): B = 28187398270738 (mod 79164837199872), clock 43, endpoint 11173526741 + 31381059609 z. -/
def route785 : Chain :=
  ⟨⟨28187398270738, 79164837199872⟩, 43, [], 43⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28187398270738 79164837199872 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 2986978 (mod 8388608): B = 28188662853394 (mod 79164837199872), clock 43, endpoint 100566252209 + 282429536481 z. -/
def route786 : Chain :=
  ⟨⟨28188662853394, 79164837199872⟩, 43, [], 43⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28188662853394 79164837199872 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 2987021 (mod 8388608): B = 28189068652306 (mod 79164837199872), clock 43, endpoint 1241576543 + 3486784401 z. -/
def route787 : Chain :=
  ⟨⟨28189068652306, 79164837199872⟩, 43, [], 43⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28189068652306 79164837199872 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 2987197 (mod 8388608): B = 28190729596690 (mod 79164837199872), clock 43, endpoint 11174847284 + 31381059609 z. -/
def route788 : Chain :=
  ⟨⟨28190729596690, 79164837199872⟩, 43, [], 43⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28190729596690 79164837199872 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 2987325 (mod 8388608): B = 28191937556242 (mod 79164837199872), clock 43, endpoint 100577935082 + 282429536481 z. -/
def route789 : Chain :=
  ⟨⟨28191937556242, 79164837199872⟩, 43, [], 43⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28191937556242 79164837199872 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 2987379 (mod 8388608): B = 28192447164178 (mod 79164837199872), clock 43, endpoint 33526584389 + 94143178827 z. -/
def route790 : Chain :=
  ⟨⟨28192447164178, 79164837199872⟩, 43, [], 43⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28192447164178 79164837199872 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 2987863 (mod 8388608): B = 28197014761234 (mod 79164837199872), clock 43, endpoint 301788145757 + 847288609443 z. -/
def route791 : Chain :=
  ⟨⟨28197014761234, 79164837199872⟩, 43, [], 43⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28197014761234 79164837199872 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 2988111 (mod 8388608): B = 28199355182866 (mod 79164837199872), clock 43, endpoint 33534799436 + 94143178827 z. -/
def route792 : Chain :=
  ⟨⟨28199355182866, 79164837199872⟩, 43, [], 43⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28199355182866 79164837199872 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 2988240 (mod 8388608): B = 28200572579602 (mod 79164837199872), clock 43, endpoint 100608741506 + 282429536481 z. -/
def route793 : Chain :=
  ⟨⟨28200572579602, 79164837199872⟩, 43, [], 43⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28200572579602 79164837199872 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 2988690 (mod 8388608): B = 28204819312402 (mod 79164837199872), clock 43, endpoint 11180432468 + 31381059609 z. -/
def route794 : Chain :=
  ⟨⟨28204819312402, 79164837199872⟩, 43, [], 43⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28204819312402 79164837199872 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 2989039 (mod 8388608): B = 28208112889618 (mod 79164837199872), clock 43, endpoint 3727246016 + 10460353203 z. -/
def route795 : Chain :=
  ⟨⟨28208112889618, 79164837199872⟩, 43, [], 43⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28208112889618 79164837199872 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 2989534 (mod 8388608): B = 28212784295698 (mod 79164837199872), clock 43, endpoint 301956924566 + 847288609443 z. -/
def route796 : Chain :=
  ⟨⟨28212784295698, 79164837199872⟩, 43, [], 43⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28212784295698 79164837199872 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 2989812 (mod 8388608): B = 28215407832850 (mod 79164837199872), clock 43, endpoint 301985003864 + 847288609443 z. -/
def route797 : Chain :=
  ⟨⟨28215407832850, 79164837199872⟩, 43, [], 43⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28215407832850 79164837199872 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 2989840 (mod 8388608): B = 28215672074002 (mod 79164837199872), clock 43, endpoint 301987831994 + 847288609443 z. -/
def route798 : Chain :=
  ⟨⟨28215672074002, 79164837199872⟩, 43, [], 43⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28215672074002 79164837199872 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 2990102 (mod 8388608): B = 28218144616210 (mod 79164837199872), clock 43, endpoint 302014295219 + 847288609443 z. -/
def route799 : Chain :=
  ⟨⟨28218144616210, 79164837199872⟩, 43, [], 43⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28218144616210 79164837199872 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 2990126 (mod 8388608): B = 28218371108626 (mod 79164837199872), clock 43, endpoint 302016719333 + 847288609443 z. -/
def route800 : Chain :=
  ⟨⟨28218371108626, 79164837199872⟩, 43, [], 43⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28218371108626 79164837199872 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 2990267 (mod 8388608): B = 28219701751570 (mod 79164837199872), clock 43, endpoint 33558995666 + 94143178827 z. -/
def route801 : Chain :=
  ⟨⟨28219701751570, 79164837199872⟩, 43, [], 43⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28219701751570 79164837199872 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 2990337 (mod 8388608): B = 28220362354450 (mod 79164837199872), clock 43, endpoint 33559781258 + 94143178827 z. -/
def route802 : Chain :=
  ⟨⟨28220362354450, 79164837199872⟩, 43, [], 43⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28220362354450 79164837199872 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 2990422 (mod 8388608): B = 28221164515090 (mod 79164837199872), clock 43, endpoint 100682205572 + 282429536481 z. -/
def route803 : Chain :=
  ⟨⟨28221164515090, 79164837199872⟩, 43, [], 43⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28221164515090 79164837199872 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 2990646 (mod 8388608): B = 28223278444306 (mod 79164837199872), clock 43, endpoint 100689747254 + 282429536481 z. -/
def route804 : Chain :=
  ⟨⟨28223278444306, 79164837199872⟩, 43, [], 43⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28223278444306 79164837199872 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 2990650 (mod 8388608): B = 28223316193042 (mod 79164837199872), clock 43, endpoint 33563293976 + 94143178827 z. -/
def route805 : Chain :=
  ⟨⟨28223316193042, 79164837199872⟩, 43, [], 43⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28223316193042 79164837199872 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 2990824 (mod 8388608): B = 28224958263058 (mod 79164837199872), clock 43, endpoint 33565246733 + 94143178827 z. -/
def route806 : Chain :=
  ⟨⟨28224958263058, 79164837199872⟩, 43, [], 43⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28224958263058 79164837199872 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 2990851 (mod 8388608): B = 28225213067026 (mod 79164837199872), clock 43, endpoint 100696649240 + 282429536481 z. -/
def route807 : Chain :=
  ⟨⟨28225213067026, 79164837199872⟩, 43, [], 43⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28225213067026 79164837199872 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 2991335 (mod 8388608): B = 28229780664082 (mod 79164837199872), clock 43, endpoint 11190327185 + 31381059609 z. -/
def route808 : Chain :=
  ⟨⟨28229780664082, 79164837199872⟩, 43, [], 43⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28229780664082 79164837199872 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 2991453 (mod 8388608): B = 28230894251794 (mod 79164837199872), clock 43, endpoint 33572305838 + 94143178827 z. -/
def route809 : Chain :=
  ⟨⟨28230894251794, 79164837199872⟩, 43, [], 43⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28230894251794 79164837199872 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 2991719 (mod 8388608): B = 28233404542738 (mod 79164837199872), clock 43, endpoint 1243529300 + 3486784401 z. -/
def route810 : Chain :=
  ⟨⟨28233404542738, 79164837199872⟩, 43, [], 43⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28233404542738 79164837199872 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 2991800 (mod 8388608): B = 28234168954642 (mod 79164837199872), clock 43, endpoint 33576200129 + 94143178827 z. -/
def route811 : Chain :=
  ⟨⟨28234168954642, 79164837199872⟩, 43, [], 43⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28234168954642 79164837199872 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 2991899 (mod 8388608): B = 28235103235858 (mod 79164837199872), clock 43, endpoint 100731933539 + 282429536481 z. -/
def route812 : Chain :=
  ⟨⟨28235103235858, 79164837199872⟩, 43, [], 43⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28235103235858 79164837199872 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 2991927 (mod 8388608): B = 28235367477010 (mod 79164837199872), clock 43, endpoint 11192541806 + 31381059609 z. -/
def route813 : Chain :=
  ⟨⟨28235367477010, 79164837199872⟩, 43, [], 43⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28235367477010 79164837199872 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 2992137 (mod 8388608): B = 28237349285650 (mod 79164837199872), clock 43, endpoint 11193327398 + 31381059609 z. -/
def route814 : Chain :=
  ⟨⟨28237349285650, 79164837199872⟩, 43, [], 43⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28237349285650 79164837199872 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 2992729 (mod 8388608): B = 28242936098578 (mod 79164837199872), clock 43, endpoint 11195542019 + 31381059609 z. -/
def route815 : Chain :=
  ⟨⟨28242936098578, 79164837199872⟩, 43, [], 43⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28242936098578 79164837199872 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 2992788 (mod 8388608): B = 28243492892434 (mod 79164837199872), clock 43, endpoint 906856781312 + 2541865828329 z. -/
def route816 : Chain :=
  ⟨⟨28243492892434, 79164837199872⟩, 43, [], 43⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28243492892434 79164837199872 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 2992835 (mod 8388608): B = 28243936440082 (mod 79164837199872), clock 43, endpoint 100763446997 + 282429536481 z. -/
def route817 : Chain :=
  ⟨⟨28243936440082, 79164837199872⟩, 43, [], 43⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28243936440082 79164837199872 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 2993122 (mod 8388608): B = 28246644911890 (mod 79164837199872), clock 43, endpoint 33591036593 + 94143178827 z. -/
def route818 : Chain :=
  ⟨⟨28246644911890, 79164837199872⟩, 43, [], 43⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28246644911890 79164837199872 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 2993312 (mod 8388608): B = 28248437976850 (mod 79164837199872), clock 43, endpoint 100779506741 + 282429536481 z. -/
def route819 : Chain :=
  ⟨⟨28248437976850, 79164837199872⟩, 43, [], 43⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28248437976850 79164837199872 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 2993462 (mod 8388608): B = 28249853554450 (mod 79164837199872), clock 43, endpoint 100784556974 + 282429536481 z. -/
def route820 : Chain :=
  ⟨⟨28249853554450, 79164837199872⟩, 43, [], 43⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28249853554450 79164837199872 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 2993671 (mod 8388608): B = 28251825925906 (mod 79164837199872), clock 43, endpoint 11199065960 + 31381059609 z. -/
def route821 : Chain :=
  ⟨⟨28251825925906, 79164837199872⟩, 43, [], 43⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28251825925906 79164837199872 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 2994688 (mod 8388608): B = 28261423542034 (mod 79164837199872), clock 43, endpoint 33608611406 + 94143178827 z. -/
def route822 : Chain :=
  ⟨⟨28261423542034, 79164837199872⟩, 43, [], 43⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28261423542034 79164837199872 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 2994951 (mod 8388608): B = 28263905521426 (mod 79164837199872), clock 43, endpoint 100834688963 + 282429536481 z. -/
def route823 : Chain :=
  ⟨⟨28263905521426, 79164837199872⟩, 43, [], 43⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28263905521426 79164837199872 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 2995122 (mod 8388608): B = 28265519279890 (mod 79164837199872), clock 43, endpoint 100840446227 + 282429536481 z. -/
def route824 : Chain :=
  ⟨⟨28265519279890, 79164837199872⟩, 43, [], 43⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28265519279890 79164837199872 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 2995280 (mod 8388608): B = 28267010354962 (mod 79164837199872), clock 43, endpoint 33615255269 + 94143178827 z. -/
def route825 : Chain :=
  ⟨⟨28267010354962, 79164837199872⟩, 43, [], 43⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28267010354962 79164837199872 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 2995347 (mod 8388608): B = 28267642646290 (mod 79164837199872), clock 43, endpoint 302544064730 + 847288609443 z. -/
def route826 : Chain :=
  ⟨⟨28267642646290, 79164837199872⟩, 43, [], 43⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28267642646290 79164837199872 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 2995580 (mod 8388608): B = 28269841510162 (mod 79164837199872), clock 43, endpoint 302567598818 + 847288609443 z. -/
def route827 : Chain :=
  ⟨⟨28269841510162, 79164837199872⟩, 43, [], 43⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28269841510162 79164837199872 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 2995689 (mod 8388608): B = 28270870163218 (mod 79164837199872), clock 43, endpoint 11206615124 + 31381059609 z. -/
def route828 : Chain :=
  ⟨⟨28270870163218, 79164837199872⟩, 43, [], 43⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28270870163218 79164837199872 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 2995761 (mod 8388608): B = 28271549640466 (mod 79164837199872), clock 43, endpoint 3735628157 + 10460353203 z. -/
def route829 : Chain :=
  ⟨⟨28271549640466, 79164837199872⟩, 43, [], 43⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28271549640466 79164837199872 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 2995769 (mod 8388608): B = 28271625137938 (mod 79164837199872), clock 43, endpoint 33620743190 + 94143178827 z. -/
def route830 : Chain :=
  ⟨⟨28271625137938, 79164837199872⟩, 43, [], 43⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28271625137938 79164837199872 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 2996049 (mod 8388608): B = 28274267549458 (mod 79164837199872), clock 43, endpoint 33623885558 + 94143178827 z. -/
def route831 : Chain :=
  ⟨⟨28274267549458, 79164837199872⟩, 43, [], 43⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28274267549458 79164837199872 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 2996288 (mod 8388608): B = 28276523036434 (mod 79164837199872), clock 43, endpoint 302639110130 + 847288609443 z. -/
def route832 : Chain :=
  ⟨⟨28276523036434, 79164837199872⟩, 43, [], 43⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28276523036434 79164837199872 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 2996324 (mod 8388608): B = 28276862775058 (mod 79164837199872), clock 43, endpoint 33626971811 + 94143178827 z. -/
def route833 : Chain :=
  ⟨⟨28276862775058, 79164837199872⟩, 43, [], 43⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28276862775058 79164837199872 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 2996734 (mod 8388608): B = 28280732020498 (mod 79164837199872), clock 43, endpoint 100894719404 + 282429536481 z. -/
def route834 : Chain :=
  ⟨⟨28280732020498, 79164837199872⟩, 43, [], 43⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28280732020498 79164837199872 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 2996758 (mod 8388608): B = 28280958512914 (mod 79164837199872), clock 43, endpoint 100895527442 + 282429536481 z. -/
def route835 : Chain :=
  ⟨⟨28280958512914, 79164837199872⟩, 43, [], 43⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28280958512914 79164837199872 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 2997021 (mod 8388608): B = 28283440492306 (mod 79164837199872), clock 43, endpoint 33634794062 + 94143178827 z. -/
def route836 : Chain :=
  ⟨⟨28283440492306, 79164837199872⟩, 43, [], 43⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28283440492306 79164837199872 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 2997246 (mod 8388608): B = 28285563858706 (mod 79164837199872), clock 43, endpoint 100911957536 + 282429536481 z. -/
def route837 : Chain :=
  ⟨⟨28285563858706, 79164837199872⟩, 43, [], 43⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28285563858706 79164837199872 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 2997438 (mod 8388608): B = 28287375798034 (mod 79164837199872), clock 43, endpoint 33639473945 + 94143178827 z. -/
def route838 : Chain :=
  ⟨⟨28287375798034, 79164837199872⟩, 43, [], 43⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28287375798034 79164837199872 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 2997485 (mod 8388608): B = 28287819345682 (mod 79164837199872), clock 43, endpoint 33640001414 + 94143178827 z. -/
def route839 : Chain :=
  ⟨⟨28287819345682, 79164837199872⟩, 43, [], 43⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28287819345682 79164837199872 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 2997558 (mod 8388608): B = 28288508260114 (mod 79164837199872), clock 43, endpoint 908302158191 + 2541865828329 z. -/
def route840 : Chain :=
  ⟨⟨28288508260114, 79164837199872⟩, 43, [], 43⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28288508260114 79164837199872 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 2997578 (mod 8388608): B = 28288697003794 (mod 79164837199872), clock 43, endpoint 33641045129 + 94143178827 z. -/
def route841 : Chain :=
  ⟨⟨28288697003794, 79164837199872⟩, 43, [], 43⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28288697003794 79164837199872 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 2997964 (mod 8388608): B = 28292339756818 (mod 79164837199872), clock 43, endpoint 100936131320 + 282429536481 z. -/
def route842 : Chain :=
  ⟨⟨28292339756818, 79164837199872⟩, 43, [], 43⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28292339756818 79164837199872 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 2998030 (mod 8388608): B = 28292962610962 (mod 79164837199872), clock 43, endpoint 33646117808 + 94143178827 z. -/
def route843 : Chain :=
  ⟨⟨28292962610962, 79164837199872⟩, 43, [], 43⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28292962610962 79164837199872 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 2998409 (mod 8388608): B = 28296539303698 (mod 79164837199872), clock 43, endpoint 100951113680 + 282429536481 z. -/
def route844 : Chain :=
  ⟨⟨28296539303698, 79164837199872⟩, 43, [], 43⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28296539303698 79164837199872 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 2998414 (mod 8388608): B = 28296586489618 (mod 79164837199872), clock 43, endpoint 33650427341 + 94143178827 z. -/
def route845 : Chain :=
  ⟨⟨28296586489618, 79164837199872⟩, 43, [], 43⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28296586489618 79164837199872 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 2998614 (mod 8388608): B = 28298473926418 (mod 79164837199872), clock 43, endpoint 100958015666 + 282429536481 z. -/
def route846 : Chain :=
  ⟨⟨28298473926418, 79164837199872⟩, 43, [], 43⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28298473926418 79164837199872 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 2998916 (mod 8388608): B = 28301323955986 (mod 79164837199872), clock 43, endpoint 100968183470 + 282429536481 z. -/
def route847 : Chain :=
  ⟨⟨28301323955986, 79164837199872⟩, 43, [], 43⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28301323955986 79164837199872 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 2998993 (mod 8388608): B = 28302050619154 (mod 79164837199872), clock 43, endpoint 11218975103 + 31381059609 z. -/
def route848 : Chain :=
  ⟨⟨28302050619154, 79164837199872⟩, 43, [], 43⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28302050619154 79164837199872 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 2999105 (mod 8388608): B = 28303107583762 (mod 79164837199872), clock 43, endpoint 100974546764 + 282429536481 z. -/
def route849 : Chain :=
  ⟨⟨28303107583762, 79164837199872⟩, 43, [], 43⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28303107583762 79164837199872 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 2999585 (mod 8388608): B = 28307637432082 (mod 79164837199872), clock 43, endpoint 11221189724 + 31381059609 z. -/
def route850 : Chain :=
  ⟨⟨28307637432082, 79164837199872⟩, 43, [], 43⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28307637432082 79164837199872 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 2999598 (mod 8388608): B = 28307760115474 (mod 79164837199872), clock 43, endpoint 33663715067 + 94143178827 z. -/
def route851 : Chain :=
  ⟨⟨28307760115474, 79164837199872⟩, 43, [], 43⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28307760115474 79164837199872 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 2999822 (mod 8388608): B = 28309874044690 (mod 79164837199872), clock 43, endpoint 302996060642 + 847288609443 z. -/
def route852 : Chain :=
  ⟨⟨28309874044690, 79164837199872⟩, 43, [], 43⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28309874044690 79164837199872 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 2999876 (mod 8388608): B = 28310383652626 (mod 79164837199872), clock 43, endpoint 303001514894 + 847288609443 z. -/
def route853 : Chain :=
  ⟨⟨28310383652626, 79164837199872⟩, 43, [], 43⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28310383652626 79164837199872 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 3000082 (mod 8388608): B = 28312327712530 (mod 79164837199872), clock 43, endpoint 303022321859 + 847288609443 z. -/
def route854 : Chain :=
  ⟨⟨28312327712530, 79164837199872⟩, 43, [], 43⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28312327712530 79164837199872 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 3000107 (mod 8388608): B = 28312563642130 (mod 79164837199872), clock 43, endpoint 11223142481 + 31381059609 z. -/
def route855 : Chain :=
  ⟨⟨28312563642130, 79164837199872⟩, 43, [], 43⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28312563642130 79164837199872 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 3000193 (mod 8388608): B = 28313375239954 (mod 79164837199872), clock 43, endpoint 33670392599 + 94143178827 z. -/
def route856 : Chain :=
  ⟨⟨28313375239954, 79164837199872⟩, 43, [], 43⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28313375239954 79164837199872 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 3000254 (mod 8388608): B = 28313950908178 (mod 79164837199872), clock 43, endpoint 101013231554 + 282429536481 z. -/
def route857 : Chain :=
  ⟨⟨28313950908178, 79164837199872⟩, 43, [], 43⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28313950908178 79164837199872 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 3000598 (mod 8388608): B = 28317197299474 (mod 79164837199872), clock 43, endpoint 101024813423 + 282429536481 z. -/
def route858 : Chain :=
  ⟨⟨28317197299474, 79164837199872⟩, 43, [], 43⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28317197299474 79164837199872 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 3001075 (mod 8388608): B = 28321698836242 (mod 79164837199872), clock 43, endpoint 101040873167 + 282429536481 z. -/
def route859 : Chain :=
  ⟨⟨28321698836242, 79164837199872⟩, 43, [], 43⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28321698836242 79164837199872 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 3001747 (mod 8388608): B = 28328040623890 (mod 79164837199872), clock 43, endpoint 101063498213 + 282429536481 z. -/
def route860 : Chain :=
  ⟨⟨28328040623890, 79164837199872⟩, 43, [], 43⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28328040623890 79164837199872 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 3002015 (mod 8388608): B = 28330569789202 (mod 79164837199872), clock 43, endpoint 101072521298 + 282429536481 z. -/
def route861 : Chain :=
  ⟨⟨28330569789202, 79164837199872⟩, 43, [], 43⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28330569789202 79164837199872 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 3002822 (mod 8388608): B = 28338185596690 (mod 79164837199872), clock 43, endpoint 11233299062 + 31381059609 z. -/
def route862 : Chain :=
  ⟨⟨28338185596690, 79164837199872⟩, 43, [], 43⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28338185596690 79164837199872 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 3003011 (mod 8388608): B = 28339969224466 (mod 79164837199872), clock 43, endpoint 909954493634 + 2541865828329 z. -/
def route863 : Chain :=
  ⟨⟨28339969224466, 79164837199872⟩, 43, [], 43⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28339969224466 79164837199872 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 3003067 (mod 8388608): B = 28340497706770 (mod 79164837199872), clock 43, endpoint 11234215586 + 31381059609 z. -/
def route864 : Chain :=
  ⟨⟨28340497706770, 79164837199872⟩, 43, [], 43⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28340497706770 79164837199872 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 3003348 (mod 8388608): B = 28343149555474 (mod 79164837199872), clock 43, endpoint 101117401040 + 282429536481 z. -/
def route865 : Chain :=
  ⟨⟨28343149555474, 79164837199872⟩, 43, [], 43⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28343149555474 79164837199872 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 3003449 (mod 8388608): B = 28344102711058 (mod 79164837199872), clock 43, endpoint 11235644615 + 31381059609 z. -/
def route866 : Chain :=
  ⟨⟨28344102711058, 79164837199872⟩, 43, [], 43⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28344102711058 79164837199872 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 3003600 (mod 8388608): B = 28345527725842 (mod 79164837199872), clock 43, endpoint 33708628478 + 94143178827 z. -/
def route867 : Chain :=
  ⟨⟨28345527725842, 79164837199872⟩, 43, [], 43⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28345527725842 79164837199872 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 3003824 (mod 8388608): B = 28347641655058 (mod 79164837199872), clock 43, endpoint 101133427115 + 282429536481 z. -/
def route868 : Chain :=
  ⟨⟨28347641655058, 79164837199872⟩, 43, [], 43⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28347641655058 79164837199872 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 3003859 (mod 8388608): B = 28347971956498 (mod 79164837199872), clock 43, endpoint 101134605503 + 282429536481 z. -/
def route869 : Chain :=
  ⟨⟨28347971956498, 79164837199872⟩, 43, [], 43⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28347971956498 79164837199872 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 3004083 (mod 8388608): B = 28350085885714 (mod 79164837199872), clock 43, endpoint 101142147185 + 282429536481 z. -/
def route870 : Chain :=
  ⟨⟨28350085885714, 79164837199872⟩, 43, [], 43⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28350085885714 79164837199872 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 3004289 (mod 8388608): B = 28352029945618 (mod 79164837199872), clock 43, endpoint 11238786983 + 31381059609 z. -/
def route871 : Chain :=
  ⟨⟨28352029945618, 79164837199872⟩, 43, [], 43⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28352029945618 79164837199872 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 3005424 (mod 8388608): B = 28362741149458 (mod 79164837199872), clock 43, endpoint 303561888821 + 847288609443 z. -/
def route872 : Chain :=
  ⟨⟨28362741149458, 79164837199872⟩, 43, [], 43⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28362741149458 79164837199872 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 3005434 (mod 8388608): B = 28362835521298 (mod 79164837199872), clock 43, endpoint 3747690110 + 10460353203 z. -/
def route873 : Chain :=
  ⟨⟨28362835521298, 79164837199872⟩, 43, [], 43⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28362835521298 79164837199872 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 3005677 (mod 8388608): B = 28365128757010 (mod 79164837199872), clock 43, endpoint 11243979371 + 31381059609 z. -/
def route874 : Chain :=
  ⟨⟨28365128757010, 79164837199872⟩, 43, [], 43⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28365128757010 79164837199872 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 3005865 (mod 8388608): B = 28366902947602 (mod 79164837199872), clock 43, endpoint 303606431894 + 847288609443 z. -/
def route875 : Chain :=
  ⟨⟨28366902947602, 79164837199872⟩, 43, [], 43⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28366902947602 79164837199872 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 3006002 (mod 8388608): B = 28368195841810 (mod 79164837199872), clock 43, endpoint 33735585503 + 94143178827 z. -/
def route876 : Chain :=
  ⟨⟨28368195841810, 79164837199872⟩, 43, [], 43⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28368195841810 79164837199872 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 3006278 (mod 8388608): B = 28370800504594 (mod 79164837199872), clock 43, endpoint 303648146813 + 847288609443 z. -/
def route877 : Chain :=
  ⟨⟨28370800504594, 79164837199872⟩, 43, [], 43⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28370800504594 79164837199872 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 3006511 (mod 8388608): B = 28372999368466 (mod 79164837199872), clock 43, endpoint 3749033099 + 10460353203 z. -/
def route878 : Chain :=
  ⟨⟨28372999368466, 79164837199872⟩, 43, [], 43⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28372999368466 79164837199872 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 3006516 (mod 8388608): B = 28373046554386 (mod 79164837199872), clock 43, endpoint 101224061975 + 282429536481 z. -/
def route879 : Chain :=
  ⟨⟨28373046554386, 79164837199872⟩, 43, [], 43⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28373046554386 79164837199872 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 3006749 (mod 8388608): B = 28375245418258 (mod 79164837199872), clock 43, endpoint 101231906672 + 282429536481 z. -/
def route880 : Chain :=
  ⟨⟨28375245418258, 79164837199872⟩, 43, [], 43⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28375245418258 79164837199872 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 3006899 (mod 8388608): B = 28376660995858 (mod 79164837199872), clock 43, endpoint 101236956905 + 282429536481 z. -/
def route881 : Chain :=
  ⟨⟨28376660995858, 79164837199872⟩, 43, [], 43⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28376660995858 79164837199872 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 3007009 (mod 8388608): B = 28377699086098 (mod 79164837199872), clock 43, endpoint 303721981229 + 847288609443 z. -/
def route882 : Chain :=
  ⟨⟨28377699086098, 79164837199872⟩, 43, [], 43⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28377699086098 79164837199872 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 3008274 (mod 8388608): B = 28389637123858 (mod 79164837199872), clock 43, endpoint 303849752141 + 847288609443 z. -/
def route883 : Chain :=
  ⟨⟨28389637123858, 79164837199872⟩, 43, [], 43⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28389637123858 79164837199872 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 3008471 (mod 8388608): B = 28391496249106 (mod 79164837199872), clock 43, endpoint 303869650061 + 847288609443 z. -/
def route884 : Chain :=
  ⟨⟨28391496249106, 79164837199872⟩, 43, [], 43⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28391496249106 79164837199872 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 3008628 (mod 8388608): B = 28392977886994 (mod 79164837199872), clock 43, endpoint 101295169265 + 282429536481 z. -/
def route885 : Chain :=
  ⟨⟨28392977886994, 79164837199872⟩, 43, [], 43⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28392977886994 79164837199872 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 3008922 (mod 8388608): B = 28395752419090 (mod 79164837199872), clock 43, endpoint 101305067723 + 282429536481 z. -/
def route886 : Chain :=
  ⟨⟨28395752419090, 79164837199872⟩, 43, [], 43⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28395752419090 79164837199872 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 3009673 (mod 8388608): B = 28402839744274 (mod 79164837199872), clock 43, endpoint 101330352560 + 282429536481 z. -/
def route887 : Chain :=
  ⟨⟨28402839744274, 79164837199872⟩, 43, [], 43⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28402839744274 79164837199872 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 3009821 (mod 8388608): B = 28404236447506 (mod 79164837199872), clock 43, endpoint 11259481718 + 31381059609 z. -/
def route888 : Chain :=
  ⟨⟨28404236447506, 79164837199872⟩, 43, [], 43⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28404236447506 79164837199872 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 3009968 (mod 8388608): B = 28405623713554 (mod 79164837199872), clock 43, endpoint 304020854057 + 847288609443 z. -/
def route889 : Chain :=
  ⟨⟨28405623713554, 79164837199872⟩, 43, [], 43⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28405623713554 79164837199872 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 3010578 (mod 8388608): B = 28411380395794 (mod 79164837199872), clock 43, endpoint 101360822303 + 282429536481 z. -/
def route890 : Chain :=
  ⟨⟨28411380395794, 79164837199872⟩, 43, [], 43⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28411380395794 79164837199872 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 3011674 (mod 8388608): B = 28421723549458 (mod 79164837199872), clock 43, endpoint 304193168030 + 847288609443 z. -/
def route891 : Chain :=
  ⟨⟨28421723549458, 79164837199872⟩, 43, [], 43⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28421723549458 79164837199872 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 3011946 (mod 8388608): B = 28424290463506 (mod 79164837199872), clock 43, endpoint 3755810387 + 10460353203 z. -/
def route892 : Chain :=
  ⟨⟨28424290463506, 79164837199872⟩, 43, [], 43⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28424290463506 79164837199872 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 3011955 (mod 8388608): B = 28424375398162 (mod 79164837199872), clock 43, endpoint 33802394483 + 94143178827 z. -/
def route893 : Chain :=
  ⟨⟨28424375398162, 79164837199872⟩, 43, [], 43⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28424375398162 79164837199872 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 3012573 (mod 8388608): B = 28430207577874 (mod 79164837199872), clock 43, endpoint 912851913692 + 2541865828329 z. -/
def route894 : Chain :=
  ⟨⟨28430207577874, 79164837199872⟩, 43, [], 43⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28430207577874 79164837199872 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 3013131 (mod 8388608): B = 28435473526546 (mod 79164837199872), clock 43, endpoint 11271864143 + 31381059609 z. -/
def route895 : Chain :=
  ⟨⟨28435473526546, 79164837199872⟩, 43, [], 43⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28435473526546 79164837199872 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 3013962 (mod 8388608): B = 28443315826450 (mod 79164837199872), clock 43, endpoint 11274972842 + 31381059609 z. -/
def route896 : Chain :=
  ⟨⟨28443315826450, 79164837199872⟩, 43, [], 43⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28443315826450 79164837199872 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 3014032 (mod 8388608): B = 28443976429330 (mod 79164837199872), clock 43, endpoint 11275234706 + 31381059609 z. -/
def route897 : Chain :=
  ⟨⟨28443976429330, 79164837199872⟩, 43, [], 43⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28443976429330 79164837199872 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 3014159 (mod 8388608): B = 28445174951698 (mod 79164837199872), clock 43, endpoint 33827129405 + 94143178827 z. -/
def route898 : Chain :=
  ⟨⟨28445174951698, 79164837199872⟩, 43, [], 43⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28445174951698 79164837199872 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 3014180 (mod 8388608): B = 28445373132562 (mod 79164837199872), clock 43, endpoint 304446285740 + 847288609443 z. -/
def route899 : Chain :=
  ⟨⟨28445373132562, 79164837199872⟩, 43, [], 43⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28445373132562 79164837199872 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 3014354 (mod 8388608): B = 28447015202578 (mod 79164837199872), clock 43, endpoint 2740174744979 + 7625597484987 z. -/
def route900 : Chain :=
  ⟨⟨28447015202578, 79164837199872⟩, 43, [], 43⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28447015202578 79164837199872 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 3014411 (mod 8388608): B = 28447553122066 (mod 79164837199872), clock 43, endpoint 101489872610 + 282429536481 z. -/
def route901 : Chain :=
  ⟨⟨28447553122066, 79164837199872⟩, 43, [], 43⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28447553122066 79164837199872 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 3014519 (mod 8388608): B = 28448572337938 (mod 79164837199872), clock 43, endpoint 11277056531 + 31381059609 z. -/
def route902 : Chain :=
  ⟨⟨28448572337938, 79164837199872⟩, 43, [], 43⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28448572337938 79164837199872 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 3015402 (mod 8388608): B = 28456905371410 (mod 79164837199872), clock 43, endpoint 3760119920 + 10460353203 z. -/
def route903 : Chain :=
  ⟨⟨28456905371410, 79164837199872⟩, 43, [], 43⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28456905371410 79164837199872 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 3015428 (mod 8388608): B = 28457150738194 (mod 79164837199872), clock 43, endpoint 101524113191 + 282429536481 z. -/
def route904 : Chain :=
  ⟨⟨28457150738194, 79164837199872⟩, 43, [], 43⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28457150738194 79164837199872 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 3015538 (mod 8388608): B = 28458188828434 (mod 79164837199872), clock 43, endpoint 2741251050785 + 7625597484987 z. -/
def route905 : Chain :=
  ⟨⟨28458188828434, 79164837199872⟩, 43, [], 43⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28458188828434 79164837199872 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 3015556 (mod 8388608): B = 28458358697746 (mod 79164837199872), clock 43, endpoint 101528422724 + 282429536481 z. -/
def route906 : Chain :=
  ⟨⟨28458358697746, 79164837199872⟩, 43, [], 43⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28458358697746 79164837199872 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 3016009 (mod 8388608): B = 28462633742098 (mod 79164837199872), clock 43, endpoint 101543674430 + 282429536481 z. -/
def route907 : Chain :=
  ⟨⟨28462633742098, 79164837199872⟩, 43, [], 43⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28462633742098 79164837199872 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 3016048 (mod 8388608): B = 28463001792274 (mod 79164837199872), clock 43, endpoint 304634962469 + 847288609443 z. -/
def route908 : Chain :=
  ⟨⟨28463001792274, 79164837199872⟩, 43, [], 43⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28463001792274 79164837199872 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 3016114 (mod 8388608): B = 28463624646418 (mod 79164837199872), clock 43, endpoint 101547209594 + 282429536481 z. -/
def route909 : Chain :=
  ⟨⟨28463624646418, 79164837199872⟩, 43, [], 43⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28463624646418 79164837199872 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 3016203 (mod 8388608): B = 28464464555794 (mod 79164837199872), clock 43, endpoint 33850068689 + 94143178827 z. -/
def route910 : Chain :=
  ⟨⟨28464464555794, 79164837199872⟩, 43, [], 43⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28464464555794 79164837199872 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 3017156 (mod 8388608): B = 28473458192146 (mod 79164837199872), clock 43, endpoint 914240626940 + 2541865828329 z. -/
def route911 : Chain :=
  ⟨⟨28473458192146, 79164837199872⟩, 43, [], 43⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28473458192146 79164837199872 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 3017387 (mod 8388608): B = 28475638181650 (mod 79164837199872), clock 43, endpoint 33863356415 + 94143178827 z. -/
def route912 : Chain :=
  ⟨⟨28475638181650, 79164837199872⟩, 43, [], 43⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28475638181650 79164837199872 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 3017479 (mod 8388608): B = 28476506402578 (mod 79164837199872), clock 43, endpoint 11288129636 + 31381059609 z. -/
def route913 : Chain :=
  ⟨⟨28476506402578, 79164837199872⟩, 43, [], 43⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28476506402578 79164837199872 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 3018153 (mod 8388608): B = 28482867064594 (mod 79164837199872), clock 43, endpoint 11290651013 + 31381059609 z. -/
def route914 : Chain :=
  ⟨⟨28482867064594, 79164837199872⟩, 43, [], 43⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28482867064594 79164837199872 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 3018466 (mod 8388608): B = 28485820903186 (mod 79164837199872), clock 43, endpoint 33875465753 + 94143178827 z. -/
def route915 : Chain :=
  ⟨⟨28485820903186, 79164837199872⟩, 43, [], 43⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28485820903186 79164837199872 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 3018497 (mod 8388608): B = 28486113455890 (mod 79164837199872), clock 43, endpoint 304882322915 + 847288609443 z. -/
def route916 : Chain :=
  ⟨⟨28486113455890, 79164837199872⟩, 43, [], 43⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28486113455890 79164837199872 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 3018663 (mod 8388608): B = 28487680028434 (mod 79164837199872), clock 43, endpoint 11292558878 + 31381059609 z. -/
def route917 : Chain :=
  ⟨⟨28487680028434, 79164837199872⟩, 43, [], 43⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28487680028434 79164837199872 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 3018828 (mod 8388608): B = 28489237163794 (mod 79164837199872), clock 43, endpoint 101638585154 + 282429536481 z. -/
def route918 : Chain :=
  ⟨⟨28489237163794, 79164837199872⟩, 43, [], 43⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28489237163794 79164837199872 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 3018896 (mod 8388608): B = 28489878892306 (mod 79164837199872), clock 43, endpoint 304922623778 + 847288609443 z. -/
def route919 : Chain :=
  ⟨⟨28489878892306, 79164837199872⟩, 43, [], 43⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28489878892306 79164837199872 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 3019444 (mod 8388608): B = 28495050469138 (mod 79164837199872), clock 43, endpoint 304977974339 + 847288609443 z. -/
def route920 : Chain :=
  ⟨⟨28495050469138, 79164837199872⟩, 43, [], 43⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28495050469138 79164837199872 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 3019490 (mod 8388608): B = 28495484579602 (mod 79164837199872), clock 43, endpoint 101660873519 + 282429536481 z. -/
def route921 : Chain :=
  ⟨⟨28495484579602, 79164837199872⟩, 43, [], 43⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28495484579602 79164837199872 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 3019709 (mod 8388608): B = 28497551322898 (mod 79164837199872), clock 43, endpoint 3765490625 + 10460353203 z. -/
def route922 : Chain :=
  ⟨⟨28497551322898, 79164837199872⟩, 43, [], 43⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28497551322898 79164837199872 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 3019866 (mod 8388608): B = 28499032960786 (mod 79164837199872), clock 43, endpoint 305020598312 + 847288609443 z. -/
def route923 : Chain :=
  ⟨⟨28499032960786, 79164837199872⟩, 43, [], 43⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28499032960786 79164837199872 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 3019881 (mod 8388608): B = 28499174518546 (mod 79164837199872), clock 43, endpoint 3765705104 + 10460353203 z. -/
def route924 : Chain :=
  ⟨⟨28499174518546, 79164837199872⟩, 43, [], 43⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28499174518546 79164837199872 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 3020240 (mod 8388608): B = 28502562467602 (mod 79164837199872), clock 43, endpoint 33895374896 + 94143178827 z. -/
def route925 : Chain :=
  ⟨⟨28502562467602, 79164837199872⟩, 43, [], 43⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28502562467602 79164837199872 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 3020464 (mod 8388608): B = 28504676396818 (mod 79164837199872), clock 43, endpoint 101693666369 + 282429536481 z. -/
def route926 : Chain :=
  ⟨⟨28504676396818, 79164837199872⟩, 43, [], 43⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28504676396818 79164837199872 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 3020532 (mod 8388608): B = 28505318125330 (mod 79164837199872), clock 43, endpoint 305087867423 + 847288609443 z. -/
def route927 : Chain :=
  ⟨⟨28505318125330, 79164837199872⟩, 43, [], 43⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28505318125330 79164837199872 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 3020623 (mod 8388608): B = 28506176909074 (mod 79164837199872), clock 43, endpoint 33899673206 + 94143178827 z. -/
def route928 : Chain :=
  ⟨⟨28506176909074, 79164837199872⟩, 43, [], 43⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28506176909074 79164837199872 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 3021031 (mod 8388608): B = 28510027280146 (mod 79164837199872), clock 43, endpoint 11301417362 + 31381059609 z. -/
def route929 : Chain :=
  ⟨⟨28510027280146, 79164837199872⟩, 43, [], 43⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28510027280146 79164837199872 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 3021391 (mod 8388608): B = 28513424666386 (mod 79164837199872), clock 43, endpoint 33908292272 + 94143178827 z. -/
def route930 : Chain :=
  ⟨⟨28513424666386, 79164837199872⟩, 43, [], 43⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28513424666386 79164837199872 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 3021648 (mod 8388608): B = 28515850022674 (mod 79164837199872), clock 43, endpoint 101733529547 + 282429536481 z. -/
def route931 : Chain :=
  ⟨⟨28515850022674, 79164837199872⟩, 43, [], 43⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28515850022674 79164837199872 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 3022170 (mod 8388608): B = 28520776232722 (mod 79164837199872), clock 43, endpoint 101751104360 + 282429536481 z. -/
def route932 : Chain :=
  ⟨⟨28520776232722, 79164837199872⟩, 43, [], 43⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28520776232722 79164837199872 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 3022359 (mod 8388608): B = 28522559860498 (mod 79164837199872), clock 43, endpoint 101757467654 + 282429536481 z. -/
def route933 : Chain :=
  ⟨⟨28522559860498, 79164837199872⟩, 43, [], 43⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28522559860498 79164837199872 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 3022400 (mod 8388608): B = 28522946785042 (mod 79164837199872), clock 43, endpoint 33919616018 + 94143178827 z. -/
def route934 : Chain :=
  ⟨⟨28522946785042, 79164837199872⟩, 43, [], 43⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28522946785042 79164837199872 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 3022896 (mod 8388608): B = 28527627628306 (mod 79164837199872), clock 43, endpoint 915979927412 + 2541865828329 z. -/
def route935 : Chain :=
  ⟨⟨28527627628306, 79164837199872⟩, 43, [], 43⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28527627628306 79164837199872 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 3023134 (mod 8388608): B = 28529873678098 (mod 79164837199872), clock 43, endpoint 305350681583 + 847288609443 z. -/
def route936 : Chain :=
  ⟨⟨28529873678098, 79164837199872⟩, 43, [], 43⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28529873678098 79164837199872 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 3023140 (mod 8388608): B = 28529930301202 (mod 79164837199872), clock 43, endpoint 916053862832 + 2541865828329 z. -/
def route937 : Chain :=
  ⟨⟨28529930301202, 79164837199872⟩, 43, [], 43⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28529930301202 79164837199872 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 3023156 (mod 8388608): B = 28530081296146 (mod 79164837199872), clock 43, endpoint 101784301229 + 282429536481 z. -/
def route938 : Chain :=
  ⟨⟨28530081296146, 79164837199872⟩, 43, [], 43⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28530081296146 79164837199872 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 3023442 (mod 8388608): B = 28532780330770 (mod 79164837199872), clock 43, endpoint 33931310114 + 94143178827 z. -/
def route939 : Chain :=
  ⟨⟨28532780330770, 79164837199872⟩, 43, [], 43⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28532780330770 79164837199872 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 3023543 (mod 8388608): B = 28533733486354 (mod 79164837199872), clock 43, endpoint 101797330832 + 282429536481 z. -/
def route940 : Chain :=
  ⟨⟨28533733486354, 79164837199872⟩, 43, [], 43⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28533733486354 79164837199872 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 3023614 (mod 8388608): B = 28534403526418 (mod 79164837199872), clock 43, endpoint 305399163827 + 847288609443 z. -/
def route941 : Chain :=
  ⟨⟨28534403526418, 79164837199872⟩, 43, [], 43⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28534403526418 79164837199872 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 3023632 (mod 8388608): B = 28534573395730 (mod 79164837199872), clock 43, endpoint 101800327304 + 282429536481 z. -/
def route942 : Chain :=
  ⟨⟨28534573395730, 79164837199872⟩, 43, [], 43⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28534573395730 79164837199872 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 3024003 (mod 8388608): B = 28538074590994 (mod 79164837199872), clock 43, endpoint 101812818215 + 282429536481 z. -/
def route943 : Chain :=
  ⟨⟨28538074590994, 79164837199872⟩, 43, [], 43⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28538074590994 79164837199872 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 3024403 (mod 8388608): B = 28541849464594 (mod 79164837199872), clock 43, endpoint 305478856514 + 847288609443 z. -/
def route944 : Chain :=
  ⟨⟨28541849464594, 79164837199872⟩, 43, [], 43⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28541849464594 79164837199872 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 3024695 (mod 8388608): B = 28544605122322 (mod 79164837199872), clock 43, endpoint 305508349883 + 847288609443 z. -/
def route945 : Chain :=
  ⟨⟨28544605122322, 79164837199872⟩, 43, [], 43⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28544605122322 79164837199872 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 3024990 (mod 8388608): B = 28547389091602 (mod 79164837199872), clock 43, endpoint 101846048753 + 282429536481 z. -/
def route946 : Chain :=
  ⟨⟨28547389091602, 79164837199872⟩, 43, [], 43⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28547389091602 79164837199872 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 3025140 (mod 8388608): B = 28548804669202 (mod 79164837199872), clock 43, endpoint 101851098986 + 282429536481 z. -/
def route947 : Chain :=
  ⟨⟨28548804669202, 79164837199872⟩, 43, [], 43⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28548804669202 79164837199872 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 3025209 (mod 8388608): B = 28549455834898 (mod 79164837199872), clock 43, endpoint 3772348967 + 10460353203 z. -/
def route948 : Chain :=
  ⟨⟨28549455834898, 79164837199872⟩, 43, [], 43⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28549455834898 79164837199872 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 3025494 (mod 8388608): B = 28552145432338 (mod 79164837199872), clock 43, endpoint 305589052613 + 847288609443 z. -/
def route949 : Chain :=
  ⟨⟨28552145432338, 79164837199872⟩, 43, [], 43⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28552145432338 79164837199872 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 3026004 (mod 8388608): B = 28556958396178 (mod 79164837199872), clock 43, endpoint 305640564995 + 847288609443 z. -/
def route950 : Chain :=
  ⟨⟨28556958396178, 79164837199872⟩, 43, [], 43⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28556958396178 79164837199872 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 3026127 (mod 8388608): B = 28558119169810 (mod 79164837199872), clock 43, endpoint 33961443176 + 94143178827 z. -/
def route951 : Chain :=
  ⟨⟨28558119169810, 79164837199872⟩, 43, [], 43⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28558119169810 79164837199872 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 3026747 (mod 8388608): B = 28563970223890 (mod 79164837199872), clock 43, endpoint 305715611468 + 847288609443 z. -/
def route952 : Chain :=
  ⟨⟨28563970223890, 79164837199872⟩, 43, [], 43⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28563970223890 79164837199872 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 3026927 (mod 8388608): B = 28565668917010 (mod 79164837199872), clock 43, endpoint 3774491264 + 10460353203 z. -/
def route953 : Chain :=
  ⟨⟨28565668917010, 79164837199872⟩, 43, [], 43⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28565668917010 79164837199872 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 3026944 (mod 8388608): B = 28565829349138 (mod 79164837199872), clock 43, endpoint 305735509388 + 847288609443 z. -/
def route954 : Chain :=
  ⟨⟨28565829349138, 79164837199872⟩, 43, [], 43⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28565829349138 79164837199872 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 3027376 (mod 8388608): B = 28569906212626 (mod 79164837199872), clock 43, endpoint 33975460379 + 94143178827 z. -/
def route955 : Chain :=
  ⟨⟨28569906212626, 79164837199872⟩, 43, [], 43⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28569906212626 79164837199872 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 3027863 (mod 8388608): B = 28574502121234 (mod 79164837199872), clock 43, endpoint 33980925854 + 94143178827 z. -/
def route956 : Chain :=
  ⟨⟨28574502121234, 79164837199872⟩, 43, [], 43⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28574502121234 79164837199872 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 3027898 (mod 8388608): B = 28574832422674 (mod 79164837199872), clock 43, endpoint 33981318650 + 94143178827 z. -/
def route957 : Chain :=
  ⟨⟨28574832422674, 79164837199872⟩, 43, [], 43⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28574832422674 79164837199872 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 3028018 (mod 8388608): B = 28575964884754 (mod 79164837199872), clock 43, endpoint 917531965226 + 2541865828329 z. -/
def route958 : Chain :=
  ⟨⟨28575964884754, 79164837199872⟩, 43, [], 43⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28575964884754 79164837199872 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 3028297 (mod 8388608): B = 28578597859090 (mod 79164837199872), clock 43, endpoint 101957389571 + 282429536481 z. -/
def route959 : Chain :=
  ⟨⟨28578597859090, 79164837199872⟩, 43, [], 43⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28578597859090 79164837199872 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 3028400 (mod 8388608): B = 28579569889042 (mod 79164837199872), clock 43, endpoint 8258829449177 + 22876792454961 z. -/
def route960 : Chain :=
  ⟨⟨28579569889042, 79164837199872⟩, 43, [], 43⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28579569889042 79164837199872 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 3029043 (mod 8388608): B = 28585637998354 (mod 79164837199872), clock 43, endpoint 101982506066 + 282429536481 z. -/
def route961 : Chain :=
  ⟨⟨28585637998354, 79164837199872⟩, 43, [], 43⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28585637998354 79164837199872 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 3029074 (mod 8388608): B = 28585930551058 (mod 79164837199872), clock 43, endpoint 101983549781 + 282429536481 z. -/
def route962 : Chain :=
  ⟨⟨28585930551058, 79164837199872⟩, 43, [], 43⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28585930551058 79164837199872 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 3029404 (mod 8388608): B = 28589044821778 (mod 79164837199872), clock 43, endpoint 305983980884 + 847288609443 z. -/
def route963 : Chain :=
  ⟨⟨28589044821778, 79164837199872⟩, 43, [], 43⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28589044821778 79164837199872 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 3029569 (mod 8388608): B = 28590601957138 (mod 79164837199872), clock 43, endpoint 34000071851 + 94143178827 z. -/
def route964 : Chain :=
  ⟨⟨28590601957138, 79164837199872⟩, 43, [], 43⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28590601957138 79164837199872 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 3029724 (mod 8388608): B = 28592064720658 (mod 79164837199872), clock 43, endpoint 102005434127 + 282429536481 z. -/
def route965 : Chain :=
  ⟨⟨28592064720658, 79164837199872⟩, 43, [], 43⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28592064720658 79164837199872 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 3029778 (mod 8388608): B = 28592574328594 (mod 79164837199872), clock 43, endpoint 34002417404 + 94143178827 z. -/
def route966 : Chain :=
  ⟨⟨28592574328594, 79164837199872⟩, 43, [], 43⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28592574328594 79164837199872 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 3029788 (mod 8388608): B = 28592668700434 (mod 79164837199872), clock 43, endpoint 306022766678 + 847288609443 z. -/
def route967 : Chain :=
  ⟨⟨28592668700434, 79164837199872⟩, 43, [], 43⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28592668700434 79164837199872 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 3029968 (mod 8388608): B = 28594367393554 (mod 79164837199872), clock 43, endpoint 102013649174 + 282429536481 z. -/
def route968 : Chain :=
  ⟨⟨28594367393554, 79164837199872⟩, 43, [], 43⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28594367393554 79164837199872 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 3030255 (mod 8388608): B = 28597075865362 (mod 79164837199872), clock 43, endpoint 11335923551 + 31381059609 z. -/
def route969 : Chain :=
  ⟨⟨28597075865362, 79164837199872⟩, 43, [], 43⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28597075865362 79164837199872 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 3030753 (mod 8388608): B = 28601775582994 (mod 79164837199872), clock 43, endpoint 34013359577 + 94143178827 z. -/
def route970 : Chain :=
  ⟨⟨28601775582994, 79164837199872⟩, 43, [], 43⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28601775582994 79164837199872 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 3030857 (mod 8388608): B = 28602757050130 (mod 79164837199872), clock 43, endpoint 34014526742 + 94143178827 z. -/
def route971 : Chain :=
  ⟨⟨28602757050130, 79164837199872⟩, 43, [], 43⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28602757050130 79164837199872 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 3031012 (mod 8388608): B = 28604219813650 (mod 79164837199872), clock 43, endpoint 102048798800 + 282429536481 z. -/
def route972 : Chain :=
  ⟨⟨28604219813650, 79164837199872⟩, 43, [], 43⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28604219813650 79164837199872 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 3031310 (mod 8388608): B = 28607032094482 (mod 79164837199872), clock 43, endpoint 34019610644 + 94143178827 z. -/
def route973 : Chain :=
  ⟨⟨28607032094482, 79164837199872⟩, 43, [], 43⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28607032094482 79164837199872 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 3032065 (mod 8388608): B = 28614157168402 (mod 79164837199872), clock 43, endpoint 3780898202 + 10460353203 z. -/
def route974 : Chain :=
  ⟨⟨28614157168402, 79164837199872⟩, 43, [], 43⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28614157168402 79164837199872 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 3032456 (mod 8388608): B = 28617847107346 (mod 79164837199872), clock 43, endpoint 306292247147 + 847288609443 z. -/
def route975 : Chain :=
  ⟨⟨28617847107346, 79164837199872⟩, 43, [], 43⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28617847107346 79164837199872 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 3032494 (mod 8388608): B = 28618205720338 (mod 79164837199872), clock 43, endpoint 34032898370 + 94143178827 z. -/
def route976 : Chain :=
  ⟨⟨28618205720338, 79164837199872⟩, 43, [], 43⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28618205720338 79164837199872 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 3032943 (mod 8388608): B = 28622443015954 (mod 79164837199872), clock 43, endpoint 3781993043 + 10460353203 z. -/
def route977 : Chain :=
  ⟨⟨28622443015954, 79164837199872⟩, 43, [], 43⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28622443015954 79164837199872 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 3033050 (mod 8388608): B = 28623452794642 (mod 79164837199872), clock 43, endpoint 34039138214 + 94143178827 z. -/
def route978 : Chain :=
  ⟨⟨28623452794642, 79164837199872⟩, 43, [], 43⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28623452794642 79164837199872 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 3033183 (mod 8388608): B = 28624707940114 (mod 79164837199872), clock 43, endpoint 11346876947 + 31381059609 z. -/
def route979 : Chain :=
  ⟨⟨28624707940114, 79164837199872⟩, 43, [], 43⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28624707940114 79164837199872 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 3033495 (mod 8388608): B = 28627652341522 (mod 79164837199872), clock 43, endpoint 102132397001 + 282429536481 z. -/
def route980 : Chain :=
  ⟨⟨28627652341522, 79164837199872⟩, 43, [], 43⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28627652341522 79164837199872 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 3034110 (mod 8388608): B = 28633456209682 (mod 79164837199872), clock 43, endpoint 919377926633 + 2541865828329 z. -/
def route981 : Chain :=
  ⟨⟨28633456209682, 79164837199872⟩, 43, [], 43⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28633456209682 79164837199872 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 3034329 (mod 8388608): B = 28635522952978 (mod 79164837199872), clock 43, endpoint 11351164034 + 31381059609 z. -/
def route982 : Chain :=
  ⟨⟨28635522952978, 79164837199872⟩, 43, [], 43⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28635522952978 79164837199872 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 3034530 (mod 8388608): B = 28637419826962 (mod 79164837199872), clock 43, endpoint 102167243615 + 282429536481 z. -/
def route983 : Chain :=
  ⟨⟨28637419826962, 79164837199872⟩, 43, [], 43⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28637419826962 79164837199872 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 3034582 (mod 8388608): B = 28637910560530 (mod 79164837199872), clock 43, endpoint 34056331454 + 94143178827 z. -/
def route984 : Chain :=
  ⟨⟨28637910560530, 79164837199872⟩, 43, [], 43⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28637910560530 79164837199872 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 3035871 (mod 8388608): B = 28650075090706 (mod 79164837199872), clock 43, endpoint 34070797568 + 94143178827 z. -/
def route985 : Chain :=
  ⟨⟨28650075090706, 79164837199872⟩, 43, [], 43⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28650075090706 79164837199872 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 3036115 (mod 8388608): B = 28652377763602 (mod 79164837199872), clock 43, endpoint 34073535917 + 94143178827 z. -/
def route986 : Chain :=
  ⟨⟨28652377763602, 79164837199872⟩, 43, [], 43⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28652377763602 79164837199872 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 3036201 (mod 8388608): B = 28653189361426 (mod 79164837199872), clock 43, endpoint 102223503218 + 282429536481 z. -/
def route987 : Chain :=
  ⟨⟨28653189361426, 79164837199872⟩, 43, [], 43⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28653189361426 79164837199872 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 3036374 (mod 8388608): B = 28654821994258 (mod 79164837199872), clock 43, endpoint 306687983456 + 847288609443 z. -/
def route988 : Chain :=
  ⟨⟨28654821994258, 79164837199872⟩, 43, [], 43⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28654821994258 79164837199872 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 3036745 (mod 8388608): B = 28658323189522 (mod 79164837199872), clock 43, endpoint 34080606245 + 94143178827 z. -/
def route989 : Chain :=
  ⟨⟨28658323189522, 79164837199872⟩, 43, [], 43⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28658323189522 79164837199872 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 3037310 (mod 8388608): B = 28663655198482 (mod 79164837199872), clock 43, endpoint 306782523830 + 847288609443 z. -/
def route990 : Chain :=
  ⟨⟨28663655198482, 79164837199872⟩, 43, [], 43⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28663655198482 79164837199872 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 3037385 (mod 8388608): B = 28664362987282 (mod 79164837199872), clock 43, endpoint 102263366396 + 282429536481 z. -/
def route991 : Chain :=
  ⟨⟨28664362987282, 79164837199872⟩, 43, [], 43⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28664362987282 79164837199872 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 3037662 (mod 8388608): B = 28666977087250 (mod 79164837199872), clock 43, endpoint 102272692493 + 282429536481 z. -/
def route992 : Chain :=
  ⟨⟨28666977087250, 79164837199872⟩, 43, [], 43⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28666977087250 79164837199872 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 3037916 (mod 8388608): B = 28669374131986 (mod 79164837199872), clock 43, endpoint 102281244221 + 282429536481 z. -/
def route993 : Chain :=
  ⟨⟨28669374131986, 79164837199872⟩, 43, [], 43⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28669374131986 79164837199872 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 3038091 (mod 8388608): B = 28671025639186 (mod 79164837199872), clock 43, endpoint 11365237352 + 31381059609 z. -/
def route994 : Chain :=
  ⟨⟨28671025639186, 79164837199872⟩, 43, [], 43⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28671025639186 79164837199872 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 3038157 (mod 8388608): B = 28671648493330 (mod 79164837199872), clock 43, endpoint 3788494751 + 10460353203 z. -/
def route995 : Chain :=
  ⟨⟨28671648493330, 79164837199872⟩, 43, [], 43⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28671648493330 79164837199872 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 3038308 (mod 8388608): B = 28673073508114 (mod 79164837199872), clock 43, endpoint 34098147389 + 94143178827 z. -/
def route996 : Chain :=
  ⟨⟨28673073508114, 79164837199872⟩, 43, [], 43⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28673073508114 79164837199872 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 3038481 (mod 8388608): B = 28674706140946 (mod 79164837199872), clock 43, endpoint 34100088923 + 94143178827 z. -/
def route997 : Chain :=
  ⟨⟨28674706140946, 79164837199872⟩, 43, [], 43⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28674706140946 79164837199872 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 3038505 (mod 8388608): B = 28674932633362 (mod 79164837199872), clock 43, endpoint 11366786090 + 31381059609 z. -/
def route998 : Chain :=
  ⟨⟨28674932633362, 79164837199872⟩, 43, [], 43⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28674932633362 79164837199872 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 3038607 (mod 8388608): B = 28675895226130 (mod 79164837199872), clock 43, endpoint 102304508969 + 282429536481 z. -/
def route999 : Chain :=
  ⟨⟨28675895226130, 79164837199872⟩, 43, [], 43⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28675895226130 79164837199872 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 3038843 (mod 8388608): B = 28678122401554 (mod 79164837199872), clock 43, endpoint 306937363994 + 847288609443 z. -/
def route1000 : Chain :=
  ⟨⟨28678122401554, 79164837199872⟩, 43, [], 43⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28678122401554 79164837199872 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 3038941 (mod 8388608): B = 28679047245586 (mod 79164837199872), clock 43, endpoint 34105251386 + 94143178827 z. -/
def route1001 : Chain :=
  ⟨⟨28679047245586, 79164837199872⟩, 43, [], 43⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28679047245586 79164837199872 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 3039188 (mod 8388608): B = 28681378230034 (mod 79164837199872), clock 43, endpoint 920916631817 + 2541865828329 z. -/
def route1002 : Chain :=
  ⟨⟨28681378230034, 79164837199872⟩, 43, [], 43⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28681378230034 79164837199872 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 3039332 (mod 8388608): B = 28682737184530 (mod 79164837199872), clock 43, endpoint 102328918427 + 282429536481 z. -/
def route1003 : Chain :=
  ⟨⟨28682737184530, 79164837199872⟩, 43, [], 43⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28682737184530 79164837199872 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 3039689 (mod 8388608): B = 28686106259218 (mod 79164837199872), clock 43, endpoint 11371215332 + 31381059609 z. -/
def route1004 : Chain :=
  ⟨⟨28686106259218, 79164837199872⟩, 43, [], 43⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28686106259218 79164837199872 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 3040060 (mod 8388608): B = 28689607454482 (mod 79164837199872), clock 43, endpoint 307060286681 + 847288609443 z. -/
def route1005 : Chain :=
  ⟨⟨28689607454482, 79164837199872⟩, 43, [], 43⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28689607454482 79164837199872 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 3040103 (mod 8388608): B = 28690013253394 (mod 79164837199872), clock 43, endpoint 3790921358 + 10460353203 z. -/
def route1006 : Chain :=
  ⟨⟨28690013253394, 79164837199872⟩, 43, [], 43⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28690013253394 79164837199872 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 3040152 (mod 8388608): B = 28690475675410 (mod 79164837199872), clock 43, endpoint 34118842124 + 94143178827 z. -/
def route1007 : Chain :=
  ⟨⟨28690475675410, 79164837199872⟩, 43, [], 43⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28690475675410 79164837199872 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 3040481 (mod 8388608): B = 28693580508946 (mod 79164837199872), clock 43, endpoint 102367603217 + 282429536481 z. -/
def route1008 : Chain :=
  ⟨⟨28693580508946, 79164837199872⟩, 43, [], 43⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28693580508946 79164837199872 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 3040558 (mod 8388608): B = 28694307172114 (mod 79164837199872), clock 43, endpoint 11374466186 + 31381059609 z. -/
def route1009 : Chain :=
  ⟨⟨28694307172114, 79164837199872⟩, 43, [], 43⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28694307172114 79164837199872 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 3040674 (mod 8388608): B = 28695401885458 (mod 79164837199872), clock 43, endpoint 34124700395 + 94143178827 z. -/
def route1010 : Chain :=
  ⟨⟨28695401885458, 79164837199872⟩, 43, [], 43⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28695401885458 79164837199872 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 3041053 (mod 8388608): B = 28698978578194 (mod 79164837199872), clock 43, endpoint 102386861441 + 282429536481 z. -/
def route1011 : Chain :=
  ⟨⟨28698978578194, 79164837199872⟩, 43, [], 43⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28698978578194 79164837199872 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 3041074 (mod 8388608): B = 28699176759058 (mod 79164837199872), clock 43, endpoint 102387568475 + 282429536481 z. -/
def route1012 : Chain :=
  ⟨⟨28699176759058, 79164837199872⟩, 43, [], 43⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28699176759058 79164837199872 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 3041135 (mod 8388608): B = 28699752427282 (mod 79164837199872), clock 43, endpoint 3792208232 + 10460353203 z. -/
def route1013 : Chain :=
  ⟨⟨28699752427282, 79164837199872⟩, 43, [], 43⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28699752427282 79164837199872 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 3041266 (mod 8388608): B = 28700988698386 (mod 79164837199872), clock 43, endpoint 34131344258 + 94143178827 z. -/
def route1014 : Chain :=
  ⟨⟨28700988698386, 79164837199872⟩, 43, [], 43⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28700988698386 79164837199872 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 3042449 (mod 8388608): B = 28712152887058 (mod 79164837199872), clock 43, endpoint 34144620761 + 94143178827 z. -/
def route1015 : Chain :=
  ⟨⟨28712152887058, 79164837199872⟩, 43, [], 43⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28712152887058 79164837199872 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 3042640 (mod 8388608): B = 28713955389202 (mod 79164837199872), clock 43, endpoint 102440292914 + 282429536481 z. -/
def route1016 : Chain :=
  ⟨⟨28713955389202, 79164837199872⟩, 43, [], 43⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28713955389202 79164837199872 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 3042866 (mod 8388608): B = 28716088192786 (mod 79164837199872), clock 43, endpoint 307343705798 + 847288609443 z. -/
def route1017 : Chain :=
  ⟨⟨28716088192786, 79164837199872⟩, 43, [], 43⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28716088192786 79164837199872 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 3043460 (mod 8388608): B = 28721693880082 (mod 79164837199872), clock 43, endpoint 307403702570 + 847288609443 z. -/
def route1018 : Chain :=
  ⟨⟨28721693880082, 79164837199872⟩, 43, [], 43⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28721693880082 79164837199872 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 3043529 (mod 8388608): B = 28722345045778 (mod 79164837199872), clock 43, endpoint 34156741322 + 94143178827 z. -/
def route1019 : Chain :=
  ⟨⟨28722345045778, 79164837199872⟩, 43, [], 43⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28722345045778 79164837199872 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 3043544 (mod 8388608): B = 28722486603538 (mod 79164837199872), clock 43, endpoint 922236560894 + 2541865828329 z. -/
def route1020 : Chain :=
  ⟨⟨28722486603538, 79164837199872⟩, 43, [], 43⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28722486603538 79164837199872 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 3043984 (mod 8388608): B = 28726638964498 (mod 79164837199872), clock 43, endpoint 922369887056 + 2541865828329 z. -/
def route1021 : Chain :=
  ⟨⟨28726638964498, 79164837199872⟩, 43, [], 43⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28726638964498 79164837199872 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 3044356 (mod 8388608): B = 28730149596946 (mod 79164837199872), clock 43, endpoint 102498067586 + 282429536481 z. -/
def route1022 : Chain :=
  ⟨⟨28730149596946, 79164837199872⟩, 43, [], 43⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28730149596946 79164837199872 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 3045313 (mod 8388608): B = 28739180982034 (mod 79164837199872), clock 43, endpoint 307590864230 + 847288609443 z. -/
def route1023 : Chain :=
  ⟨⟨28739180982034, 79164837199872⟩, 43, [], 43⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28739180982034 79164837199872 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 3045374 (mod 8388608): B = 28739756650258 (mod 79164837199872), clock 43, endpoint 34177447280 + 94143178827 z. -/
def route1024 : Chain :=
  ⟨⟨28739756650258, 79164837199872⟩, 43, [], 43⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28739756650258 79164837199872 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 3045377 (mod 8388608): B = 28739784961810 (mod 79164837199872), clock 43, endpoint 34177480949 + 94143178827 z. -/
def route1025 : Chain :=
  ⟨⟨28739784961810, 79164837199872⟩, 43, [], 43⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28739784961810 79164837199872 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 3045458 (mod 8388608): B = 28740549373714 (mod 79164837199872), clock 43, endpoint 922816529723 + 2541865828329 z. -/
def route1026 : Chain :=
  ⟨⟨28740549373714, 79164837199872⟩, 43, [], 43⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28740549373714 79164837199872 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 3045470 (mod 8388608): B = 28740662619922 (mod 79164837199872), clock 43, endpoint 102535573988 + 282429536481 z. -/
def route1027 : Chain :=
  ⟨⟨28740662619922, 79164837199872⟩, 43, [], 43⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28740662619922 79164837199872 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 3045546 (mod 8388608): B = 28741379845906 (mod 79164837199872), clock 43, endpoint 307614398321 + 847288609443 z. -/
def route1028 : Chain :=
  ⟨⟨28741379845906, 79164837199872⟩, 43, [], 43⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28741379845906 79164837199872 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 3045888 (mod 8388608): B = 28744607362834 (mod 79164837199872), clock 43, endpoint 102549647306 + 282429536481 z. -/
def route1029 : Chain :=
  ⟨⟨28744607362834, 79164837199872⟩, 43, [], 43⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28744607362834 79164837199872 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 3045992 (mod 8388608): B = 28745588829970 (mod 79164837199872), clock 43, endpoint 102553148801 + 282429536481 z. -/
def route1030 : Chain :=
  ⟨⟨28745588829970, 79164837199872⟩, 43, [], 43⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28745588829970 79164837199872 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 3046102 (mod 8388608): B = 28746626920210 (mod 79164837199872), clock 43, endpoint 307670556917 + 847288609443 z. -/
def route1031 : Chain :=
  ⟨⟨28746626920210, 79164837199872⟩, 43, [], 43⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28746626920210 79164837199872 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 3046407 (mod 8388608): B = 28749505261330 (mod 79164837199872), clock 43, endpoint 3798782264 + 10460353203 z. -/
def route1032 : Chain :=
  ⟨⟨28749505261330, 79164837199872⟩, 43, [], 43⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28749505261330 79164837199872 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 3046800 (mod 8388608): B = 28753214074642 (mod 79164837199872), clock 43, endpoint 307741058183 + 847288609443 z. -/
def route1033 : Chain :=
  ⟨⟨28753214074642, 79164837199872⟩, 43, [], 43⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28753214074642 79164837199872 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 3047741 (mod 8388608): B = 28762094464786 (mod 79164837199872), clock 43, endpoint 34204011509 + 94143178827 z. -/
def route1034 : Chain :=
  ⟨⟨28762094464786, 79164837199872⟩, 43, [], 43⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28762094464786 79164837199872 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 3047915 (mod 8388608): B = 28763736534802 (mod 79164837199872), clock 43, endpoint 34205964266 + 94143178827 z. -/
def route1035 : Chain :=
  ⟨⟨28763736534802, 79164837199872⟩, 43, [], 43⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28763736534802 79164837199872 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 3048174 (mod 8388608): B = 28766180765458 (mod 79164837199872), clock 43, endpoint 102626612867 + 282429536481 z. -/
def route1036 : Chain :=
  ⟨⟨28766180765458, 79164837199872⟩, 43, [], 43⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28766180765458 79164837199872 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 3048221 (mod 8388608): B = 28766624313106 (mod 79164837199872), clock 43, endpoint 102628195274 + 282429536481 z. -/
def route1037 : Chain :=
  ⟨⟨28766624313106, 79164837199872⟩, 43, [], 43⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28766624313106 79164837199872 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 3048801 (mod 8388608): B = 28772097879826 (mod 79164837199872), clock 43, endpoint 102647722844 + 282429536481 z. -/
def route1038 : Chain :=
  ⟨⟨28772097879826, 79164837199872⟩, 43, [], 43⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28772097879826 79164837199872 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 3049272 (mod 8388608): B = 28776542793490 (mod 79164837199872), clock 43, endpoint 34221193526 + 94143178827 z. -/
def route1039 : Chain :=
  ⟨⟨28776542793490, 79164837199872⟩, 43, [], 43⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28776542793490 79164837199872 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 3049400 (mod 8388608): B = 28777750753042 (mod 79164837199872), clock 43, endpoint 11407543346 + 31381059609 z. -/
def route1040 : Chain :=
  ⟨⟨28777750753042, 79164837199872⟩, 43, [], 43⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28777750753042 79164837199872 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 3049879 (mod 8388608): B = 28782271164178 (mod 79164837199872), clock 43, endpoint 924156154703 + 2541865828329 z. -/
def route1041 : Chain :=
  ⟨⟨28782271164178, 79164837199872⟩, 43, [], 43⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28782271164178 79164837199872 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 3050143 (mod 8388608): B = 28784762580754 (mod 79164837199872), clock 43, endpoint 34230968534 + 94143178827 z. -/
def route1042 : Chain :=
  ⟨⟨28784762580754, 79164837199872⟩, 43, [], 43⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28784762580754 79164837199872 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 3050190 (mod 8388608): B = 28785206128402 (mod 79164837199872), clock 43, endpoint 34231496003 + 94143178827 z. -/
def route1043 : Chain :=
  ⟨⟨28785206128402, 79164837199872⟩, 43, [], 43⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28785206128402 79164837199872 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 3050514 (mod 8388608): B = 28788263776018 (mod 79164837199872), clock 43, endpoint 11411710724 + 31381059609 z. -/
def route1044 : Chain :=
  ⟨⟨28788263776018, 79164837199872⟩, 43, [], 43⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28788263776018 79164837199872 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 3050782 (mod 8388608): B = 28790792941330 (mod 79164837199872), clock 43, endpoint 308143258787 + 847288609443 z. -/
def route1045 : Chain :=
  ⟨⟨28790792941330, 79164837199872⟩, 43, [], 43⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28790792941330 79164837199872 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 3050825 (mod 8388608): B = 28791198740242 (mod 79164837199872), clock 43, endpoint 308147601989 + 847288609443 z. -/
def route1046 : Chain :=
  ⟨⟨28791198740242, 79164837199872⟩, 43, [], 43⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28791198740242 79164837199872 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 3051059 (mod 8388608): B = 28793407041298 (mod 79164837199872), clock 43, endpoint 34241248565 + 94143178827 z. -/
def route1047 : Chain :=
  ⟨⟨28793407041298, 79164837199872⟩, 43, [], 43⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28793407041298 79164837199872 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 3051148 (mod 8388608): B = 28794246950674 (mod 79164837199872), clock 43, endpoint 102726742166 + 282429536481 z. -/
def route1048 : Chain :=
  ⟨⟨28794246950674, 79164837199872⟩, 43, [], 43⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28794246950674 79164837199872 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 3051486 (mod 8388608): B = 28797436718866 (mod 79164837199872), clock 43, endpoint 308214366077 + 847288609443 z. -/
def route1049 : Chain :=
  ⟨⟨28797436718866, 79164837199872⟩, 43, [], 43⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28797436718866 79164837199872 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 3051571 (mod 8388608): B = 28798238879506 (mod 79164837199872), clock 43, endpoint 34246994609 + 94143178827 z. -/
def route1050 : Chain :=
  ⟨⟨28798238879506, 79164837199872⟩, 43, [], 43⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28798238879506 79164837199872 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 3051677 (mod 8388608): B = 28799239221010 (mod 79164837199872), clock 43, endpoint 3805353803 + 10460353203 z. -/
def route1051 : Chain :=
  ⟨⟨28799239221010, 79164837199872⟩, 43, [], 43⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28799239221010 79164837199872 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 3051865 (mod 8388608): B = 28801013411602 (mod 79164837199872), clock 43, endpoint 102750882284 + 282429536481 z. -/
def route1052 : Chain :=
  ⟨⟨28801013411602, 79164837199872⟩, 43, [], 43⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28801013411602 79164837199872 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 3052057 (mod 8388608): B = 28802825350930 (mod 79164837199872), clock 43, endpoint 34252448861 + 94143178827 z. -/
def route1053 : Chain :=
  ⟨⟨28802825350930, 79164837199872⟩, 43, [], 43⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28802825350930 79164837199872 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 3052084 (mod 8388608): B = 28803080154898 (mod 79164837199872), clock 43, endpoint 102758255624 + 282429536481 z. -/
def route1054 : Chain :=
  ⟨⟨28803080154898, 79164837199872⟩, 43, [], 43⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28803080154898 79164837199872 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 3052216 (mod 8388608): B = 28804325863186 (mod 79164837199872), clock 43, endpoint 102762699830 + 282429536481 z. -/
def route1055 : Chain :=
  ⟨⟨28804325863186, 79164837199872⟩, 43, [], 43⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28804325863186 79164837199872 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 3052480 (mod 8388608): B = 28806817279762 (mod 79164837199872), clock 43, endpoint 308314764722 + 847288609443 z. -/
def route1056 : Chain :=
  ⟨⟨28806817279762, 79164837199872⟩, 43, [], 43⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28806817279762 79164837199872 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 3052893 (mod 8388608): B = 28810714836754 (mod 79164837199872), clock 43, endpoint 34261831073 + 94143178827 z. -/
def route1057 : Chain :=
  ⟨⟨28810714836754, 79164837199872⟩, 43, [], 43⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28810714836754 79164837199872 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 3053474 (mod 8388608): B = 28816197840658 (mod 79164837199872), clock 43, endpoint 11422783829 + 31381059609 z. -/
def route1058 : Chain :=
  ⟨⟨28816197840658, 79164837199872⟩, 43, [], 43⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28816197840658 79164837199872 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 3053529 (mod 8388608): B = 28816716885778 (mod 79164837199872), clock 43, endpoint 3807663194 + 10460353203 z. -/
def route1059 : Chain :=
  ⟨⟨28816716885778, 79164837199872⟩, 43, [], 43⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28816716885778 79164837199872 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 3053744 (mod 8388608): B = 28818745880338 (mod 79164837199872), clock 43, endpoint 102814144877 + 282429536481 z. -/
def route1060 : Chain :=
  ⟨⟨28818745880338, 79164837199872⟩, 43, [], 43⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28818745880338 79164837199872 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 3054007 (mod 8388608): B = 28821227859730 (mod 79164837199872), clock 43, endpoint 34274333207 + 94143178827 z. -/
def route1061 : Chain :=
  ⟨⟨28821227859730, 79164837199872⟩, 43, [], 43⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28821227859730 79164837199872 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 3054316 (mod 8388608): B = 28824143949586 (mod 79164837199872), clock 43, endpoint 102833403101 + 282429536481 z. -/
def route1062 : Chain :=
  ⟨⟨28824143949586, 79164837199872⟩, 43, [], 43⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28824143949586 79164837199872 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 3055005 (mod 8388608): B = 28830646169362 (mod 79164837199872), clock 43, endpoint 11428511168 + 31381059609 z. -/
def route1063 : Chain :=
  ⟨⟨28830646169362, 79164837199872⟩, 43, [], 43⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28830646169362 79164837199872 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 3055018 (mod 8388608): B = 28830768852754 (mod 79164837199872), clock 43, endpoint 34285679399 + 94143178827 z. -/
def route1064 : Chain :=
  ⟨⟨28830768852754, 79164837199872⟩, 43, [], 43⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28830768852754 79164837199872 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 3055293 (mod 8388608): B = 28833364078354 (mod 79164837199872), clock 43, endpoint 308598890870 + 847288609443 z. -/
def route1065 : Chain :=
  ⟨⟨28833364078354, 79164837199872⟩, 43, [], 43⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28833364078354 79164837199872 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 3055565 (mod 8388608): B = 28835930992402 (mod 79164837199872), clock 43, endpoint 11430606080 + 31381059609 z. -/
def route1066 : Chain :=
  ⟨⟨28835930992402, 79164837199872⟩, 43, [], 43⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28835930992402 79164837199872 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 3055710 (mod 8388608): B = 28837299384082 (mod 79164837199872), clock 43, endpoint 308641009817 + 847288609443 z. -/
def route1067 : Chain :=
  ⟨⟨28837299384082, 79164837199872⟩, 43, [], 43⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28837299384082 79164837199872 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 3055775 (mod 8388608): B = 28837912801042 (mod 79164837199872), clock 43, endpoint 11431391672 + 31381059609 z. -/
def route1068 : Chain :=
  ⟨⟨28837912801042, 79164837199872⟩, 43, [], 43⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28837912801042 79164837199872 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 3055807 (mod 8388608): B = 28838214790930 (mod 79164837199872), clock 43, endpoint 11431511381 + 31381059609 z. -/
def route1069 : Chain :=
  ⟨⟨28838214790930, 79164837199872⟩, 43, [], 43⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28838214790930 79164837199872 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 3056043 (mod 8388608): B = 28840441966354 (mod 79164837199872), clock 43, endpoint 102891548126 + 282429536481 z. -/
def route1070 : Chain :=
  ⟨⟨28840441966354, 79164837199872⟩, 43, [], 43⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28840441966354 79164837199872 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 3056379 (mod 8388608): B = 28843612860178 (mod 79164837199872), clock 43, endpoint 308708581943 + 847288609443 z. -/
def route1071 : Chain :=
  ⟨⟨28843612860178, 79164837199872⟩, 43, [], 43⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28843612860178 79164837199872 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 3057074 (mod 8388608): B = 28850171703058 (mod 79164837199872), clock 43, endpoint 34308753356 + 94143178827 z. -/
def route1072 : Chain :=
  ⟨⟨28850171703058, 79164837199872⟩, 43, [], 43⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28850171703058 79164837199872 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 3057373 (mod 8388608): B = 28852993421074 (mod 79164837199872), clock 43, endpoint 11437369652 + 31381059609 z. -/
def route1073 : Chain :=
  ⟨⟨28852993421074, 79164837199872⟩, 43, [], 43⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28852993421074 79164837199872 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 3057404 (mod 8388608): B = 28853285973778 (mod 79164837199872), clock 43, endpoint 308812111733 + 847288609443 z. -/
def route1074 : Chain :=
  ⟨⟨28853285973778, 79164837199872⟩, 43, [], 43⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28853285973778 79164837199872 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 3057666 (mod 8388608): B = 28855758515986 (mod 79164837199872), clock 43, endpoint 34315397219 + 94143178827 z. -/
def route1075 : Chain :=
  ⟨⟨28855758515986, 79164837199872⟩, 43, [], 43⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28855758515986 79164837199872 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 3057767 (mod 8388608): B = 28856711671570 (mod 79164837199872), clock 43, endpoint 34316530715 + 94143178827 z. -/
def route1076 : Chain :=
  ⟨⟨28856711671570, 79164837199872⟩, 43, [], 43⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28856711671570 79164837199872 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 3057956 (mod 8388608): B = 28858495299346 (mod 79164837199872), clock 43, endpoint 102955955438 + 282429536481 z. -/
def route1077 : Chain :=
  ⟨⟨28858495299346, 79164837199872⟩, 43, [], 43⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28858495299346 79164837199872 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 3058207 (mod 8388608): B = 28860864032530 (mod 79164837199872), clock 43, endpoint 11440489574 + 31381059609 z. -/
def route1078 : Chain :=
  ⟨⟨28860864032530, 79164837199872⟩, 43, [], 43⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28860864032530 79164837199872 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 3058248 (mod 8388608): B = 28861250957074 (mod 79164837199872), clock 43, endpoint 11440642952 + 31381059609 z. -/
def route1079 : Chain :=
  ⟨⟨28861250957074, 79164837199872⟩, 43, [], 43⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28861250957074 79164837199872 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 3058304 (mod 8388608): B = 28861779439378 (mod 79164837199872), clock 43, endpoint 102967671980 + 282429536481 z. -/
def route1080 : Chain :=
  ⟨⟨28861779439378, 79164837199872⟩, 43, [], 43⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28861779439378 79164837199872 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 3058327 (mod 8388608): B = 28861996494610 (mod 79164837199872), clock 43, endpoint 102968446349 + 282429536481 z. -/
def route1081 : Chain :=
  ⟨⟨28861996494610, 79164837199872⟩, 43, [], 43⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28861996494610 79164837199872 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 3058360 (mod 8388608): B = 28862307921682 (mod 79164837199872), clock 43, endpoint 34323185801 + 94143178827 z. -/
def route1082 : Chain :=
  ⟨⟨28862307921682, 79164837199872⟩, 43, [], 43⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28862307921682 79164837199872 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 3058518 (mod 8388608): B = 28863798996754 (mod 79164837199872), clock 43, endpoint 308924630939 + 847288609443 z. -/
def route1083 : Chain :=
  ⟨⟨28863798996754, 79164837199872⟩, 43, [], 43⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28863798996754 79164837199872 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 3058653 (mod 8388608): B = 28865073016594 (mod 79164837199872), clock 43, endpoint 102979422191 + 282429536481 z. -/
def route1084 : Chain :=
  ⟨⟨28865073016594, 79164837199872⟩, 43, [], 43⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28865073016594 79164837199872 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 3058704 (mod 8388608): B = 28865554312978 (mod 79164837199872), clock 43, endpoint 308943417809 + 847288609443 z. -/
def route1085 : Chain :=
  ⟨⟨28865554312978, 79164837199872⟩, 43, [], 43⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28865554312978 79164837199872 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 3058985 (mod 8388608): B = 28868206161682 (mod 79164837199872), clock 43, endpoint 34330200014 + 94143178827 z. -/
def route1086 : Chain :=
  ⟨⟨28868206161682, 79164837199872⟩, 43, [], 43⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28868206161682 79164837199872 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 3059348 (mod 8388608): B = 28871631859474 (mod 79164837199872), clock 43, endpoint 103002821606 + 282429536481 z. -/
def route1087 : Chain :=
  ⟨⟨28871631859474, 79164837199872⟩, 43, [], 43⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28871631859474 79164837199872 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 3059439 (mod 8388608): B = 28872490643218 (mod 79164837199872), clock 43, endpoint 34335295139 + 94143178827 z. -/
def route1088 : Chain :=
  ⟨⟨28872490643218, 79164837199872⟩, 43, [], 43⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28872490643218 79164837199872 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 3059805 (mod 8388608): B = 28875944652562 (mod 79164837199872), clock 43, endpoint 103018207988 + 282429536481 z. -/
def route1089 : Chain :=
  ⟨⟨28875944652562, 79164837199872⟩, 43, [], 43⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28875944652562 79164837199872 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 3060691 (mod 8388608): B = 28884305997586 (mod 79164837199872), clock 43, endpoint 34349346011 + 94143178827 z. -/
def route1090 : Chain :=
  ⟨⟨28884305997586, 79164837199872⟩, 43, [], 43⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28884305997586 79164837199872 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 3060822 (mod 8388608): B = 28885542268690 (mod 79164837199872), clock 43, endpoint 103052448569 + 282429536481 z. -/
def route1091 : Chain :=
  ⟨⟨28885542268690, 79164837199872⟩, 43, [], 43⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28885542268690 79164837199872 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 3061379 (mod 8388608): B = 28890798780178 (mod 79164837199872), clock 43, endpoint 103071201770 + 282429536481 z. -/
def route1092 : Chain :=
  ⟨⟨28890798780178, 79164837199872⟩, 43, [], 43⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28890798780178 79164837199872 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 3061665 (mod 8388608): B = 28893497814802 (mod 79164837199872), clock 43, endpoint 34360276961 + 94143178827 z. -/
def route1093 : Chain :=
  ⟨⟨28893497814802, 79164837199872⟩, 43, [], 43⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28893497814802 79164837199872 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 3062046 (mod 8388608): B = 28897093381906 (mod 79164837199872), clock 43, endpoint 309280975427 + 847288609443 z. -/
def route1094 : Chain :=
  ⟨⟨28897093381906, 79164837199872⟩, 43, [], 43⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28897093381906 79164837199872 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 3062079 (mod 8388608): B = 28897404808978 (mod 79164837199872), clock 43, endpoint 103094769527 + 282429536481 z. -/
def route1095 : Chain :=
  ⟨⟨28897404808978, 79164837199872⟩, 43, [], 43⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28897404808978 79164837199872 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 3062226 (mod 8388608): B = 28898792075026 (mod 79164837199872), clock 43, endpoint 103099718756 + 282429536481 z. -/
def route1096 : Chain :=
  ⟨⟨28898792075026, 79164837199872⟩, 43, [], 43⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28898792075026 79164837199872 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 3062240 (mod 8388608): B = 28898924195602 (mod 79164837199872), clock 43, endpoint 103100190113 + 282429536481 z. -/
def route1097 : Chain :=
  ⟨⟨28898924195602, 79164837199872⟩, 43, [], 43⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28898924195602 79164837199872 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 3062382 (mod 8388608): B = 28900264275730 (mod 79164837199872), clock 43, endpoint 309314912996 + 847288609443 z. -/
def route1098 : Chain :=
  ⟨⟨28900264275730, 79164837199872⟩, 43, [], 43⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28900264275730 79164837199872 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 3062386 (mod 8388608): B = 28900302024466 (mod 79164837199872), clock 43, endpoint 11456122853 + 31381059609 z. -/
def route1099 : Chain :=
  ⟨⟨28900302024466, 79164837199872⟩, 43, [], 43⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28900302024466 79164837199872 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 3062727 (mod 8388608): B = 28903520104210 (mod 79164837199872), clock 43, endpoint 103116586538 + 282429536481 z. -/
def route1100 : Chain :=
  ⟨⟨28903520104210, 79164837199872⟩, 43, [], 43⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28903520104210 79164837199872 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 3063371 (mod 8388608): B = 28909597650706 (mod 79164837199872), clock 43, endpoint 34379422958 + 94143178827 z. -/
def route1101 : Chain :=
  ⟨⟨28909597650706, 79164837199872⟩, 43, [], 43⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28909597650706 79164837199872 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 3064033 (mod 8388608): B = 28915845066514 (mod 79164837199872), clock 43, endpoint 34386852413 + 94143178827 z. -/
def route1102 : Chain :=
  ⟨⟨28915845066514, 79164837199872⟩, 43, [], 43⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28915845066514 79164837199872 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 3064094 (mod 8388608): B = 28916420734738 (mod 79164837199872), clock 43, endpoint 103162610999 + 282429536481 z. -/
def route1103 : Chain :=
  ⟨⟨28916420734738, 79164837199872⟩, 43, [], 43⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28916420734738 79164837199872 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 3064379 (mod 8388608): B = 28919110332178 (mod 79164837199872), clock 43, endpoint 309516619331 + 847288609443 z. -/
def route1104 : Chain :=
  ⟨⟨28919110332178, 79164837199872⟩, 43, [], 43⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28919110332178 79164837199872 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 3065149 (mod 8388608): B = 28926376963858 (mod 79164837199872), clock 43, endpoint 34399376993 + 94143178827 z. -/
def route1105 : Chain :=
  ⟨⟨28926376963858, 79164837199872⟩, 43, [], 43⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28926376963858 79164837199872 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 3065426 (mod 8388608): B = 28928991063826 (mod 79164837199872), clock 43, endpoint 34402485692 + 94143178827 z. -/
def route1106 : Chain :=
  ⟨⟨28928991063826, 79164837199872⟩, 43, [], 43⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28928991063826 79164837199872 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 3065839 (mod 8388608): B = 28932888620818 (mod 79164837199872), clock 43, endpoint 11469040229 + 31381059609 z. -/
def route1107 : Chain :=
  ⟨⟨28932888620818, 79164837199872⟩, 43, [], 43⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28932888620818 79164837199872 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 3066148 (mod 8388608): B = 28935804710674 (mod 79164837199872), clock 43, endpoint 103231765532 + 282429536481 z. -/
def route1108 : Chain :=
  ⟨⟨28935804710674, 79164837199872⟩, 43, [], 43⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28935804710674 79164837199872 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 3066221 (mod 8388608): B = 28936493625106 (mod 79164837199872), clock 43, endpoint 11470469258 + 31381059609 z. -/
def route1109 : Chain :=
  ⟨⟨28936493625106, 79164837199872⟩, 43, [], 43⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28936493625106 79164837199872 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 3066339 (mod 8388608): B = 28937607212818 (mod 79164837199872), clock 43, endpoint 309714588488 + 847288609443 z. -/
def route1110 : Chain :=
  ⟨⟨28937607212818, 79164837199872⟩, 43, [], 43⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28937607212818 79164837199872 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 3066527 (mod 8388608): B = 28939381403410 (mod 79164837199872), clock 43, endpoint 11471613977 + 31381059609 z. -/
def route1111 : Chain :=
  ⟨⟨28939381403410, 79164837199872⟩, 43, [], 43⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28939381403410 79164837199872 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 3066845 (mod 8388608): B = 28942382427922 (mod 79164837199872), clock 43, endpoint 103255232285 + 282429536481 z. -/
def route1112 : Chain :=
  ⟨⟨28942382427922, 79164837199872⟩, 43, [], 43⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28942382427922 79164837199872 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 3067200 (mod 8388608): B = 28945732628242 (mod 79164837199872), clock 43, endpoint 34422394835 + 94143178827 z. -/
def route1113 : Chain :=
  ⟨⟨28945732628242, 79164837199872⟩, 43, [], 43⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28945732628242 79164837199872 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 3067262 (mod 8388608): B = 28946317733650 (mod 79164837199872), clock 43, endpoint 103269271934 + 282429536481 z. -/
def route1114 : Chain :=
  ⟨⟨28946317733650, 79164837199872⟩, 43, [], 43⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28946317733650 79164837199872 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 3067600 (mod 8388608): B = 28949507501842 (mod 79164837199872), clock 43, endpoint 103280651795 + 282429536481 z. -/
def route1115 : Chain :=
  ⟨⟨28949507501842, 79164837199872⟩, 43, [], 43⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28949507501842 79164837199872 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 3067738 (mod 8388608): B = 28950809833234 (mod 79164837199872), clock 43, endpoint 103285298009 + 282429536481 z. -/
def route1116 : Chain :=
  ⟨⟨28950809833234, 79164837199872⟩, 43, [], 43⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28950809833234 79164837199872 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 3067792 (mod 8388608): B = 28951319441170 (mod 79164837199872), clock 43, endpoint 34429038698 + 94143178827 z. -/
def route1117 : Chain :=
  ⟨⟨28951319441170, 79164837199872⟩, 43, [], 43⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28951319441170 79164837199872 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 3067824 (mod 8388608): B = 28951621431058 (mod 79164837199872), clock 43, endpoint 2788781223845 + 7625597484987 z. -/
def route1118 : Chain :=
  ⟨⟨28951621431058, 79164837199872⟩, 43, [], 43⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28951621431058 79164837199872 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 3067862 (mod 8388608): B = 28951980044050 (mod 79164837199872), clock 43, endpoint 34429824290 + 94143178827 z. -/
def route1119 : Chain :=
  ⟨⟨28951980044050, 79164837199872⟩, 43, [], 43⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28951980044050 79164837199872 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 3068163 (mod 8388608): B = 28954820636434 (mod 79164837199872), clock 43, endpoint 11477734112 + 31381059609 z. -/
def route1120 : Chain :=
  ⟨⟨28954820636434, 79164837199872⟩, 43, [], 43⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28954820636434 79164837199872 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 3068386 (mod 8388608): B = 28956925128466 (mod 79164837199872), clock 43, endpoint 34435705007 + 94143178827 z. -/
def route1121 : Chain :=
  ⟨⟨28956925128466, 79164837199872⟩, 43, [], 43⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28956925128466 79164837199872 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 3068489 (mod 8388608): B = 28957897158418 (mod 79164837199872), clock 43, endpoint 34436860949 + 94143178827 z. -/
def route1122 : Chain :=
  ⟨⟨28957897158418, 79164837199872⟩, 43, [], 43⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28957897158418 79164837199872 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 3068522 (mod 8388608): B = 28958208585490 (mod 79164837199872), clock 43, endpoint 11479077101 + 31381059609 z. -/
def route1123 : Chain :=
  ⟨⟨28958208585490, 79164837199872⟩, 43, [], 43⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28958208585490 79164837199872 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 3068563 (mod 8388608): B = 28958595510034 (mod 79164837199872), clock 43, endpoint 309939222881 + 847288609443 z. -/
def route1124 : Chain :=
  ⟨⟨28958595510034, 79164837199872⟩, 43, [], 43⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28958595510034 79164837199872 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 3068836 (mod 8388608): B = 28961171861266 (mod 79164837199872), clock 43, endpoint 34440755240 + 94143178827 z. -/
def route1125 : Chain :=
  ⟨⟨28961171861266, 79164837199872⟩, 43, [], 43⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28961171861266 79164837199872 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 3068840 (mod 8388608): B = 28961209610002 (mod 79164837199872), clock 43, endpoint 103322400392 + 282429536481 z. -/
def route1126 : Chain :=
  ⟨⟨28961209610002, 79164837199872⟩, 43, [], 43⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28961209610002 79164837199872 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 3069535 (mod 8388608): B = 28967768452882 (mod 79164837199872), clock 43, endpoint 310037399435 + 847288609443 z. -/
def route1127 : Chain :=
  ⟨⟨28967768452882, 79164837199872⟩, 43, [], 43⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28967768452882 79164837199872 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 3069584 (mod 8388608): B = 28968230874898 (mod 79164837199872), clock 43, endpoint 310042348652 + 847288609443 z. -/
def route1128 : Chain :=
  ⟨⟨28968230874898, 79164837199872⟩, 43, [], 43⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28968230874898 79164837199872 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 3069847 (mod 8388608): B = 28970712854290 (mod 79164837199872), clock 43, endpoint 34452101432 + 94143178827 z. -/
def route1129 : Chain :=
  ⟨⟨28970712854290, 79164837199872⟩, 43, [], 43⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28970712854290 79164837199872 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 3070395 (mod 8388608): B = 28975884431122 (mod 79164837199872), clock 43, endpoint 103374754481 + 282429536481 z. -/
def route1130 : Chain :=
  ⟨⟨28975884431122, 79164837199872⟩, 43, [], 43⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28975884431122 79164837199872 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 3070476 (mod 8388608): B = 28976648843026 (mod 79164837199872), clock 43, endpoint 103377481607 + 282429536481 z. -/
def route1131 : Chain :=
  ⟨⟨28976648843026, 79164837199872⟩, 43, [], 43⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28976648843026 79164837199872 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 3070490 (mod 8388608): B = 28976780963602 (mod 79164837199872), clock 43, endpoint 103377952964 + 282429536481 z. -/
def route1132 : Chain :=
  ⟨⟨28976780963602, 79164837199872⟩, 43, [], 43⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28976780963602 79164837199872 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 3071274 (mod 8388608): B = 28984179715858 (mod 79164837199872), clock 43, endpoint 34468116284 + 94143178827 z. -/
def route1133 : Chain :=
  ⟨⟨28984179715858, 79164837199872⟩, 43, [], 43⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28984179715858 79164837199872 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 3071482 (mod 8388608): B = 28986142650130 (mod 79164837199872), clock 43, endpoint 11490150206 + 31381059609 z. -/
def route1134 : Chain :=
  ⟨⟨28986142650130, 79164837199872⟩, 43, [], 43⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28986142650130 79164837199872 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 3071491 (mod 8388608): B = 28986227584786 (mod 79164837199872), clock 43, endpoint 310234964564 + 847288609443 z. -/
def route1135 : Chain :=
  ⟨⟨28986227584786, 79164837199872⟩, 43, [], 43⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28986227584786 79164837199872 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 3071610 (mod 8388608): B = 28987350609682 (mod 79164837199872), clock 43, endpoint 11490629042 + 31381059609 z. -/
def route1136 : Chain :=
  ⟨⟨28987350609682, 79164837199872⟩, 43, [], 43⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28987350609682 79164837199872 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 3071984 (mod 8388608): B = 28990880116498 (mod 79164837199872), clock 43, endpoint 930854279603 + 2541865828329 z. -/
def route1137 : Chain :=
  ⟨⟨28990880116498, 79164837199872⟩, 43, [], 43⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28990880116498 79164837199872 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 3072103 (mod 8388608): B = 28992003141394 (mod 79164837199872), clock 43, endpoint 11492473313 + 31381059609 z. -/
def route1138 : Chain :=
  ⟨⟨28992003141394, 79164837199872⟩, 43, [], 43⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28992003141394 79164837199872 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 3072383 (mod 8388608): B = 28994645552914 (mod 79164837199872), clock 43, endpoint 103441686911 + 282429536481 z. -/
def route1139 : Chain :=
  ⟨⟨28994645552914, 79164837199872⟩, 43, [], 43⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28994645552914 79164837199872 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 3072702 (mod 8388608): B = 28997656014610 (mod 79164837199872), clock 43, endpoint 34484142359 + 94143178827 z. -/
def route1140 : Chain :=
  ⟨⟨28997656014610, 79164837199872⟩, 43, [], 43⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28997656014610 79164837199872 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 3072807 (mod 8388608): B = 28998646918930 (mod 79164837199872), clock 43, endpoint 34485320747 + 94143178827 z. -/
def route1141 : Chain :=
  ⟨⟨28998646918930, 79164837199872⟩, 43, [], 43⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28998646918930 79164837199872 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 3073278 (mod 8388608): B = 29003091832594 (mod 79164837199872), clock 43, endpoint 310415459915 + 847288609443 z. -/
def route1142 : Chain :=
  ⟨⟨29003091832594, 79164837199872⟩, 43, [], 43⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29003091832594 79164837199872 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 3073393 (mod 8388608): B = 29004177108754 (mod 79164837199872), clock 43, endpoint 103475691818 + 282429536481 z. -/
def route1143 : Chain :=
  ⟨⟨29004177108754, 79164837199872⟩, 43, [], 43⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29004177108754 79164837199872 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 3073713 (mod 8388608): B = 29007197007634 (mod 79164837199872), clock 43, endpoint 34495488551 + 94143178827 z. -/
def route1144 : Chain :=
  ⟨⟨29007197007634, 79164837199872⟩, 43, [], 43⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29007197007634 79164837199872 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 3074153 (mod 8388608): B = 29011349368594 (mod 79164837199872), clock 43, endpoint 11500142186 + 31381059609 z. -/
def route1145 : Chain :=
  ⟨⟨29011349368594, 79164837199872⟩, 43, [], 43⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29011349368594 79164837199872 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 3074155 (mod 8388608): B = 29011368242962 (mod 79164837199872), clock 43, endpoint 103501347005 + 282429536481 z. -/
def route1146 : Chain :=
  ⟨⟨29011368242962, 79164837199872⟩, 43, [], 43⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29011368242962 79164837199872 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 3074179 (mod 8388608): B = 29011594735378 (mod 79164837199872), clock 43, endpoint 103502155043 + 282429536481 z. -/
def route1147 : Chain :=
  ⟨⟨29011594735378, 79164837199872⟩, 43, [], 43⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29011594735378 79164837199872 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 3074930 (mod 8388608): B = 29018682060562 (mod 79164837199872), clock 43, endpoint 34509146627 + 94143178827 z. -/
def route1148 : Chain :=
  ⟨⟨29018682060562, 79164837199872⟩, 43, [], 43⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29018682060562 79164837199872 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 3075629 (mod 8388608): B = 29025278652178 (mod 79164837199872), clock 43, endpoint 103550973968 + 282429536481 z. -/
def route1149 : Chain :=
  ⟨⟨29025278652178, 79164837199872⟩, 43, [], 43⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29025278652178 79164837199872 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 3076291 (mod 8388608): B = 29031526067986 (mod 79164837199872), clock 43, endpoint 310719786995 + 847288609443 z. -/
def route1150 : Chain :=
  ⟨⟨29031526067986, 79164837199872⟩, 43, [], 43⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29031526067986 79164837199872 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 3077154 (mod 8388608): B = 29039670357778 (mod 79164837199872), clock 43, endpoint 310806954029 + 847288609443 z. -/
def route1151 : Chain :=
  ⟨⟨29039670357778, 79164837199872⟩, 43, [], 43⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29039670357778 79164837199872 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 3077316 (mod 8388608): B = 29041199181586 (mod 79164837199872), clock 43, endpoint 310823316785 + 847288609443 z. -/
def route1152 : Chain :=
  ⟨⟨29041199181586, 79164837199872⟩, 43, [], 43⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29041199181586 79164837199872 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 3077392 (mod 8388608): B = 29041916407570 (mod 79164837199872), clock 43, endpoint 103610331047 + 282429536481 z. -/
def route1153 : Chain :=
  ⟨⟨29041916407570, 79164837199872⟩, 43, [], 43⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29041916407570 79164837199872 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 3077572 (mod 8388608): B = 29043615100690 (mod 79164837199872), clock 43, endpoint 310849173983 + 847288609443 z. -/
def route1154 : Chain :=
  ⟨⟨29043615100690, 79164837199872⟩, 43, [], 43⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29043615100690 79164837199872 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 3077715 (mod 8388608): B = 29044964618002 (mod 79164837199872), clock 43, endpoint 34540401962 + 94143178827 z. -/
def route1155 : Chain :=
  ⟨⟨29044964618002, 79164837199872⟩, 43, [], 43⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29044964618002 79164837199872 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 3077783 (mod 8388608): B = 29045606346514 (mod 79164837199872), clock 43, endpoint 34541165108 + 94143178827 z. -/
def route1156 : Chain :=
  ⟨⟨29045606346514, 79164837199872⟩, 43, [], 43⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29045606346514 79164837199872 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 3078189 (mod 8388608): B = 29049437843218 (mod 79164837199872), clock 43, endpoint 11515240514 + 31381059609 z. -/
def route1157 : Chain :=
  ⟨⟨29049437843218, 79164837199872⟩, 43, [], 43⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29049437843218 79164837199872 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 3078272 (mod 8388608): B = 29050221129490 (mod 79164837199872), clock 43, endpoint 34546653029 + 94143178827 z. -/
def route1158 : Chain :=
  ⟨⟨29050221129490, 79164837199872⟩, 43, [], 43⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29050221129490 79164837199872 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 3078826 (mod 8388608): B = 29055449329426 (mod 79164837199872), clock 43, endpoint 310975833845 + 847288609443 z. -/
def route1159 : Chain :=
  ⟨⟨29055449329426, 79164837199872⟩, 43, [], 43⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29055449329426 79164837199872 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 3078864 (mod 8388608): B = 29055807942418 (mod 79164837199872), clock 43, endpoint 34553296892 + 94143178827 z. -/
def route1160 : Chain :=
  ⟨⟨29055807942418, 79164837199872⟩, 43, [], 43⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29055807942418 79164837199872 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 3079679 (mod 8388608): B = 29063499247378 (mod 79164837199872), clock 43, endpoint 103687330277 + 282429536481 z. -/
def route1161 : Chain :=
  ⟨⟨29063499247378, 79164837199872⟩, 43, [], 43⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29063499247378 79164837199872 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 3079714 (mod 8388608): B = 29063829548818 (mod 79164837199872), clock 43, endpoint 103688508665 + 282429536481 z. -/
def route1162 : Chain :=
  ⟨⟨29063829548818, 79164837199872⟩, 43, [], 43⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29063829548818 79164837199872 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 3080047 (mod 8388608): B = 29066972131090 (mod 79164837199872), clock 43, endpoint 11522191133 + 31381059609 z. -/
def route1163 : Chain :=
  ⟨⟨29066972131090, 79164837199872⟩, 43, [], 43⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29066972131090 79164837199872 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 3080347 (mod 8388608): B = 29069803286290 (mod 79164837199872), clock 43, endpoint 11523313406 + 31381059609 z. -/
def route1164 : Chain :=
  ⟨⟨29069803286290, 79164837199872⟩, 43, [], 43⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29069803286290 79164837199872 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 3080458 (mod 8388608): B = 29070850813714 (mod 79164837199872), clock 43, endpoint 11523728648 + 31381059609 z. -/
def route1165 : Chain :=
  ⟨⟨29070850813714, 79164837199872⟩, 43, [], 43⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29070850813714 79164837199872 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 3080670 (mod 8388608): B = 29072851496722 (mod 79164837199872), clock 43, endpoint 311162086460 + 847288609443 z. -/
def route1166 : Chain :=
  ⟨⟨29072851496722, 79164837199872⟩, 43, [], 43⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29072851496722 79164837199872 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 3080672 (mod 8388608): B = 29072870371090 (mod 79164837199872), clock 43, endpoint 34573587608 + 94143178827 z. -/
def route1167 : Chain :=
  ⟨⟨29072870371090, 79164837199872⟩, 43, [], 43⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29072870371090 79164837199872 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 3080699 (mod 8388608): B = 29073125175058 (mod 79164837199872), clock 43, endpoint 103721671865 + 282429536481 z. -/
def route1168 : Chain :=
  ⟨⟨29073125175058, 79164837199872⟩, 43, [], 43⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29073125175058 79164837199872 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 3080846 (mod 8388608): B = 29074512441106 (mod 79164837199872), clock 43, endpoint 34575540365 + 94143178827 z. -/
def route1169 : Chain :=
  ⟨⟨29074512441106, 79164837199872⟩, 43, [], 43⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29074512441106 79164837199872 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 3080906 (mod 8388608): B = 29075078672146 (mod 79164837199872), clock 43, endpoint 3841801526 + 10460353203 z. -/
def route1170 : Chain :=
  ⟨⟨29075078672146, 79164837199872⟩, 43, [], 43⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29075078672146 79164837199872 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 3080914 (mod 8388608): B = 29075154169618 (mod 79164837199872), clock 43, endpoint 311186731601 + 847288609443 z. -/
def route1171 : Chain :=
  ⟨⟨29075154169618, 79164837199872⟩, 43, [], 43⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29075154169618 79164837199872 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 3081024 (mod 8388608): B = 29076192259858 (mod 79164837199872), clock 43, endpoint 103732614038 + 282429536481 z. -/
def route1172 : Chain :=
  ⟨⟨29076192259858, 79164837199872⟩, 43, [], 43⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29076192259858 79164837199872 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 3081222 (mod 8388608): B = 29078060822290 (mod 79164837199872), clock 43, endpoint 11526586706 + 31381059609 z. -/
def route1173 : Chain :=
  ⟨⟨29078060822290, 79164837199872⟩, 43, [], 43⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29078060822290 79164837199872 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 3081823 (mod 8388608): B = 29083732569874 (mod 79164837199872), clock 43, endpoint 11528834996 + 31381059609 z. -/
def route1174 : Chain :=
  ⟨⟨29083732569874, 79164837199872⟩, 43, [], 43⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29083732569874 79164837199872 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 3081942 (mod 8388608): B = 29084855594770 (mod 79164837199872), clock 43, endpoint 311290564403 + 847288609443 z. -/
def route1175 : Chain :=
  ⟨⟨29084855594770, 79164837199872⟩, 43, [], 43⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29084855594770 79164837199872 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 3082057 (mod 8388608): B = 29085940870930 (mod 79164837199872), clock 43, endpoint 103767393314 + 282429536481 z. -/
def route1176 : Chain :=
  ⟨⟨29085940870930, 79164837199872⟩, 43, [], 43⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29085940870930 79164837199872 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 3082136 (mod 8388608): B = 29086686408466 (mod 79164837199872), clock 43, endpoint 34590017702 + 94143178827 z. -/
def route1177 : Chain :=
  ⟨⟨29086686408466, 79164837199872⟩, 43, [], 43⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29086686408466 79164837199872 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 3082158 (mod 8388608): B = 29086894026514 (mod 79164837199872), clock 43, endpoint 11530088201 + 31381059609 z. -/
def route1178 : Chain :=
  ⟨⟨29086894026514, 79164837199872⟩, 43, [], 43⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29086894026514 79164837199872 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 3082333 (mod 8388608): B = 29088545533714 (mod 79164837199872), clock 43, endpoint 11530742861 + 31381059609 z. -/
def route1179 : Chain :=
  ⟨⟨29088545533714, 79164837199872⟩, 43, [], 43⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29088545533714 79164837199872 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 3082428 (mod 8388608): B = 29089442066194 (mod 79164837199872), clock 43, endpoint 103779884225 + 282429536481 z. -/
def route1180 : Chain :=
  ⟨⟨29089442066194, 79164837199872⟩, 43, [], 43⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29089442066194 79164837199872 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 3083160 (mod 8388608): B = 29096350084882 (mod 79164837199872), clock 43, endpoint 103804529366 + 282429536481 z. -/
def route1181 : Chain :=
  ⟨⟨29096350084882, 79164837199872⟩, 43, [], 43⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29096350084882 79164837199872 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 3083492 (mod 8388608): B = 29099483229970 (mod 79164837199872), clock 43, endpoint 34605235739 + 94143178827 z. -/
def route1182 : Chain :=
  ⟨⟨29099483229970, 79164837199872⟩, 43, [], 43⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29099483229970 79164837199872 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 3083524 (mod 8388608): B = 29099785219858 (mod 79164837199872), clock 43, endpoint 2803053184166 + 7625597484987 z. -/
def route1183 : Chain :=
  ⟨⟨29099785219858, 79164837199872⟩, 43, [], 43⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29099785219858 79164837199872 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 3083840 (mod 8388608): B = 29102767370002 (mod 79164837199872), clock 43, endpoint 34609141253 + 94143178827 z. -/
def route1184 : Chain :=
  ⟨⟨29102767370002, 79164837199872⟩, 43, [], 43⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29102767370002 79164837199872 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 3084348 (mod 8388608): B = 29107561459474 (mod 79164837199872), clock 43, endpoint 311533581647 + 847288609443 z. -/
def route1185 : Chain :=
  ⟨⟨29107561459474, 79164837199872⟩, 43, [], 43⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29107561459474 79164837199872 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 3084526 (mod 8388608): B = 29109241278226 (mod 79164837199872), clock 43, endpoint 311551560479 + 847288609443 z. -/
def route1186 : Chain :=
  ⟨⟨29109241278226, 79164837199872⟩, 43, [], 43⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29109241278226 79164837199872 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 3084580 (mod 8388608): B = 29109750886162 (mod 79164837199872), clock 43, endpoint 311557014731 + 847288609443 z. -/
def route1187 : Chain :=
  ⟨⟨29109750886162, 79164837199872⟩, 43, [], 43⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29109750886162 79164837199872 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 3084927 (mod 8388608): B = 29113025589010 (mod 79164837199872), clock 43, endpoint 34621340375 + 94143178827 z. -/
def route1188 : Chain :=
  ⟨⟨29113025589010, 79164837199872⟩, 43, [], 43⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29113025589010 79164837199872 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 3085056 (mod 8388608): B = 29114242985746 (mod 79164837199872), clock 43, endpoint 311605092956 + 847288609443 z. -/
def route1189 : Chain :=
  ⟨⟨29114242985746, 79164837199872⟩, 43, [], 43⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29114242985746 79164837199872 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 3085376 (mod 8388608): B = 29117262884626 (mod 79164837199872), clock 43, endpoint 34626379385 + 94143178827 z. -/
def route1190 : Chain :=
  ⟨⟨29117262884626, 79164837199872⟩, 43, [], 43⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29117262884626 79164837199872 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 3085405 (mod 8388608): B = 29117536562962 (mod 79164837199872), clock 43, endpoint 2804763092303 + 7625597484987 z. -/
def route1191 : Chain :=
  ⟨⟨29117536562962, 79164837199872⟩, 43, [], 43⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29117536562962 79164837199872 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 3085465 (mod 8388608): B = 29118102794002 (mod 79164837199872), clock 43, endpoint 11542459403 + 31381059609 z. -/
def route1192 : Chain :=
  ⟨⟨29118102794002, 79164837199872⟩, 43, [], 43⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29118102794002 79164837199872 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 3085694 (mod 8388608): B = 29120263909138 (mod 79164837199872), clock 43, endpoint 311669533937 + 847288609443 z. -/
def route1193 : Chain :=
  ⟨⟨29120263909138, 79164837199872⟩, 43, [], 43⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29120263909138 79164837199872 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 3085755 (mod 8388608): B = 29120839577362 (mod 79164837199872), clock 43, endpoint 34630632803 + 94143178827 z. -/
def route1194 : Chain :=
  ⟨⟨29120839577362, 79164837199872⟩, 43, [], 43⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29120839577362 79164837199872 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 3086606 (mod 8388608): B = 29128870620946 (mod 79164837199872), clock 43, endpoint 103920550067 + 282429536481 z. -/
def route1195 : Chain :=
  ⟨⟨29128870620946, 79164837199872⟩, 43, [], 43⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29128870620946 79164837199872 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 3086826 (mod 8388608): B = 29130946801426 (mod 79164837199872), clock 43, endpoint 3849183596 + 10460353203 z. -/
def route1196 : Chain :=
  ⟨⟨29130946801426, 79164837199872⟩, 43, [], 43⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29130946801426 79164837199872 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 3087598 (mod 8388608): B = 29138232307474 (mod 79164837199872), clock 43, endpoint 311861846837 + 847288609443 z. -/
def route1197 : Chain :=
  ⟨⟨29138232307474, 79164837199872⟩, 43, [], 43⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29138232307474 79164837199872 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 3087601 (mod 8388608): B = 29138260619026 (mod 79164837199872), clock 43, endpoint 34651349984 + 94143178827 z. -/
def route1198 : Chain :=
  ⟨⟨29138260619026, 79164837199872⟩, 43, [], 43⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29138260619026 79164837199872 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 3087658 (mod 8388608): B = 29138798538514 (mod 79164837199872), clock 43, endpoint 11550663227 + 31381059609 z. -/
def route1199 : Chain :=
  ⟨⟨29138798538514, 79164837199872⟩, 43, [], 43⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29138798538514 79164837199872 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 3087805 (mod 8388608): B = 29140185804562 (mod 79164837199872), clock 43, endpoint 103960918268 + 282429536481 z. -/
def route1200 : Chain :=
  ⟨⟨29140185804562, 79164837199872⟩, 43, [], 43⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29140185804562 79164837199872 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 3088203 (mod 8388608): B = 29143941803794 (mod 79164837199872), clock 43, endpoint 34658106074 + 94143178827 z. -/
def route1201 : Chain :=
  ⟨⟨29143941803794, 79164837199872⟩, 43, [], 43⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29143941803794 79164837199872 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 3088231 (mod 8388608): B = 29144206044946 (mod 79164837199872), clock 43, endpoint 34658420312 + 94143178827 z. -/
def route1202 : Chain :=
  ⟨⟨29144206044946, 79164837199872⟩, 43, [], 43⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29144206044946 79164837199872 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 3088530 (mod 8388608): B = 29147027762962 (mod 79164837199872), clock 43, endpoint 11553925304 + 31381059609 z. -/
def route1203 : Chain :=
  ⟨⟨29147027762962, 79164837199872⟩, 43, [], 43⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29147027762962 79164837199872 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 3088714 (mod 8388608): B = 29148764204818 (mod 79164837199872), clock 43, endpoint 34663840895 + 94143178827 z. -/
def route1204 : Chain :=
  ⟨⟨29148764204818, 79164837199872⟩, 43, [], 43⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29148764204818 79164837199872 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 3088879 (mod 8388608): B = 29150321340178 (mod 79164837199872), clock 43, endpoint 3851743628 + 10460353203 z. -/
def route1205 : Chain :=
  ⟨⟨29150321340178, 79164837199872⟩, 43, [], 43⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29150321340178 79164837199872 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 3088888 (mod 8388608): B = 29150406274834 (mod 79164837199872), clock 43, endpoint 34665793652 + 94143178827 z. -/
def route1206 : Chain :=
  ⟨⟨29150406274834, 79164837199872⟩, 43, [], 43⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29150406274834 79164837199872 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 3088946 (mod 8388608): B = 29150953631506 (mod 79164837199872), clock 43, endpoint 3851827175 + 10460353203 z. -/
def route1207 : Chain :=
  ⟨⟨29150953631506, 79164837199872⟩, 43, [], 43⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29150953631506 79164837199872 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 3089152 (mod 8388608): B = 29152897691410 (mod 79164837199872), clock 43, endpoint 312018808097 + 847288609443 z. -/
def route1208 : Chain :=
  ⟨⟨29152897691410, 79164837199872⟩, 43, [], 43⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29152897691410 79164837199872 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 3089384 (mod 8388608): B = 29155087118098 (mod 79164837199872), clock 43, endpoint 312042241181 + 847288609443 z. -/
def route1209 : Chain :=
  ⟨⟨29155087118098, 79164837199872⟩, 43, [], 43⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29155087118098 79164837199872 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 3090307 (mod 8388608): B = 29163797638930 (mod 79164837199872), clock 43, endpoint 104045156165 + 282429536481 z. -/
def route1210 : Chain :=
  ⟨⟨29163797638930, 79164837199872⟩, 43, [], 43⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29163797638930 79164837199872 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 3090418 (mod 8388608): B = 29164845166354 (mod 79164837199872), clock 43, endpoint 312146680016 + 847288609443 z. -/
def route1211 : Chain :=
  ⟨⟨29164845166354, 79164837199872⟩, 43, [], 43⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29164845166354 79164837199872 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 3090559 (mod 8388608): B = 29166175809298 (mod 79164837199872), clock 43, endpoint 34684546853 + 94143178827 z. -/
def route1212 : Chain :=
  ⟨⟨29166175809298, 79164837199872⟩, 43, [], 43⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29166175809298 79164837199872 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 3090665 (mod 8388608): B = 29167176150802 (mod 79164837199872), clock 43, endpoint 11561912156 + 31381059609 z. -/
def route1213 : Chain :=
  ⟨⟨29167176150802, 79164837199872⟩, 43, [], 43⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29167176150802 79164837199872 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 3090960 (mod 8388608): B = 29169960120082 (mod 79164837199872), clock 43, endpoint 936604273637 + 2541865828329 z. -/
def route1214 : Chain :=
  ⟨⟨29169960120082, 79164837199872⟩, 43, [], 43⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29169960120082 79164837199872 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 3091081 (mod 8388608): B = 29171102019346 (mod 79164837199872), clock 43, endpoint 34690405124 + 94143178827 z. -/
def route1215 : Chain :=
  ⟨⟨29171102019346, 79164837199872⟩, 43, [], 43⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29171102019346 79164837199872 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 3091570 (mod 8388608): B = 29175716802322 (mod 79164837199872), clock 43, endpoint 34695893045 + 94143178827 z. -/
def route1216 : Chain :=
  ⟨⟨29175716802322, 79164837199872⟩, 43, [], 43⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29175716802322 79164837199872 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 3091724 (mod 8388608): B = 29177170128658 (mod 79164837199872), clock 43, endpoint 312278592116 + 847288609443 z. -/
def route1217 : Chain :=
  ⟨⟨29177170128658, 79164837199872⟩, 43, [], 43⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29177170128658 79164837199872 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 3091967 (mod 8388608): B = 29179463364370 (mod 79164837199872), clock 43, endpoint 104101045418 + 282429536481 z. -/
def route1218 : Chain :=
  ⟨⟨29179463364370, 79164837199872⟩, 43, [], 43⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29179463364370 79164837199872 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 3092540 (mod 8388608): B = 29184870870802 (mod 79164837199872), clock 43, endpoint 2811249107363 + 7625597484987 z. -/
def route1219 : Chain :=
  ⟨⟨29184870870802, 79164837199872⟩, 43, [], 43⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29184870870802 79164837199872 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 3093092 (mod 8388608): B = 29190080196370 (mod 79164837199872), clock 43, endpoint 104138922170 + 282429536481 z. -/
def route1220 : Chain :=
  ⟨⟨29190080196370, 79164837199872⟩, 43, [], 43⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29190080196370 79164837199872 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 3093376 (mod 8388608): B = 29192760356626 (mod 79164837199872), clock 43, endpoint 312445451837 + 847288609443 z. -/
def route1221 : Chain :=
  ⟨⟨29192760356626, 79164837199872⟩, 43, [], 43⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29192760356626 79164837199872 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 3093831 (mod 8388608): B = 29197054275346 (mod 79164837199872), clock 43, endpoint 34721267663 + 94143178827 z. -/
def route1222 : Chain :=
  ⟨⟨29197054275346, 79164837199872⟩, 43, [], 43⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29197054275346 79164837199872 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 3094126 (mod 8388608): B = 29199838244626 (mod 79164837199872), clock 43, endpoint 312521205341 + 847288609443 z. -/
def route1223 : Chain :=
  ⟨⟨29199838244626, 79164837199872⟩, 43, [], 43⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29199838244626 79164837199872 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 3094177 (mod 8388608): B = 29200319541010 (mod 79164837199872), clock 43, endpoint 312526356581 + 847288609443 z. -/
def route1224 : Chain :=
  ⟨⟨29200319541010, 79164837199872⟩, 43, [], 43⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29200319541010 79164837199872 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 3094458 (mod 8388608): B = 29202971389714 (mod 79164837199872), clock 43, endpoint 34728304322 + 94143178827 z. -/
def route1225 : Chain :=
  ⟨⟨29202971389714, 79164837199872⟩, 43, [], 43⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29202971389714 79164837199872 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 3094527 (mod 8388608): B = 29203622555410 (mod 79164837199872), clock 43, endpoint 34729078691 + 94143178827 z. -/
def route1226 : Chain :=
  ⟨⟨29203622555410, 79164837199872⟩, 43, [], 43⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29203622555410 79164837199872 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 3094578 (mod 8388608): B = 29204103851794 (mod 79164837199872), clock 43, endpoint 104188953152 + 282429536481 z. -/
def route1227 : Chain :=
  ⟨⟨29204103851794, 79164837199872⟩, 43, [], 43⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29204103851794 79164837199872 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 3094912 (mod 8388608): B = 29207255871250 (mod 79164837199872), clock 43, endpoint 34733399447 + 94143178827 z. -/
def route1228 : Chain :=
  ⟨⟨29207255871250, 79164837199872⟩, 43, [], 43⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29207255871250 79164837199872 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 3095159 (mod 8388608): B = 29209586855698 (mod 79164837199872), clock 43, endpoint 312625543169 + 847288609443 z. -/
def route1229 : Chain :=
  ⟨⟨29209586855698, 79164837199872⟩, 43, [], 43⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29209586855698 79164837199872 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 3095230 (mod 8388608): B = 29210256895762 (mod 79164837199872), clock 43, endpoint 34736968280 + 94143178827 z. -/
def route1230 : Chain :=
  ⟨⟨29210256895762, 79164837199872⟩, 43, [], 43⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29210256895762 79164837199872 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 3095502 (mod 8388608): B = 29212823809810 (mod 79164837199872), clock 43, endpoint 34740020864 + 94143178827 z. -/
def route1231 : Chain :=
  ⟨⟨29212823809810, 79164837199872⟩, 43, [], 43⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29212823809810 79164837199872 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 3095991 (mod 8388608): B = 29217438592786 (mod 79164837199872), clock 43, endpoint 34745508785 + 94143178827 z. -/
def route1232 : Chain :=
  ⟨⟨29217438592786, 79164837199872⟩, 43, [], 43⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29217438592786 79164837199872 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 3096642 (mod 8388608): B = 29223582199570 (mod 79164837199872), clock 43, endpoint 3861423866 + 10460353203 z. -/
def route1233 : Chain :=
  ⟨⟨29223582199570, 79164837199872⟩, 43, [], 43⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29223582199570 79164837199872 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 3096764 (mod 8388608): B = 29224733536018 (mod 79164837199872), clock 43, endpoint 312787655669 + 847288609443 z. -/
def route1234 : Chain :=
  ⟨⟨29224733536018, 79164837199872⟩, 43, [], 43⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29224733536018 79164837199872 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 3097321 (mod 8388608): B = 29229990047506 (mod 79164837199872), clock 43, endpoint 34760435033 + 94143178827 z. -/
def route1235 : Chain :=
  ⟨⟨29229990047506, 79164837199872⟩, 43, [], 43⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29229990047506 79164837199872 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 3097999 (mod 8388608): B = 29236388458258 (mod 79164837199872), clock 43, endpoint 11589348017 + 31381059609 z. -/
def route1236 : Chain :=
  ⟨⟨29236388458258, 79164837199872⟩, 43, [], 43⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29236388458258 79164837199872 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 3098094 (mod 8388608): B = 29237284990738 (mod 79164837199872), clock 43, endpoint 104307330629 + 282429536481 z. -/
def route1237 : Chain :=
  ⟨⟨29237284990738, 79164837199872⟩, 43, [], 43⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29237284990738 79164837199872 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 3098252 (mod 8388608): B = 29238776065810 (mod 79164837199872), clock 43, endpoint 34770883403 + 94143178827 z. -/
def route1238 : Chain :=
  ⟨⟨29238776065810, 79164837199872⟩, 43, [], 43⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29238776065810 79164837199872 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 3098410 (mod 8388608): B = 29240267140882 (mod 79164837199872), clock 43, endpoint 104317969790 + 282429536481 z. -/
def route1239 : Chain :=
  ⟨⟨29240267140882, 79164837199872⟩, 43, [], 43⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29240267140882 79164837199872 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 3098636 (mod 8388608): B = 29242399944466 (mod 79164837199872), clock 43, endpoint 34775192936 + 94143178827 z. -/
def route1240 : Chain :=
  ⟨⟨29242399944466, 79164837199872⟩, 43, [], 43⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29242399944466 79164837199872 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 3098697 (mod 8388608): B = 29242975612690 (mod 79164837199872), clock 43, endpoint 104327632568 + 282429536481 z. -/
def route1241 : Chain :=
  ⟨⟨29242975612690, 79164837199872⟩, 43, [], 43⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29242975612690 79164837199872 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 3099497 (mod 8388608): B = 29250525359890 (mod 79164837199872), clock 43, endpoint 3864983969 + 10460353203 z. -/
def route1242 : Chain :=
  ⟨⟨29250525359890, 79164837199872⟩, 43, [], 43⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29250525359890 79164837199872 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 3099785 (mod 8388608): B = 29253243268882 (mod 79164837199872), clock 43, endpoint 34788087866 + 94143178827 z. -/
def route1243 : Chain :=
  ⟨⟨29253243268882, 79164837199872⟩, 43, [], 43⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29253243268882 79164837199872 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 3099807 (mod 8388608): B = 29253450886930 (mod 79164837199872), clock 43, endpoint 11596111589 + 31381059609 z. -/
def route1244 : Chain :=
  ⟨⟨29253450886930, 79164837199872⟩, 43, [], 43⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29253450886930 79164837199872 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 3099842 (mod 8388608): B = 29253781188370 (mod 79164837199872), clock 43, endpoint 11596242521 + 31381059609 z. -/
def route1245 : Chain :=
  ⟨⟨29253781188370, 79164837199872⟩, 43, [], 43⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29253781188370 79164837199872 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 3099871 (mod 8388608): B = 29254054866706 (mod 79164837199872), clock 43, endpoint 104367159065 + 282429536481 z. -/
def route1246 : Chain :=
  ⟨⟨29254054866706, 79164837199872⟩, 43, [], 43⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29254054866706 79164837199872 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 3100415 (mod 8388608): B = 29259188694802 (mod 79164837199872), clock 43, endpoint 34795158194 + 94143178827 z. -/
def route1247 : Chain :=
  ⟨⟨29259188694802, 79164837199872⟩, 43, [], 43⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29259188694802 79164837199872 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 3100480 (mod 8388608): B = 29259802111762 (mod 79164837199872), clock 43, endpoint 34795887671 + 94143178827 z. -/
def route1248 : Chain :=
  ⟨⟨29259802111762, 79164837199872⟩, 43, [], 43⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29259802111762 79164837199872 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 3100980 (mod 8388608): B = 29264520703762 (mod 79164837199872), clock 43, endpoint 313213491371 + 847288609443 z. -/
def route1249 : Chain :=
  ⟨⟨29264520703762, 79164837199872⟩, 43, [], 43⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29264520703762 79164837199872 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 3101007 (mod 8388608): B = 29264775507730 (mod 79164837199872), clock 43, endpoint 34801802057 + 94143178827 z. -/
def route1250 : Chain :=
  ⟨⟨29264775507730, 79164837199872⟩, 43, [], 43⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29264775507730 79164837199872 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 3101139 (mod 8388608): B = 29266021216018 (mod 79164837199872), clock 43, endpoint 313229551115 + 847288609443 z. -/
def route1251 : Chain :=
  ⟨⟨29266021216018, 79164837199872⟩, 43, [], 43⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29266021216018 79164837199872 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 3101273 (mod 8388608): B = 29267285798674 (mod 79164837199872), clock 43, endpoint 3867198590 + 10460353203 z. -/
def route1252 : Chain :=
  ⟨⟨29267285798674, 79164837199872⟩, 43, [], 43⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29267285798674 79164837199872 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 3101528 (mod 8388608): B = 29269692280594 (mod 79164837199872), clock 43, endpoint 104422947311 + 282429536481 z. -/
def route1253 : Chain :=
  ⟨⟨29269692280594, 79164837199872⟩, 43, [], 43⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29269692280594 79164837199872 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 3101793 (mod 8388608): B = 29272193134354 (mod 79164837199872), clock 43, endpoint 11603541044 + 31381059609 z. -/
def route1254 : Chain :=
  ⟨⟨29272193134354, 79164837199872⟩, 43, [], 43⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29272193134354 79164837199872 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 3101994 (mod 8388608): B = 29274090008338 (mod 79164837199872), clock 43, endpoint 104438636705 + 282429536481 z. -/
def route1255 : Chain :=
  ⟨⟨29274090008338, 79164837199872⟩, 43, [], 43⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29274090008338 79164837199872 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 3102010 (mod 8388608): B = 29274241003282 (mod 79164837199872), clock 43, endpoint 313317526187 + 847288609443 z. -/
def route1256 : Chain :=
  ⟨⟨29274241003282, 79164837199872⟩, 43, [], 43⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29274241003282 79164837199872 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 3102175 (mod 8388608): B = 29275798138642 (mod 79164837199872), clock 43, endpoint 11604970073 + 31381059609 z. -/
def route1257 : Chain :=
  ⟨⟨29275798138642, 79164837199872⟩, 43, [], 43⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29275798138642 79164837199872 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 3102793 (mod 8388608): B = 29281630318354 (mod 79164837199872), clock 43, endpoint 940189838537 + 2541865828329 z. -/
def route1258 : Chain :=
  ⟨⟨29281630318354, 79164837199872⟩, 43, [], 43⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29281630318354 79164837199872 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 3103151 (mod 8388608): B = 29285008830226 (mod 79164837199872), clock 43, endpoint 1289846801 + 3486784401 z. -/
def route1259 : Chain :=
  ⟨⟨29285008830226, 79164837199872⟩, 43, [], 43⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29285008830226 79164837199872 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 3103822 (mod 8388608): B = 29291341180690 (mod 79164837199872), clock 43, endpoint 34833394073 + 94143178827 z. -/
def route1260 : Chain :=
  ⟨⟨29291341180690, 79164837199872⟩, 43, [], 43⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29291341180690 79164837199872 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 3104060 (mod 8388608): B = 29293587230482 (mod 79164837199872), clock 43, endpoint 313524585764 + 847288609443 z. -/
def route1261 : Chain :=
  ⟨⟨29293587230482, 79164837199872⟩, 43, [], 43⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29293587230482 79164837199872 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 3104179 (mod 8388608): B = 29294710255378 (mod 79164837199872), clock 43, endpoint 313536605321 + 847288609443 z. -/
def route1262 : Chain :=
  ⟨⟨29294710255378, 79164837199872⟩, 43, [], 43⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29294710255378 79164837199872 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 3104233 (mod 8388608): B = 29295219863314 (mod 79164837199872), clock 43, endpoint 104514019859 + 282429536481 z. -/
def route1263 : Chain :=
  ⟨⟨29295219863314, 79164837199872⟩, 43, [], 43⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29295219863314 79164837199872 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 3104234 (mod 8388608): B = 29295229300498 (mod 79164837199872), clock 43, endpoint 11612672615 + 31381059609 z. -/
def route1264 : Chain :=
  ⟨⟨29295229300498, 79164837199872⟩, 43, [], 43⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29295229300498 79164837199872 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 3104638 (mod 8388608): B = 29299041922834 (mod 79164837199872), clock 43, endpoint 104527655489 + 282429536481 z. -/
def route1265 : Chain :=
  ⟨⟨29299041922834, 79164837199872⟩, 43, [], 43⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29299041922834 79164837199872 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 3104639 (mod 8388608): B = 29299051360018 (mod 79164837199872), clock 43, endpoint 104527689158 + 282429536481 z. -/
def route1266 : Chain :=
  ⟨⟨29299051360018, 79164837199872⟩, 43, [], 43⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29299051360018 79164837199872 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 3104750 (mod 8388608): B = 29300098887442 (mod 79164837199872), clock 43, endpoint 11614602926 + 31381059609 z. -/
def route1267 : Chain :=
  ⟨⟨29300098887442, 79164837199872⟩, 43, [], 43⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29300098887442 79164837199872 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 3104938 (mod 8388608): B = 29301873078034 (mod 79164837199872), clock 43, endpoint 34845918653 + 94143178827 z. -/
def route1268 : Chain :=
  ⟨⟨29301873078034, 79164837199872⟩, 43, [], 43⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29301873078034 79164837199872 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 3104973 (mod 8388608): B = 29302203379474 (mod 79164837199872), clock 43, endpoint 34846311449 + 94143178827 z. -/
def route1269 : Chain :=
  ⟨⟨29302203379474, 79164837199872⟩, 43, [], 43⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29302203379474 79164837199872 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 3105006 (mod 8388608): B = 29302514806546 (mod 79164837199872), clock 43, endpoint 34846681799 + 94143178827 z. -/
def route1270 : Chain :=
  ⟨⟨29302514806546, 79164837199872⟩, 43, [], 43⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29302514806546 79164837199872 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 3105103 (mod 8388608): B = 29303430213394 (mod 79164837199872), clock 43, endpoint 11615923469 + 31381059609 z. -/
def route1271 : Chain :=
  ⟨⟨29303430213394, 79164837199872⟩, 43, [], 43⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29303430213394 79164837199872 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 3105489 (mod 8388608): B = 29307072966418 (mod 79164837199872), clock 43, endpoint 104556307148 + 282429536481 z. -/
def route1272 : Chain :=
  ⟨⟨29307072966418, 79164837199872⟩, 43, [], 43⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29307072966418 79164837199872 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 3105646 (mod 8388608): B = 29308554604306 (mod 79164837199872), clock 43, endpoint 313684779176 + 847288609443 z. -/
def route1273 : Chain :=
  ⟨⟨29308554604306, 79164837199872⟩, 43, [], 43⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29308554604306 79164837199872 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 3106450 (mod 8388608): B = 29316142100242 (mod 79164837199872), clock 43, endpoint 104588662313 + 282429536481 z. -/
def route1274 : Chain :=
  ⟨⟨29316142100242, 79164837199872⟩, 43, [], 43⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29316142100242 79164837199872 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 3106602 (mod 8388608): B = 29317576552210 (mod 79164837199872), clock 43, endpoint 11621531099 + 31381059609 z. -/
def route1275 : Chain :=
  ⟨⟨29317576552210, 79164837199872⟩, 43, [], 43⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29317576552210 79164837199872 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 3106953 (mod 8388608): B = 29320889003794 (mod 79164837199872), clock 43, endpoint 313816792286 + 847288609443 z. -/
def route1276 : Chain :=
  ⟨⟨29320889003794, 79164837199872⟩, 43, [], 43⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29320889003794 79164837199872 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 3107440 (mod 8388608): B = 29325484912402 (mod 79164837199872), clock 43, endpoint 313865981561 + 847288609443 z. -/
def route1277 : Chain :=
  ⟨⟨29325484912402, 79164837199872⟩, 43, [], 43⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29325484912402 79164837199872 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 3108452 (mod 8388608): B = 29335035342610 (mod 79164837199872), clock 43, endpoint 34885355366 + 94143178827 z. -/
def route1278 : Chain :=
  ⟨⟨29335035342610, 79164837199872⟩, 43, [], 43⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29335035342610 79164837199872 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 3108503 (mod 8388608): B = 29335516638994 (mod 79164837199872), clock 43, endpoint 104657783177 + 282429536481 z. -/
def route1279 : Chain :=
  ⟨⟨29335516638994, 79164837199872⟩, 43, [], 43⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29335516638994 79164837199872 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 3108726 (mod 8388608): B = 29337621131026 (mod 79164837199872), clock 43, endpoint 104665291190 + 282429536481 z. -/
def route1280 : Chain :=
  ⟨⟨29337621131026, 79164837199872⟩, 43, [], 43⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29337621131026 79164837199872 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 3108818 (mod 8388608): B = 29338489351954 (mod 79164837199872), clock 43, endpoint 104668388669 + 282429536481 z. -/
def route1281 : Chain :=
  ⟨⟨29338489351954, 79164837199872⟩, 43, [], 43⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29338489351954 79164837199872 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 3108909 (mod 8388608): B = 29339348135698 (mod 79164837199872), clock 43, endpoint 104671452476 + 282429536481 z. -/
def route1282 : Chain :=
  ⟨⟨29339348135698, 79164837199872⟩, 43, [], 43⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29339348135698 79164837199872 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 3109241 (mod 8388608): B = 29342481280786 (mod 79164837199872), clock 43, endpoint 11631403370 + 31381059609 z. -/
def route1283 : Chain :=
  ⟨⟨29342481280786, 79164837199872⟩, 43, [], 43⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29342481280786 79164837199872 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 3109331 (mod 8388608): B = 29343330627346 (mod 79164837199872), clock 43, endpoint 314056981397 + 847288609443 z. -/
def route1284 : Chain :=
  ⟨⟨29343330627346, 79164837199872⟩, 43, [], 43⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29343330627346 79164837199872 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 3109639 (mod 8388608): B = 29346237280018 (mod 79164837199872), clock 43, endpoint 34898676761 + 94143178827 z. -/
def route1285 : Chain :=
  ⟨⟨29346237280018, 79164837199872⟩, 43, [], 43⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29346237280018 79164837199872 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 3109686 (mod 8388608): B = 29346680827666 (mod 79164837199872), clock 43, endpoint 104697612686 + 282429536481 z. -/
def route1286 : Chain :=
  ⟨⟨29346680827666, 79164837199872⟩, 43, [], 43⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29346680827666 79164837199872 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 3110004 (mod 8388608): B = 29349681852178 (mod 79164837199872), clock 43, endpoint 314124957542 + 847288609443 z. -/
def route1287 : Chain :=
  ⟨⟨29349681852178, 79164837199872⟩, 43, [], 43⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29349681852178 79164837199872 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 3110016 (mod 8388608): B = 29349795098386 (mod 79164837199872), clock 43, endpoint 314126169599 + 847288609443 z. -/
def route1288 : Chain :=
  ⟨⟨29349795098386, 79164837199872⟩, 43, [], 43⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29349795098386 79164837199872 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 3110289 (mod 8388608): B = 29352371449618 (mod 79164837199872), clock 43, endpoint 104717914625 + 282429536481 z. -/
def route1289 : Chain :=
  ⟨⟨29352371449618, 79164837199872⟩, 43, [], 43⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29352371449618 79164837199872 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 3110365 (mod 8388608): B = 29353088675602 (mod 79164837199872), clock 43, endpoint 314161420232 + 847288609443 z. -/
def route1290 : Chain :=
  ⟨⟨29353088675602, 79164837199872⟩, 43, [], 43⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29353088675602 79164837199872 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 3110820 (mod 8388608): B = 29357382594322 (mod 79164837199872), clock 43, endpoint 34911930818 + 94143178827 z. -/
def route1291 : Chain :=
  ⟨⟨29357382594322, 79164837199872⟩, 43, [], 43⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29357382594322 79164837199872 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 3110824 (mod 8388608): B = 29357420343058 (mod 79164837199872), clock 43, endpoint 314207781374 + 847288609443 z. -/
def route1292 : Chain :=
  ⟨⟨29357420343058, 79164837199872⟩, 43, [], 43⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29357420343058 79164837199872 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 3111652 (mod 8388608): B = 29365234331410 (mod 79164837199872), clock 43, endpoint 314291413244 + 847288609443 z. -/
def route1293 : Chain :=
  ⟨⟨29365234331410, 79164837199872⟩, 43, [], 43⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29365234331410 79164837199872 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 3111655 (mod 8388608): B = 29365262642962 (mod 79164837199872), clock 43, endpoint 34921301807 + 94143178827 z. -/
def route1294 : Chain :=
  ⟨⟨29365262642962, 79164837199872⟩, 43, [], 43⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29365262642962 79164837199872 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 3111675 (mod 8388608): B = 29365451386642 (mod 79164837199872), clock 43, endpoint 314293736351 + 847288609443 z. -/
def route1295 : Chain :=
  ⟨⟨29365451386642, 79164837199872⟩, 43, [], 43⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29365451386642 79164837199872 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 3112087 (mod 8388608): B = 29369339506450 (mod 79164837199872), clock 43, endpoint 943006050830 + 2541865828329 z. -/
def route1296 : Chain :=
  ⟨⟨29369339506450, 79164837199872⟩, 43, [], 43⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29369339506450 79164837199872 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 3112201 (mod 8388608): B = 29370415345426 (mod 79164837199872), clock 43, endpoint 11642476475 + 31381059609 z. -/
def route1297 : Chain :=
  ⟨⟨29370415345426, 79164837199872⟩, 43, [], 43⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29370415345426 79164837199872 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 3112580 (mod 8388608): B = 29373992038162 (mod 79164837199872), clock 43, endpoint 314385145580 + 847288609443 z. -/
def route1298 : Chain :=
  ⟨⟨29373992038162, 79164837199872⟩, 43, [], 43⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29373992038162 79164837199872 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 3112647 (mod 8388608): B = 29374624329490 (mod 79164837199872), clock 43, endpoint 104797304300 + 282429536481 z. -/
def route1299 : Chain :=
  ⟨⟨29374624329490, 79164837199872⟩, 43, [], 43⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29374624329490 79164837199872 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 3112830 (mod 8388608): B = 29376351334162 (mod 79164837199872), clock 43, endpoint 104803465583 + 282429536481 z. -/
def route1300 : Chain :=
  ⟨⟨29376351334162, 79164837199872⟩, 43, [], 43⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29376351334162 79164837199872 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 3112994 (mod 8388608): B = 29377899032338 (mod 79164837199872), clock 43, endpoint 104808987173 + 282429536481 z. -/
def route1301 : Chain :=
  ⟨⟨29377899032338, 79164837199872⟩, 43, [], 43⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29377899032338 79164837199872 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 3113392 (mod 8388608): B = 29381655031570 (mod 79164837199872), clock 43, endpoint 25471840071314 + 68630377364883 z. -/
def route1302 : Chain :=
  ⟨⟨29381655031570, 79164837199872⟩, 43, [], 43⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29381655031570 79164837199872 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 3113778 (mod 8388608): B = 29385297784594 (mod 79164837199872), clock 43, endpoint 34945127687 + 94143178827 z. -/
def route1303 : Chain :=
  ⟨⟨29385297784594, 79164837199872⟩, 43, [], 43⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29385297784594 79164837199872 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 3114112 (mod 8388608): B = 29388449804050 (mod 79164837199872), clock 43, endpoint 314539884740 + 847288609443 z. -/
def route1304 : Chain :=
  ⟨⟨29388449804050, 79164837199872⟩, 43, [], 43⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29388449804050 79164837199872 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 3114292 (mod 8388608): B = 29390148497170 (mod 79164837199872), clock 43, endpoint 104852688527 + 282429536481 z. -/
def route1305 : Chain :=
  ⟨⟨29390148497170, 79164837199872⟩, 43, [], 43⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29390148497170 79164837199872 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 3114372 (mod 8388608): B = 29390903471890 (mod 79164837199872), clock 43, endpoint 34951793996 + 94143178827 z. -/
def route1306 : Chain :=
  ⟨⟨29390903471890, 79164837199872⟩, 43, [], 43⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29390903471890 79164837199872 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 3114495 (mod 8388608): B = 29392064245522 (mod 79164837199872), clock 43, endpoint 314578569530 + 847288609443 z. -/
def route1307 : Chain :=
  ⟨⟨29392064245522, 79164837199872⟩, 43, [], 43⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29392064245522 79164837199872 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 3114537 (mod 8388608): B = 29392460607250 (mod 79164837199872), clock 43, endpoint 11651215250 + 31381059609 z. -/
def route1308 : Chain :=
  ⟨⟨29392460607250, 79164837199872⟩, 43, [], 43⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29392460607250 79164837199872 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 3114665 (mod 8388608): B = 29393668566802 (mod 79164837199872), clock 43, endpoint 104865246776 + 282429536481 z. -/
def route1309 : Chain :=
  ⟨⟨29393668566802, 79164837199872⟩, 43, [], 43⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29393668566802 79164837199872 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 3114675 (mod 8388608): B = 29393762938642 (mod 79164837199872), clock 43, endpoint 104865583457 + 282429536481 z. -/
def route1310 : Chain :=
  ⟨⟨29393762938642, 79164837199872⟩, 43, [], 43⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29393762938642 79164837199872 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 3114786 (mod 8388608): B = 29394810466066 (mod 79164837199872), clock 43, endpoint 314607961892 + 847288609443 z. -/
def route1311 : Chain :=
  ⟨⟨29394810466066, 79164837199872⟩, 43, [], 43⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29394810466066 79164837199872 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 3114822 (mod 8388608): B = 29395150204690 (mod 79164837199872), clock 43, endpoint 34956844229 + 94143178827 z. -/
def route1312 : Chain :=
  ⟨⟨29395150204690, 79164837199872⟩, 43, [], 43⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29395150204690 79164837199872 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 3115129 (mod 8388608): B = 29398047420178 (mod 79164837199872), clock 43, endpoint 11653429871 + 31381059609 z. -/
def route1313 : Chain :=
  ⟨⟨29398047420178, 79164837199872⟩, 43, [], 43⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29398047420178 79164837199872 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 3115203 (mod 8388608): B = 29398745771794 (mod 79164837199872), clock 43, endpoint 314650080839 + 847288609443 z. -/
def route1314 : Chain :=
  ⟨⟨29398745771794, 79164837199872⟩, 43, [], 43⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29398745771794 79164837199872 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 3115225 (mod 8388608): B = 29398953389842 (mod 79164837199872), clock 43, endpoint 104884100984 + 282429536481 z. -/
def route1315 : Chain :=
  ⟨⟨29398953389842, 79164837199872⟩, 43, [], 43⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29398953389842 79164837199872 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 3115383 (mod 8388608): B = 29400444464914 (mod 79164837199872), clock 43, endpoint 104889420560 + 282429536481 z. -/
def route1316 : Chain :=
  ⟨⟨29400444464914, 79164837199872⟩, 43, [], 43⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29400444464914 79164837199872 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 3115438 (mod 8388608): B = 29400963510034 (mod 79164837199872), clock 43, endpoint 11654585813 + 31381059609 z. -/
def route1317 : Chain :=
  ⟨⟨29400963510034, 79164837199872⟩, 43, [], 43⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29400963510034 79164837199872 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 3116111 (mod 8388608): B = 29407314734866 (mod 79164837199872), clock 43, endpoint 34971310343 + 94143178827 z. -/
def route1318 : Chain :=
  ⟨⟨29407314734866, 79164837199872⟩, 43, [], 43⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29407314734866 79164837199872 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 3116313 (mod 8388608): B = 29409221046034 (mod 79164837199872), clock 43, endpoint 11657859113 + 31381059609 z. -/
def route1319 : Chain :=
  ⟨⟨29409221046034, 79164837199872⟩, 43, [], 43⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29409221046034 79164837199872 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 3116590 (mod 8388608): B = 29411835146002 (mod 79164837199872), clock 43, endpoint 104930058107 + 282429536481 z. -/
def route1320 : Chain :=
  ⟨⟨29411835146002, 79164837199872⟩, 43, [], 43⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29411835146002 79164837199872 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 3116622 (mod 8388608): B = 29412137135890 (mod 79164837199872), clock 43, endpoint 11659015055 + 31381059609 z. -/
def route1321 : Chain :=
  ⟨⟨29412137135890, 79164837199872⟩, 43, [], 43⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29412137135890 79164837199872 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 3116630 (mod 8388608): B = 29412212633362 (mod 79164837199872), clock 43, endpoint 314794214507 + 847288609443 z. -/
def route1322 : Chain :=
  ⟨⟨29412212633362, 79164837199872⟩, 43, [], 43⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29412212633362 79164837199872 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 3116892 (mod 8388608): B = 29414685175570 (mod 79164837199872), clock 43, endpoint 104940225911 + 282429536481 z. -/
def route1323 : Chain :=
  ⟨⟨29414685175570, 79164837199872⟩, 43, [], 43⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29414685175570 79164837199872 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 3117251 (mod 8388608): B = 29418073124626 (mod 79164837199872), clock 43, endpoint 104952312803 + 282429536481 z. -/
def route1324 : Chain :=
  ⟨⟨29418073124626, 79164837199872⟩, 43, [], 43⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29418073124626 79164837199872 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 3117319 (mod 8388608): B = 29418714853138 (mod 79164837199872), clock 43, endpoint 11661622472 + 31381059609 z. -/
def route1325 : Chain :=
  ⟨⟨29418714853138, 79164837199872⟩, 43, [], 43⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29418714853138 79164837199872 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 3117971 (mod 8388608): B = 29424867897106 (mod 79164837199872), clock 43, endpoint 104976553925 + 282429536481 z. -/
def route1326 : Chain :=
  ⟨⟨29424867897106, 79164837199872⟩, 43, [], 43⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29424867897106 79164837199872 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 3118320 (mod 8388608): B = 29428161474322 (mod 79164837199872), clock 43, endpoint 314964912404 + 847288609443 z. -/
def route1327 : Chain :=
  ⟨⟨29428161474322, 79164837199872⟩, 43, [], 43⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29428161474322 79164837199872 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 3118574 (mod 8388608): B = 29430558519058 (mod 79164837199872), clock 43, endpoint 104996855864 + 282429536481 z. -/
def route1328 : Chain :=
  ⟨⟨29430558519058, 79164837199872⟩, 43, [], 43⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29430558519058 79164837199872 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 3118675 (mod 8388608): B = 29431511674642 (mod 79164837199872), clock 43, endpoint 11666695151 + 31381059609 z. -/
def route1329 : Chain :=
  ⟨⟨29431511674642, 79164837199872⟩, 43, [], 43⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29431511674642 79164837199872 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 3118737 (mod 8388608): B = 29432096780050 (mod 79164837199872), clock 43, endpoint 105002343785 + 282429536481 z. -/
def route1330 : Chain :=
  ⟨⟨29432096780050, 79164837199872⟩, 43, [], 43⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29432096780050 79164837199872 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 3118752 (mod 8388608): B = 29432238337810 (mod 79164837199872), clock 43, endpoint 105002848808 + 282429536481 z. -/
def route1331 : Chain :=
  ⟨⟨29432238337810, 79164837199872⟩, 43, [], 43⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29432238337810 79164837199872 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 3118793 (mod 8388608): B = 29432625262354 (mod 79164837199872), clock 43, endpoint 35001409736 + 94143178827 z. -/
def route1332 : Chain :=
  ⟨⟨29432625262354, 79164837199872⟩, 43, [], 43⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29432625262354 79164837199872 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 3118876 (mod 8388608): B = 29433408548626 (mod 79164837199872), clock 43, endpoint 105007023668 + 282429536481 z. -/
def route1333 : Chain :=
  ⟨⟨29433408548626, 79164837199872⟩, 43, [], 43⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29433408548626 79164837199872 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 3119273 (mod 8388608): B = 29437155110674 (mod 79164837199872), clock 43, endpoint 11668932218 + 31381059609 z. -/
def route1334 : Chain :=
  ⟨⟨29437155110674, 79164837199872⟩, 43, [], 43⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29437155110674 79164837199872 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 3119799 (mod 8388608): B = 29442119069458 (mod 79164837199872), clock 43, endpoint 315114298319 + 847288609443 z. -/
def route1335 : Chain :=
  ⟨⟨29442119069458, 79164837199872⟩, 43, [], 43⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29442119069458 79164837199872 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 3120094 (mod 8388608): B = 29444903038738 (mod 79164837199872), clock 43, endpoint 105048031565 + 282429536481 z. -/
def route1336 : Chain :=
  ⟨⟨29444903038738, 79164837199872⟩, 43, [], 43⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29444903038738 79164837199872 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 3120199 (mod 8388608): B = 29445893943058 (mod 79164837199872), clock 43, endpoint 105051566729 + 282429536481 z. -/
def route1337 : Chain :=
  ⟨⟨29445893943058, 79164837199872⟩, 43, [], 43⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29445893943058 79164837199872 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 3120462 (mod 8388608): B = 29448375922450 (mod 79164837199872), clock 43, endpoint 35020140491 + 94143178827 z. -/
def route1338 : Chain :=
  ⟨⟨29448375922450, 79164837199872⟩, 43, [], 43⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29448375922450 79164837199872 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 3120637 (mod 8388608): B = 29450027429650 (mod 79164837199872), clock 43, endpoint 3891344942 + 10460353203 z. -/
def route1339 : Chain :=
  ⟨⟨29450027429650, 79164837199872⟩, 43, [], 43⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29450027429650 79164837199872 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 3120791 (mod 8388608): B = 29451480755986 (mod 79164837199872), clock 43, endpoint 105071498318 + 282429536481 z. -/
def route1340 : Chain :=
  ⟨⟨29451480755986, 79164837199872⟩, 43, [], 43⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29451480755986 79164837199872 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 3120900 (mod 8388608): B = 29452509409042 (mod 79164837199872), clock 43, endpoint 315225504461 + 847288609443 z. -/
def route1341 : Chain :=
  ⟨⟨29452509409042, 79164837199872⟩, 43, [], 43⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29452509409042 79164837199872 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 3121229 (mod 8388608): B = 29455614242578 (mod 79164837199872), clock 43, endpoint 3892083149 + 10460353203 z. -/
def route1342 : Chain :=
  ⟨⟨29455614242578, 79164837199872⟩, 43, [], 43⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29455614242578 79164837199872 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 3121313 (mod 8388608): B = 29456406966034 (mod 79164837199872), clock 43, endpoint 105089073131 + 282429536481 z. -/
def route1343 : Chain :=
  ⟨⟨29456406966034, 79164837199872⟩, 43, [], 43⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29456406966034 79164837199872 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 3121852 (mod 8388608): B = 29461493608210 (mod 79164837199872), clock 43, endpoint 315321660911 + 847288609443 z. -/
def route1344 : Chain :=
  ⟨⟨29461493608210, 79164837199872⟩, 43, [], 43⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29461493608210 79164837199872 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 3122452 (mod 8388608): B = 29467155918610 (mod 79164837199872), clock 43, endpoint 315382263713 + 847288609443 z. -/
def route1345 : Chain :=
  ⟨⟨29467155918610, 79164837199872⟩, 43, [], 43⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29467155918610 79164837199872 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 3122620 (mod 8388608): B = 29468741365522 (mod 79164837199872), clock 43, endpoint 35044359167 + 94143178827 z. -/
def route1346 : Chain :=
  ⟨⟨29468741365522, 79164837199872⟩, 43, [], 43⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29468741365522 79164837199872 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 3122655 (mod 8388608): B = 29469071666962 (mod 79164837199872), clock 43, endpoint 35044751963 + 94143178827 z. -/
def route1347 : Chain :=
  ⟨⟨29469071666962, 79164837199872⟩, 43, [], 43⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29469071666962 79164837199872 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 3123859 (mod 8388608): B = 29480434036498 (mod 79164837199872), clock 43, endpoint 315524377289 + 847288609443 z. -/
def route1348 : Chain :=
  ⟨⟨29480434036498, 79164837199872⟩, 43, [], 43⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29480434036498 79164837199872 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 3124210 (mod 8388608): B = 29483746488082 (mod 79164837199872), clock 43, endpoint 11687401109 + 31381059609 z. -/
def route1349 : Chain :=
  ⟨⟨29483746488082, 79164837199872⟩, 43, [], 43⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29483746488082 79164837199872 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 3124326 (mod 8388608): B = 29484841201426 (mod 79164837199872), clock 43, endpoint 35063505164 + 94143178827 z. -/
def route1350 : Chain :=
  ⟨⟨29484841201426, 79164837199872⟩, 43, [], 43⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29484841201426 79164837199872 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 3124361 (mod 8388608): B = 29485171502866 (mod 79164837199872), clock 43, endpoint 35063897960 + 94143178827 z. -/
def route1351 : Chain :=
  ⟨⟨29485171502866, 79164837199872⟩, 43, [], 43⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29485171502866 79164837199872 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 3124690 (mod 8388608): B = 29488276336402 (mod 79164837199872), clock 43, endpoint 105202770725 + 282429536481 z. -/
def route1352 : Chain :=
  ⟨⟨29488276336402, 79164837199872⟩, 43, [], 43⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29488276336402 79164837199872 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 3124825 (mod 8388608): B = 29489550356242 (mod 79164837199872), clock 43, endpoint 35069105312 + 94143178827 z. -/
def route1353 : Chain :=
  ⟨⟨29489550356242, 79164837199872⟩, 43, [], 43⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29489550356242 79164837199872 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 3125124 (mod 8388608): B = 29492372074258 (mod 79164837199872), clock 43, endpoint 315652148201 + 847288609443 z. -/
def route1354 : Chain :=
  ⟨⟨29492372074258, 79164837199872⟩, 43, [], 43⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29492372074258 79164837199872 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 3125188 (mod 8388608): B = 29492976054034 (mod 79164837199872), clock 43, endpoint 105219537500 + 282429536481 z. -/
def route1355 : Chain :=
  ⟨⟨29492976054034, 79164837199872⟩, 43, [], 43⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29492976054034 79164837199872 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 3125217 (mod 8388608): B = 29493249732370 (mod 79164837199872), clock 43, endpoint 315661541636 + 847288609443 z. -/
def route1356 : Chain :=
  ⟨⟨29493249732370, 79164837199872⟩, 43, [], 43⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29493249732370 79164837199872 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 3125986 (mod 8388608): B = 29500506926866 (mod 79164837199872), clock 43, endpoint 11694044972 + 31381059609 z. -/
def route1357 : Chain :=
  ⟨⟨29500506926866, 79164837199872⟩, 43, [], 43⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29500506926866 79164837199872 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 3126589 (mod 8388608): B = 29506197548818 (mod 79164837199872), clock 43, endpoint 35088902228 + 94143178827 z. -/
def route1358 : Chain :=
  ⟨⟨29506197548818, 79164837199872⟩, 43, [], 43⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29506197548818 79164837199872 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 3126849 (mod 8388608): B = 29508651216658 (mod 79164837199872), clock 43, endpoint 105275460422 + 282429536481 z. -/
def route1359 : Chain :=
  ⟨⟨29508651216658, 79164837199872⟩, 43, [], 43⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29508651216658 79164837199872 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 3126941 (mod 8388608): B = 29509519437586 (mod 79164837199872), clock 43, endpoint 35092852634 + 94143178827 z. -/
def route1360 : Chain :=
  ⟨⟨29509519437586, 79164837199872⟩, 43, [], 43⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29509519437586 79164837199872 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 3127068 (mod 8388608): B = 29510717959954 (mod 79164837199872), clock 43, endpoint 105282833762 + 282429536481 z. -/
def route1361 : Chain :=
  ⟨⟨29510717959954, 79164837199872⟩, 43, [], 43⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29510717959954 79164837199872 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 3127171 (mod 8388608): B = 29511689989906 (mod 79164837199872), clock 43, endpoint 315858904766 + 847288609443 z. -/
def route1362 : Chain :=
  ⟨⟨29511689989906, 79164837199872⟩, 43, [], 43⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29511689989906 79164837199872 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 3127581 (mod 8388608): B = 29515559235346 (mod 79164837199872), clock 43, endpoint 105300105563 + 282429536481 z. -/
def route1363 : Chain :=
  ⟨⟨29515559235346, 79164837199872⟩, 43, [], 43⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29515559235346 79164837199872 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 3127858 (mod 8388608): B = 29518173335314 (mod 79164837199872), clock 43, endpoint 947784884942 + 2541865828329 z. -/
def route1364 : Chain :=
  ⟨⟨29518173335314, 79164837199872⟩, 43, [], 43⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29518173335314 79164837199872 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 3128039 (mod 8388608): B = 29519881465618 (mod 79164837199872), clock 43, endpoint 11701725068 + 31381059609 z. -/
def route1365 : Chain :=
  ⟨⟨29519881465618, 79164837199872⟩, 43, [], 43⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29519881465618 79164837199872 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 3128109 (mod 8388608): B = 29520542068498 (mod 79164837199872), clock 43, endpoint 11701986932 + 31381059609 z. -/
def route1366 : Chain :=
  ⟨⟨29520542068498, 79164837199872⟩, 43, [], 43⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29520542068498 79164837199872 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 3128402 (mod 8388608): B = 29523307163410 (mod 79164837199872), clock 43, endpoint 35109249059 + 94143178827 z. -/
def route1367 : Chain :=
  ⟨⟨29523307163410, 79164837199872⟩, 43, [], 43⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29523307163410 79164837199872 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 3128530 (mod 8388608): B = 29524515122962 (mod 79164837199872), clock 43, endpoint 105332056706 + 282429536481 z. -/
def route1368 : Chain :=
  ⟨⟨29524515122962, 79164837199872⟩, 43, [], 43⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29524515122962 79164837199872 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 3128712 (mod 8388608): B = 29526232690450 (mod 79164837199872), clock 43, endpoint 35112728108 + 94143178827 z. -/
def route1369 : Chain :=
  ⟨⟨29526232690450, 79164837199872⟩, 43, [], 43⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29526232690450 79164837199872 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 3128814 (mod 8388608): B = 29527195283218 (mod 79164837199872), clock 43, endpoint 316024855445 + 847288609443 z. -/
def route1370 : Chain :=
  ⟨⟨29527195283218, 79164837199872⟩, 43, [], 43⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29527195283218 79164837199872 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 3128983 (mod 8388608): B = 29528790167314 (mod 79164837199872), clock 43, endpoint 105347308412 + 282429536481 z. -/
def route1371 : Chain :=
  ⟨⟨29528790167314, 79164837199872⟩, 43, [], 43⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29528790167314 79164837199872 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 3129092 (mod 8388608): B = 29529818820370 (mod 79164837199872), clock 43, endpoint 2844476412689 + 7625597484987 z. -/
def route1372 : Chain :=
  ⟨⟨29529818820370, 79164837199872⟩, 43, [], 43⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29529818820370 79164837199872 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 3129137 (mod 8388608): B = 29530243493650 (mod 79164837199872), clock 43, endpoint 35117497775 + 94143178827 z. -/
def route1373 : Chain :=
  ⟨⟨29530243493650, 79164837199872⟩, 43, [], 43⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29530243493650 79164837199872 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 3129201 (mod 8388608): B = 29530847473426 (mod 79164837199872), clock 43, endpoint 35118216029 + 94143178827 z. -/
def route1374 : Chain :=
  ⟨⟨29530847473426, 79164837199872⟩, 43, [], 43⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29530847473426 79164837199872 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 3129220 (mod 8388608): B = 29531026779922 (mod 79164837199872), clock 43, endpoint 316065863342 + 847288609443 z. -/
def route1375 : Chain :=
  ⟨⟨29531026779922, 79164837199872⟩, 43, [], 43⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29531026779922 79164837199872 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 3129271 (mod 8388608): B = 29531508076306 (mod 79164837199872), clock 43, endpoint 35119001621 + 94143178827 z. -/
def route1376 : Chain :=
  ⟨⟨29531508076306, 79164837199872⟩, 43, [], 43⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29531508076306 79164837199872 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 3129293 (mod 8388608): B = 29531715694354 (mod 79164837199872), clock 43, endpoint 11706416174 + 31381059609 z. -/
def route1377 : Chain :=
  ⟨⟨29531715694354, 79164837199872⟩, 43, [], 43⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29531715694354 79164837199872 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 3129716 (mod 8388608): B = 29535707623186 (mod 79164837199872), clock 43, endpoint 316115961659 + 847288609443 z. -/
def route1378 : Chain :=
  ⟨⟨29535707623186, 79164837199872⟩, 43, [], 43⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29535707623186 79164837199872 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 3129825 (mod 8388608): B = 29536736276242 (mod 79164837199872), clock 43, endpoint 316126971173 + 847288609443 z. -/
def route1379 : Chain :=
  ⟨⟨29536736276242, 79164837199872⟩, 43, [], 43⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29536736276242 79164837199872 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 3129826 (mod 8388608): B = 29536745713426 (mod 79164837199872), clock 43, endpoint 35125230242 + 94143178827 z. -/
def route1380 : Chain :=
  ⟨⟨29536745713426, 79164837199872⟩, 43, [], 43⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29536745713426 79164837199872 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 3129857 (mod 8388608): B = 29537038266130 (mod 79164837199872), clock 43, endpoint 105376734440 + 282429536481 z. -/
def route1381 : Chain :=
  ⟨⟨29537038266130, 79164837199872⟩, 43, [], 43⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29537038266130 79164837199872 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 3130279 (mod 8388608): B = 29541020757778 (mod 79164837199872), clock 43, endpoint 35130314144 + 94143178827 z. -/
def route1382 : Chain :=
  ⟨⟨29541020757778, 79164837199872⟩, 43, [], 43⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29541020757778 79164837199872 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 3130856 (mod 8388608): B = 29546466012946 (mod 79164837199872), clock 43, endpoint 316231106987 + 847288609443 z. -/
def route1383 : Chain :=
  ⟨⟨29546466012946, 79164837199872⟩, 43, [], 43⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29546466012946 79164837199872 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 3130870 (mod 8388608): B = 29546598133522 (mod 79164837199872), clock 43, endpoint 35136946784 + 94143178827 z. -/
def route1384 : Chain :=
  ⟨⟨29546598133522, 79164837199872⟩, 43, [], 43⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29546598133522 79164837199872 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 3130872 (mod 8388608): B = 29546617007890 (mod 79164837199872), clock 43, endpoint 35136969230 + 94143178827 z. -/
def route1385 : Chain :=
  ⟨⟨29546617007890, 79164837199872⟩, 43, [], 43⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29546617007890 79164837199872 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 3130923 (mod 8388608): B = 29547098304274 (mod 79164837199872), clock 43, endpoint 105412624769 + 282429536481 z. -/
def route1386 : Chain :=
  ⟨⟨29547098304274, 79164837199872⟩, 43, [], 43⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29547098304274 79164837199872 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 3131532 (mod 8388608): B = 29552845549330 (mod 79164837199872), clock 43, endpoint 35144376239 + 94143178827 z. -/
def route1387 : Chain :=
  ⟨⟨29552845549330, 79164837199872⟩, 43, [], 43⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29552845549330 79164837199872 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 3131626 (mod 8388608): B = 29553732644626 (mod 79164837199872), clock 43, endpoint 11715143726 + 31381059609 z. -/
def route1388 : Chain :=
  ⟨⟨29553732644626, 79164837199872⟩, 43, [], 43⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29553732644626 79164837199872 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 3131629 (mod 8388608): B = 29553760956178 (mod 79164837199872), clock 43, endpoint 11715154949 + 31381059609 z. -/
def route1389 : Chain :=
  ⟨⟨29553760956178, 79164837199872⟩, 43, [], 43⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29553760956178 79164837199872 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 3131954 (mod 8388608): B = 29556828040978 (mod 79164837199872), clock 43, endpoint 35149112237 + 94143178827 z. -/
def route1390 : Chain :=
  ⟨⟨29556828040978, 79164837199872⟩, 43, [], 43⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29556828040978 79164837199872 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 3131984 (mod 8388608): B = 29557111156498 (mod 79164837199872), clock 43, endpoint 35149448918 + 94143178827 z. -/
def route1391 : Chain :=
  ⟨⟨29557111156498, 79164837199872⟩, 43, [], 43⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29557111156498 79164837199872 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 3132159 (mod 8388608): B = 29558762663698 (mod 79164837199872), clock 43, endpoint 35151412898 + 94143178827 z. -/
def route1392 : Chain :=
  ⟨⟨29558762663698, 79164837199872⟩, 43, [], 43⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29558762663698 79164837199872 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 3132221 (mod 8388608): B = 29559347769106 (mod 79164837199872), clock 43, endpoint 11717369570 + 31381059609 z. -/
def route1393 : Chain :=
  ⟨⟨29559347769106, 79164837199872⟩, 43, [], 43⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29559347769106 79164837199872 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 3132253 (mod 8388608): B = 29559649758994 (mod 79164837199872), clock 43, endpoint 11717489279 + 31381059609 z. -/
def route1394 : Chain :=
  ⟨⟨29559649758994, 79164837199872⟩, 43, [], 43⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29559649758994 79164837199872 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 3132317 (mod 8388608): B = 29560253738770 (mod 79164837199872), clock 43, endpoint 105459558275 + 282429536481 z. -/
def route1395 : Chain :=
  ⟨⟨29560253738770, 79164837199872⟩, 43, [], 43⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29560253738770 79164837199872 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 3132400 (mod 8388608): B = 29561037025042 (mod 79164837199872), clock 43, endpoint 316387058204 + 847288609443 z. -/
def route1396 : Chain :=
  ⟨⟨29561037025042, 79164837199872⟩, 43, [], 43⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29561037025042 79164837199872 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 3132543 (mod 8388608): B = 29562386542354 (mod 79164837199872), clock 43, endpoint 35155722431 + 94143178827 z. -/
def route1397 : Chain :=
  ⟨⟨29562386542354, 79164837199872⟩, 43, [], 43⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29562386542354 79164837199872 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 3132594 (mod 8388608): B = 29562867838738 (mod 79164837199872), clock 43, endpoint 105468884372 + 282429536481 z. -/
def route1398 : Chain :=
  ⟨⟨29562867838738, 79164837199872⟩, 43, [], 43⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29562867838738 79164837199872 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 3132750 (mod 8388608): B = 29564340039442 (mod 79164837199872), clock 43, endpoint 35158045538 + 94143178827 z. -/
def route1399 : Chain :=
  ⟨⟨29564340039442, 79164837199872⟩, 43, [], 43⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29564340039442 79164837199872 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 3132823 (mod 8388608): B = 29565028953874 (mod 79164837199872), clock 43, endpoint 35158864799 + 94143178827 z. -/
def route1400 : Chain :=
  ⟨⟨29565028953874, 79164837199872⟩, 43, [], 43⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29565028953874 79164837199872 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 3133462 (mod 8388608): B = 29571059314450 (mod 79164837199872), clock 43, endpoint 105498108389 + 282429536481 z. -/
def route1401 : Chain :=
  ⟨⟨29571059314450, 79164837199872⟩, 43, [], 43⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29571059314450 79164837199872 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 3133566 (mod 8388608): B = 29572040781586 (mod 79164837199872), clock 43, endpoint 105501609884 + 282429536481 z. -/
def route1402 : Chain :=
  ⟨⟨29572040781586, 79164837199872⟩, 43, [], 43⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29572040781586 79164837199872 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 3133714 (mod 8388608): B = 29573437484818 (mod 79164837199872), clock 43, endpoint 11722954754 + 31381059609 z. -/
def route1403 : Chain :=
  ⟨⟨29573437484818, 79164837199872⟩, 43, [], 43⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29573437484818 79164837199872 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 3134071 (mod 8388608): B = 29576806559506 (mod 79164837199872), clock 43, endpoint 316555837013 + 847288609443 z. -/
def route1404 : Chain :=
  ⟨⟨29576806559506, 79164837199872⟩, 43, [], 43⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29576806559506 79164837199872 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 3134247 (mod 8388608): B = 29578467503890 (mod 79164837199872), clock 43, endpoint 35174845982 + 94143178827 z. -/
def route1405 : Chain :=
  ⟨⟨29578467503890, 79164837199872⟩, 43, [], 43⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29578467503890 79164837199872 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 3134262 (mod 8388608): B = 29578609061650 (mod 79164837199872), clock 43, endpoint 949725386714 + 2541865828329 z. -/
def route1406 : Chain :=
  ⟨⟨29578609061650, 79164837199872⟩, 43, [], 43⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29578609061650 79164837199872 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 3134306 (mod 8388608): B = 29579024297746 (mod 79164837199872), clock 43, endpoint 11725169375 + 31381059609 z. -/
def route1407 : Chain :=
  ⟨⟨29579024297746, 79164837199872⟩, 43, [], 43⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29579024297746 79164837199872 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 3134483 (mod 8388608): B = 29580694679314 (mod 79164837199872), clock 43, endpoint 105532483646 + 282429536481 z. -/
def route1408 : Chain :=
  ⟨⟨29580694679314, 79164837199872⟩, 43, [], 43⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29580694679314 79164837199872 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 3134542 (mod 8388608): B = 29581251473170 (mod 79164837199872), clock 43, endpoint 105534470072 + 282429536481 z. -/
def route1409 : Chain :=
  ⟨⟨29581251473170, 79164837199872⟩, 43, [], 43⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29581251473170 79164837199872 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 3134657 (mod 8388608): B = 29582336749330 (mod 79164837199872), clock 43, endpoint 105538341917 + 282429536481 z. -/
def route1410 : Chain :=
  ⟨⟨29582336749330, 79164837199872⟩, 43, [], 43⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29582336749330 79164837199872 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 3134799 (mod 8388608): B = 29583676829458 (mod 79164837199872), clock 43, endpoint 11727013646 + 31381059609 z. -/
def route1411 : Chain :=
  ⟨⟨29583676829458, 79164837199872⟩, 43, [], 43⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29583676829458 79164837199872 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 3134898 (mod 8388608): B = 29584611110674 (mod 79164837199872), clock 43, endpoint 11727383996 + 31381059609 z. -/
def route1412 : Chain :=
  ⟨⟨29584611110674, 79164837199872⟩, 43, [], 43⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29584611110674 79164837199872 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 3134992 (mod 8388608): B = 29585498205970 (mod 79164837199872), clock 43, endpoint 316648862315 + 847288609443 z. -/
def route1413 : Chain :=
  ⟨⟨29585498205970, 79164837199872⟩, 43, [], 43⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29585498205970 79164837199872 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 3135540 (mod 8388608): B = 29590669782802 (mod 79164837199872), clock 43, endpoint 316704212876 + 847288609443 z. -/
def route1414 : Chain :=
  ⟨⟨29590669782802, 79164837199872⟩, 43, [], 43⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29590669782802 79164837199872 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 3135620 (mod 8388608): B = 29591424757522 (mod 79164837199872), clock 43, endpoint 105570764417 + 282429536481 z. -/
def route1415 : Chain :=
  ⟨⟨29591424757522, 79164837199872⟩, 43, [], 43⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29591424757522 79164837199872 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 3136316 (mod 8388608): B = 29597993037586 (mod 79164837199872), clock 43, endpoint 105594197501 + 282429536481 z. -/
def route1416 : Chain :=
  ⟨⟨29597993037586, 79164837199872⟩, 43, [], 43⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29597993037586 79164837199872 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 3136569 (mod 8388608): B = 29600380645138 (mod 79164837199872), clock 43, endpoint 11733635063 + 31381059609 z. -/
def route1417 : Chain :=
  ⟨⟨29600380645138, 79164837199872⟩, 43, [], 43⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29600380645138 79164837199872 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 3136641 (mod 8388608): B = 29601060122386 (mod 79164837199872), clock 43, endpoint 3911301470 + 10460353203 z. -/
def route1418 : Chain :=
  ⟨⟨29601060122386, 79164837199872⟩, 43, [], 43⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29601060122386 79164837199872 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 3137171 (mod 8388608): B = 29606061829906 (mod 79164837199872), clock 43, endpoint 35207661278 + 94143178827 z. -/
def route1419 : Chain :=
  ⟨⟨29606061829906, 79164837199872⟩, 43, [], 43⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29606061829906 79164837199872 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 3137383 (mod 8388608): B = 29608062512914 (mod 79164837199872), clock 43, endpoint 35210040500 + 94143178827 z. -/
def route1420 : Chain :=
  ⟨⟨29608062512914, 79164837199872⟩, 43, [], 43⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29608062512914 79164837199872 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 3137501 (mod 8388608): B = 29609176100626 (mod 79164837199872), clock 43, endpoint 105634094348 + 282429536481 z. -/
def route1421 : Chain :=
  ⟨⟨29609176100626, 79164837199872⟩, 43, [], 43⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29609176100626 79164837199872 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 3137741 (mod 8388608): B = 29611441024786 (mod 79164837199872), clock 43, endpoint 35214058241 + 94143178827 z. -/
def route1422 : Chain :=
  ⟨⟨29611441024786, 79164837199872⟩, 43, [], 43⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29611441024786 79164837199872 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 3137761 (mod 8388608): B = 29611629768466 (mod 79164837199872), clock 43, endpoint 316928544257 + 847288609443 z. -/
def route1423 : Chain :=
  ⟨⟨29611629768466, 79164837199872⟩, 43, [], 43⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29611629768466 79164837199872 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 3137825 (mod 8388608): B = 29612233748242 (mod 79164837199872), clock 43, endpoint 105645002852 + 282429536481 z. -/
def route1424 : Chain :=
  ⟨⟨29612233748242, 79164837199872⟩, 43, [], 43⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29612233748242 79164837199872 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 3138113 (mod 8388608): B = 29614951657234 (mod 79164837199872), clock 43, endpoint 35218233101 + 94143178827 z. -/
def route1425 : Chain :=
  ⟨⟨29614951657234, 79164837199872⟩, 43, [], 43⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29614951657234 79164837199872 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 3138963 (mod 8388608): B = 29622973263634 (mod 79164837199872), clock 43, endpoint 105683317292 + 282429536481 z. -/
def route1426 : Chain :=
  ⟨⟨29622973263634, 79164837199872⟩, 43, [], 43⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29622973263634 79164837199872 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 3139203 (mod 8388608): B = 29625238187794 (mod 79164837199872), clock 43, endpoint 317074192994 + 847288609443 z. -/
def route1427 : Chain :=
  ⟨⟨29625238187794, 79164837199872⟩, 43, [], 43⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29625238187794 79164837199872 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 3139277 (mod 8388608): B = 29625936539410 (mod 79164837199872), clock 43, endpoint 105693889115 + 282429536481 z. -/
def route1428 : Chain :=
  ⟨⟨29625936539410, 79164837199872⟩, 43, [], 43⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29625936539410 79164837199872 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 3139617 (mod 8388608): B = 29629145181970 (mod 79164837199872), clock 43, endpoint 317116008929 + 847288609443 z. -/
def route1429 : Chain :=
  ⟨⟨29629145181970, 79164837199872⟩, 43, [], 43⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29629145181970 79164837199872 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 3139635 (mod 8388608): B = 29629315051282 (mod 79164837199872), clock 43, endpoint 105705942338 + 282429536481 z. -/
def route1430 : Chain :=
  ⟨⟨29629315051282, 79164837199872⟩, 43, [], 43⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29629315051282 79164837199872 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 3140306 (mod 8388608): B = 29635647401746 (mod 79164837199872), clock 43, endpoint 35242844573 + 94143178827 z. -/
def route1431 : Chain :=
  ⟨⟨29635647401746, 79164837199872⟩, 43, [], 43⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29635647401746 79164837199872 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 3140710 (mod 8388608): B = 29639460024082 (mod 79164837199872), clock 43, endpoint 11749126187 + 31381059609 z. -/
def route1432 : Chain :=
  ⟨⟨29639460024082, 79164837199872⟩, 43, [], 43⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29639460024082 79164837199872 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 3140720 (mod 8388608): B = 29639554395922 (mod 79164837199872), clock 43, endpoint 317227417085 + 847288609443 z. -/
def route1433 : Chain :=
  ⟨⟨29639554395922, 79164837199872⟩, 43, [], 43⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29639554395922 79164837199872 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 3140824 (mod 8388608): B = 29640535863058 (mod 79164837199872), clock 43, endpoint 317237921570 + 847288609443 z. -/
def route1434 : Chain :=
  ⟨⟨29640535863058, 79164837199872⟩, 43, [], 43⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29640535863058 79164837199872 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 3140898 (mod 8388608): B = 29641234214674 (mod 79164837199872), clock 43, endpoint 35249488436 + 94143178827 z. -/
def route1435 : Chain :=
  ⟨⟨29641234214674, 79164837199872⟩, 43, [], 43⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29641234214674 79164837199872 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 3141166 (mod 8388608): B = 29643763379986 (mod 79164837199872), clock 43, endpoint 951817395503 + 2541865828329 z. -/
def route1436 : Chain :=
  ⟨⟨29643763379986, 79164837199872⟩, 43, [], 43⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29643763379986 79164837199872 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 3141279 (mod 8388608): B = 29644829781778 (mod 79164837199872), clock 43, endpoint 35253764300 + 94143178827 z. -/
def route1437 : Chain :=
  ⟨⟨29644829781778, 79164837199872⟩, 43, [], 43⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29644829781778 79164837199872 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 3141302 (mod 8388608): B = 29645046837010 (mod 79164837199872), clock 43, endpoint 11751340808 + 31381059609 z. -/
def route1438 : Chain :=
  ⟨⟨29645046837010, 79164837199872⟩, 43, [], 43⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29645046837010 79164837199872 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 3142768 (mod 8388608): B = 29658881748754 (mod 79164837199872), clock 43, endpoint 105811424885 + 282429536481 z. -/
def route1439 : Chain :=
  ⟨⟨29658881748754, 79164837199872⟩, 43, [], 43⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29658881748754 79164837199872 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 3143384 (mod 8388608): B = 29664695054098 (mod 79164837199872), clock 43, endpoint 105832164512 + 282429536481 z. -/
def route1440 : Chain :=
  ⟨⟨29664695054098, 79164837199872⟩, 43, [], 43⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29664695054098 79164837199872 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 3143748 (mod 8388608): B = 29668130189074 (mod 79164837199872), clock 43, endpoint 317533259234 + 847288609443 z. -/
def route1441 : Chain :=
  ⟨⟨29668130189074, 79164837199872⟩, 43, [], 43⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29668130189074 79164837199872 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 3144190 (mod 8388608): B = 29672301424402 (mod 79164837199872), clock 43, endpoint 317577903299 + 847288609443 z. -/
def route1442 : Chain :=
  ⟨⟨29672301424402, 79164837199872⟩, 43, [], 43⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29672301424402 79164837199872 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 3144238 (mod 8388608): B = 29672754409234 (mod 79164837199872), clock 43, endpoint 35286972392 + 94143178827 z. -/
def route1443 : Chain :=
  ⟨⟨29672754409234, 79164837199872⟩, 43, [], 43⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29672754409234 79164837199872 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 3144681 (mod 8388608): B = 29676935081746 (mod 79164837199872), clock 43, endpoint 3921327119 + 10460353203 z. -/
def route1444 : Chain :=
  ⟨⟨29676935081746, 79164837199872⟩, 43, [], 43⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29676935081746 79164837199872 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 3144775 (mod 8388608): B = 29677822177042 (mod 79164837199872), clock 43, endpoint 952910973101 + 2541865828329 z. -/
def route1445 : Chain :=
  ⟨⟨29677822177042, 79164837199872⟩, 43, [], 43⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29677822177042 79164837199872 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 3144830 (mod 8388608): B = 29678341222162 (mod 79164837199872), clock 43, endpoint 35293616255 + 94143178827 z. -/
def route1446 : Chain :=
  ⟨⟨29678341222162, 79164837199872⟩, 43, [], 43⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29678341222162 79164837199872 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 3145073 (mod 8388608): B = 29680634457874 (mod 79164837199872), clock 43, endpoint 35296343381 + 94143178827 z. -/
def route1447 : Chain :=
  ⟨⟨29680634457874, 79164837199872⟩, 43, [], 43⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29680634457874 79164837199872 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 3145201 (mod 8388608): B = 29681842417426 (mod 79164837199872), clock 43, endpoint 11765926631 + 31381059609 z. -/
def route1448 : Chain :=
  ⟨⟨29681842417426, 79164837199872⟩, 43, [], 43⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29681842417426 79164837199872 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 3145491 (mod 8388608): B = 29684579200786 (mod 79164837199872), clock 43, endpoint 35301034487 + 94143178827 z. -/
def route1449 : Chain :=
  ⟨⟨29684579200786, 79164837199872⟩, 43, [], 43⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29684579200786 79164837199872 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 3145612 (mod 8388608): B = 29685721100050 (mod 79164837199872), clock 43, endpoint 317721531944 + 847288609443 z. -/
def route1450 : Chain :=
  ⟨⟨29685721100050, 79164837199872⟩, 43, [], 43⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29685721100050 79164837199872 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 3145727 (mod 8388608): B = 29686806376210 (mod 79164837199872), clock 43, endpoint 105911049161 + 282429536481 z. -/
def route1451 : Chain :=
  ⟨⟨29686806376210, 79164837199872⟩, 43, [], 43⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29686806376210 79164837199872 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 3145806 (mod 8388608): B = 29687551913746 (mod 79164837199872), clock 43, endpoint 35304569651 + 94143178827 z. -/
def route1452 : Chain :=
  ⟨⟨29687551913746, 79164837199872⟩, 43, [], 43⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29687551913746 79164837199872 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 3146110 (mod 8388608): B = 29690420817682 (mod 79164837199872), clock 43, endpoint 105923944091 + 282429536481 z. -/
def route1453 : Chain :=
  ⟨⟨29690420817682, 79164837199872⟩, 43, [], 43⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29690420817682 79164837199872 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 3146238 (mod 8388608): B = 29691628777234 (mod 79164837199872), clock 43, endpoint 105928253624 + 282429536481 z. -/
def route1454 : Chain :=
  ⟨⟨29691628777234, 79164837199872⟩, 43, [], 43⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29691628777234 79164837199872 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 3146503 (mod 8388608): B = 29694129630994 (mod 79164837199872), clock 43, endpoint 35312391902 + 94143178827 z. -/
def route1455 : Chain :=
  ⟨⟨29694129630994, 79164837199872⟩, 43, [], 43⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29694129630994 79164837199872 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 3146603 (mod 8388608): B = 29695073349394 (mod 79164837199872), clock 43, endpoint 317821627577 + 847288609443 z. -/
def route1456 : Chain :=
  ⟨⟨29695073349394, 79164837199872⟩, 43, [], 43⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29695073349394 79164837199872 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 3146830 (mod 8388608): B = 29697215590162 (mod 79164837199872), clock 43, endpoint 105948185213 + 282429536481 z. -/
def route1457 : Chain :=
  ⟨⟨29697215590162, 79164837199872⟩, 43, [], 43⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29697215590162 79164837199872 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 3147049 (mod 8388608): B = 29699282333458 (mod 79164837199872), clock 43, endpoint 3924279947 + 10460353203 z. -/
def route1458 : Chain :=
  ⟨⟨29699282333458, 79164837199872⟩, 43, [], 43⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29699282333458 79164837199872 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 3147058 (mod 8388608): B = 29699367268114 (mod 79164837199872), clock 43, endpoint 35318620523 + 94143178827 z. -/
def route1459 : Chain :=
  ⟨⟨29699367268114, 79164837199872⟩, 43, [], 43⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29699367268114 79164837199872 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 3148206 (mod 8388608): B = 29710201155346 (mod 79164837199872), clock 43, endpoint 317983538072 + 847288609443 z. -/
def route1460 : Chain :=
  ⟨⟨29710201155346, 79164837199872⟩, 43, [], 43⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29710201155346 79164837199872 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 3148558 (mod 8388608): B = 29713523044114 (mod 79164837199872), clock 43, endpoint 106006363904 + 282429536481 z. -/
def route1461 : Chain :=
  ⟨⟨29713523044114, 79164837199872⟩, 43, [], 43⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29713523044114 79164837199872 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 3149727 (mod 8388608): B = 29724555112210 (mod 79164837199872), clock 43, endpoint 11782858007 + 31381059609 z. -/
def route1462 : Chain :=
  ⟨⟨29724555112210, 79164837199872⟩, 43, [], 43⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29724555112210 79164837199872 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 3149910 (mod 8388608): B = 29726282116882 (mod 79164837199872), clock 43, endpoint 318155650031 + 847288609443 z. -/
def route1463 : Chain :=
  ⟨⟨29726282116882, 79164837199872⟩, 43, [], 43⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29726282116882 79164837199872 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 3152385 (mod 8388608): B = 29749639147282 (mod 79164837199872), clock 43, endpoint 35378404067 + 94143178827 z. -/
def route1464 : Chain :=
  ⟨⟨29749639147282, 79164837199872⟩, 43, [], 43⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29749639147282 79164837199872 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 3153041 (mod 8388608): B = 29755829939986 (mod 79164837199872), clock 43, endpoint 106157298554 + 282429536481 z. -/
def route1465 : Chain :=
  ⟨⟨29755829939986, 79164837199872⟩, 43, [], 43⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29755829939986 79164837199872 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 3153082 (mod 8388608): B = 29756216864530 (mod 79164837199872), clock 43, endpoint 35386226318 + 94143178827 z. -/
def route1466 : Chain :=
  ⟨⟨29756216864530, 79164837199872⟩, 43, [], 43⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29756216864530 79164837199872 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 3153103 (mod 8388608): B = 29756415045394 (mod 79164837199872), clock 43, endpoint 3931829111 + 10460353203 z. -/
def route1467 : Chain :=
  ⟨⟨29756415045394, 79164837199872⟩, 43, [], 43⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29756415045394 79164837199872 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 3153457 (mod 8388608): B = 29759755808530 (mod 79164837199872), clock 43, endpoint 11796811616 + 31381059609 z. -/
def route1468 : Chain :=
  ⟨⟨29759755808530, 79164837199872⟩, 43, [], 43⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29759755808530 79164837199872 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 3154161 (mod 8388608): B = 29766399586066 (mod 79164837199872), clock 43, endpoint 35398335656 + 94143178827 z. -/
def route1469 : Chain :=
  ⟨⟨29766399586066, 79164837199872⟩, 43, [], 43⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29766399586066 79164837199872 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 3154335 (mod 8388608): B = 29768041656082 (mod 79164837199872), clock 43, endpoint 11800096139 + 31381059609 z. -/
def route1470 : Chain :=
  ⟨⟨29768041656082, 79164837199872⟩, 43, [], 43⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29768041656082 79164837199872 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 3154751 (mod 8388608): B = 29771967524626 (mod 79164837199872), clock 43, endpoint 35404957073 + 94143178827 z. -/
def route1471 : Chain :=
  ⟨⟨29771967524626, 79164837199872⟩, 43, [], 43⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29771967524626 79164837199872 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 3155663 (mod 8388608): B = 29780574236434 (mod 79164837199872), clock 43, endpoint 35415192215 + 94143178827 z. -/
def route1472 : Chain :=
  ⟨⟨29780574236434, 79164837199872⟩, 43, [], 43⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29780574236434 79164837199872 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 3155670 (mod 8388608): B = 29780640296722 (mod 79164837199872), clock 43, endpoint 318737436947 + 847288609443 z. -/
def route1473 : Chain :=
  ⟨⟨29780640296722, 79164837199872⟩, 43, [], 43⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29780640296722 79164837199872 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 3155675 (mod 8388608): B = 29780687482642 (mod 79164837199872), clock 43, endpoint 106245980657 + 282429536481 z. -/
def route1474 : Chain :=
  ⟨⟨29780687482642, 79164837199872⟩, 43, [], 43⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29780687482642 79164837199872 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 3155714 (mod 8388608): B = 29781055532818 (mod 79164837199872), clock 43, endpoint 11805254858 + 31381059609 z. -/
def route1475 : Chain :=
  ⟨⟨29781055532818, 79164837199872⟩, 43, [], 43⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29781055532818 79164837199872 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 3155937 (mod 8388608): B = 29783160024850 (mod 79164837199872), clock 43, endpoint 35418267245 + 94143178827 z. -/
def route1476 : Chain :=
  ⟨⟨29783160024850, 79164837199872⟩, 43, [], 43⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29783160024850 79164837199872 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 3156979 (mod 8388608): B = 29792993570578 (mod 79164837199872), clock 43, endpoint 35429961341 + 94143178827 z. -/
def route1477 : Chain :=
  ⟨⟨29792993570578, 79164837199872⟩, 43, [], 43⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29792993570578 79164837199872 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 3157003 (mod 8388608): B = 29793220062994 (mod 79164837199872), clock 43, endpoint 11810076896 + 31381059609 z. -/
def route1478 : Chain :=
  ⟨⟨29793220062994, 79164837199872⟩, 43, [], 43⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29793220062994 79164837199872 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 3157049 (mod 8388608): B = 29793654173458 (mod 79164837199872), clock 43, endpoint 35430746933 + 94143178827 z. -/
def route1479 : Chain :=
  ⟨⟨29793654173458, 79164837199872⟩, 43, [], 43⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29793654173458 79164837199872 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 3157675 (mod 8388608): B = 29799561850642 (mod 79164837199872), clock 43, endpoint 35437772369 + 94143178827 z. -/
def route1480 : Chain :=
  ⟨⟨29799561850642, 79164837199872⟩, 43, [], 43⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29799561850642 79164837199872 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 3157830 (mod 8388608): B = 29801024614162 (mod 79164837199872), clock 43, endpoint 106318535681 + 282429536481 z. -/
def route1481 : Chain :=
  ⟨⟨29801024614162, 79164837199872⟩, 43, [], 43⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29801024614162 79164837199872 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 3157947 (mod 8388608): B = 29802128764690 (mod 79164837199872), clock 43, endpoint 318967424588 + 847288609443 z. -/
def route1482 : Chain :=
  ⟨⟨29802128764690, 79164837199872⟩, 43, [], 43⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29802128764690 79164837199872 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 3157988 (mod 8388608): B = 29802515689234 (mod 79164837199872), clock 43, endpoint 35441285087 + 94143178827 z. -/
def route1483 : Chain :=
  ⟨⟨29802515689234, 79164837199872⟩, 43, [], 43⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29802515689234 79164837199872 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 3158025 (mod 8388608): B = 29802864865042 (mod 79164837199872), clock 43, endpoint 35441700329 + 94143178827 z. -/
def route1484 : Chain :=
  ⟨⟨29802864865042, 79164837199872⟩, 43, [], 43⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29802864865042 79164837199872 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 3158493 (mod 8388608): B = 29807281467154 (mod 79164837199872), clock 43, endpoint 106340857715 + 282429536481 z. -/
def route1485 : Chain :=
  ⟨⟨29807281467154, 79164837199872⟩, 43, [], 43⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29807281467154 79164837199872 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 3158989 (mod 8388608): B = 29811962310418 (mod 79164837199872), clock 43, endpoint 11817506351 + 31381059609 z. -/
def route1486 : Chain :=
  ⟨⟨29811962310418, 79164837199872⟩, 43, [], 43⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29811962310418 79164837199872 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 3159069 (mod 8388608): B = 29812717285138 (mod 79164837199872), clock 43, endpoint 35453416871 + 94143178827 z. -/
def route1487 : Chain :=
  ⟨⟨29812717285138, 79164837199872⟩, 43, [], 43⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29812717285138 79164837199872 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 3159467 (mod 8388608): B = 29816473284370 (mod 79164837199872), clock 43, endpoint 106373650565 + 282429536481 z. -/
def route1488 : Chain :=
  ⟨⟨29816473284370, 79164837199872⟩, 43, [], 43⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29816473284370 79164837199872 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 3159547 (mod 8388608): B = 29817228259090 (mod 79164837199872), clock 43, endpoint 106376344022 + 282429536481 z. -/
def route1489 : Chain :=
  ⟨⟨29817228259090, 79164837199872⟩, 43, [], 43⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29817228259090 79164837199872 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 3159663 (mod 8388608): B = 29818322972434 (mod 79164837199872), clock 43, endpoint 11820027728 + 31381059609 z. -/
def route1490 : Chain :=
  ⟨⟨29818322972434, 79164837199872⟩, 43, [], 43⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29818322972434 79164837199872 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 3159895 (mod 8388608): B = 29820512399122 (mod 79164837199872), clock 43, endpoint 106388060564 + 282429536481 z. -/
def route1491 : Chain :=
  ⟨⟨29820512399122, 79164837199872⟩, 43, [], 43⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29820512399122 79164837199872 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 3160128 (mod 8388608): B = 29822711262994 (mod 79164837199872), clock 43, endpoint 106395905261 + 282429536481 z. -/
def route1492 : Chain :=
  ⟨⟨29822711262994, 79164837199872⟩, 43, [], 43⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29822711262994 79164837199872 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 3160253 (mod 8388608): B = 29823890910994 (mod 79164837199872), clock 43, endpoint 35466704597 + 94143178827 z. -/
def route1493 : Chain :=
  ⟨⟨29823890910994, 79164837199872⟩, 43, [], 43⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29823890910994 79164837199872 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 3160345 (mod 8388608): B = 29824759131922 (mod 79164837199872), clock 43, endpoint 11822579030 + 31381059609 z. -/
def route1494 : Chain :=
  ⟨⟨29824759131922, 79164837199872⟩, 43, [], 43⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29824759131922 79164837199872 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 3160418 (mod 8388608): B = 29825448046354 (mod 79164837199872), clock 43, endpoint 11822852117 + 31381059609 z. -/
def route1495 : Chain :=
  ⟨⟨29825448046354, 79164837199872⟩, 43, [], 43⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29825448046354 79164837199872 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 3160523 (mod 8388608): B = 29826438950674 (mod 79164837199872), clock 43, endpoint 11823244913 + 31381059609 z. -/
def route1496 : Chain :=
  ⟨⟨29826438950674, 79164837199872⟩, 43, [], 43⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29826438950674 79164837199872 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 3161504 (mod 8388608): B = 29835696828178 (mod 79164837199872), clock 43, endpoint 35480744246 + 94143178827 z. -/
def route1497 : Chain :=
  ⟨⟨29835696828178, 79164837199872⟩, 43, [], 43⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29835696828178 79164837199872 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 3161566 (mod 8388608): B = 29836281933586 (mod 79164837199872), clock 43, endpoint 106444320167 + 282429536481 z. -/
def route1498 : Chain :=
  ⟨⟨29836281933586, 79164837199872⟩, 43, [], 43⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29836281933586 79164837199872 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 3161945 (mod 8388608): B = 29839858626322 (mod 79164837199872), clock 43, endpoint 3942854831 + 10460353203 z. -/
def route1499 : Chain :=
  ⟨⟨29839858626322, 79164837199872⟩, 43, [], 43⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29839858626322 79164837199872 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 3161972 (mod 8388608): B = 29840113430290 (mod 79164837199872), clock 43, endpoint 106457989466 + 282429536481 z. -/
def route1500 : Chain :=
  ⟨⟨29840113430290, 79164837199872⟩, 43, [], 43⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29840113430290 79164837199872 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 3162112 (mod 8388608): B = 29841434636050 (mod 79164837199872), clock 43, endpoint 106462703018 + 282429536481 z. -/
def route1501 : Chain :=
  ⟨⟨29841434636050, 79164837199872⟩, 43, [], 43⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29841434636050 79164837199872 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 3162134 (mod 8388608): B = 29841642254098 (mod 79164837199872), clock 43, endpoint 958170993464 + 2541865828329 z. -/
def route1502 : Chain :=
  ⟨⟨29841642254098, 79164837199872⟩, 43, [], 43⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29841642254098 79164837199872 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 3162367 (mod 8388608): B = 29843841117970 (mod 79164837199872), clock 43, endpoint 106471288415 + 282429536481 z. -/
def route1503 : Chain :=
  ⟨⟨29843841117970, 79164837199872⟩, 43, [], 43⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29843841117970 79164837199872 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 3162448 (mod 8388608): B = 29844605529874 (mod 79164837199872), clock 43, endpoint 106474015541 + 282429536481 z. -/
def route1504 : Chain :=
  ⟨⟨29844605529874, 79164837199872⟩, 43, [], 43⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29844605529874 79164837199872 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 3163455 (mod 8388608): B = 29854108774162 (mod 79164837199872), clock 43, endpoint 35502639815 + 94143178827 z. -/
def route1505 : Chain :=
  ⟨⟨29854108774162, 79164837199872⟩, 43, [], 43⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29854108774162 79164837199872 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 3163826 (mod 8388608): B = 29857609969426 (mod 79164837199872), clock 43, endpoint 3945200384 + 10460353203 z. -/
def route1506 : Chain :=
  ⟨⟨29857609969426, 79164837199872⟩, 43, [], 43⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29857609969426 79164837199872 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 3163924 (mod 8388608): B = 29858534813458 (mod 79164837199872), clock 43, endpoint 319571129519 + 847288609443 z. -/
def route1507 : Chain :=
  ⟨⟨29858534813458, 79164837199872⟩, 43, [], 43⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29858534813458 79164837199872 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 3163970 (mod 8388608): B = 29858968923922 (mod 79164837199872), clock 43, endpoint 11836139843 + 31381059609 z. -/
def route1508 : Chain :=
  ⟨⟨29858968923922, 79164837199872⟩, 43, [], 43⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29858968923922 79164837199872 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 3164082 (mod 8388608): B = 29860025888530 (mod 79164837199872), clock 43, endpoint 35509676474 + 94143178827 z. -/
def route1509 : Chain :=
  ⟨⟨29860025888530, 79164837199872⟩, 43, [], 43⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29860025888530 79164837199872 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 3164569 (mod 8388608): B = 29864621797138 (mod 79164837199872), clock 43, endpoint 35515141949 + 94143178827 z. -/
def route1510 : Chain :=
  ⟨⟨29864621797138, 79164837199872⟩, 43, [], 43⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29864621797138 79164837199872 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 3164695 (mod 8388608): B = 29865810882322 (mod 79164837199872), clock 43, endpoint 3946284002 + 10460353203 z. -/
def route1511 : Chain :=
  ⟨⟨29865810882322, 79164837199872⟩, 43, [], 43⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29865810882322 79164837199872 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 3164779 (mod 8388608): B = 29866603605778 (mod 79164837199872), clock 43, endpoint 35517498725 + 94143178827 z. -/
def route1512 : Chain :=
  ⟨⟨29866603605778, 79164837199872⟩, 43, [], 43⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29866603605778 79164837199872 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 3165111 (mod 8388608): B = 29869736750866 (mod 79164837199872), clock 43, endpoint 319691022068 + 847288609443 z. -/
def route1513 : Chain :=
  ⟨⟨29869736750866, 79164837199872⟩, 43, [], 43⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29869736750866 79164837199872 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 3165438 (mod 8388608): B = 29872822710034 (mod 79164837199872), clock 43, endpoint 35524894511 + 94143178827 z. -/
def route1514 : Chain :=
  ⟨⟨29872822710034, 79164837199872⟩, 43, [], 43⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29872822710034 79164837199872 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 3165775 (mod 8388608): B = 29876003041042 (mod 79164837199872), clock 43, endpoint 11842892192 + 31381059609 z. -/
def route1515 : Chain :=
  ⟨⟨29876003041042, 79164837199872⟩, 43, [], 43⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29876003041042 79164837199872 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 3165858 (mod 8388608): B = 29876786327314 (mod 79164837199872), clock 43, endpoint 35529608063 + 94143178827 z. -/
def route1516 : Chain :=
  ⟨⟨29876786327314, 79164837199872⟩, 43, [], 43⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29876786327314 79164837199872 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 3166463 (mod 8388608): B = 29882495823634 (mod 79164837199872), clock 43, endpoint 959482741160 + 2541865828329 z. -/
def route1517 : Chain :=
  ⟨⟨29882495823634, 79164837199872⟩, 43, [], 43⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29882495823634 79164837199872 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 3166471 (mod 8388608): B = 29882571321106 (mod 79164837199872), clock 43, endpoint 3948498623 + 10460353203 z. -/
def route1518 : Chain :=
  ⟨⟨29882571321106, 79164837199872⟩, 43, [], 43⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29882571321106 79164837199872 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 3166672 (mod 8388608): B = 29884468195090 (mod 79164837199872), clock 43, endpoint 106616230121 + 282429536481 z. -/
def route1519 : Chain :=
  ⟨⟨29884468195090, 79164837199872⟩, 43, [], 43⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29884468195090 79164837199872 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 3166681 (mod 8388608): B = 29884553129746 (mod 79164837199872), clock 43, endpoint 3948760487 + 10460353203 z. -/
def route1520 : Chain :=
  ⟨⟨29884553129746, 79164837199872⟩, 43, [], 43⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29884553129746 79164837199872 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 3166832 (mod 8388608): B = 29885978144530 (mod 79164837199872), clock 43, endpoint 35540539013 + 94143178827 z. -/
def route1521 : Chain :=
  ⟨⟨29885978144530, 79164837199872⟩, 43, [], 43⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29885978144530 79164837199872 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 3167005 (mod 8388608): B = 29887610777362 (mod 79164837199872), clock 43, endpoint 35542480547 + 94143178827 z. -/
def route1522 : Chain :=
  ⟨⟨29887610777362, 79164837199872⟩, 43, [], 43⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29887610777362 79164837199872 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 3167484 (mod 8388608): B = 29892131188498 (mod 79164837199872), clock 43, endpoint 106643568719 + 282429536481 z. -/
def route1523 : Chain :=
  ⟨⟨29892131188498, 79164837199872⟩, 43, [], 43⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29892131188498 79164837199872 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 3167492 (mod 8388608): B = 29892206685970 (mod 79164837199872), clock 43, endpoint 35547946022 + 94143178827 z. -/
def route1524 : Chain :=
  ⟨⟨29892206685970, 79164837199872⟩, 43, [], 43⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29892206685970 79164837199872 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 3167865 (mod 8388608): B = 29895726755602 (mod 79164837199872), clock 43, endpoint 3950236901 + 10460353203 z. -/
def route1525 : Chain :=
  ⟨⟨29895726755602, 79164837199872⟩, 43, [], 43⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29895726755602 79164837199872 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 3168393 (mod 8388608): B = 29900709588754 (mod 79164837199872), clock 43, endpoint 106674173135 + 282429536481 z. -/
def route1526 : Chain :=
  ⟨⟨29900709588754, 79164837199872⟩, 43, [], 43⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29900709588754 79164837199872 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 3168516 (mod 8388608): B = 29901870362386 (mod 79164837199872), clock 43, endpoint 8640943460426 + 22876792454961 z. -/
def route1527 : Chain :=
  ⟨⟨29901870362386, 79164837199872⟩, 43, [], 43⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29901870362386 79164837199872 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 3168598 (mod 8388608): B = 29902644211474 (mod 79164837199872), clock 43, endpoint 106681075121 + 282429536481 z. -/
def route1528 : Chain :=
  ⟨⟨29902644211474, 79164837199872⟩, 43, [], 43⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29902644211474 79164837199872 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 3168899 (mod 8388608): B = 29905484803858 (mod 79164837199872), clock 43, endpoint 960220883306 + 2541865828329 z. -/
def route1529 : Chain :=
  ⟨⟨29905484803858, 79164837199872⟩, 43, [], 43⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29905484803858 79164837199872 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 3169098 (mod 8388608): B = 29907362803474 (mod 79164837199872), clock 43, endpoint 35565969746 + 94143178827 z. -/
def route1530 : Chain :=
  ⟨⟨29907362803474, 79164837199872⟩, 43, [], 43⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29907362803474 79164837199872 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 3169280 (mod 8388608): B = 29909080370962 (mod 79164837199872), clock 43, endpoint 320112110549 + 847288609443 z. -/
def route1531 : Chain :=
  ⟨⟨29909080370962, 79164837199872⟩, 43, [], 43⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29909080370962 79164837199872 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 3169712 (mod 8388608): B = 29913157234450 (mod 79164837199872), clock 43, endpoint 106718581523 + 282429536481 z. -/
def route1532 : Chain :=
  ⟨⟨29913157234450, 79164837199872⟩, 43, [], 43⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29913157234450 79164837199872 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 3169787 (mod 8388608): B = 29913865023250 (mod 79164837199872), clock 43, endpoint 320163319919 + 847288609443 z. -/
def route1533 : Chain :=
  ⟨⟨29913865023250, 79164837199872⟩, 43, [], 43⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29913865023250 79164837199872 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 3170930 (mod 8388608): B = 29924651724562 (mod 79164837199872), clock 43, endpoint 3954058868 + 10460353203 z. -/
def route1534 : Chain :=
  ⟨⟨29924651724562, 79164837199872⟩, 43, [], 43⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29924651724562 79164837199872 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 3171079 (mod 8388608): B = 29926057864978 (mod 79164837199872), clock 43, endpoint 35588201996 + 94143178827 z. -/
def route1535 : Chain :=
  ⟨⟨29926057864978, 79164837199872⟩, 43, [], 43⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29926057864978 79164837199872 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 3171092 (mod 8388608): B = 29926180548370 (mod 79164837199872), clock 43, endpoint 960885393050 + 2541865828329 z. -/
def route1536 : Chain :=
  ⟨⟨29926180548370, 79164837199872⟩, 43, [], 43⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29926180548370 79164837199872 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 3171151 (mod 8388608): B = 29926737342226 (mod 79164837199872), clock 43, endpoint 35589010034 + 94143178827 z. -/
def route1537 : Chain :=
  ⟨⟨29926737342226, 79164837199872⟩, 43, [], 43⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29926737342226 79164837199872 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 3171834 (mod 8388608): B = 29933182938898 (mod 79164837199872), clock 43, endpoint 1318395377 + 3486784401 z. -/
def route1538 : Chain :=
  ⟨⟨29933182938898, 79164837199872⟩, 43, [], 43⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29933182938898 79164837199872 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 3172354 (mod 8388608): B = 29938090274578 (mod 79164837199872), clock 43, endpoint 11867503664 + 31381059609 z. -/
def route1539 : Chain :=
  ⟨⟨29938090274578, 79164837199872⟩, 43, [], 43⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29938090274578 79164837199872 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 3173309 (mod 8388608): B = 29947102785298 (mod 79164837199872), clock 43, endpoint 35613228710 + 94143178827 z. -/
def route1540 : Chain :=
  ⟨⟨29947102785298, 79164837199872⟩, 43, [], 43⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29947102785298 79164837199872 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 3173503 (mod 8388608): B = 29948933598994 (mod 79164837199872), clock 43, endpoint 11871801974 + 31381059609 z. -/
def route1541 : Chain :=
  ⟨⟨29948933598994, 79164837199872⟩, 43, [], 43⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29948933598994 79164837199872 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 3173681 (mod 8388608): B = 29950613417746 (mod 79164837199872), clock 43, endpoint 11872467857 + 31381059609 z. -/
def route1542 : Chain :=
  ⟨⟨29950613417746, 79164837199872⟩, 43, [], 43⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29950613417746 79164837199872 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 3174035 (mod 8388608): B = 29953954180882 (mod 79164837199872), clock 43, endpoint 320592387773 + 847288609443 z. -/
def route1543 : Chain :=
  ⟨⟨29953954180882, 79164837199872⟩, 43, [], 43⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29953954180882 79164837199872 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 3174067 (mod 8388608): B = 29954256170770 (mod 79164837199872), clock 43, endpoint 106865206640 + 282429536481 z. -/
def route1544 : Chain :=
  ⟨⟨29954256170770, 79164837199872⟩, 43, [], 43⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29954256170770 79164837199872 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 3174095 (mod 8388608): B = 29954520411922 (mod 79164837199872), clock 43, endpoint 11874016595 + 31381059609 z. -/
def route1545 : Chain :=
  ⟨⟨29954520411922, 79164837199872⟩, 43, [], 43⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29954520411922 79164837199872 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 3174365 (mod 8388608): B = 29957068451602 (mod 79164837199872), clock 43, endpoint 961877157941 + 2541865828329 z. -/
def route1546 : Chain :=
  ⟨⟨29957068451602, 79164837199872⟩, 43, [], 43⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29957068451602 79164837199872 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 3174378 (mod 8388608): B = 29957191134994 (mod 79164837199872), clock 43, endpoint 11875075274 + 31381059609 z. -/
def route1547 : Chain :=
  ⟨⟨29957191134994, 79164837199872⟩, 43, [], 43⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29957191134994 79164837199872 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 3174452 (mod 8388608): B = 29957889486610 (mod 79164837199872), clock 43, endpoint 320634506720 + 847288609443 z. -/
def route1548 : Chain :=
  ⟨⟨29957889486610, 79164837199872⟩, 43, [], 43⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29957889486610 79164837199872 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 3174493 (mod 8388608): B = 29958276411154 (mod 79164837199872), clock 43, endpoint 35626516436 + 94143178827 z. -/
def route1549 : Chain :=
  ⟨⟨29958276411154, 79164837199872⟩, 43, [], 43⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29958276411154 79164837199872 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 3174494 (mod 8388608): B = 29958285848338 (mod 79164837199872), clock 43, endpoint 320638748915 + 847288609443 z. -/
def route1550 : Chain :=
  ⟨⟨29958285848338, 79164837199872⟩, 43, [], 43⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29958285848338 79164837199872 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 3174525 (mod 8388608): B = 29958578401042 (mod 79164837199872), clock 43, endpoint 35626875563 + 94143178827 z. -/
def route1551 : Chain :=
  ⟨⟨29958578401042, 79164837199872⟩, 43, [], 43⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29958578401042 79164837199872 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 3175073 (mod 8388608): B = 29963749977874 (mod 79164837199872), clock 43, endpoint 106899076874 + 282429536481 z. -/
def route1552 : Chain :=
  ⟨⟨29963749977874, 79164837199872⟩, 43, [], 43⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29963749977874 79164837199872 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 3175224 (mod 8388608): B = 29965174992658 (mod 79164837199872), clock 43, endpoint 106904160776 + 282429536481 z. -/
def route1553 : Chain :=
  ⟨⟨29965174992658, 79164837199872⟩, 43, [], 43⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29965174992658 79164837199872 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 3175561 (mod 8388608): B = 29968355323666 (mod 79164837199872), clock 43, endpoint 106915506968 + 282429536481 z. -/
def route1554 : Chain :=
  ⟨⟨29968355323666, 79164837199872⟩, 43, [], 43⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29968355323666 79164837199872 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 3175847 (mod 8388608): B = 29971054358290 (mod 79164837199872), clock 43, endpoint 35641712027 + 94143178827 z. -/
def route1555 : Chain :=
  ⟨⟨29971054358290, 79164837199872⟩, 43, [], 43⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29971054358290 79164837199872 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 3175902 (mod 8388608): B = 29971573403410 (mod 79164837199872), clock 43, endpoint 320780963495 + 847288609443 z. -/
def route1556 : Chain :=
  ⟨⟨29971573403410, 79164837199872⟩, 43, [], 43⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29971573403410 79164837199872 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 3176500 (mod 8388608): B = 29977216839442 (mod 79164837199872), clock 43, endpoint 106947121430 + 282429536481 z. -/
def route1557 : Chain :=
  ⟨⟨29977216839442, 79164837199872⟩, 43, [], 43⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29977216839442 79164837199872 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 3176664 (mod 8388608): B = 29978764537618 (mod 79164837199872), clock 43, endpoint 106952643020 + 282429536481 z. -/
def route1558 : Chain :=
  ⟨⟨29978764537618, 79164837199872⟩, 43, [], 43⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29978764537618 79164837199872 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 3176823 (mod 8388608): B = 29980265049874 (mod 79164837199872), clock 43, endpoint 35652665423 + 94143178827 z. -/
def route1559 : Chain :=
  ⟨⟨29980265049874, 79164837199872⟩, 43, [], 43⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29980265049874 79164837199872 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 3177483 (mod 8388608): B = 29986493591314 (mod 79164837199872), clock 43, endpoint 35660072432 + 94143178827 z. -/
def route1560 : Chain :=
  ⟨⟨29986493591314, 79164837199872⟩, 43, [], 43⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29986493591314 79164837199872 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 3177709 (mod 8388608): B = 29988626394898 (mod 79164837199872), clock 43, endpoint 106987826315 + 282429536481 z. -/
def route1561 : Chain :=
  ⟨⟨29988626394898, 79164837199872⟩, 43, [], 43⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29988626394898 79164837199872 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 3177833 (mod 8388608): B = 29989796605714 (mod 79164837199872), clock 43, endpoint 3962666711 + 10460353203 z. -/
def route1562 : Chain :=
  ⟨⟨29989796605714, 79164837199872⟩, 43, [], 43⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29989796605714 79164837199872 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 3178207 (mod 8388608): B = 29993326112530 (mod 79164837199872), clock 43, endpoint 11889399233 + 31381059609 z. -/
def route1563 : Chain :=
  ⟨⟨29993326112530, 79164837199872⟩, 43, [], 43⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29993326112530 79164837199872 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 3178335 (mod 8388608): B = 29994534072082 (mod 79164837199872), clock 43, endpoint 107008902623 + 282429536481 z. -/
def route1564 : Chain :=
  ⟨⟨29994534072082, 79164837199872⟩, 43, [], 43⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29994534072082 79164837199872 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 3178456 (mod 8388608): B = 29995675971346 (mod 79164837199872), clock 43, endpoint 321038929433 + 847288609443 z. -/
def route1565 : Chain :=
  ⟨⟨29995675971346, 79164837199872⟩, 43, [], 43⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29995675971346 79164837199872 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 3178492 (mod 8388608): B = 29996015709970 (mod 79164837199872), clock 43, endpoint 35671396178 + 94143178827 z. -/
def route1566 : Chain :=
  ⟨⟨29996015709970, 79164837199872⟩, 43, [], 43⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29996015709970 79164837199872 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 3178762 (mod 8388608): B = 29998563749650 (mod 79164837199872), clock 43, endpoint 11891475440 + 31381059609 z. -/
def route1567 : Chain :=
  ⟨⟨29998563749650, 79164837199872⟩, 43, [], 43⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29998563749650 79164837199872 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 3178895 (mod 8388608): B = 29999818895122 (mod 79164837199872), clock 43, endpoint 107027756831 + 282429536481 z. -/
def route1568 : Chain :=
  ⟨⟨29999818895122, 79164837199872⟩, 43, [], 43⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29999818895122 79164837199872 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 3179210 (mod 8388608): B = 30002791608082 (mod 79164837199872), clock 43, endpoint 107038362323 + 282429536481 z. -/
def route1569 : Chain :=
  ⟨⟨30002791608082, 79164837199872⟩, 43, [], 43⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30002791608082 79164837199872 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 3179506 (mod 8388608): B = 30005585014546 (mod 79164837199872), clock 43, endpoint 35682776039 + 94143178827 z. -/
def route1570 : Chain :=
  ⟨⟨30005585014546, 79164837199872⟩, 43, [], 43⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30005585014546 79164837199872 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 3180222 (mod 8388608): B = 30012342038290 (mod 79164837199872), clock 43, endpoint 11896937174 + 31381059609 z. -/
def route1571 : Chain :=
  ⟨⟨30012342038290, 79164837199872⟩, 43, [], 43⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30012342038290 79164837199872 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 3180233 (mod 8388608): B = 30012445847314 (mod 79164837199872), clock 43, endpoint 35690934971 + 94143178827 z. -/
def route1572 : Chain :=
  ⟨⟨30012445847314, 79164837199872⟩, 43, [], 43⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30012445847314 79164837199872 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 3180562 (mod 8388608): B = 30015550680850 (mod 79164837199872), clock 43, endpoint 107083881758 + 282429536481 z. -/
def route1573 : Chain :=
  ⟨⟨30015550680850, 79164837199872⟩, 43, [], 43⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30015550680850 79164837199872 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 3181330 (mod 8388608): B = 30022798438162 (mod 79164837199872), clock 43, endpoint 107109738956 + 282429536481 z. -/
def route1574 : Chain :=
  ⟨⟨30022798438162, 79164837199872⟩, 43, [], 43⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30022798438162 79164837199872 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 3181500 (mod 8388608): B = 30024402759442 (mod 79164837199872), clock 43, endpoint 321346387655 + 847288609443 z. -/
def route1575 : Chain :=
  ⟨⟨30024402759442, 79164837199872⟩, 43, [], 43⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30024402759442 79164837199872 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 3181581 (mod 8388608): B = 30025167171346 (mod 79164837199872), clock 43, endpoint 11902021076 + 31381059609 z. -/
def route1576 : Chain :=
  ⟨⟨30025167171346, 79164837199872⟩, 43, [], 43⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30025167171346 79164837199872 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 3182345 (mod 8388608): B = 30032377179922 (mod 79164837199872), clock 43, endpoint 11904879134 + 31381059609 z. -/
def route1577 : Chain :=
  ⟨⟨30032377179922, 79164837199872⟩, 43, [], 43⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30032377179922 79164837199872 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 3182358 (mod 8388608): B = 30032499863314 (mod 79164837199872), clock 43, endpoint 35714783297 + 94143178827 z. -/
def route1578 : Chain :=
  ⟨⟨30032499863314, 79164837199872⟩, 43, [], 43⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30032499863314 79164837199872 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 3182599 (mod 8388608): B = 30034774224658 (mod 79164837199872), clock 43, endpoint 11905829327 + 31381059609 z. -/
def route1579 : Chain :=
  ⟨⟨30034774224658, 79164837199872⟩, 43, [], 43⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30034774224658 79164837199872 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 3182788 (mod 8388608): B = 30036557852434 (mod 79164837199872), clock 43, endpoint 321476481674 + 847288609443 z. -/
def route1580 : Chain :=
  ⟨⟨30036557852434, 79164837199872⟩, 43, [], 43⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30036557852434 79164837199872 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 3182790 (mod 8388608): B = 30036576726802 (mod 79164837199872), clock 43, endpoint 107158894562 + 282429536481 z. -/
def route1581 : Chain :=
  ⟨⟨30036576726802, 79164837199872⟩, 43, [], 43⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30036576726802 79164837199872 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 3182943 (mod 8388608): B = 30038020615954 (mod 79164837199872), clock 43, endpoint 11907116201 + 31381059609 z. -/
def route1582 : Chain :=
  ⟨⟨30038020615954, 79164837199872⟩, 43, [], 43⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30038020615954 79164837199872 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 3183147 (mod 8388608): B = 30039945801490 (mod 79164837199872), clock 43, endpoint 11907879347 + 31381059609 z. -/
def route1583 : Chain :=
  ⟨⟨30039945801490, 79164837199872⟩, 43, [], 43⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30039945801490 79164837199872 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 3183897 (mod 8388608): B = 30047023689490 (mod 79164837199872), clock 43, endpoint 11910685034 + 31381059609 z. -/
def route1584 : Chain :=
  ⟨⟨30047023689490, 79164837199872⟩, 43, [], 43⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30047023689490 79164837199872 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 3184048 (mod 8388608): B = 30048448704274 (mod 79164837199872), clock 43, endpoint 321603747563 + 847288609443 z. -/
def route1585 : Chain :=
  ⟨⟨30048448704274, 79164837199872⟩, 43, [], 43⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30048448704274 79164837199872 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 3184061 (mod 8388608): B = 30048571387666 (mod 79164837199872), clock 43, endpoint 321605060627 + 847288609443 z. -/
def route1586 : Chain :=
  ⟨⟨30048571387666, 79164837199872⟩, 43, [], 43⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30048571387666 79164837199872 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 3184147 (mod 8388608): B = 30049382985490 (mod 79164837199872), clock 43, endpoint 964841241080 + 2541865828329 z. -/
def route1587 : Chain :=
  ⟨⟨30049382985490, 79164837199872⟩, 43, [], 43⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30049382985490 79164837199872 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 3184472 (mod 8388608): B = 30052450070290 (mod 79164837199872), clock 43, endpoint 107215524515 + 282429536481 z. -/
def route1588 : Chain :=
  ⟨⟨30052450070290, 79164837199872⟩, 43, [], 43⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30052450070290 79164837199872 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 3185025 (mod 8388608): B = 30057668833042 (mod 79164837199872), clock 43, endpoint 11914904783 + 31381059609 z. -/
def route1589 : Chain :=
  ⟨⟨30057668833042, 79164837199872⟩, 43, [], 43⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30057668833042 79164837199872 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 3185238 (mod 8388608): B = 30059678953234 (mod 79164837199872), clock 43, endpoint 107241314375 + 282429536481 z. -/
def route1590 : Chain :=
  ⟨⟨30059678953234, 79164837199872⟩, 43, [], 43⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30059678953234 79164837199872 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 3185916 (mod 8388608): B = 30066077363986 (mod 79164837199872), clock 43, endpoint 321792424292 + 847288609443 z. -/
def route1591 : Chain :=
  ⟨⟨30066077363986, 79164837199872⟩, 43, [], 43⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30066077363986 79164837199872 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 3186062 (mod 8388608): B = 30067455192850 (mod 79164837199872), clock 43, endpoint 107269056992 + 282429536481 z. -/
def route1592 : Chain :=
  ⟨⟨30067455192850, 79164837199872⟩, 43, [], 43⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30067455192850 79164837199872 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 3186419 (mod 8388608): B = 30070824267538 (mod 79164837199872), clock 43, endpoint 11920119617 + 31381059609 z. -/
def route1593 : Chain :=
  ⟨⟨30070824267538, 79164837199872⟩, 43, [], 43⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30070824267538 79164837199872 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 3186480 (mod 8388608): B = 30071399935762 (mod 79164837199872), clock 43, endpoint 107283130310 + 282429536481 z. -/
def route1594 : Chain :=
  ⟨⟨30071399935762, 79164837199872⟩, 43, [], 43⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30071399935762 79164837199872 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 3186491 (mod 8388608): B = 30071503744786 (mod 79164837199872), clock 43, endpoint 107283500660 + 282429536481 z. -/
def route1595 : Chain :=
  ⟨⟨30071503744786, 79164837199872⟩, 43, [], 43⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30071503744786 79164837199872 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 3186766 (mod 8388608): B = 30074098970386 (mod 79164837199872), clock 43, endpoint 11921417714 + 31381059609 z. -/
def route1596 : Chain :=
  ⟨⟨30074098970386, 79164837199872⟩, 43, [], 43⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30074098970386 79164837199872 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 3186798 (mod 8388608): B = 30074400960274 (mod 79164837199872), clock 43, endpoint 321881510414 + 847288609443 z. -/
def route1597 : Chain :=
  ⟨⟨30074400960274, 79164837199872⟩, 43, [], 43⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30074400960274 79164837199872 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 3187145 (mod 8388608): B = 30077675663122 (mod 79164837199872), clock 43, endpoint 107305519682 + 282429536481 z. -/
def route1598 : Chain :=
  ⟨⟨30077675663122, 79164837199872⟩, 43, [], 43⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30077675663122 79164837199872 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 3187183 (mod 8388608): B = 30078034276114 (mod 79164837199872), clock 43, endpoint 107306799077 + 282429536481 z. -/
def route1599 : Chain :=
  ⟨⟨30078034276114, 79164837199872⟩, 43, [], 43⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30078034276114 79164837199872 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 3187950 (mod 8388608): B = 30085272596242 (mod 79164837199872), clock 43, endpoint 11925846956 + 31381059609 z. -/
def route1600 : Chain :=
  ⟨⟨30085272596242, 79164837199872⟩, 43, [], 43⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30085272596242 79164837199872 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 3188036 (mod 8388608): B = 30086084194066 (mod 79164837199872), clock 43, endpoint 966019662596 + 2541865828329 z. -/
def route1601 : Chain :=
  ⟨⟨30086084194066, 79164837199872⟩, 43, [], 43⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30086084194066 79164837199872 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 3188292 (mod 8388608): B = 30088500113170 (mod 79164837199872), clock 43, endpoint 322032411395 + 847288609443 z. -/
def route1602 : Chain :=
  ⟨⟨30088500113170, 79164837199872⟩, 43, [], 43⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30088500113170 79164837199872 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 3188386 (mod 8388608): B = 30089387208466 (mod 79164837199872), clock 43, endpoint 35782433984 + 94143178827 z. -/
def route1603 : Chain :=
  ⟨⟨30089387208466, 79164837199872⟩, 43, [], 43⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30089387208466 79164837199872 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 3188620 (mod 8388608): B = 30091595509522 (mod 79164837199872), clock 43, endpoint 322065540929 + 847288609443 z. -/
def route1604 : Chain :=
  ⟨⟨30091595509522, 79164837199872⟩, 43, [], 43⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30091595509522 79164837199872 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 3188732 (mod 8388608): B = 30092652474130 (mod 79164837199872), clock 43, endpoint 322076853452 + 847288609443 z. -/
def route1605 : Chain :=
  ⟨⟨30092652474130, 79164837199872⟩, 43, [], 43⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30092652474130 79164837199872 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 3189374 (mod 8388608): B = 30098711146258 (mod 79164837199872), clock 43, endpoint 322141698452 + 847288609443 z. -/
def route1606 : Chain :=
  ⟨⟨30098711146258, 79164837199872⟩, 43, [], 43⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30098711146258 79164837199872 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 3189446 (mod 8388608): B = 30099390623506 (mod 79164837199872), clock 43, endpoint 11931443363 + 31381059609 z. -/
def route1607 : Chain :=
  ⟨⟨30099390623506, 79164837199872⟩, 43, [], 43⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30099390623506 79164837199872 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 3189656 (mod 8388608): B = 30101372432146 (mod 79164837199872), clock 43, endpoint 11932228955 + 31381059609 z. -/
def route1608 : Chain :=
  ⟨⟨30101372432146, 79164837199872⟩, 43, [], 43⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30101372432146 79164837199872 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 3189726 (mod 8388608): B = 30102033035026 (mod 79164837199872), clock 43, endpoint 322177252097 + 847288609443 z. -/
def route1609 : Chain :=
  ⟨⟨30102033035026, 79164837199872⟩, 43, [], 43⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30102033035026 79164837199872 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 3190068 (mod 8388608): B = 30105260551954 (mod 79164837199872), clock 43, endpoint 966635387084 + 2541865828329 z. -/
def route1610 : Chain :=
  ⟨⟨30105260551954, 79164837199872⟩, 43, [], 43⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30105260551954 79164837199872 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 3190162 (mod 8388608): B = 30106147647250 (mod 79164837199872), clock 43, endpoint 35802365573 + 94143178827 z. -/
def route1611 : Chain :=
  ⟨⟨30106147647250, 79164837199872⟩, 43, [], 43⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30106147647250 79164837199872 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 3190448 (mod 8388608): B = 30108846681874 (mod 79164837199872), clock 43, endpoint 107416725824 + 282429536481 z. -/
def route1612 : Chain :=
  ⟨⟨30108846681874, 79164837199872⟩, 43, [], 43⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30108846681874 79164837199872 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 3190793 (mod 8388608): B = 30112102510354 (mod 79164837199872), clock 43, endpoint 35809447121 + 94143178827 z. -/
def route1613 : Chain :=
  ⟨⟨30112102510354, 79164837199872⟩, 43, [], 43⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30112102510354 79164837199872 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 3191318 (mod 8388608): B = 30117057031954 (mod 79164837199872), clock 43, endpoint 967014154613 + 2541865828329 z. -/
def route1614 : Chain :=
  ⟨⟨30117057031954, 79164837199872⟩, 43, [], 43⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30117057031954 79164837199872 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 3191431 (mod 8388608): B = 30118123433746 (mod 79164837199872), clock 43, endpoint 3979623026 + 10460353203 z. -/
def route1615 : Chain :=
  ⟨⟨30118123433746, 79164837199872⟩, 43, [], 43⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30118123433746 79164837199872 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 3191470 (mod 8388608): B = 30118491483922 (mod 79164837199872), clock 43, endpoint 11939014973 + 31381059609 z. -/
def route1616 : Chain :=
  ⟨⟨30118491483922, 79164837199872⟩, 43, [], 43⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30118491483922 79164837199872 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 3191649 (mod 8388608): B = 30120180739858 (mod 79164837199872), clock 43, endpoint 322371484085 + 847288609443 z. -/
def route1617 : Chain :=
  ⟨⟨30120180739858, 79164837199872⟩, 43, [], 43⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30120180739858 79164837199872 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 3191808 (mod 8388608): B = 30121681252114 (mod 79164837199872), clock 43, endpoint 322387543826 + 847288609443 z. -/
def route1618 : Chain :=
  ⟨⟨30121681252114, 79164837199872⟩, 43, [], 43⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30121681252114 79164837199872 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 3192347 (mod 8388608): B = 30126767894290 (mod 79164837199872), clock 43, endpoint 35826887261 + 94143178827 z. -/
def route1619 : Chain :=
  ⟨⟨30126767894290, 79164837199872⟩, 43, [], 43⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30126767894290 79164837199872 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 3192489 (mod 8388608): B = 30128107974418 (mod 79164837199872), clock 43, endpoint 35828480891 + 94143178827 z. -/
def route1620 : Chain :=
  ⟨⟨30128107974418, 79164837199872⟩, 43, [], 43⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30128107974418 79164837199872 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 3192711 (mod 8388608): B = 30130203029266 (mod 79164837199872), clock 43, endpoint 107492917016 + 282429536481 z. -/
def route1621 : Chain :=
  ⟨⟨30130203029266, 79164837199872⟩, 43, [], 43⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30130203029266 79164837199872 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 3193496 (mod 8388608): B = 30137611218706 (mod 79164837199872), clock 43, endpoint 35839782191 + 94143178827 z. -/
def route1622 : Chain :=
  ⟨⟨30137611218706, 79164837199872⟩, 43, [], 43⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30137611218706 79164837199872 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 3193533 (mod 8388608): B = 30137960394514 (mod 79164837199872), clock 43, endpoint 35840197433 + 94143178827 z. -/
def route1623 : Chain :=
  ⟨⟨30137960394514, 79164837199872⟩, 43, [], 43⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30137960394514 79164837199872 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 3193561 (mod 8388608): B = 30138224635666 (mod 79164837199872), clock 43, endpoint 11946837224 + 31381059609 z. -/
def route1624 : Chain :=
  ⟨⟨30138224635666, 79164837199872⟩, 43, [], 43⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30138224635666 79164837199872 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 3194190 (mod 8388608): B = 30144160624402 (mod 79164837199872), clock 43, endpoint 322628136959 + 847288609443 z. -/
def route1625 : Chain :=
  ⟨⟨30144160624402, 79164837199872⟩, 43, [], 43⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30144160624402 79164837199872 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 3194557 (mod 8388608): B = 30147624070930 (mod 79164837199872), clock 43, endpoint 107555068559 + 282429536481 z. -/
def route1626 : Chain :=
  ⟨⟨30147624070930, 79164837199872⟩, 43, [], 43⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30147624070930 79164837199872 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 3194593 (mod 8388608): B = 30147963809554 (mod 79164837199872), clock 43, endpoint 107556280616 + 282429536481 z. -/
def route1627 : Chain :=
  ⟨⟨30147963809554, 79164837199872⟩, 43, [], 43⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30147963809554 79164837199872 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 3194672 (mod 8388608): B = 30148709347090 (mod 79164837199872), clock 43, endpoint 107558940404 + 282429536481 z. -/
def route1628 : Chain :=
  ⟨⟨30148709347090, 79164837199872⟩, 43, [], 43⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30148709347090 79164837199872 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 3195518 (mod 8388608): B = 30156693204754 (mod 79164837199872), clock 43, endpoint 968286813491 + 2541865828329 z. -/
def route1629 : Chain :=
  ⟨⟨30156693204754, 79164837199872⟩, 43, [], 43⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30156693204754 79164837199872 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 3195613 (mod 8388608): B = 30157589737234 (mod 79164837199872), clock 43, endpoint 3984837860 + 10460353203 z. -/
def route1630 : Chain :=
  ⟨⟨30157589737234, 79164837199872⟩, 43, [], 43⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30157589737234 79164837199872 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 3195726 (mod 8388608): B = 30158656139026 (mod 79164837199872), clock 43, endpoint 35864808905 + 94143178827 z. -/
def route1631 : Chain :=
  ⟨⟨30158656139026, 79164837199872⟩, 43, [], 43⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30158656139026 79164837199872 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 3195753 (mod 8388608): B = 30158910942994 (mod 79164837199872), clock 43, endpoint 1328337479 + 3486784401 z. -/
def route1632 : Chain :=
  ⟨⟨30158910942994, 79164837199872⟩, 43, [], 43⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30158910942994 79164837199872 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 3195968 (mod 8388608): B = 30160939937554 (mod 79164837199872), clock 43, endpoint 322807723274 + 847288609443 z. -/
def route1633 : Chain :=
  ⟨⟨30160939937554, 79164837199872⟩, 43, [], 43⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30160939937554 79164837199872 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 3196420 (mod 8388608): B = 30165205544722 (mod 79164837199872), clock 43, endpoint 35872597487 + 94143178827 z. -/
def route1634 : Chain :=
  ⟨⟨30165205544722, 79164837199872⟩, 43, [], 43⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30165205544722 79164837199872 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 3196722 (mod 8388608): B = 30168055574290 (mod 79164837199872), clock 43, endpoint 11958662252 + 31381059609 z. -/
def route1635 : Chain :=
  ⟨⟨30168055574290, 79164837199872⟩, 43, [], 43⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30168055574290 79164837199872 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 3197236 (mod 8388608): B = 30172906286866 (mod 79164837199872), clock 43, endpoint 107645265731 + 282429536481 z. -/
def route1636 : Chain :=
  ⟨⟨30172906286866, 79164837199872⟩, 43, [], 43⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30172906286866 79164837199872 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 3197801 (mod 8388608): B = 30178238295826 (mod 79164837199872), clock 43, endpoint 107664288284 + 282429536481 z. -/
def route1637 : Chain :=
  ⟨⟨30178238295826, 79164837199872⟩, 43, [], 43⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30178238295826 79164837199872 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 3197830 (mod 8388608): B = 30178511974162 (mod 79164837199872), clock 43, endpoint 107665264658 + 282429536481 z. -/
def route1638 : Chain :=
  ⟨⟨30178511974162, 79164837199872⟩, 43, [], 43⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30178511974162 79164837199872 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 3198268 (mod 8388608): B = 30182645460754 (mod 79164837199872), clock 43, endpoint 969120102044 + 2541865828329 z. -/
def route1639 : Chain :=
  ⟨⟨30182645460754, 79164837199872⟩, 43, [], 43⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30182645460754 79164837199872 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 3198281 (mod 8388608): B = 30182768144146 (mod 79164837199872), clock 43, endpoint 107680449026 + 282429536481 z. -/
def route1640 : Chain :=
  ⟨⟨30182768144146, 79164837199872⟩, 43, [], 43⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30182768144146 79164837199872 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 3198327 (mod 8388608): B = 30183202254610 (mod 79164837199872), clock 43, endpoint 107681997764 + 282429536481 z. -/
def route1641 : Chain :=
  ⟨⟨30183202254610, 79164837199872⟩, 43, [], 43⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30183202254610 79164837199872 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 3199453 (mod 8388608): B = 30193828523794 (mod 79164837199872), clock 43, endpoint 35906636063 + 94143178827 z. -/
def route1642 : Chain :=
  ⟨⟨30193828523794, 79164837199872⟩, 43, [], 43⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30193828523794 79164837199872 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 3199540 (mod 8388608): B = 30194649558802 (mod 79164837199872), clock 43, endpoint 323168511959 + 847288609443 z. -/
def route1643 : Chain :=
  ⟨⟨30194649558802, 79164837199872⟩, 43, [], 43⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30194649558802 79164837199872 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 3199647 (mod 8388608): B = 30195659337490 (mod 79164837199872), clock 43, endpoint 11969604425 + 31381059609 z. -/
def route1644 : Chain :=
  ⟨⟨30195659337490, 79164837199872⟩, 43, [], 43⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30195659337490 79164837199872 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 3200064 (mod 8388608): B = 30199594643218 (mod 79164837199872), clock 43, endpoint 11971164386 + 31381059609 z. -/
def route1645 : Chain :=
  ⟨⟨30199594643218, 79164837199872⟩, 43, [], 43⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30199594643218 79164837199872 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 3200110 (mod 8388608): B = 30200028753682 (mod 79164837199872), clock 43, endpoint 35914009403 + 94143178827 z. -/
def route1646 : Chain :=
  ⟨⟨30200028753682, 79164837199872⟩, 43, [], 43⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30200028753682 79164837199872 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 3200274 (mod 8388608): B = 30201576451858 (mod 79164837199872), clock 43, endpoint 11971949978 + 31381059609 z. -/
def route1647 : Chain :=
  ⟨⟨30201576451858, 79164837199872⟩, 43, [], 43⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30201576451858 79164837199872 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 3200370 (mod 8388608): B = 30202482421522 (mod 79164837199872), clock 43, endpoint 969757037525 + 2541865828329 z. -/
def route1648 : Chain :=
  ⟨⟨30202482421522, 79164837199872⟩, 43, [], 43⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30202482421522 79164837199872 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 3200737 (mod 8388608): B = 30205945868050 (mod 79164837199872), clock 43, endpoint 35921046062 + 94143178827 z. -/
def route1649 : Chain :=
  ⟨⟨30205945868050, 79164837199872⟩, 43, [], 43⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30205945868050 79164837199872 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 3201808 (mod 8388608): B = 30216053092114 (mod 79164837199872), clock 43, endpoint 107799196853 + 282429536481 z. -/
def route1650 : Chain :=
  ⟨⟨30216053092114, 79164837199872⟩, 43, [], 43⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30216053092114 79164837199872 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 3202006 (mod 8388608): B = 30217921654546 (mod 79164837199872), clock 43, endpoint 107805863162 + 282429536481 z. -/
def route1651 : Chain :=
  ⟨⟨30217921654546, 79164837199872⟩, 43, [], 43⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30217921654546 79164837199872 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 3202369 (mod 8388608): B = 30221347352338 (mod 79164837199872), clock 43, endpoint 107818084727 + 282429536481 z. -/
def route1652 : Chain :=
  ⟨⟨30221347352338, 79164837199872⟩, 43, [], 43⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30221347352338 79164837199872 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 3202397 (mod 8388608): B = 30221611593490 (mod 79164837199872), clock 43, endpoint 11979891938 + 31381059609 z. -/
def route1653 : Chain :=
  ⟨⟨30221611593490, 79164837199872⟩, 43, [], 43⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30221611593490 79164837199872 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 3203024 (mod 8388608): B = 30227528707858 (mod 79164837199872), clock 43, endpoint 323520412241 + 847288609443 z. -/
def route1654 : Chain :=
  ⟨⟨30227528707858, 79164837199872⟩, 43, [], 43⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30227528707858 79164837199872 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 3203259 (mod 8388608): B = 30229746446098 (mod 79164837199872), clock 43, endpoint 107848049447 + 282429536481 z. -/
def route1655 : Chain :=
  ⟨⟨30229746446098, 79164837199872⟩, 43, [], 43⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30229746446098 79164837199872 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 3203782 (mod 8388608): B = 30234682093330 (mod 79164837199872), clock 43, endpoint 107865657929 + 282429536481 z. -/
def route1656 : Chain :=
  ⟨⟨30234682093330, 79164837199872⟩, 43, [], 43⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30234682093330 79164837199872 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 3204359 (mod 8388608): B = 30240127348498 (mod 79164837199872), clock 43, endpoint 3995743871 + 10460353203 z. -/
def route1657 : Chain :=
  ⟨⟨30240127348498, 79164837199872⟩, 43, [], 43⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30240127348498 79164837199872 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 3204425 (mod 8388608): B = 30240750202642 (mod 79164837199872), clock 43, endpoint 323661919790 + 847288609443 z. -/
def route1658 : Chain :=
  ⟨⟨30240750202642, 79164837199872⟩, 43, [], 43⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30240750202642 79164837199872 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 3204466 (mod 8388608): B = 30241137127186 (mod 79164837199872), clock 43, endpoint 35962895666 + 94143178827 z. -/
def route1659 : Chain :=
  ⟨⟨30241137127186, 79164837199872⟩, 43, [], 43⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30241137127186 79164837199872 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 3204512 (mod 8388608): B = 30241571237650 (mod 79164837199872), clock 43, endpoint 107890235732 + 282429536481 z. -/
def route1660 : Chain :=
  ⟨⟨30241571237650, 79164837199872⟩, 43, [], 43⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30241571237650 79164837199872 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 3204566 (mod 8388608): B = 30242080845586 (mod 79164837199872), clock 43, endpoint 35964017939 + 94143178827 z. -/
def route1661 : Chain :=
  ⟨⟨30242080845586, 79164837199872⟩, 43, [], 43⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30242080845586 79164837199872 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 3204568 (mod 8388608): B = 30242099719954 (mod 79164837199872), clock 43, endpoint 35964040385 + 94143178827 z. -/
def route1662 : Chain :=
  ⟨⟨30242099719954, 79164837199872⟩, 43, [], 43⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30242099719954 79164837199872 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 3204619 (mod 8388608): B = 30242581016338 (mod 79164837199872), clock 43, endpoint 107893838234 + 282429536481 z. -/
def route1663 : Chain :=
  ⟨⟨30242581016338, 79164837199872⟩, 43, [], 43⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30242581016338 79164837199872 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 3204860 (mod 8388608): B = 30244855377682 (mod 79164837199872), clock 43, endpoint 107901952274 + 282429536481 z. -/
def route1664 : Chain :=
  ⟨⟨30244855377682, 79164837199872⟩, 43, [], 43⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30244855377682 79164837199872 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 3205123 (mod 8388608): B = 30247337357074 (mod 79164837199872), clock 43, endpoint 35970269006 + 94143178827 z. -/
def route1665 : Chain :=
  ⟨⟨30247337357074, 79164837199872⟩, 43, [], 43⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30247337357074 79164837199872 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 3205426 (mod 8388608): B = 30250196823826 (mod 79164837199872), clock 43, endpoint 323763025466 + 847288609443 z. -/
def route1666 : Chain :=
  ⟨⟨30250196823826, 79164837199872⟩, 43, [], 43⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30250196823826 79164837199872 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 3205846 (mod 8388608): B = 30254160441106 (mod 79164837199872), clock 43, endpoint 107935149143 + 282429536481 z. -/
def route1667 : Chain :=
  ⟨⟨30254160441106, 79164837199872⟩, 43, [], 43⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30254160441106 79164837199872 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 3206096 (mod 8388608): B = 30256519737106 (mod 79164837199872), clock 43, endpoint 323830698599 + 847288609443 z. -/
def route1668 : Chain :=
  ⟨⟨30256519737106, 79164837199872⟩, 43, [], 43⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30256519737106 79164837199872 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 3206509 (mod 8388608): B = 30260417294098 (mod 79164837199872), clock 43, endpoint 11995274576 + 31381059609 z. -/
def route1669 : Chain :=
  ⟨⟨30260417294098, 79164837199872⟩, 43, [], 43⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30260417294098 79164837199872 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 3206818 (mod 8388608): B = 30263333383954 (mod 79164837199872), clock 43, endpoint 11996430518 + 31381059609 z. -/
def route1670 : Chain :=
  ⟨⟨30263333383954, 79164837199872⟩, 43, [], 43⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30263333383954 79164837199872 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 3206863 (mod 8388608): B = 30263758057234 (mod 79164837199872), clock 43, endpoint 323908169186 + 847288609443 z. -/
def route1671 : Chain :=
  ⟨⟨30263758057234, 79164837199872⟩, 43, [], 43⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30263758057234 79164837199872 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 3207876 (mod 8388608): B = 30273317924626 (mod 79164837199872), clock 43, endpoint 972031460744 + 2541865828329 z. -/
def route1672 : Chain :=
  ⟨⟨30273317924626, 79164837199872⟩, 43, [], 43⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30273317924626 79164837199872 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 3208295 (mod 8388608): B = 30277272104722 (mod 79164837199872), clock 43, endpoint 36005867543 + 94143178827 z. -/
def route1673 : Chain :=
  ⟨⟨30277272104722, 79164837199872⟩, 43, [], 43⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30277272104722 79164837199872 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 3208849 (mod 8388608): B = 30282500304658 (mod 79164837199872), clock 43, endpoint 36012084941 + 94143178827 z. -/
def route1674 : Chain :=
  ⟨⟨30282500304658, 79164837199872⟩, 43, [], 43⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30282500304658 79164837199872 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 3209147 (mod 8388608): B = 30285312585490 (mod 79164837199872), clock 43, endpoint 324138863855 + 847288609443 z. -/
def route1675 : Chain :=
  ⟨⟨30285312585490, 79164837199872⟩, 43, [], 43⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30285312585490 79164837199872 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 3209186 (mod 8388608): B = 30285680635666 (mod 79164837199872), clock 43, endpoint 12005289002 + 31381059609 z. -/
def route1676 : Chain :=
  ⟨⟨30285680635666, 79164837199872⟩, 43, [], 43⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30285680635666 79164837199872 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 3209368 (mod 8388608): B = 30287398203154 (mod 79164837199872), clock 43, endpoint 324161185889 + 847288609443 z. -/
def route1677 : Chain :=
  ⟨⟨30287398203154, 79164837199872⟩, 43, [], 43⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30287398203154 79164837199872 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 3209673 (mod 8388608): B = 30290276544274 (mod 79164837199872), clock 43, endpoint 12007110827 + 31381059609 z. -/
def route1678 : Chain :=
  ⟨⟨30290276544274, 79164837199872⟩, 43, [], 43⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30290276544274 79164837199872 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 3209778 (mod 8388608): B = 30291267448594 (mod 79164837199872), clock 43, endpoint 12007503623 + 31381059609 z. -/
def route1679 : Chain :=
  ⟨⟨30291267448594, 79164837199872⟩, 43, [], 43⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30291267448594 79164837199872 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 3209872 (mod 8388608): B = 30292154543890 (mod 79164837199872), clock 43, endpoint 972636276728 + 2541865828329 z. -/
def route1680 : Chain :=
  ⟨⟨30292154543890, 79164837199872⟩, 43, [], 43⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30292154543890 79164837199872 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 3210173 (mod 8388608): B = 30294995136274 (mod 79164837199872), clock 43, endpoint 36026943851 + 94143178827 z. -/
def route1681 : Chain :=
  ⟨⟨30294995136274, 79164837199872⟩, 43, [], 43⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30294995136274 79164837199872 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 3210465 (mod 8388608): B = 30297750794002 (mod 79164837199872), clock 43, endpoint 108090662672 + 282429536481 z. -/
def route1682 : Chain :=
  ⟨⟨30297750794002, 79164837199872⟩, 43, [], 43⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30297750794002 79164837199872 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 3210623 (mod 8388608): B = 30299241869074 (mod 79164837199872), clock 43, endpoint 36031994084 + 94143178827 z. -/
def route1683 : Chain :=
  ⟨⟨30299241869074, 79164837199872⟩, 43, [], 43⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30299241869074 79164837199872 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 3210719 (mod 8388608): B = 30300147838738 (mod 79164837199872), clock 43, endpoint 4003674608 + 10460353203 z. -/
def route1684 : Chain :=
  ⟨⟨30300147838738, 79164837199872⟩, 43, [], 43⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30300147838738 79164837199872 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 3210930 (mod 8388608): B = 30302139084562 (mod 79164837199872), clock 43, endpoint 12011813156 + 31381059609 z. -/
def route1685 : Chain :=
  ⟨⟨30302139084562, 79164837199872⟩, 43, [], 43⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30302139084562 79164837199872 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 3211195 (mod 8388608): B = 30304639938322 (mod 79164837199872), clock 43, endpoint 973037164277 + 2541865828329 z. -/
def route1686 : Chain :=
  ⟨⟨30304639938322, 79164837199872⟩, 43, [], 43⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30304639938322 79164837199872 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 3211250 (mod 8388608): B = 30305158983442 (mod 79164837199872), clock 43, endpoint 36039030743 + 94143178827 z. -/
def route1687 : Chain :=
  ⟨⟨30305158983442, 79164837199872⟩, 43, [], 43⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30305158983442 79164837199872 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 3211737 (mod 8388608): B = 30309754892050 (mod 79164837199872), clock 43, endpoint 1334981342 + 3486784401 z. -/
def route1688 : Chain :=
  ⟨⟨30309754892050, 79164837199872⟩, 43, [], 43⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30309754892050 79164837199872 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 3212329 (mod 8388608): B = 30315341704978 (mod 79164837199872), clock 43, endpoint 36051140081 + 94143178827 z. -/
def route1689 : Chain :=
  ⟨⟨30315341704978, 79164837199872⟩, 43, [], 43⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30315341704978 79164837199872 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 3212457 (mod 8388608): B = 30316549664530 (mod 79164837199872), clock 43, endpoint 4005841844 + 10460353203 z. -/
def route1690 : Chain :=
  ⟨⟨30316549664530, 79164837199872⟩, 43, [], 43⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30316549664530 79164837199872 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 3212508 (mod 8388608): B = 30317030960914 (mod 79164837199872), clock 43, endpoint 324478340561 + 847288609443 z. -/
def route1691 : Chain :=
  ⟨⟨30317030960914, 79164837199872⟩, 43, [], 43⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30317030960914 79164837199872 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 3212745 (mod 8388608): B = 30319267573522 (mod 79164837199872), clock 43, endpoint 2920520508041 + 7625597484987 z. -/
def route1692 : Chain :=
  ⟨⟨30319267573522, 79164837199872⟩, 43, [], 43⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30319267573522 79164837199872 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 3212851 (mod 8388608): B = 30320267915026 (mod 79164837199872), clock 43, endpoint 36056998352 + 94143178827 z. -/
def route1693 : Chain :=
  ⟨⟨30320267915026, 79164837199872⟩, 43, [], 43⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30320267915026 79164837199872 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 3212886 (mod 8388608): B = 30320598216466 (mod 79164837199872), clock 43, endpoint 36057391148 + 94143178827 z. -/
def route1694 : Chain :=
  ⟨⟨30320598216466, 79164837199872⟩, 43, [], 43⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30320598216466 79164837199872 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 3213052 (mod 8388608): B = 30322164789010 (mod 79164837199872), clock 43, endpoint 108177762368 + 282429536481 z. -/
def route1695 : Chain :=
  ⟨⟨30322164789010, 79164837199872⟩, 43, [], 43⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30322164789010 79164837199872 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 3213267 (mod 8388608): B = 30324193783570 (mod 79164837199872), clock 43, endpoint 324555003110 + 847288609443 z. -/
def route1696 : Chain :=
  ⟨⟨30324193783570, 79164837199872⟩, 43, [], 43⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30324193783570 79164837199872 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 3213897 (mod 8388608): B = 30330139209490 (mod 79164837199872), clock 43, endpoint 36068737340 + 94143178827 z. -/
def route1697 : Chain :=
  ⟨⟨30330139209490, 79164837199872⟩, 43, [], 43⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30330139209490 79164837199872 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 3214166 (mod 8388608): B = 30332677811986 (mod 79164837199872), clock 43, endpoint 108215268770 + 282429536481 z. -/
def route1698 : Chain :=
  ⟨⟨30332677811986, 79164837199872⟩, 43, [], 43⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30332677811986 79164837199872 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 3214294 (mod 8388608): B = 30333885771538 (mod 79164837199872), clock 43, endpoint 108219578303 + 282429536481 z. -/
def route1699 : Chain :=
  ⟨⟨30333885771538, 79164837199872⟩, 43, [], 43⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30333885771538 79164837199872 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 3215145 (mod 8388608): B = 30341916815122 (mod 79164837199872), clock 43, endpoint 108248229962 + 282429536481 z. -/
def route1700 : Chain :=
  ⟨⟨30341916815122, 79164837199872⟩, 43, [], 43⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30341916815122 79164837199872 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 3215291 (mod 8388608): B = 30343294643986 (mod 79164837199872), clock 43, endpoint 974278309700 + 2541865828329 z. -/
def route1701 : Chain :=
  ⟨⟨30343294643986, 79164837199872⟩, 43, [], 43⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30343294643986 79164837199872 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 3215454 (mod 8388608): B = 30344832904978 (mod 79164837199872), clock 43, endpoint 108258633443 + 282429536481 z. -/
def route1702 : Chain :=
  ⟨⟨30344832904978, 79164837199872⟩, 43, [], 43⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30344832904978 79164837199872 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 3215616 (mod 8388608): B = 30346361728786 (mod 79164837199872), clock 43, endpoint 974376789257 + 2541865828329 z. -/
def route1703 : Chain :=
  ⟨⟨30346361728786, 79164837199872⟩, 43, [], 43⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30346361728786 79164837199872 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 3216228 (mod 8388608): B = 30352137285394 (mod 79164837199872), clock 43, endpoint 36094897550 + 94143178827 z. -/
def route1704 : Chain :=
  ⟨⟨30352137285394, 79164837199872⟩, 43, [], 43⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30352137285394 79164837199872 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 3216298 (mod 8388608): B = 30352797888274 (mod 79164837199872), clock 43, endpoint 36095683142 + 94143178827 z. -/
def route1705 : Chain :=
  ⟨⟨30352797888274, 79164837199872⟩, 43, [], 43⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30352797888274 79164837199872 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 3216592 (mod 8388608): B = 30355572420370 (mod 79164837199872), clock 43, endpoint 108296947883 + 282429536481 z. -/
def route1706 : Chain :=
  ⟨⟨30355572420370, 79164837199872⟩, 43, [], 43⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30355572420370 79164837199872 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 3217560 (mod 8388608): B = 30364707614482 (mod 79164837199872), clock 43, endpoint 324988616171 + 847288609443 z. -/
def route1707 : Chain :=
  ⟨⟨30364707614482, 79164837199872⟩, 43, [], 43⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30364707614482 79164837199872 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 3217636 (mod 8388608): B = 30365424840466 (mod 79164837199872), clock 43, endpoint 108332097509 + 282429536481 z. -/
def route1708 : Chain :=
  ⟨⟨30365424840466, 79164837199872⟩, 43, [], 43⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30365424840466 79164837199872 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 3217726 (mod 8388608): B = 30366274187026 (mod 79164837199872), clock 43, endpoint 36111709217 + 94143178827 z. -/
def route1709 : Chain :=
  ⟨⟨30366274187026, 79164837199872⟩, 43, [], 43⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30366274187026 79164837199872 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 3217831 (mod 8388608): B = 30367265091346 (mod 79164837199872), clock 43, endpoint 36112887605 + 94143178827 z. -/
def route1710 : Chain :=
  ⟨⟨30367265091346, 79164837199872⟩, 43, [], 43⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30367265091346 79164837199872 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 3217899 (mod 8388608): B = 30367906819858 (mod 79164837199872), clock 43, endpoint 36113650751 + 94143178827 z. -/
def route1711 : Chain :=
  ⟨⟨30367906819858, 79164837199872⟩, 43, [], 43⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30367906819858 79164837199872 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 3218052 (mod 8388608): B = 30369350709010 (mod 79164837199872), clock 43, endpoint 325038310469 + 847288609443 z. -/
def route1712 : Chain :=
  ⟨⟨30369350709010, 79164837199872⟩, 43, [], 43⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30369350709010 79164837199872 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 3218109 (mod 8388608): B = 30369888628498 (mod 79164837199872), clock 43, endpoint 36116007527 + 94143178827 z. -/
def route1713 : Chain :=
  ⟨⟨30369888628498, 79164837199872⟩, 43, [], 43⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30369888628498 79164837199872 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 3218193 (mod 8388608): B = 30370681351954 (mod 79164837199872), clock 43, endpoint 108350850710 + 282429536481 z. -/
def route1714 : Chain :=
  ⟨⟨30370681351954, 79164837199872⟩, 43, [], 43⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30370681351954 79164837199872 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 3218305 (mod 8388608): B = 30371738316562 (mod 79164837199872), clock 43, endpoint 12039402395 + 31381059609 z. -/
def route1715 : Chain :=
  ⟨⟨30371738316562, 79164837199872⟩, 43, [], 43⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30371738316562 79164837199872 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 3218364 (mod 8388608): B = 30372295110418 (mod 79164837199872), clock 43, endpoint 325069823927 + 847288609443 z. -/
def route1716 : Chain :=
  ⟨⟨30372295110418, 79164837199872⟩, 43, [], 43⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30372295110418 79164837199872 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 3218448 (mod 8388608): B = 30373087833874 (mod 79164837199872), clock 43, endpoint 108359436107 + 282429536481 z. -/
def route1717 : Chain :=
  ⟨⟨30373087833874, 79164837199872⟩, 43, [], 43⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30373087833874 79164837199872 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 3219219 (mod 8388608): B = 30380363902738 (mod 79164837199872), clock 43, endpoint 2926405646309 + 7625597484987 z. -/
def route1718 : Chain :=
  ⟨⟨30380363902738, 79164837199872⟩, 43, [], 43⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30380363902738 79164837199872 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 3219384 (mod 8388608): B = 30381921038098 (mod 79164837199872), clock 43, endpoint 12043438841 + 31381059609 z. -/
def route1719 : Chain :=
  ⟨⟨30381921038098, 79164837199872⟩, 43, [], 43⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30381921038098 79164837199872 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 3219467 (mod 8388608): B = 30382704324370 (mod 79164837199872), clock 43, endpoint 36131248010 + 94143178827 z. -/
def route1720 : Chain :=
  ⟨⟨30382704324370, 79164837199872⟩, 43, [], 43⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30382704324370 79164837199872 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 3219570 (mod 8388608): B = 30383676354322 (mod 79164837199872), clock 43, endpoint 36132403952 + 94143178827 z. -/
def route1721 : Chain :=
  ⟨⟨30383676354322, 79164837199872⟩, 43, [], 43⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30383676354322 79164837199872 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 3219712 (mod 8388608): B = 30385016434450 (mod 79164837199872), clock 43, endpoint 975617934680 + 2541865828329 z. -/
def route1722 : Chain :=
  ⟨⟨30385016434450, 79164837199872⟩, 43, [], 43⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30385016434450 79164837199872 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 3220196 (mod 8388608): B = 30389584031506 (mod 79164837199872), clock 43, endpoint 36139429388 + 94143178827 z. -/
def route1723 : Chain :=
  ⟨⟨30389584031506, 79164837199872⟩, 43, [], 43⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30389584031506 79164837199872 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 3220438 (mod 8388608): B = 30391867830034 (mod 79164837199872), clock 43, endpoint 325279307621 + 847288609443 z. -/
def route1724 : Chain :=
  ⟨⟨30391867830034, 79164837199872⟩, 43, [], 43⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30391867830034 79164837199872 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 3220718 (mod 8388608): B = 30394510241554 (mod 79164837199872), clock 43, endpoint 325307588933 + 847288609443 z. -/
def route1725 : Chain :=
  ⟨⟨30394510241554, 79164837199872⟩, 43, [], 43⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30394510241554 79164837199872 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 3221071 (mod 8388608): B = 30397841567506 (mod 79164837199872), clock 43, endpoint 36149249288 + 94143178827 z. -/
def route1726 : Chain :=
  ⟨⟨30397841567506, 79164837199872⟩, 43, [], 43⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30397841567506 79164837199872 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 3221119 (mod 8388608): B = 30398294552338 (mod 79164837199872), clock 43, endpoint 108449363936 + 282429536481 z. -/
def route1727 : Chain :=
  ⟨⟨30398294552338, 79164837199872⟩, 43, [], 43⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30398294552338 79164837199872 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 3221136 (mod 8388608): B = 30398454984466 (mod 79164837199872), clock 43, endpoint 36149978765 + 94143178827 z. -/
def route1728 : Chain :=
  ⟨⟨30398454984466, 79164837199872⟩, 43, [], 43⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30398454984466 79164837199872 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 3221345 (mod 8388608): B = 30400427355922 (mod 79164837199872), clock 43, endpoint 36152324318 + 94143178827 z. -/
def route1729 : Chain :=
  ⟨⟨30400427355922, 79164837199872⟩, 43, [], 43⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30400427355922 79164837199872 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 3221695 (mod 8388608): B = 30403730370322 (mod 79164837199872), clock 43, endpoint 36156252278 + 94143178827 z. -/
def route1730 : Chain :=
  ⟨⟨30403730370322, 79164837199872⟩, 43, [], 43⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30403730370322 79164837199872 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 3221697 (mod 8388608): B = 30403749244690 (mod 79164837199872), clock 43, endpoint 108468824168 + 282429536481 z. -/
def route1731 : Chain :=
  ⟨⟨30403749244690, 79164837199872⟩, 43, [], 43⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30403749244690 79164837199872 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 3221711 (mod 8388608): B = 30403881365266 (mod 79164837199872), clock 43, endpoint 108469295525 + 282429536481 z. -/
def route1732 : Chain :=
  ⟨⟨30403881365266, 79164837199872⟩, 43, [], 43⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30403881365266 79164837199872 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 3222169 (mod 8388608): B = 30408203595538 (mod 79164837199872), clock 43, endpoint 12053857286 + 31381059609 z. -/
def route1733 : Chain :=
  ⟨⟨30408203595538, 79164837199872⟩, 43, [], 43⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30408203595538 79164837199872 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 3222704 (mod 8388608): B = 30413252488978 (mod 79164837199872), clock 43, endpoint 36167576024 + 94143178827 z. -/
def route1734 : Chain :=
  ⟨⟨30413252488978, 79164837199872⟩, 43, [], 43⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30413252488978 79164837199872 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 3222739 (mod 8388608): B = 30413582790418 (mod 79164837199872), clock 43, endpoint 36167968820 + 94143178827 z. -/
def route1735 : Chain :=
  ⟨⟨30413582790418, 79164837199872⟩, 43, [], 43⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30413582790418 79164837199872 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 3222904 (mod 8388608): B = 30415139925778 (mod 79164837199872), clock 43, endpoint 12056606858 + 31381059609 z. -/
def route1736 : Chain :=
  ⟨⟨30415139925778, 79164837199872⟩, 43, [], 43⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30415139925778 79164837199872 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 3222912 (mod 8388608): B = 30415215423250 (mod 79164837199872), clock 43, endpoint 36169910354 + 94143178827 z. -/
def route1737 : Chain :=
  ⟨⟨30415215423250, 79164837199872⟩, 43, [], 43⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30415215423250 79164837199872 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 3223248 (mod 8388608): B = 30418386317074 (mod 79164837199872), clock 43, endpoint 12057893732 + 31381059609 z. -/
def route1738 : Chain :=
  ⟨⟨30418386317074, 79164837199872⟩, 43, [], 43⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30418386317074 79164837199872 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 3223382 (mod 8388608): B = 30419650899730 (mod 79164837199872), clock 43, endpoint 108525555128 + 282429536481 z. -/
def route1739 : Chain :=
  ⟨⟨30419650899730, 79164837199872⟩, 43, [], 43⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30419650899730 79164837199872 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 3223504 (mod 8388608): B = 30420802236178 (mod 79164837199872), clock 43, endpoint 36176554217 + 94143178827 z. -/
def route1740 : Chain :=
  ⟨⟨30420802236178, 79164837199872⟩, 43, [], 43⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30420802236178 79164837199872 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 3223563 (mod 8388608): B = 30421359030034 (mod 79164837199872), clock 43, endpoint 12059072120 + 31381059609 z. -/
def route1741 : Chain :=
  ⟨⟨30421359030034, 79164837199872⟩, 43, [], 43⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30421359030034 79164837199872 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 3223587 (mod 8388608): B = 30421585522450 (mod 79164837199872), clock 43, endpoint 325597371335 + 847288609443 z. -/
def route1742 : Chain :=
  ⟨⟨30421585522450, 79164837199872⟩, 43, [], 43⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30421585522450 79164837199872 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 3223888 (mod 8388608): B = 30424426114834 (mod 79164837199872), clock 43, endpoint 36180863750 + 94143178827 z. -/
def route1743 : Chain :=
  ⟨⟨30424426114834, 79164837199872⟩, 43, [], 43⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30424426114834 79164837199872 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 3224015 (mod 8388608): B = 30425624637202 (mod 79164837199872), clock 43, endpoint 12060763013 + 31381059609 z. -/
def route1744 : Chain :=
  ⟨⟨30425624637202, 79164837199872⟩, 43, [], 43⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30425624637202 79164837199872 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 3224088 (mod 8388608): B = 30426313551634 (mod 79164837199872), clock 43, endpoint 12061036100 + 31381059609 z. -/
def route1745 : Chain :=
  ⟨⟨30426313551634, 79164837199872⟩, 43, [], 43⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30426313551634 79164837199872 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 3224289 (mod 8388608): B = 30428210425618 (mod 79164837199872), clock 43, endpoint 108556092209 + 282429536481 z. -/
def route1746 : Chain :=
  ⟨⟨30428210425618, 79164837199872⟩, 43, [], 43⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30428210425618 79164837199872 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 3224897 (mod 8388608): B = 30433948233490 (mod 79164837199872), clock 43, endpoint 36192187496 + 94143178827 z. -/
def route1747 : Chain :=
  ⟨⟨30433948233490, 79164837199872⟩, 43, [], 43⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30433948233490 79164837199872 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 3224989 (mod 8388608): B = 30434816454418 (mod 79164837199872), clock 43, endpoint 12064406663 + 31381059609 z. -/
def route1748 : Chain :=
  ⟨⟨30434816454418, 79164837199872⟩, 43, [], 43⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30434816454418 79164837199872 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 3225002 (mod 8388608): B = 30434939137810 (mod 79164837199872), clock 43, endpoint 36193365884 + 94143178827 z. -/
def route1749 : Chain :=
  ⟨⟨30434939137810, 79164837199872⟩, 43, [], 43⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30434939137810 79164837199872 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 3225178 (mod 8388608): B = 30436600082194 (mod 79164837199872), clock 43, endpoint 108586023257 + 282429536481 z. -/
def route1750 : Chain :=
  ⟨⟨30436600082194, 79164837199872⟩, 43, [], 43⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30436600082194 79164837199872 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 3226186 (mod 8388608): B = 30446112763666 (mod 79164837199872), clock 43, endpoint 36206653610 + 94143178827 z. -/
def route1751 : Chain :=
  ⟨⟨30446112763666, 79164837199872⟩, 43, [], 43⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30446112763666 79164837199872 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 3226878 (mod 8388608): B = 30452643294994 (mod 79164837199872), clock 43, endpoint 325929777716 + 847288609443 z. -/
def route1752 : Chain :=
  ⟨⟨30452643294994, 79164837199872⟩, 43, [], 43⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30452643294994 79164837199872 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 3227070 (mod 8388608): B = 30454455234322 (mod 79164837199872), clock 43, endpoint 108649723538 + 282429536481 z. -/
def route1753 : Chain :=
  ⟨⟨30454455234322, 79164837199872⟩, 43, [], 43⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30454455234322 79164837199872 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 3227122 (mod 8388608): B = 30454945967890 (mod 79164837199872), clock 43, endpoint 325954422857 + 847288609443 z. -/
def route1754 : Chain :=
  ⟨⟨30454945967890, 79164837199872⟩, 43, [], 43⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30454945967890 79164837199872 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 3227186 (mod 8388608): B = 30455549947666 (mod 79164837199872), clock 43, endpoint 108653629052 + 282429536481 z. -/
def route1755 : Chain :=
  ⟨⟨30455549947666, 79164837199872⟩, 43, [], 43⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30455549947666 79164837199872 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 3227263 (mod 8388608): B = 30456276610834 (mod 79164837199872), clock 43, endpoint 36218740502 + 94143178827 z. -/
def route1756 : Chain :=
  ⟨⟨30456276610834, 79164837199872⟩, 43, [], 43⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30456276610834 79164837199872 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 3227265 (mod 8388608): B = 30456295485202 (mod 79164837199872), clock 43, endpoint 36218762948 + 94143178827 z. -/
def route1757 : Chain :=
  ⟨⟨30456295485202, 79164837199872⟩, 43, [], 43⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30456295485202 79164837199872 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 3228195 (mod 8388608): B = 30465072066322 (mod 79164837199872), clock 43, endpoint 108687600290 + 282429536481 z. -/
def route1758 : Chain :=
  ⟨⟨30465072066322, 79164837199872⟩, 43, [], 43⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30465072066322 79164837199872 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 3228219 (mod 8388608): B = 30465298558738 (mod 79164837199872), clock 43, endpoint 108688408328 + 282429536481 z. -/
def route1759 : Chain :=
  ⟨⟨30465298558738, 79164837199872⟩, 43, [], 43⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30465298558738 79164837199872 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 3228344 (mod 8388608): B = 30466478206738 (mod 79164837199872), clock 43, endpoint 36230872286 + 94143178827 z. -/
def route1760 : Chain :=
  ⟨⟨30466478206738, 79164837199872⟩, 43, [], 43⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30466478206738 79164837199872 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 3229167 (mod 8388608): B = 30474245009170 (mod 79164837199872), clock 43, endpoint 4026678734 + 10460353203 z. -/
def route1761 : Chain :=
  ⟨⟨30474245009170, 79164837199872⟩, 43, [], 43⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30474245009170 79164837199872 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 3229549 (mod 8388608): B = 30477850013458 (mod 79164837199872), clock 43, endpoint 4027155077 + 10460353203 z. -/
def route1762 : Chain :=
  ⟨⟨30477850013458, 79164837199872⟩, 43, [], 43⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30477850013458 79164837199872 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 3229630 (mod 8388608): B = 30478614425362 (mod 79164837199872), clock 43, endpoint 36245304731 + 94143178827 z. -/
def route1763 : Chain :=
  ⟨⟨30478614425362, 79164837199872⟩, 43, [], 43⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30478614425362 79164837199872 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 3229807 (mod 8388608): B = 30480284806930 (mod 79164837199872), clock 43, endpoint 12082430387 + 31381059609 z. -/
def route1764 : Chain :=
  ⟨⟨30480284806930, 79164837199872⟩, 43, [], 43⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30480284806930 79164837199872 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 3229910 (mod 8388608): B = 30481256836882 (mod 79164837199872), clock 43, endpoint 36248447099 + 94143178827 z. -/
def route1765 : Chain :=
  ⟨⟨30481256836882, 79164837199872⟩, 43, [], 43⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30481256836882 79164837199872 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 3230048 (mod 8388608): B = 30482559168274 (mod 79164837199872), clock 43, endpoint 36249995837 + 94143178827 z. -/
def route1766 : Chain :=
  ⟨⟨30482559168274, 79164837199872⟩, 43, [], 43⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30482559168274 79164837199872 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 3230699 (mod 8388608): B = 30488702775058 (mod 79164837199872), clock 43, endpoint 12085767281 + 31381059609 z. -/
def route1767 : Chain :=
  ⟨⟨30488702775058, 79164837199872⟩, 43, [], 43⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30488702775058 79164837199872 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 3230877 (mod 8388608): B = 30490382593810 (mod 79164837199872), clock 43, endpoint 12086433164 + 31381059609 z. -/
def route1768 : Chain :=
  ⟨⟨30490382593810, 79164837199872⟩, 43, [], 43⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30490382593810 79164837199872 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 3230909 (mod 8388608): B = 30490684583698 (mod 79164837199872), clock 43, endpoint 12086552873 + 31381059609 z. -/
def route1769 : Chain :=
  ⟨⟨30490684583698, 79164837199872⟩, 43, [], 43⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30490684583698 79164837199872 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 3232275 (mod 8388608): B = 30503575777042 (mod 79164837199872), clock 43, endpoint 979424699807 + 2541865828329 z. -/
def route1770 : Chain :=
  ⟨⟨30503575777042, 79164837199872⟩, 43, [], 43⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30503575777042 79164837199872 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 3232682 (mod 8388608): B = 30507416710930 (mod 79164837199872), clock 43, endpoint 12093185513 + 31381059609 z. -/
def route1771 : Chain :=
  ⟨⟨30507416710930, 79164837199872⟩, 43, [], 43⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30507416710930 79164837199872 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 3233284 (mod 8388608): B = 30513097895698 (mod 79164837199872), clock 43, endpoint 326576813654 + 847288609443 z. -/
def route1772 : Chain :=
  ⟨⟨30513097895698, 79164837199872⟩, 43, [], 43⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30513097895698 79164837199872 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 3233425 (mod 8388608): B = 30514428538642 (mod 79164837199872), clock 43, endpoint 36287895035 + 94143178827 z. -/
def route1773 : Chain :=
  ⟨⟨30514428538642, 79164837199872⟩, 43, [], 43⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30514428538642 79164837199872 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 3233476 (mod 8388608): B = 30514909835026 (mod 79164837199872), clock 43, endpoint 326596206548 + 847288609443 z. -/
def route1774 : Chain :=
  ⟨⟨30514909835026, 79164837199872⟩, 43, [], 43⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30514909835026 79164837199872 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 3233693 (mod 8388608): B = 30516957703954 (mod 79164837199872), clock 43, endpoint 4032322526 + 10460353203 z. -/
def route1775 : Chain :=
  ⟨⟨30516957703954, 79164837199872⟩, 43, [], 43⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30516957703954 79164837199872 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 3234292 (mod 8388608): B = 30522610577170 (mod 79164837199872), clock 43, endpoint 2940107637251 + 7625597484987 z. -/
def route1776 : Chain :=
  ⟨⟨30522610577170, 79164837199872⟩, 43, [], 43⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30522610577170 79164837199872 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 3234330 (mod 8388608): B = 30522969190162 (mod 79164837199872), clock 43, endpoint 36298051616 + 94143178827 z. -/
def route1777 : Chain :=
  ⟨⟨30522969190162, 79164837199872⟩, 43, [], 43⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30522969190162 79164837199872 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 3234331 (mod 8388608): B = 30522978627346 (mod 79164837199872), clock 43, endpoint 36298062839 + 94143178827 z. -/
def route1778 : Chain :=
  ⟨⟨30522978627346, 79164837199872⟩, 43, [], 43⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30522978627346 79164837199872 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 3234539 (mod 8388608): B = 30524941561618 (mod 79164837199872), clock 43, endpoint 36300397169 + 94143178827 z. -/
def route1779 : Chain :=
  ⟨⟨30524941561618, 79164837199872⟩, 43, [], 43⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30524941561618 79164837199872 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 3234606 (mod 8388608): B = 30525573852946 (mod 79164837199872), clock 43, endpoint 326710341830 + 847288609443 z. -/
def route1780 : Chain :=
  ⟨⟨30525573852946, 79164837199872⟩, 43, [], 43⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30525573852946 79164837199872 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 3234706 (mod 8388608): B = 30526517571346 (mod 79164837199872), clock 43, endpoint 12100757123 + 31381059609 z. -/
def route1781 : Chain :=
  ⟨⟨30526517571346, 79164837199872⟩, 43, [], 43⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30526517571346 79164837199872 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 3234923 (mod 8388608): B = 30528565440274 (mod 79164837199872), clock 43, endpoint 36304706702 + 94143178827 z. -/
def route1782 : Chain :=
  ⟨⟨30528565440274, 79164837199872⟩, 43, [], 43⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30528565440274 79164837199872 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 3235122 (mod 8388608): B = 30530443439890 (mod 79164837199872), clock 43, endpoint 980287380722 + 2541865828329 z. -/
def route1783 : Chain :=
  ⟨⟨30530443439890, 79164837199872⟩, 43, [], 43⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30530443439890 79164837199872 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 3235133 (mod 8388608): B = 30530547248914 (mod 79164837199872), clock 43, endpoint 36307063478 + 94143178827 z. -/
def route1784 : Chain :=
  ⟨⟨30530547248914, 79164837199872⟩, 43, [], 43⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30530547248914 79164837199872 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 3235165 (mod 8388608): B = 30530849238802 (mod 79164837199872), clock 43, endpoint 326766803447 + 847288609443 z. -/
def route1785 : Chain :=
  ⟨⟨30530849238802, 79164837199872⟩, 43, [], 43⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30530849238802 79164837199872 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 3235418 (mod 8388608): B = 30533236846354 (mod 79164837199872), clock 43, endpoint 326792357624 + 847288609443 z. -/
def route1786 : Chain :=
  ⟨⟨30533236846354, 79164837199872⟩, 43, [], 43⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30533236846354 79164837199872 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 3236594 (mod 8388608): B = 30544334974738 (mod 79164837199872), clock 43, endpoint 36323459903 + 94143178827 z. -/
def route1787 : Chain :=
  ⟨⟨30544334974738, 79164837199872⟩, 43, [], 43⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30544334974738 79164837199872 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 3236692 (mod 8388608): B = 30545259818770 (mod 79164837199872), clock 43, endpoint 980763112730 + 2541865828329 z. -/
def route1788 : Chain :=
  ⟨⟨30545259818770, 79164837199872⟩, 43, [], 43⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30545259818770 79164837199872 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 3236898 (mod 8388608): B = 30547203878674 (mod 79164837199872), clock 43, endpoint 108980614847 + 282429536481 z. -/
def route1789 : Chain :=
  ⟨⟨30547203878674, 79164837199872⟩, 43, [], 43⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30547203878674 79164837199872 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 3237072 (mod 8388608): B = 30548845948690 (mod 79164837199872), clock 43, endpoint 108986473118 + 282429536481 z. -/
def route1790 : Chain :=
  ⟨⟨30548845948690, 79164837199872⟩, 43, [], 43⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30548845948690 79164837199872 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 3237186 (mod 8388608): B = 30549921787666 (mod 79164837199872), clock 43, endpoint 36330103766 + 94143178827 z. -/
def route1791 : Chain :=
  ⟨⟨30549921787666, 79164837199872⟩, 43, [], 43⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30549921787666 79164837199872 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 3237246 (mod 8388608): B = 30550488018706 (mod 79164837199872), clock 43, endpoint 108992331389 + 282429536481 z. -/
def route1792 : Chain :=
  ⟨⟨30550488018706, 79164837199872⟩, 43, [], 43⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30550488018706 79164837199872 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 3238009 (mod 8388608): B = 30557688590098 (mod 79164837199872), clock 43, endpoint 4037704454 + 10460353203 z. -/
def route1793 : Chain :=
  ⟨⟨30557688590098, 79164837199872⟩, 43, [], 43⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30557688590098 79164837199872 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 3238298 (mod 8388608): B = 30560415936274 (mod 79164837199872), clock 43, endpoint 36342583454 + 94143178827 z. -/
def route1794 : Chain :=
  ⟨⟨30560415936274, 79164837199872⟩, 43, [], 43⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30560415936274 79164837199872 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 3239572 (mod 8388608): B = 30572438908690 (mod 79164837199872), clock 43, endpoint 327211931036 + 847288609443 z. -/
def route1795 : Chain :=
  ⟨⟨30572438908690, 79164837199872⟩, 43, [], 43⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30572438908690 79164837199872 :=
  path (face J) hinv route1795 (by decide +kernel)

/-- n = 3239586 (mod 8388608): B = 30572571029266 (mod 79164837199872), clock 43, endpoint 327213345107 + 847288609443 z. -/
def route1796 : Chain :=
  ⟨⟨30572571029266, 79164837199872⟩, 43, [], 43⟩

theorem line1796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30572571029266 79164837199872 :=
  path (face J) hinv route1796 (by decide +kernel)

/-- n = 3240426 (mod 8388608): B = 30580498263826 (mod 79164837199872), clock 43, endpoint 36366465449 + 94143178827 z. -/
def route1797 : Chain :=
  ⟨⟨30580498263826, 79164837199872⟩, 43, [], 43⟩

theorem line1797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30580498263826 79164837199872 :=
  path (face J) hinv route1797 (by decide +kernel)

/-- n = 3240655 (mod 8388608): B = 30582659378962 (mod 79164837199872), clock 43, endpoint 12123011819 + 31381059609 z. -/
def route1798 : Chain :=
  ⟨⟨30582659378962, 79164837199872⟩, 43, [], 43⟩

theorem line1798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30582659378962 79164837199872 :=
  path (face J) hinv route1798 (by decide +kernel)

/-- n = 3240663 (mod 8388608): B = 30582734876434 (mod 79164837199872), clock 43, endpoint 327322127135 + 847288609443 z. -/
def route1799 : Chain :=
  ⟨⟨30582734876434, 79164837199872⟩, 43, [], 43⟩

theorem line1799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30582734876434 79164837199872 :=
  path (face J) hinv route1799 (by decide +kernel)

/-- n = 3241220 (mod 8388608): B = 30587991387922 (mod 79164837199872), clock 43, endpoint 327378386738 + 847288609443 z. -/
def route1800 : Chain :=
  ⟨⟨30587991387922, 79164837199872⟩, 43, [], 43⟩

theorem line1800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30587991387922 79164837199872 :=
  path (face J) hinv route1800 (by decide +kernel)

/-- n = 3242094 (mod 8388608): B = 30596239486738 (mod 79164837199872), clock 43, endpoint 327466664822 + 847288609443 z. -/
def route1801 : Chain :=
  ⟨⟨30596239486738, 79164837199872⟩, 43, [], 43⟩

theorem line1801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30596239486738 79164837199872 :=
  path (face J) hinv route1801 (by decide +kernel)

/-- n = 3242387 (mod 8388608): B = 30599004581650 (mod 79164837199872), clock 43, endpoint 109165419731 + 282429536481 z. -/
def route1802 : Chain :=
  ⟨⟨30599004581650, 79164837199872⟩, 43, [], 43⟩

theorem line1802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30599004581650 79164837199872 :=
  path (face J) hinv route1802 (by decide +kernel)

/-- n = 3242666 (mod 8388608): B = 30601637555986 (mod 79164837199872), clock 43, endpoint 109174813166 + 282429536481 z. -/
def route1803 : Chain :=
  ⟨⟨30601637555986, 79164837199872⟩, 43, [], 43⟩

theorem line1803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30601637555986 79164837199872 :=
  path (face J) hinv route1803 (by decide +kernel)

/-- n = 3242791 (mod 8388608): B = 30602817203986 (mod 79164837199872), clock 43, endpoint 36393007232 + 94143178827 z. -/
def route1804 : Chain :=
  ⟨⟨30602817203986, 79164837199872⟩, 43, [], 43⟩

theorem line1804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30602817203986 79164837199872 :=
  path (face J) hinv route1804 (by decide +kernel)

/-- n = 3243084 (mod 8388608): B = 30605582298898 (mod 79164837199872), clock 43, endpoint 109188886484 + 282429536481 z. -/
def route1805 : Chain :=
  ⟨⟨30605582298898, 79164837199872⟩, 43, [], 43⟩

theorem line1805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30605582298898 79164837199872 :=
  path (face J) hinv route1805 (by decide +kernel)

/-- n = 3243370 (mod 8388608): B = 30608281333522 (mod 79164837199872), clock 43, endpoint 12133168400 + 31381059609 z. -/
def route1806 : Chain :=
  ⟨⟨30608281333522, 79164837199872⟩, 43, [], 43⟩

theorem line1806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30608281333522 79164837199872 :=
  path (face J) hinv route1806 (by decide +kernel)

/-- n = 3243903 (mod 8388608): B = 30613311352594 (mod 79164837199872), clock 43, endpoint 36405486920 + 94143178827 z. -/
def route1807 : Chain :=
  ⟨⟨30613311352594, 79164837199872⟩, 43, [], 43⟩

theorem line1807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30613311352594 79164837199872 :=
  path (face J) hinv route1807 (by decide +kernel)

/-- n = 3243962 (mod 8388608): B = 30613868146450 (mod 79164837199872), clock 43, endpoint 12135383021 + 31381059609 z. -/
def route1808 : Chain :=
  ⟨⟨30613868146450, 79164837199872⟩, 43, [], 43⟩

theorem line1808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30613868146450 79164837199872 :=
  path (face J) hinv route1808 (by decide +kernel)

/-- n = 3244020 (mod 8388608): B = 30614415503122 (mod 79164837199872), clock 43, endpoint 327661199822 + 847288609443 z. -/
def route1809 : Chain :=
  ⟨⟨30614415503122, 79164837199872⟩, 43, [], 43⟩

theorem line1809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30614415503122 79164837199872 :=
  path (face J) hinv route1809 (by decide +kernel)

/-- n = 3244043 (mod 8388608): B = 30614632558354 (mod 79164837199872), clock 43, endpoint 36407058104 + 94143178827 z. -/
def route1810 : Chain :=
  ⟨⟨30614632558354, 79164837199872⟩, 43, [], 43⟩

theorem line1810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30614632558354 79164837199872 :=
  path (face J) hinv route1810 (by decide +kernel)

/-- n = 3244232 (mod 8388608): B = 30616416186130 (mod 79164837199872), clock 43, endpoint 109227537605 + 282429536481 z. -/
def route1811 : Chain :=
  ⟨⟨30616416186130, 79164837199872⟩, 43, [], 43⟩

theorem line1811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30616416186130 79164837199872 :=
  path (face J) hinv route1811 (by decide +kernel)

/-- n = 3244452 (mod 8388608): B = 30618492366610 (mod 79164837199872), clock 43, endpoint 109234944614 + 282429536481 z. -/
def route1812 : Chain :=
  ⟨⟨30618492366610, 79164837199872⟩, 43, [], 43⟩

theorem line1812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30618492366610 79164837199872 :=
  path (face J) hinv route1812 (by decide +kernel)

/-- n = 3244521 (mod 8388608): B = 30619143532306 (mod 79164837199872), clock 43, endpoint 4045824731 + 10460353203 z. -/
def route1813 : Chain :=
  ⟨⟨30619143532306, 79164837199872⟩, 43, [], 43⟩

theorem line1813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30619143532306 79164837199872 :=
  path (face J) hinv route1813 (by decide +kernel)

/-- n = 3245467 (mod 8388608): B = 30628071108370 (mod 79164837199872), clock 43, endpoint 327807353585 + 847288609443 z. -/
def route1814 : Chain :=
  ⟨⟨30628071108370, 79164837199872⟩, 43, [], 43⟩

theorem line1814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30628071108370 79164837199872 :=
  path (face J) hinv route1814 (by decide +kernel)

/-- n = 3246305 (mod 8388608): B = 30635979468562 (mod 79164837199872), clock 43, endpoint 36432443945 + 94143178827 z. -/
def route1815 : Chain :=
  ⟨⟨30635979468562, 79164837199872⟩, 43, [], 43⟩

theorem line1815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30635979468562 79164837199872 :=
  path (face J) hinv route1815 (by decide +kernel)

/-- n = 3246332 (mod 8388608): B = 30636234272530 (mod 79164837199872), clock 43, endpoint 109298240876 + 282429536481 z. -/
def route1816 : Chain :=
  ⟨⟨30636234272530, 79164837199872⟩, 43, [], 43⟩

theorem line1816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30636234272530 79164837199872 :=
  path (face J) hinv route1816 (by decide +kernel)

/-- n = 3246355 (mod 8388608): B = 30636451327762 (mod 79164837199872), clock 43, endpoint 109299015245 + 282429536481 z. -/
def route1817 : Chain :=
  ⟨⟨30636451327762, 79164837199872⟩, 43, [], 43⟩

theorem line1817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30636451327762 79164837199872 :=
  path (face J) hinv route1817 (by decide +kernel)

/-- n = 3246642 (mod 8388608): B = 30639159799570 (mod 79164837199872), clock 43, endpoint 12145408670 + 31381059609 z. -/
def route1818 : Chain :=
  ⟨⟨30639159799570, 79164837199872⟩, 43, [], 43⟩

theorem line1818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30639159799570 79164837199872 :=
  path (face J) hinv route1818 (by decide +kernel)

/-- n = 3246827 (mod 8388608): B = 30640905678610 (mod 79164837199872), clock 43, endpoint 36438302216 + 94143178827 z. -/
def route1819 : Chain :=
  ⟨⟨30640905678610, 79164837199872⟩, 43, [], 43⟩

theorem line1819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30640905678610 79164837199872 :=
  path (face J) hinv route1819 (by decide +kernel)

/-- n = 3247005 (mod 8388608): B = 30642585497362 (mod 79164837199872), clock 43, endpoint 36440299865 + 94143178827 z. -/
def route1820 : Chain :=
  ⟨⟨30642585497362, 79164837199872⟩, 43, [], 43⟩

theorem line1820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30642585497362 79164837199872 :=
  path (face J) hinv route1820 (by decide +kernel)

/-- n = 3247069 (mod 8388608): B = 30643189477138 (mod 79164837199872), clock 43, endpoint 327969163073 + 847288609443 z. -/
def route1821 : Chain :=
  ⟨⟨30643189477138, 79164837199872⟩, 43, [], 43⟩

theorem line1821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30643189477138 79164837199872 :=
  path (face J) hinv route1821 (by decide +kernel)

/-- n = 3247190 (mod 8388608): B = 30644331376402 (mod 79164837199872), clock 43, endpoint 983944153910 + 2541865828329 z. -/
def route1822 : Chain :=
  ⟨⟨30644331376402, 79164837199872⟩, 43, [], 43⟩

theorem line1822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30644331376402 79164837199872 :=
  path (face J) hinv route1822 (by decide +kernel)

/-- n = 3247280 (mod 8388608): B = 30645180722962 (mod 79164837199872), clock 43, endpoint 36443386118 + 94143178827 z. -/
def route1823 : Chain :=
  ⟨⟨30645180722962, 79164837199872⟩, 43, [], 43⟩

theorem line1823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30645180722962 79164837199872 :=
  path (face J) hinv route1823 (by decide +kernel)

/-- n = 3247312 (mod 8388608): B = 30645482712850 (mod 79164837199872), clock 43, endpoint 327993707207 + 847288609443 z. -/
def route1824 : Chain :=
  ⟨⟨30645482712850, 79164837199872⟩, 43, [], 43⟩

theorem line1824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30645482712850 79164837199872 :=
  path (face J) hinv route1824 (by decide +kernel)

/-- n = 3247409 (mod 8388608): B = 30646398119698 (mod 79164837199872), clock 43, endpoint 12148277951 + 31381059609 z. -/
def route1825 : Chain :=
  ⟨⟨30646398119698, 79164837199872⟩, 43, [], 43⟩

theorem line1825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30646398119698 79164837199872 :=
  path (face J) hinv route1825 (by decide +kernel)

/-- n = 3247598 (mod 8388608): B = 30648181747474 (mod 79164837199872), clock 43, endpoint 328022594543 + 847288609443 z. -/
def route1826 : Chain :=
  ⟨⟨30648181747474, 79164837199872⟩, 43, [], 43⟩

theorem line1826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30648181747474 79164837199872 :=
  path (face J) hinv route1826 (by decide +kernel)

/-- n = 3248142 (mod 8388608): B = 30653315575570 (mod 79164837199872), clock 43, endpoint 109359180362 + 282429536481 z. -/
def route1827 : Chain :=
  ⟨⟨30653315575570, 79164837199872⟩, 43, [], 43⟩

theorem line1827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30653315575570 79164837199872 :=
  path (face J) hinv route1827 (by decide +kernel)

/-- n = 3248185 (mod 8388608): B = 30653721374482 (mod 79164837199872), clock 43, endpoint 36453542699 + 94143178827 z. -/
def route1828 : Chain :=
  ⟨⟨30653721374482, 79164837199872⟩, 43, [], 43⟩

theorem line1828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30653721374482 79164837199872 :=
  path (face J) hinv route1828 (by decide +kernel)

/-- n = 3248619 (mod 8388608): B = 30657817112338 (mod 79164837199872), clock 43, endpoint 109375240106 + 282429536481 z. -/
def route1829 : Chain :=
  ⟨⟨30657817112338, 79164837199872⟩, 43, [], 43⟩

theorem line1829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30657817112338 79164837199872 :=
  path (face J) hinv route1829 (by decide +kernel)

/-- n = 3248688 (mod 8388608): B = 30658468278034 (mod 79164837199872), clock 43, endpoint 109377563213 + 282429536481 z. -/
def route1830 : Chain :=
  ⟨⟨30658468278034, 79164837199872⟩, 43, [], 43⟩

theorem line1830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30658468278034 79164837199872 :=
  path (face J) hinv route1830 (by decide +kernel)

/-- n = 3248695 (mod 8388608): B = 30658534338322 (mod 79164837199872), clock 43, endpoint 12153088766 + 31381059609 z. -/
def route1831 : Chain :=
  ⟨⟨30658534338322, 79164837199872⟩, 43, [], 43⟩

theorem line1831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30658534338322 79164837199872 :=
  path (face J) hinv route1831 (by decide +kernel)

/-- n = 3249006 (mod 8388608): B = 30661469302546 (mod 79164837199872), clock 43, endpoint 328164809123 + 847288609443 z. -/
def route1832 : Chain :=
  ⟨⟨30661469302546, 79164837199872⟩, 43, [], 43⟩

theorem line1832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30661469302546 79164837199872 :=
  path (face J) hinv route1832 (by decide +kernel)

/-- n = 3249604 (mod 8388608): B = 30667112738578 (mod 79164837199872), clock 43, endpoint 109408403306 + 282429536481 z. -/
def route1833 : Chain :=
  ⟨⟨30667112738578, 79164837199872⟩, 43, [], 43⟩

theorem line1833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30667112738578 79164837199872 :=
  path (face J) hinv route1833 (by decide +kernel)

/-- n = 3249691 (mod 8388608): B = 30667933773586 (mod 79164837199872), clock 43, endpoint 328233997325 + 847288609443 z. -/
def route1834 : Chain :=
  ⟨⟨30667933773586, 79164837199872⟩, 43, [], 43⟩

theorem line1834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30667933773586 79164837199872 :=
  path (face J) hinv route1834 (by decide +kernel)

/-- n = 3249821 (mod 8388608): B = 30669160607506 (mod 79164837199872), clock 43, endpoint 12157301036 + 31381059609 z. -/
def route1835 : Chain :=
  ⟨⟨30669160607506, 79164837199872⟩, 43, [], 43⟩

theorem line1835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30669160607506 79164837199872 :=
  path (face J) hinv route1835 (by decide +kernel)

/-- n = 3250115 (mod 8388608): B = 30671935139602 (mod 79164837199872), clock 43, endpoint 109425607769 + 282429536481 z. -/
def route1836 : Chain :=
  ⟨⟨30671935139602, 79164837199872⟩, 43, [], 43⟩

theorem line1836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30671935139602 79164837199872 :=
  path (face J) hinv route1836 (by decide +kernel)

/-- n = 3250579 (mod 8388608): B = 30676313992978 (mod 79164837199872), clock 43, endpoint 109441229825 + 282429536481 z. -/
def route1837 : Chain :=
  ⟨⟨30676313992978, 79164837199872⟩, 43, [], 43⟩

theorem line1837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30676313992978 79164837199872 :=
  path (face J) hinv route1837 (by decide +kernel)

/-- n = 3250892 (mod 8388608): B = 30679267831570 (mod 79164837199872), clock 43, endpoint 109451767979 + 282429536481 z. -/
def route1838 : Chain :=
  ⟨⟨30679267831570, 79164837199872⟩, 43, [], 43⟩

theorem line1838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30679267831570 79164837199872 :=
  path (face J) hinv route1838 (by decide +kernel)

/-- n = 3250898 (mod 8388608): B = 30679324454674 (mod 79164837199872), clock 43, endpoint 328355909966 + 847288609443 z. -/
def route1839 : Chain :=
  ⟨⟨30679324454674, 79164837199872⟩, 43, [], 43⟩

theorem line1839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30679324454674 79164837199872 :=
  path (face J) hinv route1839 (by decide +kernel)

/-- n = 3251176 (mod 8388608): B = 30681947991826 (mod 79164837199872), clock 43, endpoint 328383989264 + 847288609443 z. -/
def route1840 : Chain :=
  ⟨⟨30681947991826, 79164837199872⟩, 43, [], 43⟩

theorem line1840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30681947991826 79164837199872 :=
  path (face J) hinv route1840 (by decide +kernel)

/-- n = 3251310 (mod 8388608): B = 30683212574482 (mod 79164837199872), clock 43, endpoint 109465841297 + 282429536481 z. -/
def route1841 : Chain :=
  ⟨⟨30683212574482, 79164837199872⟩, 43, [], 43⟩

theorem line1841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30683212574482 79164837199872 :=
  path (face J) hinv route1841 (by decide +kernel)

/-- n = 3251625 (mod 8388608): B = 30686185287442 (mod 79164837199872), clock 43, endpoint 4054683215 + 10460353203 z. -/
def route1842 : Chain :=
  ⟨⟨30686185287442, 79164837199872⟩, 43, [], 43⟩

theorem line1842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30686185287442 79164837199872 :=
  path (face J) hinv route1842 (by decide +kernel)

/-- n = 3252188 (mod 8388608): B = 30691498422034 (mod 79164837199872), clock 43, endpoint 36498467333 + 94143178827 z. -/
def route1843 : Chain :=
  ⟨⟨30691498422034, 79164837199872⟩, 43, [], 43⟩

theorem line1843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30691498422034 79164837199872 :=
  path (face J) hinv route1843 (by decide +kernel)

/-- n = 3252919 (mod 8388608): B = 30698397003538 (mod 79164837199872), clock 43, endpoint 36506671157 + 94143178827 z. -/
def route1844 : Chain :=
  ⟨⟨30698397003538, 79164837199872⟩, 43, [], 43⟩

theorem line1844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30698397003538 79164837199872 :=
  path (face J) hinv route1844 (by decide +kernel)

/-- n = 3252946 (mod 8388608): B = 30698651807506 (mod 79164837199872), clock 43, endpoint 109520922512 + 282429536481 z. -/
def route1845 : Chain :=
  ⟨⟨30698651807506, 79164837199872⟩, 43, [], 43⟩

theorem line1845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30698651807506 79164837199872 :=
  path (face J) hinv route1845 (by decide +kernel)

/-- n = 3252980 (mod 8388608): B = 30698972671762 (mod 79164837199872), clock 43, endpoint 985698605081 + 2541865828329 z. -/
def route1846 : Chain :=
  ⟨⟨30698972671762, 79164837199872⟩, 43, [], 43⟩

theorem line1846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30698972671762 79164837199872 :=
  path (face J) hinv route1846 (by decide +kernel)

/-- n = 3253325 (mod 8388608): B = 30702228500242 (mod 79164837199872), clock 43, endpoint 4056803066 + 10460353203 z. -/
def route1847 : Chain :=
  ⟨⟨30702228500242, 79164837199872⟩, 43, [], 43⟩

theorem line1847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30702228500242 79164837199872 :=
  path (face J) hinv route1847 (by decide +kernel)

/-- n = 3253326 (mod 8388608): B = 30702237937426 (mod 79164837199872), clock 43, endpoint 12170412938 + 31381059609 z. -/
def route1848 : Chain :=
  ⟨⟨30702237937426, 79164837199872⟩, 43, [], 43⟩

theorem line1848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30702237937426 79164837199872 :=
  path (face J) hinv route1848 (by decide +kernel)

/-- n = 3253442 (mod 8388608): B = 30703332650770 (mod 79164837199872), clock 43, endpoint 36512540651 + 94143178827 z. -/
def route1849 : Chain :=
  ⟨⟨30703332650770, 79164837199872⟩, 43, [], 43⟩

theorem line1849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30703332650770 79164837199872 :=
  path (face J) hinv route1849 (by decide +kernel)

/-- n = 3253666 (mod 8388608): B = 30705446579986 (mod 79164837199872), clock 43, endpoint 109545163634 + 282429536481 z. -/
def route1850 : Chain :=
  ⟨⟨30705446579986, 79164837199872⟩, 43, [], 43⟩

theorem line1850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30705446579986 79164837199872 :=
  path (face J) hinv route1850 (by decide +kernel)

/-- n = 3253686 (mod 8388608): B = 30705635323666 (mod 79164837199872), clock 43, endpoint 36515279000 + 94143178827 z. -/
def route1851 : Chain :=
  ⟨⟨30705635323666, 79164837199872⟩, 43, [], 43⟩

theorem line1851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30705635323666 79164837199872 :=
  path (face J) hinv route1851 (by decide +kernel)

/-- n = 3253929 (mod 8388608): B = 30707928559378 (mod 79164837199872), clock 43, endpoint 36518006126 + 94143178827 z. -/
def route1852 : Chain :=
  ⟨⟨30707928559378, 79164837199872⟩, 43, [], 43⟩

theorem line1852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30707928559378 79164837199872 :=
  path (face J) hinv route1852 (by decide +kernel)

/-- n = 3254281 (mod 8388608): B = 30711250448146 (mod 79164837199872), clock 43, endpoint 36521956532 + 94143178827 z. -/
def route1853 : Chain :=
  ⟨⟨30711250448146, 79164837199872⟩, 43, [], 43⟩

theorem line1853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30711250448146 79164837199872 :=
  path (face J) hinv route1853 (by decide +kernel)

/-- n = 3254305 (mod 8388608): B = 30711476940562 (mod 79164837199872), clock 43, endpoint 328700032886 + 847288609443 z. -/
def route1854 : Chain :=
  ⟨⟨30711476940562, 79164837199872⟩, 43, [], 43⟩

theorem line1854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30711476940562 79164837199872 :=
  path (face J) hinv route1854 (by decide +kernel)

/-- n = 3254463 (mod 8388608): B = 30712968015634 (mod 79164837199872), clock 43, endpoint 36523999070 + 94143178827 z. -/
def route1855 : Chain :=
  ⟨⟨30712968015634, 79164837199872⟩, 43, [], 43⟩

theorem line1855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30712968015634 79164837199872 :=
  path (face J) hinv route1855 (by decide +kernel)

/-- n = 3254701 (mod 8388608): B = 30715214065426 (mod 79164837199872), clock 43, endpoint 36526670084 + 94143178827 z. -/
def route1856 : Chain :=
  ⟨⟨30715214065426, 79164837199872⟩, 43, [], 43⟩

theorem line1856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30715214065426 79164837199872 :=
  path (face J) hinv route1856 (by decide +kernel)

/-- n = 3254873 (mod 8388608): B = 30716837261074 (mod 79164837199872), clock 43, endpoint 36528600395 + 94143178827 z. -/
def route1857 : Chain :=
  ⟨⟨30716837261074, 79164837199872⟩, 43, [], 43⟩

theorem line1857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30716837261074 79164837199872 :=
  path (face J) hinv route1857 (by decide +kernel)

/-- n = 3255659 (mod 8388608): B = 30724254887698 (mod 79164837199872), clock 43, endpoint 12179140490 + 31381059609 z. -/
def route1858 : Chain :=
  ⟨⟨30724254887698, 79164837199872⟩, 43, [], 43⟩

theorem line1858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30724254887698 79164837199872 :=
  path (face J) hinv route1858 (by decide +kernel)

/-- n = 3255739 (mod 8388608): B = 30725009862418 (mod 79164837199872), clock 43, endpoint 36538319288 + 94143178827 z. -/
def route1859 : Chain :=
  ⟨⟨30725009862418, 79164837199872⟩, 43, [], 43⟩

theorem line1859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30725009862418 79164837199872 :=
  path (face J) hinv route1859 (by decide +kernel)

/-- n = 3255966 (mod 8388608): B = 30727152103186 (mod 79164837199872), clock 43, endpoint 986603404943 + 2541865828329 z. -/
def route1860 : Chain :=
  ⟨⟨30727152103186, 79164837199872⟩, 43, [], 43⟩

theorem line1860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30727152103186 79164837199872 :=
  path (face J) hinv route1860 (by decide +kernel)

/-- n = 3256030 (mod 8388608): B = 30727756082962 (mod 79164837199872), clock 43, endpoint 328874265947 + 847288609443 z. -/
def route1861 : Chain :=
  ⟨⟨30727756082962, 79164837199872⟩, 43, [], 43⟩

theorem line1861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30727756082962 79164837199872 :=
  path (face J) hinv route1861 (by decide +kernel)

/-- n = 3256159 (mod 8388608): B = 30728973479698 (mod 79164837199872), clock 43, endpoint 36543032840 + 94143178827 z. -/
def route1862 : Chain :=
  ⟨⟨30728973479698, 79164837199872⟩, 43, [], 43⟩

theorem line1862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30728973479698 79164837199872 :=
  path (face J) hinv route1862 (by decide +kernel)

/-- n = 3256409 (mod 8388608): B = 30731332775698 (mod 79164837199872), clock 43, endpoint 12181946177 + 31381059609 z. -/
def route1863 : Chain :=
  ⟨⟨30731332775698, 79164837199872⟩, 43, [], 43⟩

theorem line1863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30731332775698 79164837199872 :=
  path (face J) hinv route1863 (by decide +kernel)

/-- n = 3256477 (mod 8388608): B = 30731974504210 (mod 79164837199872), clock 43, endpoint 36546601673 + 94143178827 z. -/
def route1864 : Chain :=
  ⟨⟨30731974504210, 79164837199872⟩, 43, [], 43⟩

theorem line1864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30731974504210 79164837199872 :=
  path (face J) hinv route1864 (by decide +kernel)

/-- n = 3257166 (mod 8388608): B = 30738476723986 (mod 79164837199872), clock 43, endpoint 36554334140 + 94143178827 z. -/
def route1865 : Chain :=
  ⟨⟨30738476723986, 79164837199872⟩, 43, [], 43⟩

theorem line1865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30738476723986 79164837199872 :=
  path (face J) hinv route1865 (by decide +kernel)

/-- n = 3257193 (mod 8388608): B = 30738731527954 (mod 79164837199872), clock 43, endpoint 12184879052 + 31381059609 z. -/
def route1866 : Chain :=
  ⟨⟨30738731527954, 79164837199872⟩, 43, [], 43⟩

theorem line1866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30738731527954 79164837199872 :=
  path (face J) hinv route1866 (by decide +kernel)

/-- n = 3257231 (mod 8388608): B = 30739090140946 (mod 79164837199872), clock 43, endpoint 12185021207 + 31381059609 z. -/
def route1867 : Chain :=
  ⟨⟨30739090140946, 79164837199872⟩, 43, [], 43⟩

theorem line1867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30739090140946 79164837199872 :=
  path (face J) hinv route1867 (by decide +kernel)

/-- n = 3257531 (mod 8388608): B = 30741921296146 (mod 79164837199872), clock 43, endpoint 109675291322 + 282429536481 z. -/
def route1868 : Chain :=
  ⟨⟨30741921296146, 79164837199872⟩, 43, [], 43⟩

theorem line1868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30741921296146 79164837199872 :=
  path (face J) hinv route1868 (by decide +kernel)

/-- n = 3257558 (mod 8388608): B = 30742176100114 (mod 79164837199872), clock 43, endpoint 329028601088 + 847288609443 z. -/
def route1869 : Chain :=
  ⟨⟨30742176100114, 79164837199872⟩, 43, [], 43⟩

theorem line1869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30742176100114 79164837199872 :=
  path (face J) hinv route1869 (by decide +kernel)

/-- n = 3257585 (mod 8388608): B = 30742430904082 (mod 79164837199872), clock 43, endpoint 36559036469 + 94143178827 z. -/
def route1870 : Chain :=
  ⟨⟨30742430904082, 79164837199872⟩, 43, [], 43⟩

theorem line1870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30742430904082 79164837199872 :=
  path (face J) hinv route1870 (by decide +kernel)

/-- n = 3257747 (mod 8388608): B = 30743959727890 (mod 79164837199872), clock 43, endpoint 12186951518 + 31381059609 z. -/
def route1871 : Chain :=
  ⟨⟨30743959727890, 79164837199872⟩, 43, [], 43⟩

theorem line1871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30743959727890 79164837199872 :=
  path (face J) hinv route1871 (by decide +kernel)

/-- n = 3257833 (mod 8388608): B = 30744771325714 (mod 79164837199872), clock 43, endpoint 36561819710 + 94143178827 z. -/
def route1872 : Chain :=
  ⟨⟨30744771325714, 79164837199872⟩, 43, [], 43⟩

theorem line1872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30744771325714 79164837199872 :=
  path (face J) hinv route1872 (by decide +kernel)

/-- n = 3257878 (mod 8388608): B = 30745195998994 (mod 79164837199872), clock 43, endpoint 109686974195 + 282429536481 z. -/
def route1873 : Chain :=
  ⟨⟨30745195998994, 79164837199872⟩, 43, [], 43⟩

theorem line1873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30745195998994 79164837199872 :=
  path (face J) hinv route1873 (by decide +kernel)

/-- n = 3258307 (mod 8388608): B = 30749244550930 (mod 79164837199872), clock 43, endpoint 109701417863 + 282429536481 z. -/
def route1874 : Chain :=
  ⟨⟨30749244550930, 79164837199872⟩, 43, [], 43⟩

theorem line1874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30749244550930 79164837199872 :=
  path (face J) hinv route1874 (by decide +kernel)

/-- n = 3258419 (mod 8388608): B = 30750301515538 (mod 79164837199872), clock 43, endpoint 36568396235 + 94143178827 z. -/
def route1875 : Chain :=
  ⟨⟨30750301515538, 79164837199872⟩, 43, [], 43⟩

theorem line1875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30750301515538 79164837199872 :=
  path (face J) hinv route1875 (by decide +kernel)

/-- n = 3259131 (mod 8388608): B = 30757020790546 (mod 79164837199872), clock 43, endpoint 109729160480 + 282429536481 z. -/
def route1876 : Chain :=
  ⟨⟨30757020790546, 79164837199872⟩, 43, [], 43⟩

theorem line1876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30757020790546 79164837199872 :=
  path (face J) hinv route1876 (by decide +kernel)

/-- n = 3259568 (mod 8388608): B = 30761144839954 (mod 79164837199872), clock 43, endpoint 36581291165 + 94143178827 z. -/
def route1877 : Chain :=
  ⟨⟨30761144839954, 79164837199872⟩, 43, [], 43⟩

theorem line1877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30761144839954 79164837199872 :=
  path (face J) hinv route1877 (by decide +kernel)

/-- n = 3259593 (mod 8388608): B = 30761380769554 (mod 79164837199872), clock 43, endpoint 12193857245 + 31381059609 z. -/
def route1878 : Chain :=
  ⟨⟨30761380769554, 79164837199872⟩, 43, [], 43⟩

theorem line1878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30761380769554 79164837199872 :=
  path (face J) hinv route1878 (by decide +kernel)

/-- n = 3259657 (mod 8388608): B = 30761984749330 (mod 79164837199872), clock 43, endpoint 109746869969 + 282429536481 z. -/
def route1879 : Chain :=
  ⟨⟨30761984749330, 79164837199872⟩, 43, [], 43⟩

theorem line1879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30761984749330 79164837199872 :=
  path (face J) hinv route1879 (by decide +kernel)

/-- n = 3259883 (mod 8388608): B = 30764117552914 (mod 79164837199872), clock 43, endpoint 36584826329 + 94143178827 z. -/
def route1880 : Chain :=
  ⟨⟨30764117552914, 79164837199872⟩, 43, [], 43⟩

theorem line1880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30764117552914 79164837199872 :=
  path (face J) hinv route1880 (by decide +kernel)

/-- n = 3260315 (mod 8388608): B = 30768194416402 (mod 79164837199872), clock 43, endpoint 109769023658 + 282429536481 z. -/
def route1881 : Chain :=
  ⟨⟨30768194416402, 79164837199872⟩, 43, [], 43⟩

theorem line1881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30768194416402 79164837199872 :=
  path (face J) hinv route1881 (by decide +kernel)

/-- n = 3260545 (mod 8388608): B = 30770364968722 (mod 79164837199872), clock 43, endpoint 329330302058 + 847288609443 z. -/
def route1882 : Chain :=
  ⟨⟨30770364968722, 79164837199872⟩, 43, [], 43⟩

theorem line1882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30770364968722 79164837199872 :=
  path (face J) hinv route1882 (by decide +kernel)

/-- n = 3260691 (mod 8388608): B = 30771742797586 (mod 79164837199872), clock 43, endpoint 329345048729 + 847288609443 z. -/
def route1883 : Chain :=
  ⟨⟨30771742797586, 79164837199872⟩, 43, [], 43⟩

theorem line1883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30771742797586 79164837199872 :=
  path (face J) hinv route1883 (by decide +kernel)

/-- n = 3260907 (mod 8388608): B = 30773781229330 (mod 79164837199872), clock 43, endpoint 109788955247 + 282429536481 z. -/
def route1884 : Chain :=
  ⟨⟨30773781229330, 79164837199872⟩, 43, [], 43⟩

theorem line1884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30773781229330 79164837199872 :=
  path (face J) hinv route1884 (by decide +kernel)

/-- n = 3261184 (mod 8388608): B = 30776395329298 (mod 79164837199872), clock 43, endpoint 988184532098 + 2541865828329 z. -/
def route1885 : Chain :=
  ⟨⟨30776395329298, 79164837199872⟩, 43, [], 43⟩

theorem line1885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30776395329298 79164837199872 :=
  path (face J) hinv route1885 (by decide +kernel)

/-- n = 3261951 (mod 8388608): B = 30783633649426 (mod 79164837199872), clock 43, endpoint 109824104873 + 282429536481 z. -/
def route1886 : Chain :=
  ⟨⟨30783633649426, 79164837199872⟩, 43, [], 43⟩

theorem line1886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30783633649426 79164837199872 :=
  path (face J) hinv route1886 (by decide +kernel)

/-- n = 3262652 (mod 8388608): B = 30790249115410 (mod 79164837199872), clock 43, endpoint 329543118893 + 847288609443 z. -/
def route1887 : Chain :=
  ⟨⟨30790249115410, 79164837199872⟩, 43, [], 43⟩

theorem line1887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30790249115410 79164837199872 :=
  path (face J) hinv route1887 (by decide +kernel)

/-- n = 3262945 (mod 8388608): B = 30793014210322 (mod 79164837199872), clock 43, endpoint 36619190363 + 94143178827 z. -/
def route1888 : Chain :=
  ⟨⟨30793014210322, 79164837199872⟩, 43, [], 43⟩

theorem line1888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30793014210322 79164837199872 :=
  path (face J) hinv route1888 (by decide +kernel)

/-- n = 3262995 (mod 8388608): B = 30793486069522 (mod 79164837199872), clock 43, endpoint 109859254499 + 282429536481 z. -/
def route1889 : Chain :=
  ⟨⟨30793486069522, 79164837199872⟩, 43, [], 43⟩

theorem line1889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30793486069522 79164837199872 :=
  path (face J) hinv route1889 (by decide +kernel)

/-- n = 3263223 (mod 8388608): B = 30795637747474 (mod 79164837199872), clock 43, endpoint 36622310285 + 94143178827 z. -/
def route1890 : Chain :=
  ⟨⟨30795637747474, 79164837199872⟩, 43, [], 43⟩

theorem line1890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30795637747474 79164837199872 :=
  path (face J) hinv route1890 (by decide +kernel)

/-- n = 3263502 (mod 8388608): B = 30798270721810 (mod 79164837199872), clock 43, endpoint 36625441430 + 94143178827 z. -/
def route1891 : Chain :=
  ⟨⟨30798270721810, 79164837199872⟩, 43, [], 43⟩

theorem line1891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30798270721810 79164837199872 :=
  path (face J) hinv route1891 (by decide +kernel)

/-- n = 3263699 (mod 8388608): B = 30800129847058 (mod 79164837199872), clock 43, endpoint 12209217437 + 31381059609 z. -/
def route1892 : Chain :=
  ⟨⟨30800129847058, 79164837199872⟩, 43, [], 43⟩

theorem line1892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30800129847058 79164837199872 :=
  path (face J) hinv route1892 (by decide +kernel)

/-- n = 3263940 (mod 8388608): B = 30802404208402 (mod 79164837199872), clock 43, endpoint 329673212912 + 847288609443 z. -/
def route1893 : Chain :=
  ⟨⟨30802404208402, 79164837199872⟩, 43, [], 43⟩

theorem line1893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30802404208402 79164837199872 :=
  path (face J) hinv route1893 (by decide +kernel)

/-- n = 3264078 (mod 8388608): B = 30803706539794 (mod 79164837199872), clock 43, endpoint 109895717189 + 282429536481 z. -/
def route1894 : Chain :=
  ⟨⟨30803706539794, 79164837199872⟩, 43, [], 43⟩

theorem line1894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30803706539794 79164837199872 :=
  path (face J) hinv route1894 (by decide +kernel)

/-- n = 3264144 (mod 8388608): B = 30804329393938 (mod 79164837199872), clock 43, endpoint 109897939289 + 282429536481 z. -/
def route1895 : Chain :=
  ⟨⟨30804329393938, 79164837199872⟩, 43, [], 43⟩

theorem line1895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30804329393938 79164837199872 :=
  path (face J) hinv route1895 (by decide +kernel)

/-- n = 3264686 (mod 8388608): B = 30809444347666 (mod 79164837199872), clock 43, endpoint 36638729156 + 94143178827 z. -/
def route1896 : Chain :=
  ⟨⟨30809444347666, 79164837199872⟩, 43, [], 43⟩

theorem line1896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30809444347666 79164837199872 :=
  path (face J) hinv route1896 (by decide +kernel)

/-- n = 3264707 (mod 8388608): B = 30809642528530 (mod 79164837199872), clock 43, endpoint 329750683496 + 847288609443 z. -/
def route1897 : Chain :=
  ⟨⟨30809642528530, 79164837199872⟩, 43, [], 43⟩

theorem line1897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30809642528530 79164837199872 :=
  path (face J) hinv route1897 (by decide +kernel)

/-- n = 3264737 (mod 8388608): B = 30809925644050 (mod 79164837199872), clock 43, endpoint 109917904547 + 282429536481 z. -/
def route1898 : Chain :=
  ⟨⟨30809925644050, 79164837199872⟩, 43, [], 43⟩

theorem line1898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30809925644050 79164837199872 :=
  path (face J) hinv route1898 (by decide +kernel)

/-- n = 3264896 (mod 8388608): B = 30811426156306 (mod 79164837199872), clock 43, endpoint 36641085932 + 94143178827 z. -/
def route1899 : Chain :=
  ⟨⟨30811426156306, 79164837199872⟩, 43, [], 43⟩

theorem line1899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30811426156306 79164837199872 :=
  path (face J) hinv route1899 (by decide +kernel)

/-- n = 3265326 (mod 8388608): B = 30815484145426 (mod 79164837199872), clock 43, endpoint 329813205389 + 847288609443 z. -/
def route1900 : Chain :=
  ⟨⟨30815484145426, 79164837199872⟩, 43, [], 43⟩

theorem line1900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30815484145426 79164837199872 :=
  path (face J) hinv route1900 (by decide +kernel)

/-- n = 3265340 (mod 8388608): B = 30815616266002 (mod 79164837199872), clock 43, endpoint 329814619454 + 847288609443 z. -/
def route1901 : Chain :=
  ⟨⟨30815616266002, 79164837199872⟩, 43, [], 43⟩

theorem line1901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30815616266002 79164837199872 :=
  path (face J) hinv route1901 (by decide +kernel)

/-- n = 3265547 (mod 8388608): B = 30817569763090 (mod 79164837199872), clock 43, endpoint 4072043549 + 10460353203 z. -/
def route1902 : Chain :=
  ⟨⟨30817569763090, 79164837199872⟩, 43, [], 43⟩

theorem line1902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30817569763090 79164837199872 :=
  path (face J) hinv route1902 (by decide +kernel)

/-- n = 3265652 (mod 8388608): B = 30818560667410 (mod 79164837199872), clock 43, endpoint 109948710971 + 282429536481 z. -/
def route1903 : Chain :=
  ⟨⟨30818560667410, 79164837199872⟩, 43, [], 43⟩

theorem line1903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30818560667410 79164837199872 :=
  path (face J) hinv route1903 (by decide +kernel)

/-- n = 3265850 (mod 8388608): B = 30820429229842 (mod 79164837199872), clock 43, endpoint 109955377280 + 282429536481 z. -/
def route1904 : Chain :=
  ⟨⟨30820429229842, 79164837199872⟩, 43, [], 43⟩

theorem line1904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30820429229842 79164837199872 :=
  path (face J) hinv route1904 (by decide +kernel)

/-- n = 3266070 (mod 8388608): B = 30822505410322 (mod 79164837199872), clock 43, endpoint 109962784289 + 282429536481 z. -/
def route1905 : Chain :=
  ⟨⟨30822505410322, 79164837199872⟩, 43, [], 43⟩

theorem line1905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30822505410322 79164837199872 :=
  path (face J) hinv route1905 (by decide +kernel)

/-- n = 3267967 (mod 8388608): B = 30840407748370 (mod 79164837199872), clock 43, endpoint 330079958732 + 847288609443 z. -/
def route1906 : Chain :=
  ⟨⟨30840407748370, 79164837199872⟩, 43, [], 43⟩

theorem line1906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30840407748370 79164837199872 :=
  path (face J) hinv route1906 (by decide +kernel)

/-- n = 3268095 (mod 8388608): B = 30841615707922 (mod 79164837199872), clock 43, endpoint 330092887331 + 847288609443 z. -/
def route1907 : Chain :=
  ⟨⟨30841615707922, 79164837199872⟩, 43, [], 43⟩

theorem line1907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30841615707922 79164837199872 :=
  path (face J) hinv route1907 (by decide +kernel)

/-- n = 3268306 (mod 8388608): B = 30843606953746 (mod 79164837199872), clock 43, endpoint 36679355480 + 94143178827 z. -/
def route1908 : Chain :=
  ⟨⟨30843606953746, 79164837199872⟩, 43, [], 43⟩

theorem line1908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30843606953746 79164837199872 :=
  path (face J) hinv route1908 (by decide +kernel)

/-- n = 3269052 (mod 8388608): B = 30850647093010 (mod 79164837199872), clock 43, endpoint 110063182934 + 282429536481 z. -/
def route1909 : Chain :=
  ⟨⟨30850647093010, 79164837199872⟩, 43, [], 43⟩

theorem line1909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30850647093010 79164837199872 :=
  path (face J) hinv route1909 (by decide +kernel)

/-- n = 3269714 (mod 8388608): B = 30856894508818 (mod 79164837199872), clock 43, endpoint 110085471299 + 282429536481 z. -/
def route1910 : Chain :=
  ⟨⟨30856894508818, 79164837199872⟩, 43, [], 43⟩

theorem line1910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30856894508818 79164837199872 :=
  path (face J) hinv route1910 (by decide +kernel)

/-- n = 3269791 (mod 8388608): B = 30857621171986 (mod 79164837199872), clock 43, endpoint 12232007084 + 31381059609 z. -/
def route1911 : Chain :=
  ⟨⟨30857621171986, 79164837199872⟩, 43, [], 43⟩

theorem line1911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30857621171986 79164837199872 :=
  path (face J) hinv route1911 (by decide +kernel)

/-- n = 3269872 (mod 8388608): B = 30858385583890 (mod 79164837199872), clock 43, endpoint 36696930293 + 94143178827 z. -/
def route1912 : Chain :=
  ⟨⟨30858385583890, 79164837199872⟩, 43, [], 43⟩

theorem line1912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30858385583890 79164837199872 :=
  path (face J) hinv route1912 (by decide +kernel)

/-- n = 3269965 (mod 8388608): B = 30859263242002 (mod 79164837199872), clock 43, endpoint 1359184223 + 3486784401 z. -/
def route1913 : Chain :=
  ⟨⟨30859263242002, 79164837199872⟩, 43, [], 43⟩

theorem line1913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30859263242002 79164837199872 :=
  path (face J) hinv route1913 (by decide +kernel)

/-- n = 3270013 (mod 8388608): B = 30859716226834 (mod 79164837199872), clock 43, endpoint 36698512700 + 94143178827 z. -/
def route1914 : Chain :=
  ⟨⟨30859716226834, 79164837199872⟩, 43, [], 43⟩

theorem line1914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30859716226834 79164837199872 :=
  path (face J) hinv route1914 (by decide +kernel)

/-- n = 3270130 (mod 8388608): B = 30860820377362 (mod 79164837199872), clock 43, endpoint 330298431839 + 847288609443 z. -/
def route1915 : Chain :=
  ⟨⟨30860820377362, 79164837199872⟩, 43, [], 43⟩

theorem line1915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30860820377362 79164837199872 :=
  path (face J) hinv route1915 (by decide +kernel)

/-- n = 3270678 (mod 8388608): B = 30865991954194 (mod 79164837199872), clock 43, endpoint 330353782400 + 847288609443 z. -/
def route1916 : Chain :=
  ⟨⟨30865991954194, 79164837199872⟩, 43, [], 43⟩

theorem line1916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30865991954194 79164837199872 :=
  path (face J) hinv route1916 (by decide +kernel)

/-- n = 3270844 (mod 8388608): B = 30867558526738 (mod 79164837199872), clock 43, endpoint 2973334942577 + 7625597484987 z. -/
def route1917 : Chain :=
  ⟨⟨30867558526738, 79164837199872⟩, 43, [], 43⟩

theorem line1917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30867558526738 79164837199872 :=
  path (face J) hinv route1917 (by decide +kernel)

/-- n = 3270989 (mod 8388608): B = 30868926918418 (mod 79164837199872), clock 43, endpoint 4078829567 + 10460353203 z. -/
def route1918 : Chain :=
  ⟨⟨30868926918418, 79164837199872⟩, 43, [], 43⟩

theorem line1918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30868926918418 79164837199872 :=
  path (face J) hinv route1918 (by decide +kernel)

/-- n = 3271123 (mod 8388608): B = 30870191501074 (mod 79164837199872), clock 43, endpoint 330398729480 + 847288609443 z. -/
def route1919 : Chain :=
  ⟨⟨30870191501074, 79164837199872⟩, 43, [], 43⟩

theorem line1919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30870191501074 79164837199872 :=
  path (face J) hinv route1919 (by decide +kernel)

/-- n = 3271315 (mod 8388608): B = 30872003440402 (mod 79164837199872), clock 43, endpoint 110139374126 + 282429536481 z. -/
def route1920 : Chain :=
  ⟨⟨30872003440402, 79164837199872⟩, 43, [], 43⟩

theorem line1920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30872003440402 79164837199872 :=
  path (face J) hinv route1920 (by decide +kernel)

/-- n = 3271698 (mod 8388608): B = 30875617881874 (mod 79164837199872), clock 43, endpoint 991370421506 + 2541865828329 z. -/
def route1921 : Chain :=
  ⟨⟨30875617881874, 79164837199872⟩, 43, [], 43⟩

theorem line1921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30875617881874 79164837199872 :=
  path (face J) hinv route1921 (by decide +kernel)

/-- n = 3271850 (mod 8388608): B = 30877052333842 (mod 79164837199872), clock 43, endpoint 12239709626 + 31381059609 z. -/
def route1922 : Chain :=
  ⟨⟨30877052333842, 79164837199872⟩, 43, [], 43⟩

theorem line1922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30877052333842 79164837199872 :=
  path (face J) hinv route1922 (by decide +kernel)

/-- n = 3271965 (mod 8388608): B = 30878137610002 (mod 79164837199872), clock 43, endpoint 36720419492 + 94143178827 z. -/
def route1923 : Chain :=
  ⟨⟨30878137610002, 79164837199872⟩, 43, [], 43⟩

theorem line1923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30878137610002 79164837199872 :=
  path (face J) hinv route1923 (by decide +kernel)

/-- n = 3272510 (mod 8388608): B = 30883280875282 (mod 79164837199872), clock 43, endpoint 110179607654 + 282429536481 z. -/
def route1924 : Chain :=
  ⟨⟨30883280875282, 79164837199872⟩, 43, [], 43⟩

theorem line1924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30883280875282 79164837199872 :=
  path (face J) hinv route1924 (by decide +kernel)

/-- n = 3272833 (mod 8388608): B = 30886329085714 (mod 79164837199872), clock 43, endpoint 12243386945 + 31381059609 z. -/
def route1925 : Chain :=
  ⟨⟨30886329085714, 79164837199872⟩, 43, [], 43⟩

theorem line1925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30886329085714 79164837199872 :=
  path (face J) hinv route1925 (by decide +kernel)

/-- n = 3272880 (mod 8388608): B = 30886772633362 (mod 79164837199872), clock 43, endpoint 330576194690 + 847288609443 z. -/
def route1926 : Chain :=
  ⟨⟨30886772633362, 79164837199872⟩, 43, [], 43⟩

theorem line1926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30886772633362 79164837199872 :=
  path (face J) hinv route1926 (by decide +kernel)

/-- n = 3273249 (mod 8388608): B = 30890254954258 (mod 79164837199872), clock 43, endpoint 36734829491 + 94143178827 z. -/
def route1927 : Chain :=
  ⟨⟨30890254954258, 79164837199872⟩, 43, [], 43⟩

theorem line1927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30890254954258 79164837199872 :=
  path (face J) hinv route1927 (by decide +kernel)

/-- n = 3273343 (mod 8388608): B = 30891142049554 (mod 79164837199872), clock 43, endpoint 12245294810 + 31381059609 z. -/
def route1928 : Chain :=
  ⟨⟨30891142049554, 79164837199872⟩, 43, [], 43⟩

theorem line1928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30891142049554 79164837199872 :=
  path (face J) hinv route1928 (by decide +kernel)

/-- n = 3273544 (mod 8388608): B = 30893038923538 (mod 79164837199872), clock 43, endpoint 110214420599 + 282429536481 z. -/
def route1929 : Chain :=
  ⟨⟨30893038923538, 79164837199872⟩, 43, [], 43⟩

theorem line1929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30893038923538 79164837199872 :=
  path (face J) hinv route1929 (by decide +kernel)

/-- n = 3273595 (mod 8388608): B = 30893520219922 (mod 79164837199872), clock 43, endpoint 330648413033 + 847288609443 z. -/
def route1930 : Chain :=
  ⟨⟨30893520219922, 79164837199872⟩, 43, [], 43⟩

theorem line1930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30893520219922 79164837199872 :=
  path (face J) hinv route1930 (by decide +kernel)

/-- n = 3273716 (mod 8388608): B = 30894662119186 (mod 79164837199872), clock 43, endpoint 991981903790 + 2541865828329 z. -/
def route1931 : Chain :=
  ⟨⟨30894662119186, 79164837199872⟩, 43, [], 43⟩

theorem line1931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30894662119186 79164837199872 :=
  path (face J) hinv route1931 (by decide +kernel)

/-- n = 3274135 (mod 8388608): B = 30898616299282 (mod 79164837199872), clock 43, endpoint 110234318519 + 282429536481 z. -/
def route1932 : Chain :=
  ⟨⟨30898616299282, 79164837199872⟩, 43, [], 43⟩

theorem line1932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30898616299282 79164837199872 :=
  path (face J) hinv route1932 (by decide +kernel)

/-- n = 3274538 (mod 8388608): B = 30902419484434 (mod 79164837199872), clock 43, endpoint 36749295605 + 94143178827 z. -/
def route1933 : Chain :=
  ⟨⟨30902419484434, 79164837199872⟩, 43, [], 43⟩

theorem line1933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30902419484434 79164837199872 :=
  path (face J) hinv route1933 (by decide +kernel)

/-- n = 3274599 (mod 8388608): B = 30902995152658 (mod 79164837199872), clock 43, endpoint 4083331133 + 10460353203 z. -/
def route1934 : Chain :=
  ⟨⟨30902995152658, 79164837199872⟩, 43, [], 43⟩

theorem line1934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30902995152658 79164837199872 :=
  path (face J) hinv route1934 (by decide +kernel)

/-- n = 3275094 (mod 8388608): B = 30907666558738 (mod 79164837199872), clock 43, endpoint 36755535449 + 94143178827 z. -/
def route1935 : Chain :=
  ⟨⟨30907666558738, 79164837199872⟩, 43, [], 43⟩

theorem line1935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30907666558738 79164837199872 :=
  path (face J) hinv route1935 (by decide +kernel)

/-- n = 3275999 (mod 8388608): B = 30916207210258 (mod 79164837199872), clock 43, endpoint 36765692030 + 94143178827 z. -/
def route1936 : Chain :=
  ⟨⟨30916207210258, 79164837199872⟩, 43, [], 43⟩

theorem line1936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30916207210258 79164837199872 :=
  path (face J) hinv route1936 (by decide +kernel)

/-- n = 3276084 (mod 8388608): B = 30917009370898 (mod 79164837199872), clock 43, endpoint 110299937888 + 282429536481 z. -/
def route1937 : Chain :=
  ⟨⟨30917009370898, 79164837199872⟩, 43, [], 43⟩

theorem line1937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30917009370898 79164837199872 :=
  path (face J) hinv route1937 (by decide +kernel)

/-- n = 3276127 (mod 8388608): B = 30917415169810 (mod 79164837199872), clock 43, endpoint 4085236505 + 10460353203 z. -/
def route1938 : Chain :=
  ⟨⟨30917415169810, 79164837199872⟩, 43, [], 43⟩

theorem line1938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30917415169810 79164837199872 :=
  path (face J) hinv route1938 (by decide +kernel)

/-- n = 3276488 (mod 8388608): B = 30920821993234 (mod 79164837199872), clock 43, endpoint 36771179951 + 94143178827 z. -/
def route1939 : Chain :=
  ⟨⟨30920821993234, 79164837199872⟩, 43, [], 43⟩

theorem line1939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30920821993234 79164837199872 :=
  path (face J) hinv route1939 (by decide +kernel)

/-- n = 3276850 (mod 8388608): B = 30924238253842 (mod 79164837199872), clock 43, endpoint 110325727748 + 282429536481 z. -/
def route1940 : Chain :=
  ⟨⟨30924238253842, 79164837199872⟩, 43, [], 43⟩

theorem line1940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30924238253842 79164837199872 :=
  path (face J) hinv route1940 (by decide +kernel)

/-- n = 3276886 (mod 8388608): B = 30924577992466 (mod 79164837199872), clock 43, endpoint 110326939805 + 282429536481 z. -/
def route1941 : Chain :=
  ⟨⟨30924577992466, 79164837199872⟩, 43, [], 43⟩

theorem line1941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30924577992466 79164837199872 :=
  path (face J) hinv route1941 (by decide +kernel)

/-- n = 3276931 (mod 8388608): B = 30925002665746 (mod 79164837199872), clock 43, endpoint 110328454874 + 282429536481 z. -/
def route1942 : Chain :=
  ⟨⟨30925002665746, 79164837199872⟩, 43, [], 43⟩

theorem line1942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30925002665746 79164837199872 :=
  path (face J) hinv route1942 (by decide +kernel)

/-- n = 3277277 (mod 8388608): B = 30928267931410 (mod 79164837199872), clock 43, endpoint 12260011565 + 31381059609 z. -/
def route1943 : Chain :=
  ⟨⟨30928267931410, 79164837199872⟩, 43, [], 43⟩

theorem line1943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30928267931410 79164837199872 :=
  path (face J) hinv route1943 (by decide +kernel)

/-- n = 3277567 (mod 8388608): B = 30931004714770 (mod 79164837199872), clock 43, endpoint 36783289289 + 94143178827 z. -/
def route1944 : Chain :=
  ⟨⟨30931004714770, 79164837199872⟩, 43, [], 43⟩

theorem line1944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30931004714770 79164837199872 :=
  path (face J) hinv route1944 (by decide +kernel)

/-- n = 3278403 (mod 8388608): B = 30938894200594 (mod 79164837199872), clock 43, endpoint 993402130499 + 2541865828329 z. -/
def route1945 : Chain :=
  ⟨⟨30938894200594, 79164837199872⟩, 43, [], 43⟩

theorem line1945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30938894200594 79164837199872 :=
  path (face J) hinv route1945 (by decide +kernel)

/-- n = 3278436 (mod 8388608): B = 30939205627666 (mod 79164837199872), clock 43, endpoint 36793041851 + 94143178827 z. -/
def route1946 : Chain :=
  ⟨⟨30939205627666, 79164837199872⟩, 43, [], 43⟩

theorem line1946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30939205627666 79164837199872 :=
  path (face J) hinv route1946 (by decide +kernel)

/-- n = 3278626 (mod 8388608): B = 30940998692626 (mod 79164837199872), clock 43, endpoint 110385522515 + 282429536481 z. -/
def route1947 : Chain :=
  ⟨⟨30940998692626, 79164837199872⟩, 43, [], 43⟩

theorem line1947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30940998692626 79164837199872 :=
  path (face J) hinv route1947 (by decide +kernel)

/-- n = 3278802 (mod 8388608): B = 30942659637010 (mod 79164837199872), clock 43, endpoint 110391448124 + 282429536481 z. -/
def route1948 : Chain :=
  ⟨⟨30942659637010, 79164837199872⟩, 43, [], 43⟩

theorem line1948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30942659637010 79164837199872 :=
  path (face J) hinv route1948 (by decide +kernel)

/-- n = 3278815 (mod 8388608): B = 30942782320402 (mod 79164837199872), clock 43, endpoint 110391885809 + 282429536481 z. -/
def route1949 : Chain :=
  ⟨⟨30942782320402, 79164837199872⟩, 43, [], 43⟩

theorem line1949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30942782320402 79164837199872 :=
  path (face J) hinv route1949 (by decide +kernel)

/-- n = 3278819 (mod 8388608): B = 30942820069138 (mod 79164837199872), clock 43, endpoint 36797340161 + 94143178827 z. -/
def route1950 : Chain :=
  ⟨⟨30942820069138, 79164837199872⟩, 43, [], 43⟩

theorem line1950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30942820069138 79164837199872 :=
  path (face J) hinv route1950 (by decide +kernel)

/-- n = 3279240 (mod 8388608): B = 30946793123602 (mod 79164837199872), clock 43, endpoint 110406194804 + 282429536481 z. -/
def route1951 : Chain :=
  ⟨⟨30946793123602, 79164837199872⟩, 43, [], 43⟩

theorem line1951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30946793123602 79164837199872 :=
  path (face J) hinv route1951 (by decide +kernel)

/-- n = 3279262 (mod 8388608): B = 30947000741650 (mod 79164837199872), clock 43, endpoint 331220806514 + 847288609443 z. -/
def route1952 : Chain :=
  ⟨⟨30947000741650, 79164837199872⟩, 43, [], 43⟩

theorem line1952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30947000741650 79164837199872 :=
  path (face J) hinv route1952 (by decide +kernel)

/-- n = 3279330 (mod 8388608): B = 30947642470162 (mod 79164837199872), clock 43, endpoint 12267691661 + 31381059609 z. -/
def route1953 : Chain :=
  ⟨⟨30947642470162, 79164837199872⟩, 43, [], 43⟩

theorem line1953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30947642470162 79164837199872 :=
  path (face J) hinv route1953 (by decide +kernel)

/-- n = 3279623 (mod 8388608): B = 30950407565074 (mod 79164837199872), clock 43, endpoint 36806363246 + 94143178827 z. -/
def route1954 : Chain :=
  ⟨⟨30950407565074, 79164837199872⟩, 43, [], 43⟩

theorem line1954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30950407565074 79164837199872 :=
  path (face J) hinv route1954 (by decide +kernel)

/-- n = 3280000 (mod 8388608): B = 30953965383442 (mod 79164837199872), clock 43, endpoint 331295347964 + 847288609443 z. -/
def route1955 : Chain :=
  ⟨⟨30953965383442, 79164837199872⟩, 43, [], 43⟩

theorem line1955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30953965383442 79164837199872 :=
  path (face J) hinv route1955 (by decide +kernel)

/-- n = 3280064 (mod 8388608): B = 30954569363218 (mod 79164837199872), clock 43, endpoint 110433937421 + 282429536481 z. -/
def route1956 : Chain :=
  ⟨⟨30954569363218, 79164837199872⟩, 43, [], 43⟩

theorem line1956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30954569363218 79164837199872 :=
  path (face J) hinv route1956 (by decide +kernel)

/-- n = 3280459 (mod 8388608): B = 30958297050898 (mod 79164837199872), clock 43, endpoint 110447236370 + 282429536481 z. -/
def route1957 : Chain :=
  ⟨⟨30958297050898, 79164837199872⟩, 43, [], 43⟩

theorem line1957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30958297050898 79164837199872 :=
  path (face J) hinv route1957 (by decide +kernel)

/-- n = 3280473 (mod 8388608): B = 30958429171474 (mod 79164837199872), clock 43, endpoint 110447707727 + 282429536481 z. -/
def route1958 : Chain :=
  ⟨⟨30958429171474, 79164837199872⟩, 43, [], 43⟩

theorem line1958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30958429171474 79164837199872 :=
  path (face J) hinv route1958 (by decide +kernel)

/-- n = 3280797 (mod 8388608): B = 30961486819090 (mod 79164837199872), clock 43, endpoint 12273179582 + 31381059609 z. -/
def route1959 : Chain :=
  ⟨⟨30961486819090, 79164837199872⟩, 43, [], 43⟩

theorem line1959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30961486819090 79164837199872 :=
  path (face J) hinv route1959 (by decide +kernel)

/-- n = 3280807 (mod 8388608): B = 30961581190930 (mod 79164837199872), clock 43, endpoint 36819650972 + 94143178827 z. -/
def route1960 : Chain :=
  ⟨⟨30961581190930, 79164837199872⟩, 43, [], 43⟩

theorem line1960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30961581190930 79164837199872 :=
  path (face J) hinv route1960 (by decide +kernel)

/-- n = 3281307 (mod 8388608): B = 30966299782930 (mod 79164837199872), clock 43, endpoint 110475787025 + 282429536481 z. -/
def route1961 : Chain :=
  ⟨⟨30966299782930, 79164837199872⟩, 43, [], 43⟩

theorem line1961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30966299782930 79164837199872 :=
  path (face J) hinv route1961 (by decide +kernel)

/-- n = 3281455 (mod 8388608): B = 30967696486162 (mod 79164837199872), clock 43, endpoint 4091880368 + 10460353203 z. -/
def route1962 : Chain :=
  ⟨⟨30967696486162, 79164837199872⟩, 43, [], 43⟩

theorem line1962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30967696486162 79164837199872 :=
  path (face J) hinv route1962 (by decide +kernel)

/-- n = 3281975 (mod 8388608): B = 30972603821842 (mod 79164837199872), clock 43, endpoint 12277586378 + 31381059609 z. -/
def route1963 : Chain :=
  ⟨⟨30972603821842, 79164837199872⟩, 43, [], 43⟩

theorem line1963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30972603821842 79164837199872 :=
  path (face J) hinv route1963 (by decide +kernel)

/-- n = 3281981 (mod 8388608): B = 30972660444946 (mod 79164837199872), clock 43, endpoint 12277608824 + 31381059609 z. -/
def route1964 : Chain :=
  ⟨⟨30972660444946, 79164837199872⟩, 43, [], 43⟩

theorem line1964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30972660444946 79164837199872 :=
  path (face J) hinv route1964 (by decide +kernel)

/-- n = 3282091 (mod 8388608): B = 30973698535186 (mod 79164837199872), clock 43, endpoint 36834060971 + 94143178827 z. -/
def route1965 : Chain :=
  ⟨⟨30973698535186, 79164837199872⟩, 43, [], 43⟩

theorem line1965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30973698535186 79164837199872 :=
  path (face J) hinv route1965 (by decide +kernel)

/-- n = 3282161 (mod 8388608): B = 30974359138066 (mod 79164837199872), clock 43, endpoint 36834846563 + 94143178827 z. -/
def route1966 : Chain :=
  ⟨⟨30974359138066, 79164837199872⟩, 43, [], 43⟩

theorem line1966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30974359138066 79164837199872 :=
  path (face J) hinv route1966 (by decide +kernel)

/-- n = 3282212 (mod 8388608): B = 30974840434450 (mod 79164837199872), clock 43, endpoint 331518770300 + 847288609443 z. -/
def route1967 : Chain :=
  ⟨⟨30974840434450, 79164837199872⟩, 43, [], 43⟩

theorem line1967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30974840434450 79164837199872 :=
  path (face J) hinv route1967 (by decide +kernel)

/-- n = 3282290 (mod 8388608): B = 30975576534802 (mod 79164837199872), clock 43, endpoint 12278764766 + 31381059609 z. -/
def route1968 : Chain :=
  ⟨⟨30975576534802, 79164837199872⟩, 43, [], 43⟩

theorem line1968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30975576534802 79164837199872 :=
  path (face J) hinv route1968 (by decide +kernel)

/-- n = 3282525 (mod 8388608): B = 30977794273042 (mod 79164837199872), clock 43, endpoint 110516794922 + 282429536481 z. -/
def route1969 : Chain :=
  ⟨⟨30977794273042, 79164837199872⟩, 43, [], 43⟩

theorem line1969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30977794273042 79164837199872 :=
  path (face J) hinv route1969 (by decide +kernel)

/-- n = 3283068 (mod 8388608): B = 30982918663954 (mod 79164837199872), clock 43, endpoint 331605230300 + 847288609443 z. -/
def route1970 : Chain :=
  ⟨⟨30982918663954, 79164837199872⟩, 43, [], 43⟩

theorem line1970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30982918663954 79164837199872 :=
  path (face J) hinv route1970 (by decide +kernel)

/-- n = 3283175 (mod 8388608): B = 30983928442642 (mod 79164837199872), clock 43, endpoint 36846226424 + 94143178827 z. -/
def route1971 : Chain :=
  ⟨⟨30983928442642, 79164837199872⟩, 43, [], 43⟩

theorem line1971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30983928442642 79164837199872 :=
  path (face J) hinv route1971 (by decide +kernel)

/-- n = 3283326 (mod 8388608): B = 30985353457426 (mod 79164837199872), clock 43, endpoint 331631289506 + 847288609443 z. -/
def route1972 : Chain :=
  ⟨⟨30985353457426, 79164837199872⟩, 43, [], 43⟩

theorem line1972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30985353457426 79164837199872 :=
  path (face J) hinv route1972 (by decide +kernel)

/-- n = 3283344 (mod 8388608): B = 30985523326738 (mod 79164837199872), clock 43, endpoint 36848123066 + 94143178827 z. -/
def route1973 : Chain :=
  ⟨⟨30985523326738, 79164837199872⟩, 43, [], 43⟩

theorem line1973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30985523326738 79164837199872 :=
  path (face J) hinv route1973 (by decide +kernel)

/-- n = 3283388 (mod 8388608): B = 30985938562834 (mod 79164837199872), clock 43, endpoint 331637551796 + 847288609443 z. -/
def route1974 : Chain :=
  ⟨⟨30985938562834, 79164837199872⟩, 43, [], 43⟩

theorem line1974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30985938562834 79164837199872 :=
  path (face J) hinv route1974 (by decide +kernel)

/-- n = 3283403 (mod 8388608): B = 30986080120594 (mod 79164837199872), clock 43, endpoint 4094309468 + 10460353203 z. -/
def route1975 : Chain :=
  ⟨⟨30986080120594, 79164837199872⟩, 43, [], 43⟩

theorem line1975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30986080120594 79164837199872 :=
  path (face J) hinv route1975 (by decide +kernel)

/-- n = 3283732 (mod 8388608): B = 30989184954130 (mod 79164837199872), clock 43, endpoint 331672297403 + 847288609443 z. -/
def route1976 : Chain :=
  ⟨⟨30989184954130, 79164837199872⟩, 43, [], 43⟩

theorem line1976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30989184954130 79164837199872 :=
  path (face J) hinv route1976 (by decide +kernel)

/-- n = 3284626 (mod 8388608): B = 30997621796626 (mod 79164837199872), clock 43, endpoint 12287503541 + 31381059609 z. -/
def route1977 : Chain :=
  ⟨⟨30997621796626, 79164837199872⟩, 43, [], 43⟩

theorem line1977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30997621796626 79164837199872 :=
  path (face J) hinv route1977 (by decide +kernel)

/-- n = 3284649 (mod 8388608): B = 30997838851858 (mod 79164837199872), clock 43, endpoint 110588306231 + 282429536481 z. -/
def route1978 : Chain :=
  ⟨⟨30997838851858, 79164837199872⟩, 43, [], 43⟩

theorem line1978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30997838851858 79164837199872 :=
  path (face J) hinv route1978 (by decide +kernel)

/-- n = 3284823 (mod 8388608): B = 30999480921874 (mod 79164837199872), clock 43, endpoint 331782493502 + 847288609443 z. -/
def route1979 : Chain :=
  ⟨⟨30999480921874, 79164837199872⟩, 43, [], 43⟩

theorem line1979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30999480921874 79164837199872 :=
  path (face J) hinv route1979 (by decide +kernel)

/-- n = 3284961 (mod 8388608): B = 31000783253266 (mod 79164837199872), clock 43, endpoint 995389296446 + 2541865828329 z. -/
def route1980 : Chain :=
  ⟨⟨31000783253266, 79164837199872⟩, 43, [], 43⟩

theorem line1980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31000783253266 79164837199872 :=
  path (face J) hinv route1980 (by decide +kernel)

/-- n = 3285367 (mod 8388608): B = 31004614749970 (mod 79164837199872), clock 43, endpoint 110612480015 + 282429536481 z. -/
def route1981 : Chain :=
  ⟨⟨31004614749970, 79164837199872⟩, 43, [], 43⟩

theorem line1981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31004614749970 79164837199872 :=
  path (face J) hinv route1981 (by decide +kernel)

/-- n = 3285982 (mod 8388608): B = 31010418618130 (mod 79164837199872), clock 43, endpoint 110633185973 + 282429536481 z. -/
def route1982 : Chain :=
  ⟨⟨31010418618130, 79164837199872⟩, 43, [], 43⟩

theorem line1982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31010418618130 79164837199872 :=
  path (face J) hinv route1982 (by decide +kernel)

/-- n = 3286156 (mod 8388608): B = 31012060688146 (mod 79164837199872), clock 43, endpoint 110639044244 + 282429536481 z. -/
def route1983 : Chain :=
  ⟨⟨31012060688146, 79164837199872⟩, 43, [], 43⟩

theorem line1983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31012060688146 79164837199872 :=
  path (face J) hinv route1983 (by decide +kernel)

/-- n = 3286512 (mod 8388608): B = 31015420325650 (mod 79164837199872), clock 43, endpoint 36883676711 + 94143178827 z. -/
def route1984 : Chain :=
  ⟨⟨31015420325650, 79164837199872⟩, 43, [], 43⟩

theorem line1984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31015420325650 79164837199872 :=
  path (face J) hinv route1984 (by decide +kernel)

/-- n = 3286582 (mod 8388608): B = 31016080928530 (mod 79164837199872), clock 43, endpoint 36884462303 + 94143178827 z. -/
def route1985 : Chain :=
  ⟨⟨31016080928530, 79164837199872⟩, 43, [], 43⟩

theorem line1985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31016080928530 79164837199872 :=
  path (face J) hinv route1985 (by decide +kernel)

/-- n = 3286606 (mod 8388608): B = 31016307420946 (mod 79164837199872), clock 43, endpoint 12294910550 + 31381059609 z. -/
def route1986 : Chain :=
  ⟨⟨31016307420946, 79164837199872⟩, 43, [], 43⟩

theorem line1986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31016307420946 79164837199872 :=
  path (face J) hinv route1986 (by decide +kernel)

/-- n = 3287104 (mod 8388608): B = 31021007138578 (mod 79164837199872), clock 43, endpoint 36890320574 + 94143178827 z. -/
def route1987 : Chain :=
  ⟨⟨31021007138578, 79164837199872⟩, 43, [], 43⟩

theorem line1987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31021007138578 79164837199872 :=
  path (face J) hinv route1987 (by decide +kernel)

/-- n = 3287208 (mod 8388608): B = 31021988605714 (mod 79164837199872), clock 43, endpoint 36891487739 + 94143178827 z. -/
def route1988 : Chain :=
  ⟨⟨31021988605714, 79164837199872⟩, 43, [], 43⟩

theorem line1988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31021988605714 79164837199872 :=
  path (face J) hinv route1988 (by decide +kernel)

/-- n = 3287271 (mod 8388608): B = 31022583148306 (mod 79164837199872), clock 43, endpoint 12297398258 + 31381059609 z. -/
def route1989 : Chain :=
  ⟨⟨31022583148306, 79164837199872⟩, 43, [], 43⟩

theorem line1989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31022583148306 79164837199872 :=
  path (face J) hinv route1989 (by decide +kernel)

/-- n = 3287279 (mod 8388608): B = 31022658645778 (mod 79164837199872), clock 43, endpoint 36892284554 + 94143178827 z. -/
def route1990 : Chain :=
  ⟨⟨31022658645778, 79164837199872⟩, 43, [], 43⟩

theorem line1990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31022658645778 79164837199872 :=
  path (face J) hinv route1990 (by decide +kernel)

/-- n = 3287520 (mod 8388608): B = 31024933007122 (mod 79164837199872), clock 43, endpoint 332054903108 + 847288609443 z. -/
def route1991 : Chain :=
  ⟨⟨31024933007122, 79164837199872⟩, 43, [], 43⟩

theorem line1991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31024933007122 79164837199872 :=
  path (face J) hinv route1991 (by decide +kernel)

/-- n = 3287593 (mod 8388608): B = 31025621921554 (mod 79164837199872), clock 43, endpoint 36895808495 + 94143178827 z. -/
def route1992 : Chain :=
  ⟨⟨31025621921554, 79164837199872⟩, 43, [], 43⟩

theorem line1992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31025621921554 79164837199872 :=
  path (face J) hinv route1992 (by decide +kernel)

/-- n = 3288001 (mod 8388608): B = 31029472292626 (mod 79164837199872), clock 43, endpoint 110701162118 + 282429536481 z. -/
def route1993 : Chain :=
  ⟨⟨31029472292626, 79164837199872⟩, 43, [], 43⟩

theorem line1993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31029472292626 79164837199872 :=
  path (face J) hinv route1993 (by decide +kernel)

/-- n = 3288023 (mod 8388608): B = 31029679910674 (mod 79164837199872), clock 43, endpoint 332105708456 + 847288609443 z. -/
def route1994 : Chain :=
  ⟨⟨31029679910674, 79164837199872⟩, 43, [], 43⟩

theorem line1994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31029679910674 79164837199872 :=
  path (face J) hinv route1994 (by decide +kernel)

/-- n = 3288558 (mod 8388608): B = 31034728804114 (mod 79164837199872), clock 43, endpoint 110719915319 + 282429536481 z. -/
def route1995 : Chain :=
  ⟨⟨31034728804114, 79164837199872⟩, 43, [], 43⟩

theorem line1995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31034728804114 79164837199872 :=
  path (face J) hinv route1995 (by decide +kernel)

/-- n = 3288571 (mod 8388608): B = 31034851487506 (mod 79164837199872), clock 43, endpoint 332161059017 + 847288609443 z. -/
def route1996 : Chain :=
  ⟨⟨31034851487506, 79164837199872⟩, 43, [], 43⟩

theorem line1996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31034851487506 79164837199872 :=
  path (face J) hinv route1996 (by decide +kernel)

/-- n = 3288672 (mod 8388608): B = 31035804643090 (mod 79164837199872), clock 43, endpoint 36907917833 + 94143178827 z. -/
def route1997 : Chain :=
  ⟨⟨31035804643090, 79164837199872⟩, 43, [], 43⟩

theorem line1997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31035804643090 79164837199872 :=
  path (face J) hinv route1997 (by decide +kernel)

/-- n = 3288721 (mod 8388608): B = 31036267065106 (mod 79164837199872), clock 43, endpoint 110725403240 + 282429536481 z. -/
def route1998 : Chain :=
  ⟨⟨31036267065106, 79164837199872⟩, 43, [], 43⟩

theorem line1998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31036267065106 79164837199872 :=
  path (face J) hinv route1998 (by decide +kernel)

/-- n = 3289070 (mod 8388608): B = 31039560642322 (mod 79164837199872), clock 43, endpoint 110737153451 + 282429536481 z. -/
def route1999 : Chain :=
  ⟨⟨31039560642322, 79164837199872⟩, 43, [], 43⟩

theorem line1999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31039560642322 79164837199872 :=
  path (face J) hinv route1999 (by decide +kernel)

/-- n = 3289437 (mod 8388608): B = 31043024088850 (mod 79164837199872), clock 43, endpoint 36916503230 + 94143178827 z. -/
def route2000 : Chain :=
  ⟨⟨31043024088850, 79164837199872⟩, 43, [], 43⟩

theorem line2000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31043024088850 79164837199872 :=
  path (face J) hinv route2000 (by decide +kernel)

/-- n = 3289678 (mod 8388608): B = 31045298450194 (mod 79164837199872), clock 43, endpoint 2990455840730 + 7625597484987 z. -/
def route2001 : Chain :=
  ⟨⟨31045298450194, 79164837199872⟩, 43, [], 43⟩

theorem line2001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31045298450194 79164837199872 :=
  path (face J) hinv route2001 (by decide +kernel)

/-- n = 3290574 (mod 8388608): B = 31053754167058 (mod 79164837199872), clock 43, endpoint 4103251499 + 10460353203 z. -/
def route2002 : Chain :=
  ⟨⟨31053754167058, 79164837199872⟩, 43, [], 43⟩

theorem line2002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31053754167058 79164837199872 :=
  path (face J) hinv route2002 (by decide +kernel)

/-- n = 3290775 (mod 8388608): B = 31055651041042 (mod 79164837199872), clock 43, endpoint 110794557773 + 282429536481 z. -/
def route2003 : Chain :=
  ⟨⟨31055651041042, 79164837199872⟩, 43, [], 43⟩

theorem line2003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31055651041042 79164837199872 :=
  path (face J) hinv route2003 (by decide +kernel)

/-- n = 3290817 (mod 8388608): B = 31056047402770 (mod 79164837199872), clock 43, endpoint 12310663538 + 31381059609 z. -/
def route2004 : Chain :=
  ⟨⟨31056047402770, 79164837199872⟩, 43, [], 43⟩

theorem line2004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31056047402770 79164837199872 :=
  path (face J) hinv route2004 (by decide +kernel)

/-- n = 3290935 (mod 8388608): B = 31057160990482 (mod 79164837199872), clock 43, endpoint 36933314897 + 94143178827 z. -/
def route2005 : Chain :=
  ⟨⟨31057160990482, 79164837199872⟩, 43, [], 43⟩

theorem line2005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31057160990482 79164837199872 :=
  path (face J) hinv route2005 (by decide +kernel)

/-- n = 3291297 (mod 8388608): B = 31060577251090 (mod 79164837199872), clock 43, endpoint 110812132586 + 282429536481 z. -/
def route2006 : Chain :=
  ⟨⟨31060577251090, 79164837199872⟩, 43, [], 43⟩

theorem line2006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31060577251090 79164837199872 :=
  path (face J) hinv route2006 (by decide +kernel)

/-- n = 3291646 (mod 8388608): B = 31063870828306 (mod 79164837199872), clock 43, endpoint 332471648387 + 847288609443 z. -/
def route2007 : Chain :=
  ⟨⟨31063870828306, 79164837199872⟩, 43, [], 43⟩

theorem line2007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31063870828306 79164837199872 :=
  path (face J) hinv route2007 (by decide +kernel)

/-- n = 3291785 (mod 8388608): B = 31065182596882 (mod 79164837199872), clock 43, endpoint 110828562680 + 282429536481 z. -/
def route2008 : Chain :=
  ⟨⟨31065182596882, 79164837199872⟩, 43, [], 43⟩

theorem line2008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31065182596882 79164837199872 :=
  path (face J) hinv route2008 (by decide +kernel)

/-- n = 3292590 (mod 8388608): B = 31072779530002 (mod 79164837199872), clock 43, endpoint 332566996799 + 847288609443 z. -/
def route2009 : Chain :=
  ⟨⟨31072779530002, 79164837199872⟩, 43, [], 43⟩

theorem line2009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31072779530002 79164837199872 :=
  path (face J) hinv route2009 (by decide +kernel)

/-- n = 3293507 (mod 8388608): B = 31081433427730 (mod 79164837199872), clock 43, endpoint 332659618085 + 847288609443 z. -/
def route2010 : Chain :=
  ⟨⟨31081433427730, 79164837199872⟩, 43, [], 43⟩

theorem line2010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31081433427730 79164837199872 :=
  path (face J) hinv route2010 (by decide +kernel)

/-- n = 3294159 (mod 8388608): B = 31087586471698 (mod 79164837199872), clock 43, endpoint 12323165672 + 31381059609 z. -/
def route2011 : Chain :=
  ⟨⟨31087586471698, 79164837199872⟩, 43, [], 43⟩

theorem line2011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31087586471698 79164837199872 :=
  path (face J) hinv route2011 (by decide +kernel)

/-- n = 3294345 (mod 8388608): B = 31089341787922 (mod 79164837199872), clock 43, endpoint 36971584445 + 94143178827 z. -/
def route2012 : Chain :=
  ⟨⟨31089341787922, 79164837199872⟩, 43, [], 43⟩

theorem line2012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31089341787922 79164837199872 :=
  path (face J) hinv route2012 (by decide +kernel)

/-- n = 3294891 (mod 8388608): B = 31094494490386 (mod 79164837199872), clock 43, endpoint 12325904021 + 31381059609 z. -/
def route2013 : Chain :=
  ⟨⟨31094494490386, 79164837199872⟩, 43, [], 43⟩

theorem line2013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31094494490386 79164837199872 :=
  path (face J) hinv route2013 (by decide +kernel)

/-- n = 3295243 (mod 8388608): B = 31097816379154 (mod 79164837199872), clock 43, endpoint 110944987400 + 282429536481 z. -/
def route2014 : Chain :=
  ⟨⟨31097816379154, 79164837199872⟩, 43, [], 43⟩

theorem line2014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31097816379154 79164837199872 :=
  path (face J) hinv route2014 (by decide +kernel)

/-- n = 3295983 (mod 8388608): B = 31104799895314 (mod 79164837199872), clock 43, endpoint 36989967296 + 94143178827 z. -/
def route2015 : Chain :=
  ⟨⟨31104799895314, 79164837199872⟩, 43, [], 43⟩

theorem line2015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31104799895314 79164837199872 :=
  path (face J) hinv route2015 (by decide +kernel)

/-- n = 3296206 (mod 8388608): B = 31106904387346 (mod 79164837199872), clock 43, endpoint 110977409900 + 282429536481 z. -/
def route2016 : Chain :=
  ⟨⟨31106904387346, 79164837199872⟩, 43, [], 43⟩

theorem line2016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31106904387346 79164837199872 :=
  path (face J) hinv route2016 (by decide +kernel)

/-- n = 3296887 (mod 8388608): B = 31113331109650 (mod 79164837199872), clock 43, endpoint 37000112654 + 94143178827 z. -/
def route2017 : Chain :=
  ⟨⟨31113331109650, 79164837199872⟩, 43, [], 43⟩

theorem line2017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31113331109650 79164837199872 :=
  path (face J) hinv route2017 (by decide +kernel)

/-- n = 3297258 (mod 8388608): B = 31116832304914 (mod 79164837199872), clock 43, endpoint 4111586255 + 10460353203 z. -/
def route2018 : Chain :=
  ⟨⟨31116832304914, 79164837199872⟩, 43, [], 43⟩

theorem line2018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31116832304914 79164837199872 :=
  path (face J) hinv route2018 (by decide +kernel)

/-- n = 3298102 (mod 8388608): B = 31124797288210 (mod 79164837199872), clock 43, endpoint 333123734558 + 847288609443 z. -/
def route2019 : Chain :=
  ⟨⟨31124797288210, 79164837199872⟩, 43, [], 43⟩

theorem line2019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31124797288210 79164837199872 :=
  path (face J) hinv route2019 (by decide +kernel)

/-- n = 3298209 (mod 8388608): B = 31125807066898 (mod 79164837199872), clock 43, endpoint 37014949118 + 94143178827 z. -/
def route2020 : Chain :=
  ⟨⟨31125807066898, 79164837199872⟩, 43, [], 43⟩

theorem line2020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31125807066898 79164837199872 :=
  path (face J) hinv route2020 (by decide +kernel)

/-- n = 3298593 (mod 8388608): B = 31129430945554 (mod 79164837199872), clock 43, endpoint 37019258651 + 94143178827 z. -/
def route2021 : Chain :=
  ⟨⟨31129430945554, 79164837199872⟩, 43, [], 43⟩

theorem line2021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31129430945554 79164837199872 :=
  path (face J) hinv route2021 (by decide +kernel)

/-- n = 3298731 (mod 8388608): B = 31130733276946 (mod 79164837199872), clock 43, endpoint 37020807389 + 94143178827 z. -/
def route2022 : Chain :=
  ⟨⟨31130733276946, 79164837199872⟩, 43, [], 43⟩

theorem line2022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31130733276946 79164837199872 :=
  path (face J) hinv route2022 (by decide +kernel)

/-- n = 3299818 (mod 8388608): B = 31140991495954 (mod 79164837199872), clock 43, endpoint 37033006511 + 94143178827 z. -/
def route2023 : Chain :=
  ⟨⟨31140991495954, 79164837199872⟩, 43, [], 43⟩

theorem line2023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31140991495954 79164837199872 :=
  path (face J) hinv route2023 (by decide +kernel)

/-- n = 3300084 (mod 8388608): B = 31143501786898 (mod 79164837199872), clock 43, endpoint 999971777456 + 2541865828329 z. -/
def route2024 : Chain :=
  ⟨⟨31143501786898, 79164837199872⟩, 43, [], 43⟩

theorem line2024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31143501786898 79164837199872 :=
  path (face J) hinv route2024 (by decide +kernel)

/-- n = 3300279 (mod 8388608): B = 31145342037778 (mod 79164837199872), clock 43, endpoint 111114540578 + 282429536481 z. -/
def route2025 : Chain :=
  ⟨⟨31145342037778, 79164837199872⟩, 43, [], 43⟩

theorem line2025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31145342037778 79164837199872 :=
  path (face J) hinv route2025 (by decide +kernel)

/-- n = 3300318 (mod 8388608): B = 31145710087954 (mod 79164837199872), clock 43, endpoint 333347560913 + 847288609443 z. -/
def route2026 : Chain :=
  ⟨⟨31145710087954, 79164837199872⟩, 43, [], 43⟩

theorem line2026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31145710087954 79164837199872 :=
  path (face J) hinv route2026 (by decide +kernel)

/-- n = 3300568 (mod 8388608): B = 31148069383954 (mod 79164837199872), clock 43, endpoint 111124270694 + 282429536481 z. -/
def route2027 : Chain :=
  ⟨⟨31148069383954, 79164837199872⟩, 43, [], 43⟩

theorem line2027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31148069383954 79164837199872 :=
  path (face J) hinv route2027 (by decide +kernel)

/-- n = 3300649 (mod 8388608): B = 31148833795858 (mod 79164837199872), clock 43, endpoint 37042332608 + 94143178827 z. -/
def route2028 : Chain :=
  ⟨⟨31148833795858, 79164837199872⟩, 43, [], 43⟩

theorem line2028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31148833795858 79164837199872 :=
  path (face J) hinv route2028 (by decide +kernel)

/-- n = 3300662 (mod 8388608): B = 31148956479250 (mod 79164837199872), clock 43, endpoint 111127435508 + 282429536481 z. -/
def route2029 : Chain :=
  ⟨⟨31148956479250, 79164837199872⟩, 43, [], 43⟩

theorem line2029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31148956479250 79164837199872 :=
  path (face J) hinv route2029 (by decide +kernel)

/-- n = 3300843 (mod 8388608): B = 31150664609554 (mod 79164837199872), clock 43, endpoint 12348169940 + 31381059609 z. -/
def route2030 : Chain :=
  ⟨⟨31150664609554, 79164837199872⟩, 43, [], 43⟩

theorem line2030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31150664609554 79164837199872 :=
  path (face J) hinv route2030 (by decide +kernel)

/-- n = 3300856 (mod 8388608): B = 31150787292946 (mod 79164837199872), clock 43, endpoint 37044655715 + 94143178827 z. -/
def route2031 : Chain :=
  ⟨⟨31150787292946, 79164837199872⟩, 43, [], 43⟩

theorem line2031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31150787292946 79164837199872 :=
  path (face J) hinv route2031 (by decide +kernel)

/-- n = 3300887 (mod 8388608): B = 31151079845650 (mod 79164837199872), clock 43, endpoint 333405032573 + 847288609443 z. -/
def route2032 : Chain :=
  ⟨⟨31151079845650, 79164837199872⟩, 43, [], 43⟩

theorem line2032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31151079845650 79164837199872 :=
  path (face J) hinv route2032 (by decide +kernel)

/-- n = 3300961 (mod 8388608): B = 31151778197266 (mod 79164837199872), clock 43, endpoint 37045834103 + 94143178827 z. -/
def route2033 : Chain :=
  ⟨⟨31151778197266, 79164837199872⟩, 43, [], 43⟩

theorem line2033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31151778197266 79164837199872 :=
  path (face J) hinv route2033 (by decide +kernel)

/-- n = 3301279 (mod 8388608): B = 31154779221778 (mod 79164837199872), clock 43, endpoint 37049402936 + 94143178827 z. -/
def route2034 : Chain :=
  ⟨⟨31154779221778, 79164837199872⟩, 43, [], 43⟩

theorem line2034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31154779221778 79164837199872 :=
  path (face J) hinv route2034 (by decide +kernel)

/-- n = 3301620 (mod 8388608): B = 31157997301522 (mod 79164837199872), clock 43, endpoint 37053229889 + 94143178827 z. -/
def route2035 : Chain :=
  ⟨⟨31157997301522, 79164837199872⟩, 43, [], 43⟩

theorem line2035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31157997301522 79164837199872 :=
  path (face J) hinv route2035 (by decide +kernel)

/-- n = 3301679 (mod 8388608): B = 31158554095378 (mod 79164837199872), clock 43, endpoint 4117099115 + 10460353203 z. -/
def route2036 : Chain :=
  ⟨⟨31158554095378, 79164837199872⟩, 43, [], 43⟩

theorem line2036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31158554095378 79164837199872 :=
  path (face J) hinv route2036 (by decide +kernel)

/-- n = 3301833 (mod 8388608): B = 31160007421714 (mod 79164837199872), clock 43, endpoint 37055620334 + 94143178827 z. -/
def route2037 : Chain :=
  ⟨⟨31160007421714, 79164837199872⟩, 43, [], 43⟩

theorem line2037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31160007421714 79164837199872 :=
  path (face J) hinv route2037 (by decide +kernel)

/-- n = 3301922 (mod 8388608): B = 31160847331090 (mod 79164837199872), clock 43, endpoint 12352206386 + 31381059609 z. -/
def route2038 : Chain :=
  ⟨⟨31160847331090, 79164837199872⟩, 43, [], 43⟩

theorem line2038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31160847331090 79164837199872 :=
  path (face J) hinv route2038 (by decide +kernel)

/-- n = 3303254 (mod 8388608): B = 31173417660178 (mod 79164837199872), clock 43, endpoint 333644110634 + 847288609443 z. -/
def route2039 : Chain :=
  ⟨⟨31173417660178, 79164837199872⟩, 43, [], 43⟩

theorem line2039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31173417660178 79164837199872 :=
  path (face J) hinv route2039 (by decide +kernel)

/-- n = 3303709 (mod 8388608): B = 31177711578898 (mod 79164837199872), clock 43, endpoint 37076674196 + 94143178827 z. -/
def route2040 : Chain :=
  ⟨⟨31177711578898, 79164837199872⟩, 43, [], 43⟩

theorem line2040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31177711578898 79164837199872 :=
  path (face J) hinv route2040 (by decide +kernel)

/-- n = 3304097 (mod 8388608): B = 31181373206290 (mod 79164837199872), clock 43, endpoint 333729257573 + 847288609443 z. -/
def route2041 : Chain :=
  ⟨⟨31181373206290, 79164837199872⟩, 43, [], 43⟩

theorem line2041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31181373206290 79164837199872 :=
  path (face J) hinv route2041 (by decide +kernel)

/-- n = 3304432 (mod 8388608): B = 31184534662930 (mod 79164837199872), clock 43, endpoint 111254364713 + 282429536481 z. -/
def route2042 : Chain :=
  ⟨⟨31184534662930, 79164837199872⟩, 43, [], 43⟩

theorem line2042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31184534662930 79164837199872 :=
  path (face J) hinv route2042 (by decide +kernel)

/-- n = 3305049 (mod 8388608): B = 31190357405458 (mod 79164837199872), clock 43, endpoint 111275138009 + 282429536481 z. -/
def route2043 : Chain :=
  ⟨⟨31190357405458, 79164837199872⟩, 43, [], 43⟩

theorem line2043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31190357405458 79164837199872 :=
  path (face J) hinv route2043 (by decide +kernel)

/-- n = 3305586 (mod 8388608): B = 31195425173266 (mod 79164837199872), clock 43, endpoint 27044251936031 + 68630377364883 z. -/
def route2044 : Chain :=
  ⟨⟨31195425173266, 79164837199872⟩, 43, [], 43⟩

theorem line2044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31195425173266 79164837199872 :=
  path (face J) hinv route2044 (by decide +kernel)

/-- n = 3305714 (mod 8388608): B = 31196633132818 (mod 79164837199872), clock 43, endpoint 333892582130 + 847288609443 z. -/
def route2045 : Chain :=
  ⟨⟨31196633132818, 79164837199872⟩, 43, [], 43⟩

theorem line2045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31196633132818 79164837199872 :=
  path (face J) hinv route2045 (by decide +kernel)

/-- n = 3305756 (mod 8388608): B = 31197029494546 (mod 79164837199872), clock 43, endpoint 333896824325 + 847288609443 z. -/
def route2046 : Chain :=
  ⟨⟨31197029494546, 79164837199872⟩, 43, [], 43⟩

theorem line2046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31197029494546 79164837199872 :=
  path (face J) hinv route2046 (by decide +kernel)

/-- n = 3305856 (mod 8388608): B = 31197973212946 (mod 79164837199872), clock 43, endpoint 12366923141 + 31381059609 z. -/
def route2047 : Chain :=
  ⟨⟨31197973212946, 79164837199872⟩, 43, [], 43⟩

theorem line2047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31197973212946 79164837199872 :=
  path (face J) hinv route2047 (by decide +kernel)

/-- n = 3306146 (mod 8388608): B = 31200709996306 (mod 79164837199872), clock 43, endpoint 37104024017 + 94143178827 z. -/
def route2048 : Chain :=
  ⟨⟨31200709996306, 79164837199872⟩, 43, [], 43⟩

theorem line2048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31200709996306 79164837199872 :=
  path (face J) hinv route2048 (by decide +kernel)

/-- n = 3306448 (mod 8388608): B = 31203560025874 (mod 79164837199872), clock 43, endpoint 12369137762 + 31381059609 z. -/
def route2049 : Chain :=
  ⟨⟨31203560025874, 79164837199872⟩, 43, [], 43⟩

theorem line2049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31203560025874 79164837199872 :=
  path (face J) hinv route2049 (by decide +kernel)

/-- n = 3306461 (mod 8388608): B = 31203682709266 (mod 79164837199872), clock 43, endpoint 37107559181 + 94143178827 z. -/
def route2050 : Chain :=
  ⟨⟨31203682709266, 79164837199872⟩, 43, [], 43⟩

theorem line2050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31203682709266 79164837199872 :=
  path (face J) hinv route2050 (by decide +kernel)

/-- n = 3306545 (mod 8388608): B = 31204475432722 (mod 79164837199872), clock 43, endpoint 111325505672 + 282429536481 z. -/
def route2051 : Chain :=
  ⟨⟨31204475432722, 79164837199872⟩, 43, [], 43⟩

theorem line2051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31204475432722 79164837199872 :=
  path (face J) hinv route2051 (by decide +kernel)

/-- n = 3307155 (mod 8388608): B = 31210232114962 (mod 79164837199872), clock 43, endpoint 37115347763 + 94143178827 z. -/
def route2052 : Chain :=
  ⟨⟨31210232114962, 79164837199872⟩, 43, [], 43⟩

theorem line2052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31210232114962 79164837199872 :=
  path (face J) hinv route2052 (by decide +kernel)

/-- n = 3307357 (mod 8388608): B = 31212138426130 (mod 79164837199872), clock 43, endpoint 111352844270 + 282429536481 z. -/
def route2053 : Chain :=
  ⟨⟨31212138426130, 79164837199872⟩, 43, [], 43⟩

theorem line2053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31212138426130 79164837199872 :=
  path (face J) hinv route2053 (by decide +kernel)

/-- n = 3307643 (mod 8388608): B = 31214837460754 (mod 79164837199872), clock 43, endpoint 37120824461 + 94143178827 z. -/
def route2054 : Chain :=
  ⟨⟨31214837460754, 79164837199872⟩, 43, [], 43⟩

theorem line2054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31214837460754 79164837199872 :=
  path (face J) hinv route2054 (by decide +kernel)

/-- n = 3307752 (mod 8388608): B = 31215866113810 (mod 79164837199872), clock 43, endpoint 334098429653 + 847288609443 z. -/
def route2055 : Chain :=
  ⟨⟨31215866113810, 79164837199872⟩, 43, [], 43⟩

theorem line2055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31215866113810 79164837199872 :=
  path (face J) hinv route2055 (by decide +kernel)

/-- n = 3307842 (mod 8388608): B = 31216715460370 (mod 79164837199872), clock 43, endpoint 12374352596 + 31381059609 z. -/
def route2056 : Chain :=
  ⟨⟨31216715460370, 79164837199872⟩, 43, [], 43⟩

theorem line2056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31216715460370 79164837199872 :=
  path (face J) hinv route2056 (by decide +kernel)

/-- n = 3307938 (mod 8388608): B = 31217621430034 (mod 79164837199872), clock 43, endpoint 111372405509 + 282429536481 z. -/
def route2057 : Chain :=
  ⟨⟨31217621430034, 79164837199872⟩, 43, [], 43⟩

theorem line2057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31217621430034 79164837199872 :=
  path (face J) hinv route2057 (by decide +kernel)

/-- n = 3308130 (mod 8388608): B = 31219433369362 (mod 79164837199872), clock 43, endpoint 37126289936 + 94143178827 z. -/
def route2058 : Chain :=
  ⟨⟨31219433369362, 79164837199872⟩, 43, [], 43⟩

theorem line2058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31219433369362 79164837199872 :=
  path (face J) hinv route2058 (by decide +kernel)

/-- n = 3308267 (mod 8388608): B = 31220726263570 (mod 79164837199872), clock 43, endpoint 334150447061 + 847288609443 z. -/
def route2059 : Chain :=
  ⟨⟨31220726263570, 79164837199872⟩, 43, [], 43⟩

theorem line2059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31220726263570 79164837199872 :=
  path (face J) hinv route2059 (by decide +kernel)

/-- n = 3308304 (mod 8388608): B = 31221075439378 (mod 79164837199872), clock 43, endpoint 37128242693 + 94143178827 z. -/
def route2060 : Chain :=
  ⟨⟨31221075439378, 79164837199872⟩, 43, [], 43⟩

theorem line2060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31221075439378 79164837199872 :=
  path (face J) hinv route2060 (by decide +kernel)

/-- n = 3308434 (mod 8388608): B = 31222302273298 (mod 79164837199872), clock 43, endpoint 12376567217 + 31381059609 z. -/
def route2061 : Chain :=
  ⟨⟨31222302273298, 79164837199872⟩, 43, [], 43⟩

theorem line2061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31222302273298 79164837199872 :=
  path (face J) hinv route2061 (by decide +kernel)

/-- n = 3308615 (mod 8388608): B = 31224010403602 (mod 79164837199872), clock 43, endpoint 334185596687 + 847288609443 z. -/
def route2062 : Chain :=
  ⟨⟨31224010403602, 79164837199872⟩, 43, [], 43⟩

theorem line2062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31224010403602 79164837199872 :=
  path (face J) hinv route2062 (by decide +kernel)

/-- n = 3308722 (mod 8388608): B = 31225020182290 (mod 79164837199872), clock 43, endpoint 37132933799 + 94143178827 z. -/
def route2063 : Chain :=
  ⟨⟨31225020182290, 79164837199872⟩, 43, [], 43⟩

theorem line2063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31225020182290 79164837199872 :=
  path (face J) hinv route2063 (by decide +kernel)

/-- n = 3308947 (mod 8388608): B = 31227143548690 (mod 79164837199872), clock 43, endpoint 111406376747 + 282429536481 z. -/
def route2064 : Chain :=
  ⟨⟨31227143548690, 79164837199872⟩, 43, [], 43⟩

theorem line2064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31227143548690 79164837199872 :=
  path (face J) hinv route2064 (by decide +kernel)

/-- n = 3309803 (mod 8388608): B = 31235221778194 (mod 79164837199872), clock 43, endpoint 37145065583 + 94143178827 z. -/
def route2065 : Chain :=
  ⟨⟨31235221778194, 79164837199872⟩, 43, [], 43⟩

theorem line2065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31235221778194 79164837199872 :=
  path (face J) hinv route2065 (by decide +kernel)

/-- n = 3310497 (mod 8388608): B = 31241771183890 (mod 79164837199872), clock 43, endpoint 37152854165 + 94143178827 z. -/
def route2066 : Chain :=
  ⟨⟨31241771183890, 79164837199872⟩, 43, [], 43⟩

theorem line2066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31241771183890 79164837199872 :=
  path (face J) hinv route2066 (by decide +kernel)

/-- n = 3310656 (mod 8388608): B = 31243271696146 (mod 79164837199872), clock 43, endpoint 111463915745 + 282429536481 z. -/
def route2067 : Chain :=
  ⟨⟨31243271696146, 79164837199872⟩, 43, [], 43⟩

theorem line2067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31243271696146 79164837199872 :=
  path (face J) hinv route2067 (by decide +kernel)

/-- n = 3310672 (mod 8388608): B = 31243422691090 (mod 79164837199872), clock 43, endpoint 37154818145 + 94143178827 z. -/
def route2068 : Chain :=
  ⟨⟨31243422691090, 79164837199872⟩, 43, [], 43⟩

theorem line2068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31243422691090 79164837199872 :=
  path (face J) hinv route2068 (by decide +kernel)

/-- n = 3310770 (mod 8388608): B = 31244347535122 (mod 79164837199872), clock 43, endpoint 12385305992 + 31381059609 z. -/
def route2069 : Chain :=
  ⟨⟨31244347535122, 79164837199872⟩, 43, [], 43⟩

theorem line2069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31244347535122 79164837199872 :=
  path (face J) hinv route2069 (by decide +kernel)

/-- n = 3311070 (mod 8388608): B = 31247178690322 (mod 79164837199872), clock 43, endpoint 111477854387 + 282429536481 z. -/
def route2070 : Chain :=
  ⟨⟨31247178690322, 79164837199872⟩, 43, [], 43⟩

theorem line2070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31247178690322 79164837199872 :=
  path (face J) hinv route2070 (by decide +kernel)

/-- n = 3311406 (mod 8388608): B = 31250349584146 (mod 79164837199872), clock 43, endpoint 111489166910 + 282429536481 z. -/
def route2071 : Chain :=
  ⟨⟨31250349584146, 79164837199872⟩, 43, [], 43⟩

theorem line2071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31250349584146 79164837199872 :=
  path (face J) hinv route2071 (by decide +kernel)

/-- n = 3311632 (mod 8388608): B = 31252482387730 (mod 79164837199872), clock 43, endpoint 1003470983354 + 2541865828329 z. -/
def route2072 : Chain :=
  ⟨⟨31252482387730, 79164837199872⟩, 43, [], 43⟩

theorem line2072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31252482387730 79164837199872 :=
  path (face J) hinv route2072 (by decide +kernel)

/-- n = 3311662 (mod 8388608): B = 31252765503250 (mod 79164837199872), clock 43, endpoint 111497785976 + 282429536481 z. -/
def route2073 : Chain :=
  ⟨⟨31252765503250, 79164837199872⟩, 43, [], 43⟩

theorem line2073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31252765503250 79164837199872 :=
  path (face J) hinv route2073 (by decide +kernel)

/-- n = 3311961 (mod 8388608): B = 31255587221266 (mod 79164837199872), clock 43, endpoint 37169284259 + 94143178827 z. -/
def route2074 : Chain :=
  ⟨⟨31255587221266, 79164837199872⟩, 43, [], 43⟩

theorem line2074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31255587221266 79164837199872 :=
  path (face J) hinv route2074 (by decide +kernel)

/-- n = 3312098 (mod 8388608): B = 31256880115474 (mod 79164837199872), clock 43, endpoint 334537395968 + 847288609443 z. -/
def route2075 : Chain :=
  ⟨⟨31256880115474, 79164837199872⟩, 43, [], 43⟩

theorem line2075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31256880115474 79164837199872 :=
  path (face J) hinv route2075 (by decide +kernel)

/-- n = 3312961 (mod 8388608): B = 31265024405266 (mod 79164837199872), clock 43, endpoint 111541520999 + 282429536481 z. -/
def route2076 : Chain :=
  ⟨⟨31265024405266, 79164837199872⟩, 43, [], 43⟩

theorem line2076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31265024405266 79164837199872 :=
  path (face J) hinv route2076 (by decide +kernel)

/-- n = 3313146 (mod 8388608): B = 31266770284306 (mod 79164837199872), clock 43, endpoint 4131398135 + 10460353203 z. -/
def route2077 : Chain :=
  ⟨⟨31266770284306, 79164837199872⟩, 43, [], 43⟩

theorem line2077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31266770284306 79164837199872 :=
  path (face J) hinv route2077 (by decide +kernel)

/-- n = 3313309 (mod 8388608): B = 31268308545298 (mod 79164837199872), clock 43, endpoint 4131601391 + 10460353203 z. -/
def route2078 : Chain :=
  ⟨⟨31268308545298, 79164837199872⟩, 43, [], 43⟩

theorem line2078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31268308545298 79164837199872 :=
  path (face J) hinv route2078 (by decide +kernel)

/-- n = 3313472 (mod 8388608): B = 31269846806290 (mod 79164837199872), clock 43, endpoint 111558725462 + 282429536481 z. -/
def route2079 : Chain :=
  ⟨⟨31269846806290, 79164837199872⟩, 43, [], 43⟩

theorem line2079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31269846806290 79164837199872 :=
  path (face J) hinv route2079 (by decide +kernel)

/-- n = 3313790 (mod 8388608): B = 31272847830802 (mod 79164837199872), clock 43, endpoint 334708295870 + 847288609443 z. -/
def route2080 : Chain :=
  ⟨⟨31272847830802, 79164837199872⟩, 43, [], 43⟩

theorem line2080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31272847830802 79164837199872 :=
  path (face J) hinv route2080 (by decide +kernel)

/-- n = 3313874 (mod 8388608): B = 31273640554258 (mod 79164837199872), clock 43, endpoint 37190753363 + 94143178827 z. -/
def route2081 : Chain :=
  ⟨⟨31273640554258, 79164837199872⟩, 43, [], 43⟩

theorem line2081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31273640554258 79164837199872 :=
  path (face J) hinv route2081 (by decide +kernel)

/-- n = 3314307 (mod 8388608): B = 31277726854930 (mod 79164837199872), clock 43, endpoint 111586838429 + 282429536481 z. -/
def route2082 : Chain :=
  ⟨⟨31277726854930, 79164837199872⟩, 43, [], 43⟩

theorem line2082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31277726854930 79164837199872 :=
  path (face J) hinv route2082 (by decide +kernel)

/-- n = 3314568 (mod 8388608): B = 31280189959954 (mod 79164837199872), clock 43, endpoint 334786877507 + 847288609443 z. -/
def route2083 : Chain :=
  ⟨⟨31280189959954, 79164837199872⟩, 43, [], 43⟩

theorem line2083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31280189959954 79164837199872 :=
  path (face J) hinv route2083 (by decide +kernel)

/-- n = 3314921 (mod 8388608): B = 31283521285906 (mod 79164837199872), clock 43, endpoint 37202503574 + 94143178827 z. -/
def route2084 : Chain :=
  ⟨⟨31283521285906, 79164837199872⟩, 43, [], 43⟩

theorem line2084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31283521285906 79164837199872 :=
  path (face J) hinv route2084 (by decide +kernel)

/-- n = 3315108 (mod 8388608): B = 31285286039314 (mod 79164837199872), clock 43, endpoint 111613806677 + 282429536481 z. -/
def route2085 : Chain :=
  ⟨⟨31285286039314, 79164837199872⟩, 43, [], 43⟩

theorem line2085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31285286039314 79164837199872 :=
  path (face J) hinv route2085 (by decide +kernel)

/-- n = 3315295 (mod 8388608): B = 31287050792722 (mod 79164837199872), clock 43, endpoint 4134077876 + 10460353203 z. -/
def route2086 : Chain :=
  ⟨⟨31287050792722, 79164837199872⟩, 43, [], 43⟩

theorem line2086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31287050792722 79164837199872 :=
  path (face J) hinv route2086 (by decide +kernel)

/-- n = 3315438 (mod 8388608): B = 31288400310034 (mod 79164837199872), clock 43, endpoint 334874751572 + 847288609443 z. -/
def route2087 : Chain :=
  ⟨⟨31288400310034, 79164837199872⟩, 43, [], 43⟩

theorem line2087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31288400310034 79164837199872 :=
  path (face J) hinv route2087 (by decide +kernel)

/-- n = 3315456 (mod 8388608): B = 31288570179346 (mod 79164837199872), clock 43, endpoint 111625523219 + 282429536481 z. -/
def route2088 : Chain :=
  ⟨⟨31288570179346, 79164837199872⟩, 43, [], 43⟩

theorem line2088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31288570179346 79164837199872 :=
  path (face J) hinv route2088 (by decide +kernel)

/-- n = 3315772 (mod 8388608): B = 31291552329490 (mod 79164837199872), clock 43, endpoint 1004725461395 + 2541865828329 z. -/
def route2089 : Chain :=
  ⟨⟨31291552329490, 79164837199872⟩, 43, [], 43⟩

theorem line2089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31291552329490 79164837199872 :=
  path (face J) hinv route2089 (by decide +kernel)

/-- n = 3315987 (mod 8388608): B = 31293581324050 (mod 79164837199872), clock 43, endpoint 334930203137 + 847288609443 z. -/
def route2090 : Chain :=
  ⟨⟨31293581324050, 79164837199872⟩, 43, [], 43⟩

theorem line2090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31293581324050 79164837199872 :=
  path (face J) hinv route2090 (by decide +kernel)

/-- n = 3316987 (mod 8388608): B = 31303018508050 (mod 79164837199872), clock 43, endpoint 1005093623432 + 2541865828329 z. -/
def route2091 : Chain :=
  ⟨⟨31303018508050, 79164837199872⟩, 43, [], 43⟩

theorem line2091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31303018508050 79164837199872 :=
  path (face J) hinv route2091 (by decide +kernel)

/-- n = 3317599 (mod 8388608): B = 31308794064658 (mod 79164837199872), clock 43, endpoint 37232558075 + 94143178827 z. -/
def route2092 : Chain :=
  ⟨⟨31308794064658, 79164837199872⟩, 43, [], 43⟩

theorem line2092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31308794064658 79164837199872 :=
  path (face J) hinv route2092 (by decide +kernel)

/-- n = 3317828 (mod 8388608): B = 31310955179794 (mod 79164837199872), clock 43, endpoint 335116152740 + 847288609443 z. -/
def route2093 : Chain :=
  ⟨⟨31310955179794, 79164837199872⟩, 43, [], 43⟩

theorem line2093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31310955179794 79164837199872 :=
  path (face J) hinv route2093 (by decide +kernel)

/-- n = 3317904 (mod 8388608): B = 31311672405778 (mod 79164837199872), clock 43, endpoint 111707943032 + 282429536481 z. -/
def route2094 : Chain :=
  ⟨⟨31311672405778, 79164837199872⟩, 43, [], 43⟩

theorem line2094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31311672405778 79164837199872 :=
  path (face J) hinv route2094 (by decide +kernel)

/-- n = 3317951 (mod 8388608): B = 31312115953426 (mod 79164837199872), clock 43, endpoint 37236508481 + 94143178827 z. -/
def route2095 : Chain :=
  ⟨⟨31312115953426, 79164837199872⟩, 43, [], 43⟩

theorem line2095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31312115953426 79164837199872 :=
  path (face J) hinv route2095 (by decide +kernel)

/-- n = 3318768 (mod 8388608): B = 31319826132754 (mod 79164837199872), clock 43, endpoint 335211097133 + 847288609443 z. -/
def route2096 : Chain :=
  ⟨⟨31319826132754, 79164837199872⟩, 43, [], 43⟩

theorem line2096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31319826132754 79164837199872 :=
  path (face J) hinv route2096 (by decide +kernel)

/-- n = 3318809 (mod 8388608): B = 31320213057298 (mod 79164837199872), clock 43, endpoint 4138459733 + 10460353203 z. -/
def route2097 : Chain :=
  ⟨⟨31320213057298, 79164837199872⟩, 43, [], 43⟩

theorem line2097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31320213057298 79164837199872 :=
  path (face J) hinv route2097 (by decide +kernel)

/-- n = 3319154 (mod 8388608): B = 31323468885778 (mod 79164837199872), clock 43, endpoint 12416669813 + 31381059609 z. -/
def route2098 : Chain :=
  ⟨⟨31323468885778, 79164837199872⟩, 43, [], 43⟩

theorem line2098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31323468885778 79164837199872 :=
  path (face J) hinv route2098 (by decide +kernel)

/-- n = 3319227 (mod 8388608): B = 31324157800210 (mod 79164837199872), clock 43, endpoint 111752486093 + 282429536481 z. -/
def route2099 : Chain :=
  ⟨⟨31324157800210, 79164837199872⟩, 43, [], 43⟩

theorem line2099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31324157800210 79164837199872 :=
  path (face J) hinv route2099 (by decide +kernel)

/-- n = 3319250 (mod 8388608): B = 31324374855442 (mod 79164837199872), clock 43, endpoint 1005779344160 + 2541865828329 z. -/
def route2100 : Chain :=
  ⟨⟨31324374855442, 79164837199872⟩, 43, [], 43⟩

theorem line2100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31324374855442 79164837199872 :=
  path (face J) hinv route2100 (by decide +kernel)

/-- n = 3319700 (mod 8388608): B = 31328621588242 (mod 79164837199872), clock 43, endpoint 335305233488 + 847288609443 z. -/
def route2101 : Chain :=
  ⟨⟨31328621588242, 79164837199872⟩, 43, [], 43⟩

theorem line2101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31328621588242 79164837199872 :=
  path (face J) hinv route2101 (by decide +kernel)

/-- n = 3319774 (mod 8388608): B = 31329319939858 (mod 79164837199872), clock 43, endpoint 1005938123501 + 2541865828329 z. -/
def route2102 : Chain :=
  ⟨⟨31329319939858, 79164837199872⟩, 43, [], 43⟩

theorem line2102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31329319939858 79164837199872 :=
  path (face J) hinv route2102 (by decide +kernel)

/-- n = 3320033 (mod 8388608): B = 31331764170514 (mod 79164837199872), clock 43, endpoint 3018049812407 + 7625597484987 z. -/
def route2103 : Chain :=
  ⟨⟨31331764170514, 79164837199872⟩, 43, [], 43⟩

theorem line2103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31331764170514 79164837199872 :=
  path (face J) hinv route2103 (by decide +kernel)

/-- n = 3320079 (mod 8388608): B = 31332198280978 (mod 79164837199872), clock 43, endpoint 12420130160 + 31381059609 z. -/
def route2104 : Chain :=
  ⟨⟨31332198280978, 79164837199872⟩, 43, [], 43⟩

theorem line2104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31332198280978 79164837199872 :=
  path (face J) hinv route2104 (by decide +kernel)

/-- n = 3320303 (mod 8388608): B = 31334312210194 (mod 79164837199872), clock 43, endpoint 12420968123 + 31381059609 z. -/
def route2105 : Chain :=
  ⟨⟨31334312210194, 79164837199872⟩, 43, [], 43⟩

theorem line2105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31334312210194 79164837199872 :=
  path (face J) hinv route2105 (by decide +kernel)

/-- n = 3320337 (mod 8388608): B = 31334633074450 (mod 79164837199872), clock 43, endpoint 4140365105 + 10460353203 z. -/
def route2106 : Chain :=
  ⟨⟨31334633074450, 79164837199872⟩, 43, [], 43⟩

theorem line2106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31334633074450 79164837199872 :=
  path (face J) hinv route2106 (by decide +kernel)

/-- n = 3320687 (mod 8388608): B = 31337936088850 (mod 79164837199872), clock 43, endpoint 1380267182 + 3486784401 z. -/
def route2107 : Chain :=
  ⟨⟨31337936088850, 79164837199872⟩, 43, [], 43⟩

theorem line2107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31337936088850 79164837199872 :=
  path (face J) hinv route2107 (by decide +kernel)

/-- n = 3320790 (mod 8388608): B = 31338908118802 (mod 79164837199872), clock 43, endpoint 12422789948 + 31381059609 z. -/
def route2108 : Chain :=
  ⟨⟨31338908118802, 79164837199872⟩, 43, [], 43⟩

theorem line2108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31338908118802 79164837199872 :=
  path (face J) hinv route2108 (by decide +kernel)

/-- n = 3320815 (mod 8388608): B = 31339144048402 (mod 79164837199872), clock 43, endpoint 37268650415 + 94143178827 z. -/
def route2109 : Chain :=
  ⟨⟨31339144048402, 79164837199872⟩, 43, [], 43⟩

theorem line2109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31339144048402 79164837199872 :=
  path (face J) hinv route2109 (by decide +kernel)

/-- n = 3320873 (mod 8388608): B = 31339691405074 (mod 79164837199872), clock 43, endpoint 37269301331 + 94143178827 z. -/
def route2110 : Chain :=
  ⟨⟨31339691405074, 79164837199872⟩, 43, [], 43⟩

theorem line2110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31339691405074 79164837199872 :=
  path (face J) hinv route2110 (by decide +kernel)

/-- n = 3321107 (mod 8388608): B = 31341899706130 (mod 79164837199872), clock 43, endpoint 111815782355 + 282429536481 z. -/
def route2111 : Chain :=
  ⟨⟨31341899706130, 79164837199872⟩, 43, [], 43⟩

theorem line2111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31341899706130 79164837199872 :=
  path (face J) hinv route2111 (by decide +kernel)

/-- n = 3321235 (mod 8388608): B = 31343107665682 (mod 79164837199872), clock 43, endpoint 111820091888 + 282429536481 z. -/
def route2112 : Chain :=
  ⟨⟨31343107665682, 79164837199872⟩, 43, [], 43⟩

theorem line2112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31343107665682 79164837199872 :=
  path (face J) hinv route2112 (by decide +kernel)

/-- n = 3321688 (mod 8388608): B = 31347382710034 (mod 79164837199872), clock 43, endpoint 111835343594 + 282429536481 z. -/
def route2113 : Chain :=
  ⟨⟨31347382710034, 79164837199872⟩, 43, [], 43⟩

theorem line2113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31347382710034 79164837199872 :=
  path (face J) hinv route2113 (by decide +kernel)

/-- n = 3322362 (mod 8388608): B = 31353743372050 (mod 79164837199872), clock 43, endpoint 12428670665 + 31381059609 z. -/
def route2114 : Chain :=
  ⟨⟨31353743372050, 79164837199872⟩, 43, [], 43⟩

theorem line2114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31353743372050 79164837199872 :=
  path (face J) hinv route2114 (by decide +kernel)

/-- n = 3322566 (mod 8388608): B = 31355668557586 (mod 79164837199872), clock 43, endpoint 12429433811 + 31381059609 z. -/
def route2115 : Chain :=
  ⟨⟨31355668557586, 79164837199872⟩, 43, [], 43⟩

theorem line2115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31355668557586 79164837199872 :=
  path (face J) hinv route2115 (by decide +kernel)

/-- n = 3322871 (mod 8388608): B = 31358546898706 (mod 79164837199872), clock 43, endpoint 111875173103 + 282429536481 z. -/
def route2116 : Chain :=
  ⟨⟨31358546898706, 79164837199872⟩, 43, [], 43⟩

theorem line2116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31358546898706 79164837199872 :=
  path (face J) hinv route2116 (by decide +kernel)

/-- n = 3322991 (mod 8388608): B = 31359679360786 (mod 79164837199872), clock 43, endpoint 4143674567 + 10460353203 z. -/
def route2117 : Chain :=
  ⟨⟨31359679360786, 79164837199872⟩, 43, [], 43⟩

theorem line2117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31359679360786 79164837199872 :=
  path (face J) hinv route2117 (by decide +kernel)

/-- n = 3323224 (mod 8388608): B = 31361878224658 (mod 79164837199872), clock 43, endpoint 335661173957 + 847288609443 z. -/
def route2118 : Chain :=
  ⟨⟨31361878224658, 79164837199872⟩, 43, [], 43⟩

theorem line2118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31361878224658 79164837199872 :=
  path (face J) hinv route2118 (by decide +kernel)

/-- n = 3323252 (mod 8388608): B = 31362142465810 (mod 79164837199872), clock 43, endpoint 335664002087 + 847288609443 z. -/
def route2119 : Chain :=
  ⟨⟨31362142465810, 79164837199872⟩, 43, [], 43⟩

theorem line2119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31362142465810 79164837199872 :=
  path (face J) hinv route2119 (by decide +kernel)

/-- n = 3323901 (mod 8388608): B = 31368267198226 (mod 79164837199872), clock 43, endpoint 37303283792 + 94143178827 z. -/
def route2120 : Chain :=
  ⟨⟨31368267198226, 79164837199872⟩, 43, [], 43⟩

theorem line2120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31368267198226 79164837199872 :=
  path (face J) hinv route2120 (by decide +kernel)

/-- n = 3324109 (mod 8388608): B = 31370230132498 (mod 79164837199872), clock 43, endpoint 12435206042 + 31381059609 z. -/
def route2121 : Chain :=
  ⟨⟨31370230132498, 79164837199872⟩, 43, [], 43⟩

theorem line2121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31370230132498 79164837199872 :=
  path (face J) hinv route2121 (by decide +kernel)

/-- n = 3324329 (mod 8388608): B = 31372306312978 (mod 79164837199872), clock 43, endpoint 37308087128 + 94143178827 z. -/
def route2122 : Chain :=
  ⟨⟨31372306312978, 79164837199872⟩, 43, [], 43⟩

theorem line2122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31372306312978 79164837199872 :=
  path (face J) hinv route2122 (by decide +kernel)

/-- n = 3324449 (mod 8388608): B = 31373438775058 (mod 79164837199872), clock 43, endpoint 111928301561 + 282429536481 z. -/
def route2123 : Chain :=
  ⟨⟨31373438775058, 79164837199872⟩, 43, [], 43⟩

theorem line2123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31373438775058 79164837199872 :=
  path (face J) hinv route2123 (by decide +kernel)

/-- n = 3324530 (mod 8388608): B = 31374203186962 (mod 79164837199872), clock 43, endpoint 37310342897 + 94143178827 z. -/
def route2124 : Chain :=
  ⟨⟨31374203186962, 79164837199872⟩, 43, [], 43⟩

theorem line2124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31374203186962 79164837199872 :=
  path (face J) hinv route2124 (by decide +kernel)

/-- n = 3325099 (mod 8388608): B = 31379572944658 (mod 79164837199872), clock 43, endpoint 111950185907 + 282429536481 z. -/
def route2125 : Chain :=
  ⟨⟨31379572944658, 79164837199872⟩, 43, [], 43⟩

theorem line2125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31379572944658 79164837199872 :=
  path (face J) hinv route2125 (by decide +kernel)

/-- n = 3325841 (mod 8388608): B = 31386575335186 (mod 79164837199872), clock 43, endpoint 111975167729 + 282429536481 z. -/
def route2126 : Chain :=
  ⟨⟨31386575335186, 79164837199872⟩, 43, [], 43⟩

theorem line2126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31386575335186 79164837199872 :=
  path (face J) hinv route2126 (by decide +kernel)

/-- n = 3325849 (mod 8388608): B = 31386650832658 (mod 79164837199872), clock 43, endpoint 37325145692 + 94143178827 z. -/
def route2127 : Chain :=
  ⟨⟨31386650832658, 79164837199872⟩, 43, [], 43⟩

theorem line2127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31386650832658 79164837199872 :=
  path (face J) hinv route2127 (by decide +kernel)

/-- n = 3325934 (mod 8388608): B = 31387452993298 (mod 79164837199872), clock 43, endpoint 1007804689868 + 2541865828329 z. -/
def route2128 : Chain :=
  ⟨⟨31387452993298, 79164837199872⟩, 43, [], 43⟩

theorem line2128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31387452993298 79164837199872 :=
  path (face J) hinv route2128 (by decide +kernel)

/-- n = 3325974 (mod 8388608): B = 31387830480658 (mod 79164837199872), clock 43, endpoint 335938936808 + 847288609443 z. -/
def route2129 : Chain :=
  ⟨⟨31387830480658, 79164837199872⟩, 43, [], 43⟩

theorem line2129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31387830480658 79164837199872 :=
  path (face J) hinv route2129 (by decide +kernel)

/-- n = 3326406 (mod 8388608): B = 31391907344146 (mod 79164837199872), clock 43, endpoint 37331396759 + 94143178827 z. -/
def route2130 : Chain :=
  ⟨⟨31391907344146, 79164837199872⟩, 43, [], 43⟩

theorem line2130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31391907344146 79164837199872 :=
  path (face J) hinv route2130 (by decide +kernel)

/-- n = 3326447 (mod 8388608): B = 31392294268690 (mod 79164837199872), clock 43, endpoint 4147984100 + 10460353203 z. -/
def route2131 : Chain :=
  ⟨⟨31392294268690, 79164837199872⟩, 43, [], 43⟩

theorem line2131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31392294268690 79164837199872 :=
  path (face J) hinv route2131 (by decide +kernel)

/-- n = 3327780 (mod 8388608): B = 31404874034962 (mod 79164837199872), clock 43, endpoint 336121351247 + 847288609443 z. -/
def route2132 : Chain :=
  ⟨⟨31404874034962, 79164837199872⟩, 43, [], 43⟩

theorem line2132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31404874034962 79164837199872 :=
  path (face J) hinv route2132 (by decide +kernel)

/-- n = 3328171 (mod 8388608): B = 31408563973906 (mod 79164837199872), clock 43, endpoint 12450401633 + 31381059609 z. -/
def route2133 : Chain :=
  ⟨⟨31408563973906, 79164837199872⟩, 43, [], 43⟩

theorem line2133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31408563973906 79164837199872 :=
  path (face J) hinv route2133 (by decide +kernel)

/-- n = 3328559 (mod 8388608): B = 31412225601298 (mod 79164837199872), clock 43, endpoint 12451853108 + 31381059609 z. -/
def route2134 : Chain :=
  ⟨⟨31412225601298, 79164837199872⟩, 43, [], 43⟩

theorem line2134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31412225601298 79164837199872 :=
  path (face J) hinv route2134 (by decide +kernel)

/-- n = 3328751 (mod 8388608): B = 31414037540626 (mod 79164837199872), clock 43, endpoint 37357714088 + 94143178827 z. -/
def route2135 : Chain :=
  ⟨⟨31414037540626, 79164837199872⟩, 43, [], 43⟩

theorem line2135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31414037540626 79164837199872 :=
  path (face J) hinv route2135 (by decide +kernel)

/-- n = 3328996 (mod 8388608): B = 31416349650706 (mod 79164837199872), clock 43, endpoint 336244172930 + 847288609443 z. -/
def route2136 : Chain :=
  ⟨⟨31416349650706, 79164837199872⟩, 43, [], 43⟩

theorem line2136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31416349650706 79164837199872 :=
  path (face J) hinv route2136 (by decide +kernel)

/-- n = 3329134 (mod 8388608): B = 31417651982098 (mod 79164837199872), clock 43, endpoint 336258111575 + 847288609443 z. -/
def route2137 : Chain :=
  ⟨⟨31417651982098, 79164837199872⟩, 43, [], 43⟩

theorem line2137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31417651982098 79164837199872 :=
  path (face J) hinv route2137 (by decide +kernel)

/-- n = 3329136 (mod 8388608): B = 31417670856466 (mod 79164837199872), clock 43, endpoint 1008774940754 + 2541865828329 z. -/
def route2138 : Chain :=
  ⟨⟨31417670856466, 79164837199872⟩, 43, [], 43⟩

theorem line2138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31417670856466 79164837199872 :=
  path (face J) hinv route2138 (by decide +kernel)

/-- n = 3329505 (mod 8388608): B = 31421153177362 (mod 79164837199872), clock 43, endpoint 336295584317 + 847288609443 z. -/
def route2139 : Chain :=
  ⟨⟨31421153177362, 79164837199872⟩, 43, [], 43⟩

theorem line2139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31421153177362 79164837199872 :=
  path (face J) hinv route2139 (by decide +kernel)

/-- n = 3329531 (mod 8388608): B = 31421398544146 (mod 79164837199872), clock 43, endpoint 112099403477 + 282429536481 z. -/
def route2140 : Chain :=
  ⟨⟨31421398544146, 79164837199872⟩, 43, [], 43⟩

theorem line2140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31421398544146 79164837199872 :=
  path (face J) hinv route2140 (by decide +kernel)

/-- n = 3329737 (mod 8388608): B = 31423342604050 (mod 79164837199872), clock 43, endpoint 12456259904 + 31381059609 z. -/
def route2141 : Chain :=
  ⟨⟨31423342604050, 79164837199872⟩, 43, [], 43⟩

theorem line2141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31423342604050 79164837199872 :=
  path (face J) hinv route2141 (by decide +kernel)

/-- n = 3329981 (mod 8388608): B = 31425645276946 (mod 79164837199872), clock 43, endpoint 4152390896 + 10460353203 z. -/
def route2142 : Chain :=
  ⟨⟨31425645276946, 79164837199872⟩, 43, [], 43⟩

theorem line2142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31425645276946 79164837199872 :=
  path (face J) hinv route2142 (by decide +kernel)

/-- n = 3330180 (mod 8388608): B = 31427523276562 (mod 79164837199872), clock 43, endpoint 9081821586494 + 22876792454961 z. -/
def route2143 : Chain :=
  ⟨⟨31427523276562, 79164837199872⟩, 43, [], 43⟩

theorem line2143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31427523276562 79164837199872 :=
  path (face J) hinv route2143 (by decide +kernel)

/-- n = 3330305 (mod 8388608): B = 31428702924562 (mod 79164837199872), clock 43, endpoint 37375154228 + 94143178827 z. -/
def route2144 : Chain :=
  ⟨⟨31428702924562, 79164837199872⟩, 43, [], 43⟩

theorem line2144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31428702924562 79164837199872 :=
  path (face J) hinv route2144 (by decide +kernel)

/-- n = 3330765 (mod 8388608): B = 31433044029202 (mod 79164837199872), clock 43, endpoint 37380316691 + 94143178827 z. -/
def route2145 : Chain :=
  ⟨⟨31433044029202, 79164837199872⟩, 43, [], 43⟩

theorem line2145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31433044029202 79164837199872 :=
  path (face J) hinv route2145 (by decide +kernel)

/-- n = 3330923 (mod 8388608): B = 31434535104274 (mod 79164837199872), clock 43, endpoint 1009316426807 + 2541865828329 z. -/
def route2146 : Chain :=
  ⟨⟨31434535104274, 79164837199872⟩, 43, [], 43⟩

theorem line2146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31434535104274 79164837199872 :=
  path (face J) hinv route2146 (by decide +kernel)

/-- n = 3331175 (mod 8388608): B = 31436913274642 (mod 79164837199872), clock 43, endpoint 12461639339 + 31381059609 z. -/
def route2147 : Chain :=
  ⟨⟨31436913274642, 79164837199872⟩, 43, [], 43⟩

theorem line2147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31436913274642 79164837199872 :=
  path (face J) hinv route2147 (by decide +kernel)

/-- n = 3331357 (mod 8388608): B = 31438630842130 (mod 79164837199872), clock 43, endpoint 37386960554 + 94143178827 z. -/
def route2148 : Chain :=
  ⟨⟨31438630842130, 79164837199872⟩, 43, [], 43⟩

theorem line2148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31438630842130 79164837199872 :=
  path (face J) hinv route2148 (by decide +kernel)

/-- n = 3333089 (mod 8388608): B = 31454976044818 (mod 79164837199872), clock 43, endpoint 1009972755173 + 2541865828329 z. -/
def route2149 : Chain :=
  ⟨⟨31454976044818, 79164837199872⟩, 43, [], 43⟩

theorem line2149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31454976044818 79164837199872 :=
  path (face J) hinv route2149 (by decide +kernel)

/-- n = 3333296 (mod 8388608): B = 31456929541906 (mod 79164837199872), clock 43, endpoint 3030106437227 + 7625597484987 z. -/
def route2150 : Chain :=
  ⟨⟨31456929541906, 79164837199872⟩, 43, [], 43⟩

theorem line2150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31456929541906 79164837199872 :=
  path (face J) hinv route2150 (by decide +kernel)

/-- n = 3333384 (mod 8388608): B = 31457760014098 (mod 79164837199872), clock 43, endpoint 112229127146 + 282429536481 z. -/
def route2151 : Chain :=
  ⟨⟨31457760014098, 79164837199872⟩, 43, [], 43⟩

theorem line2151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31457760014098 79164837199872 :=
  path (face J) hinv route2151 (by decide +kernel)

/-- n = 3333410 (mod 8388608): B = 31458005380882 (mod 79164837199872), clock 43, endpoint 37410000842 + 94143178827 z. -/
def route2152 : Chain :=
  ⟨⟨31458005380882, 79164837199872⟩, 43, [], 43⟩

theorem line2152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31458005380882 79164837199872 :=
  path (face J) hinv route2152 (by decide +kernel)

/-- n = 3333563 (mod 8388608): B = 31459449270034 (mod 79164837199872), clock 43, endpoint 336705461273 + 847288609443 z. -/
def route2153 : Chain :=
  ⟨⟨31459449270034, 79164837199872⟩, 43, [], 43⟩

theorem line2153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31459449270034 79164837199872 :=
  path (face J) hinv route2153 (by decide +kernel)

/-- n = 3333682 (mod 8388608): B = 31460572294930 (mod 79164837199872), clock 43, endpoint 37413053426 + 94143178827 z. -/
def route2154 : Chain :=
  ⟨⟨31460572294930, 79164837199872⟩, 43, [], 43⟩

theorem line2154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31460572294930 79164837199872 :=
  path (face J) hinv route2154 (by decide +kernel)

/-- n = 3333795 (mod 8388608): B = 31461638696722 (mod 79164837199872), clock 43, endpoint 336728894357 + 847288609443 z. -/
def route2155 : Chain :=
  ⟨⟨31461638696722, 79164837199872⟩, 43, [], 43⟩

theorem line2155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31461638696722 79164837199872 :=
  path (face J) hinv route2155 (by decide +kernel)

/-- n = 3334464 (mod 8388608): B = 31467952172818 (mod 79164837199872), clock 43, endpoint 112265488829 + 282429536481 z. -/
def route2156 : Chain :=
  ⟨⟨31467952172818, 79164837199872⟩, 43, [], 43⟩

theorem line2156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31467952172818 79164837199872 :=
  path (face J) hinv route2156 (by decide +kernel)

/-- n = 3334544 (mod 8388608): B = 31468707147538 (mod 79164837199872), clock 43, endpoint 112268182286 + 282429536481 z. -/
def route2157 : Chain :=
  ⟨⟨31468707147538, 79164837199872⟩, 43, [], 43⟩

theorem line2157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31468707147538 79164837199872 :=
  path (face J) hinv route2157 (by decide +kernel)

/-- n = 3334763 (mod 8388608): B = 31470773890834 (mod 79164837199872), clock 43, endpoint 37425185210 + 94143178827 z. -/
def route2158 : Chain :=
  ⟨⟨31470773890834, 79164837199872⟩, 43, [], 43⟩

theorem line2158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31470773890834 79164837199872 :=
  path (face J) hinv route2158 (by decide +kernel)

/-- n = 3335228 (mod 8388608): B = 31475162181394 (mod 79164837199872), clock 43, endpoint 1010620902161 + 2541865828329 z. -/
def route2159 : Chain :=
  ⟨⟨31475162181394, 79164837199872⟩, 43, [], 43⟩

theorem line2159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31475162181394 79164837199872 :=
  path (face J) hinv route2159 (by decide +kernel)

/-- n = 3335248 (mod 8388608): B = 31475350925074 (mod 79164837199872), clock 43, endpoint 37430628239 + 94143178827 z. -/
def route2160 : Chain :=
  ⟨⟨31475350925074, 79164837199872⟩, 43, [], 43⟩

theorem line2160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31475350925074 79164837199872 :=
  path (face J) hinv route2160 (by decide +kernel)

/-- n = 3335694 (mod 8388608): B = 31479559909138 (mod 79164837199872), clock 43, endpoint 336920702231 + 847288609443 z. -/
def route2161 : Chain :=
  ⟨⟨31479559909138, 79164837199872⟩, 43, [], 43⟩

theorem line2161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31479559909138 79164837199872 :=
  path (face J) hinv route2161 (by decide +kernel)

/-- n = 3335924 (mod 8388608): B = 31481730461458 (mod 79164837199872), clock 43, endpoint 1010831799917 + 2541865828329 z. -/
def route2162 : Chain :=
  ⟨⟨31481730461458, 79164837199872⟩, 43, [], 43⟩

theorem line2162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31481730461458 79164837199872 :=
  path (face J) hinv route2162 (by decide +kernel)

/-- n = 3336526 (mod 8388608): B = 31487411646226 (mod 79164837199872), clock 43, endpoint 12481656968 + 31381059609 z. -/
def route2163 : Chain :=
  ⟨⟨31487411646226, 79164837199872⟩, 43, [], 43⟩

theorem line2163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31487411646226 79164837199872 :=
  path (face J) hinv route2163 (by decide +kernel)

/-- n = 3336989 (mod 8388608): B = 31491781062418 (mod 79164837199872), clock 43, endpoint 37450167032 + 94143178827 z. -/
def route2164 : Chain :=
  ⟨⟨31491781062418, 79164837199872⟩, 43, [], 43⟩

theorem line2164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31491781062418 79164837199872 :=
  path (face J) hinv route2164 (by decide +kernel)

/-- n = 3337065 (mod 8388608): B = 31492498288402 (mod 79164837199872), clock 43, endpoint 4161224441 + 10460353203 z. -/
def route2165 : Chain :=
  ⟨⟨31492498288402, 79164837199872⟩, 43, [], 43⟩

theorem line2165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31492498288402 79164837199872 :=
  path (face J) hinv route2165 (by decide +kernel)

/-- n = 3337198 (mod 8388608): B = 31493753433874 (mod 79164837199872), clock 43, endpoint 37452512585 + 94143178827 z. -/
def route2166 : Chain :=
  ⟨⟨31493753433874, 79164837199872⟩, 43, [], 43⟩

theorem line2166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31493753433874 79164837199872 :=
  path (face J) hinv route2166 (by decide +kernel)

/-- n = 3337433 (mod 8388608): B = 31495971172114 (mod 79164837199872), clock 43, endpoint 12485049977 + 31381059609 z. -/
def route2167 : Chain :=
  ⟨⟨31495971172114, 79164837199872⟩, 43, [], 43⟩

theorem line2167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31495971172114 79164837199872 :=
  path (face J) hinv route2167 (by decide +kernel)

/-- n = 3337468 (mod 8388608): B = 31496301473554 (mod 79164837199872), clock 43, endpoint 112366628174 + 282429536481 z. -/
def route2168 : Chain :=
  ⟨⟨31496301473554, 79164837199872⟩, 43, [], 43⟩

theorem line2168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31496301473554 79164837199872 :=
  path (face J) hinv route2168 (by decide +kernel)

/-- n = 3337513 (mod 8388608): B = 31496726146834 (mod 79164837199872), clock 43, endpoint 37456047749 + 94143178827 z. -/
def route2169 : Chain :=
  ⟨⟨31496726146834, 79164837199872⟩, 43, [], 43⟩

theorem line2169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31496726146834 79164837199872 :=
  path (face J) hinv route2169 (by decide +kernel)

/-- n = 3337546 (mod 8388608): B = 31497037573906 (mod 79164837199872), clock 43, endpoint 37456418099 + 94143178827 z. -/
def route2170 : Chain :=
  ⟨⟨31497037573906, 79164837199872⟩, 43, [], 43⟩

theorem line2170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31497037573906 79164837199872 :=
  path (face J) hinv route2170 (by decide +kernel)

/-- n = 3337712 (mod 8388608): B = 31498604146450 (mod 79164837199872), clock 43, endpoint 112374843221 + 282429536481 z. -/
def route2171 : Chain :=
  ⟨⟨31498604146450, 79164837199872⟩, 43, [], 43⟩

theorem line2171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31498604146450 79164837199872 :=
  path (face J) hinv route2171 (by decide +kernel)

/-- n = 3337927 (mod 8388608): B = 31500633141010 (mod 79164837199872), clock 43, endpoint 337146245669 + 847288609443 z. -/
def route2172 : Chain :=
  ⟨⟨31500633141010, 79164837199872⟩, 43, [], 43⟩

theorem line2172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31500633141010 79164837199872 :=
  path (face J) hinv route2172 (by decide +kernel)

/-- n = 3337932 (mod 8388608): B = 31500680326930 (mod 79164837199872), clock 43, endpoint 112382250230 + 282429536481 z. -/
def route2173 : Chain :=
  ⟨⟨31500680326930, 79164837199872⟩, 43, [], 43⟩

theorem line2173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31500680326930 79164837199872 :=
  path (face J) hinv route2173 (by decide +kernel)

/-- n = 3338172 (mod 8388608): B = 31502945251090 (mod 79164837199872), clock 43, endpoint 37463443535 + 94143178827 z. -/
def route2174 : Chain :=
  ⟨⟨31502945251090, 79164837199872⟩, 43, [], 43⟩

theorem line2174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31502945251090 79164837199872 :=
  path (face J) hinv route2174 (by decide +kernel)

/-- n = 3338205 (mod 8388608): B = 31503256678162 (mod 79164837199872), clock 43, endpoint 337174324967 + 847288609443 z. -/
def route2175 : Chain :=
  ⟨⟨31503256678162, 79164837199872⟩, 43, [], 43⟩

theorem line2175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31503256678162 79164837199872 :=
  path (face J) hinv route2175 (by decide +kernel)

/-- n = 3338287 (mod 8388608): B = 31504030527250 (mod 79164837199872), clock 43, endpoint 4162748240 + 10460353203 z. -/
def route2176 : Chain :=
  ⟨⟨31504030527250, 79164837199872⟩, 43, [], 43⟩

theorem line2176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31504030527250 79164837199872 :=
  path (face J) hinv route2176 (by decide +kernel)

/-- n = 3338624 (mod 8388608): B = 31507210858258 (mod 79164837199872), clock 43, endpoint 337216645928 + 847288609443 z. -/
def route2177 : Chain :=
  ⟨⟨31507210858258, 79164837199872⟩, 43, [], 43⟩

theorem line2177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31507210858258 79164837199872 :=
  path (face J) hinv route2177 (by decide +kernel)

/-- n = 3338684 (mod 8388608): B = 31507777089298 (mod 79164837199872), clock 43, endpoint 337222706204 + 847288609443 z. -/
def route2178 : Chain :=
  ⟨⟨31507777089298, 79164837199872⟩, 43, [], 43⟩

theorem line2178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31507777089298 79164837199872 :=
  path (face J) hinv route2178 (by decide +kernel)

/-- n = 3339143 (mod 8388608): B = 31512108756754 (mod 79164837199872), clock 43, endpoint 112423022450 + 282429536481 z. -/
def route2179 : Chain :=
  ⟨⟨31512108756754, 79164837199872⟩, 43, [], 43⟩

theorem line2179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31512108756754 79164837199872 :=
  path (face J) hinv route2179 (by decide +kernel)

/-- n = 3339216 (mod 8388608): B = 31512797671186 (mod 79164837199872), clock 43, endpoint 337276440695 + 847288609443 z. -/
def route2180 : Chain :=
  ⟨⟨31512797671186, 79164837199872⟩, 43, [], 43⟩

theorem line2180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31512797671186 79164837199872 :=
  path (face J) hinv route2180 (by decide +kernel)

/-- n = 3339566 (mod 8388608): B = 31516100685586 (mod 79164837199872), clock 43, endpoint 37479088037 + 94143178827 z. -/
def route2181 : Chain :=
  ⟨⟨31516100685586, 79164837199872⟩, 43, [], 43⟩

theorem line2181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31516100685586 79164837199872 :=
  path (face J) hinv route2181 (by decide +kernel)

/-- n = 3339806 (mod 8388608): B = 31518365609746 (mod 79164837199872), clock 43, endpoint 1012008100340 + 2541865828329 z. -/
def route2182 : Chain :=
  ⟨⟨31518365609746, 79164837199872⟩, 43, [], 43⟩

theorem line2182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31518365609746 79164837199872 :=
  path (face J) hinv route2182 (by decide +kernel)

/-- n = 3340114 (mod 8388608): B = 31521272262418 (mod 79164837199872), clock 43, endpoint 112455714296 + 282429536481 z. -/
def route2183 : Chain :=
  ⟨⟨31521272262418, 79164837199872⟩, 43, [], 43⟩

theorem line2183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31521272262418 79164837199872 :=
  path (face J) hinv route2183 (by decide +kernel)

/-- n = 3340285 (mod 8388608): B = 31522886020882 (mod 79164837199872), clock 43, endpoint 12495719063 + 31381059609 z. -/
def route2184 : Chain :=
  ⟨⟨31522886020882, 79164837199872⟩, 43, [], 43⟩

theorem line2184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31522886020882 79164837199872 :=
  path (face J) hinv route2184 (by decide +kernel)

/-- n = 3340750 (mod 8388608): B = 31527274311442 (mod 79164837199872), clock 43, endpoint 37492375763 + 94143178827 z. -/
def route2185 : Chain :=
  ⟨⟨31527274311442, 79164837199872⟩, 43, [], 43⟩

theorem line2185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31527274311442 79164837199872 :=
  path (face J) hinv route2185 (by decide +kernel)

/-- n = 3341506 (mod 8388608): B = 31534408822546 (mod 79164837199872), clock 43, endpoint 4166762240 + 10460353203 z. -/
def route2186 : Chain :=
  ⟨⟨31534408822546, 79164837199872⟩, 43, [], 43⟩

theorem line2186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31534408822546 79164837199872 :=
  path (face J) hinv route2186 (by decide +kernel)

/-- n = 3341924 (mod 8388608): B = 31538353565458 (mod 79164837199872), clock 43, endpoint 112516653782 + 282429536481 z. -/
def route2187 : Chain :=
  ⟨⟨31538353565458, 79164837199872⟩, 43, [], 43⟩

theorem line2187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31538353565458 79164837199872 :=
  path (face J) hinv route2187 (by decide +kernel)

/-- n = 3342210 (mod 8388608): B = 31541052600082 (mod 79164837199872), clock 43, endpoint 37508760965 + 94143178827 z. -/
def route2188 : Chain :=
  ⟨⟨31541052600082, 79164837199872⟩, 43, [], 43⟩

theorem line2188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31541052600082 79164837199872 :=
  path (face J) hinv route2188 (by decide +kernel)

/-- n = 3342296 (mod 8388608): B = 31541864197906 (mod 79164837199872), clock 43, endpoint 112529178362 + 282429536481 z. -/
def route2189 : Chain :=
  ⟨⟨31541864197906, 79164837199872⟩, 43, [], 43⟩

theorem line2189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31541864197906 79164837199872 :=
  path (face J) hinv route2189 (by decide +kernel)

/-- n = 3342377 (mod 8388608): B = 31542628609810 (mod 79164837199872), clock 43, endpoint 112531905488 + 282429536481 z. -/
def route2190 : Chain :=
  ⟨⟨31542628609810, 79164837199872⟩, 43, [], 43⟩

theorem line2190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31542628609810 79164837199872 :=
  path (face J) hinv route2190 (by decide +kernel)

/-- n = 3342454 (mod 8388608): B = 31543355272978 (mod 79164837199872), clock 43, endpoint 37511499314 + 94143178827 z. -/
def route2191 : Chain :=
  ⟨⟨31543355272978, 79164837199872⟩, 43, [], 43⟩

theorem line2191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31543355272978 79164837199872 :=
  path (face J) hinv route2191 (by decide +kernel)

/-- n = 3342825 (mod 8388608): B = 31546856468242 (mod 79164837199872), clock 43, endpoint 112546988858 + 282429536481 z. -/
def route2192 : Chain :=
  ⟨⟨31546856468242, 79164837199872⟩, 43, [], 43⟩

theorem line2192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31546856468242 79164837199872 :=
  path (face J) hinv route2192 (by decide +kernel)

/-- n = 3343178 (mod 8388608): B = 31550187794194 (mod 79164837199872), clock 43, endpoint 12506541527 + 31381059609 z. -/
def route2193 : Chain :=
  ⟨⟨31550187794194, 79164837199872⟩, 43, [], 43⟩

theorem line2193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31550187794194 79164837199872 :=
  path (face J) hinv route2193 (by decide +kernel)

/-- n = 3343235 (mod 8388608): B = 31550725713682 (mod 79164837199872), clock 43, endpoint 112560792824 + 282429536481 z. -/
def route2194 : Chain :=
  ⟨⟨31550725713682, 79164837199872⟩, 43, [], 43⟩

theorem line2194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31550725713682 79164837199872 :=
  path (face J) hinv route2194 (by decide +kernel)

/-- n = 3343410 (mod 8388608): B = 31552377220882 (mod 79164837199872), clock 43, endpoint 112566684764 + 282429536481 z. -/
def route2195 : Chain :=
  ⟨⟨31552377220882, 79164837199872⟩, 43, [], 43⟩

theorem line2195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31552377220882 79164837199872 :=
  path (face J) hinv route2195 (by decide +kernel)

/-- n = 3343475 (mod 8388608): B = 31552990637842 (mod 79164837199872), clock 43, endpoint 37522957733 + 94143178827 z. -/
def route2196 : Chain :=
  ⟨⟨31552990637842, 79164837199872⟩, 43, [], 43⟩

theorem line2196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31552990637842 79164837199872 :=
  path (face J) hinv route2196 (by decide +kernel)

/-- n = 3343747 (mod 8388608): B = 31555557551890 (mod 79164837199872), clock 43, endpoint 337734092864 + 847288609443 z. -/
def route2197 : Chain :=
  ⟨⟨31555557551890, 79164837199872⟩, 43, [], 43⟩

theorem line2197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31555557551890 79164837199872 :=
  path (face J) hinv route2197 (by decide +kernel)

/-- n = 3343943 (mod 8388608): B = 31557407239954 (mod 79164837199872), clock 43, endpoint 112584629927 + 282429536481 z. -/
def route2198 : Chain :=
  ⟨⟨31557407239954, 79164837199872⟩, 43, [], 43⟩

theorem line2198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31557407239954 79164837199872 :=
  path (face J) hinv route2198 (by decide +kernel)

/-- n = 3344113 (mod 8388608): B = 31559011561234 (mod 79164837199872), clock 43, endpoint 4170013094 + 10460353203 z. -/
def route2199 : Chain :=
  ⟨⟨31559011561234, 79164837199872⟩, 43, [], 43⟩

theorem line2199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31559011561234 79164837199872 :=
  path (face J) hinv route2199 (by decide +kernel)

/-- n = 3344210 (mod 8388608): B = 31559926968082 (mod 79164837199872), clock 43, endpoint 1013342574089 + 2541865828329 z. -/
def route2200 : Chain :=
  ⟨⟨31559926968082, 79164837199872⟩, 43, [], 43⟩

theorem line2200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31559926968082 79164837199872 :=
  path (face J) hinv route2200 (by decide +kernel)

/-- n = 3344315 (mod 8388608): B = 31560917872402 (mod 79164837199872), clock 43, endpoint 112597154507 + 282429536481 z. -/
def route2201 : Chain :=
  ⟨⟨31560917872402, 79164837199872⟩, 43, [], 43⟩

theorem line2201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31560917872402 79164837199872 :=
  path (face J) hinv route2201 (by decide +kernel)

/-- n = 3344477 (mod 8388608): B = 31562446696210 (mod 79164837199872), clock 43, endpoint 37534202921 + 94143178827 z. -/
def route2202 : Chain :=
  ⟨⟨31562446696210, 79164837199872⟩, 43, [], 43⟩

theorem line2202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31562446696210 79164837199872 :=
  path (face J) hinv route2202 (by decide +kernel)

/-- n = 3345057 (mod 8388608): B = 31567920262930 (mod 79164837199872), clock 43, endpoint 112622136329 + 282429536481 z. -/
def route2203 : Chain :=
  ⟨⟨31567920262930, 79164837199872⟩, 43, [], 43⟩

theorem line2203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31567920262930 79164837199872 :=
  path (face J) hinv route2203 (by decide +kernel)

/-- n = 3345568 (mod 8388608): B = 31572742663954 (mod 79164837199872), clock 43, endpoint 112639340792 + 282429536481 z. -/
def route2204 : Chain :=
  ⟨⟨31572742663954, 79164837199872⟩, 43, [], 43⟩

theorem line2204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31572742663954 79164837199872 :=
  path (face J) hinv route2204 (by decide +kernel)

/-- n = 3345578 (mod 8388608): B = 31572837035794 (mod 79164837199872), clock 43, endpoint 12515519720 + 31381059609 z. -/
def route2205 : Chain :=
  ⟨⟨31572837035794, 79164837199872⟩, 43, [], 43⟩

theorem line2205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31572837035794 79164837199872 :=
  path (face J) hinv route2205 (by decide +kernel)

/-- n = 3345776 (mod 8388608): B = 31574705598226 (mod 79164837199872), clock 43, endpoint 1013817094040 + 2541865828329 z. -/
def route2206 : Chain :=
  ⟨⟨31574705598226, 79164837199872⟩, 43, [], 43⟩

theorem line2206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31574705598226 79164837199872 :=
  path (face J) hinv route2206 (by decide +kernel)

/-- n = 3345818 (mod 8388608): B = 31575101959954 (mod 79164837199872), clock 43, endpoint 337943273543 + 847288609443 z. -/
def route2207 : Chain :=
  ⟨⟨31575101959954, 79164837199872⟩, 43, [], 43⟩

theorem line2207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31575101959954 79164837199872 :=
  path (face J) hinv route2207 (by decide +kernel)

/-- n = 3345831 (mod 8388608): B = 31575224643346 (mod 79164837199872), clock 43, endpoint 37549398512 + 94143178827 z. -/
def route2208 : Chain :=
  ⟨⟨31575224643346, 79164837199872⟩, 43, [], 43⟩

theorem line2208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31575224643346 79164837199872 :=
  path (face J) hinv route2208 (by decide +kernel)

/-- n = 3346091 (mod 8388608): B = 31577678311186 (mod 79164837199872), clock 43, endpoint 112656949274 + 282429536481 z. -/
def route2209 : Chain :=
  ⟨⟨31577678311186, 79164837199872⟩, 43, [], 43⟩

theorem line2209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31577678311186 79164837199872 :=
  path (face J) hinv route2209 (by decide +kernel)

/-- n = 3346448 (mod 8388608): B = 31581047385874 (mod 79164837199872), clock 43, endpoint 338006906486 + 847288609443 z. -/
def route2210 : Chain :=
  ⟨⟨31581047385874, 79164837199872⟩, 43, [], 43⟩

theorem line2210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31581047385874 79164837199872 :=
  path (face J) hinv route2210 (by decide +kernel)

/-- n = 3346673 (mod 8388608): B = 31583170752274 (mod 79164837199872), clock 43, endpoint 37558848062 + 94143178827 z. -/
def route2211 : Chain :=
  ⟨⟨31583170752274, 79164837199872⟩, 43, [], 43⟩

theorem line2211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31583170752274 79164837199872 :=
  path (face J) hinv route2211 (by decide +kernel)

/-- n = 3347030 (mod 8388608): B = 31586539826962 (mod 79164837199872), clock 43, endpoint 112688563736 + 282429536481 z. -/
def route2212 : Chain :=
  ⟨⟨31586539826962, 79164837199872⟩, 43, [], 43⟩

theorem line2212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31586539826962 79164837199872 :=
  path (face J) hinv route2212 (by decide +kernel)

/-- n = 3347076 (mod 8388608): B = 31586973937426 (mod 79164837199872), clock 43, endpoint 112690112474 + 282429536481 z. -/
def route2213 : Chain :=
  ⟨⟨31586973937426, 79164837199872⟩, 43, [], 43⟩

theorem line2213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31586973937426 79164837199872 :=
  path (face J) hinv route2213 (by decide +kernel)

/-- n = 3347901 (mod 8388608): B = 31594759614226 (mod 79164837199872), clock 43, endpoint 112717888760 + 282429536481 z. -/
def route2214 : Chain :=
  ⟨⟨31594759614226, 79164837199872⟩, 43, [], 43⟩

theorem line2214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31594759614226 79164837199872 :=
  path (face J) hinv route2214 (by decide +kernel)

/-- n = 3348128 (mod 8388608): B = 31596901854994 (mod 79164837199872), clock 43, endpoint 37575177149 + 94143178827 z. -/
def route2215 : Chain :=
  ⟨⟨31596901854994, 79164837199872⟩, 43, [], 43⟩

theorem line2215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31596901854994 79164837199872 :=
  path (face J) hinv route2215 (by decide +kernel)

/-- n = 3348319 (mod 8388608): B = 31598704357138 (mod 79164837199872), clock 43, endpoint 112731962078 + 282429536481 z. -/
def route2216 : Chain :=
  ⟨⟨31598704357138, 79164837199872⟩, 43, [], 43⟩

theorem line2216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31598704357138 79164837199872 :=
  path (face J) hinv route2216 (by decide +kernel)

/-- n = 3348605 (mod 8388608): B = 31601403391762 (mod 79164837199872), clock 43, endpoint 12526843466 + 31381059609 z. -/
def route2217 : Chain :=
  ⟨⟨31601403391762, 79164837199872⟩, 43, [], 43⟩

theorem line2217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31601403391762 79164837199872 :=
  path (face J) hinv route2217 (by decide +kernel)

/-- n = 3349197 (mod 8388608): B = 31606990204690 (mod 79164837199872), clock 43, endpoint 12529058087 + 31381059609 z. -/
def route2218 : Chain :=
  ⟨⟨31606990204690, 79164837199872⟩, 43, [], 43⟩

theorem line2218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31606990204690 79164837199872 :=
  path (face J) hinv route2218 (by decide +kernel)

/-- n = 3349594 (mod 8388608): B = 31610736766738 (mod 79164837199872), clock 43, endpoint 112774889063 + 282429536481 z. -/
def route2219 : Chain :=
  ⟨⟨31610736766738, 79164837199872⟩, 43, [], 43⟩

theorem line2219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31610736766738 79164837199872 :=
  path (face J) hinv route2219 (by decide +kernel)

/-- n = 3349789 (mod 8388608): B = 31612577017618 (mod 79164837199872), clock 43, endpoint 12531272708 + 31381059609 z. -/
def route2220 : Chain :=
  ⟨⟨31612577017618, 79164837199872⟩, 43, [], 43⟩

theorem line2220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31612577017618 79164837199872 :=
  path (face J) hinv route2220 (by decide +kernel)

/-- n = 3349810 (mod 8388608): B = 31612775198482 (mod 79164837199872), clock 43, endpoint 1015039452593 + 2541865828329 z. -/
def route2221 : Chain :=
  ⟨⟨31612775198482, 79164837199872⟩, 43, [], 43⟩

theorem line2221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31612775198482 79164837199872 :=
  path (face J) hinv route2221 (by decide +kernel)

/-- n = 3349920 (mod 8388608): B = 31613813288722 (mod 79164837199872), clock 43, endpoint 112785864905 + 282429536481 z. -/
def route2222 : Chain :=
  ⟨⟨31613813288722, 79164837199872⟩, 43, [], 43⟩

theorem line2222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31613813288722 79164837199872 :=
  path (face J) hinv route2222 (by decide +kernel)

/-- n = 3349999 (mod 8388608): B = 31614558826258 (mod 79164837199872), clock 43, endpoint 12532058300 + 31381059609 z. -/
def route2223 : Chain :=
  ⟨⟨31614558826258, 79164837199872⟩, 43, [], 43⟩

theorem line2223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31614558826258 79164837199872 :=
  path (face J) hinv route2223 (by decide +kernel)

/-- n = 3350528 (mod 8388608): B = 31619551096594 (mod 79164837199872), clock 43, endpoint 338419005554 + 847288609443 z. -/
def route2224 : Chain :=
  ⟨⟨31619551096594, 79164837199872⟩, 43, [], 43⟩

theorem line2224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31619551096594 79164837199872 :=
  path (face J) hinv route2224 (by decide +kernel)

/-- n = 3350674 (mod 8388608): B = 31620928925458 (mod 79164837199872), clock 43, endpoint 37603750250 + 94143178827 z. -/
def route2225 : Chain :=
  ⟨⟨31620928925458, 79164837199872⟩, 43, [], 43⟩

theorem line2225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31620928925458 79164837199872 :=
  path (face J) hinv route2225 (by decide +kernel)

/-- n = 3350878 (mod 8388608): B = 31622854110994 (mod 79164837199872), clock 43, endpoint 37606039688 + 94143178827 z. -/
def route2226 : Chain :=
  ⟨⟨31622854110994, 79164837199872⟩, 43, [], 43⟩

theorem line2226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31622854110994 79164837199872 :=
  path (face J) hinv route2226 (by decide +kernel)

/-- n = 3350941 (mod 8388608): B = 31623448653586 (mod 79164837199872), clock 43, endpoint 12535582241 + 31381059609 z. -/
def route2227 : Chain :=
  ⟨⟨31623448653586, 79164837199872⟩, 43, [], 43⟩

theorem line2227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31623448653586 79164837199872 :=
  path (face J) hinv route2227 (by decide +kernel)

/-- n = 3351263 (mod 8388608): B = 31626487426834 (mod 79164837199872), clock 43, endpoint 37610360444 + 94143178827 z. -/
def route2228 : Chain :=
  ⟨⟨31626487426834, 79164837199872⟩, 43, [], 43⟩

theorem line2228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31626487426834 79164837199872 :=
  path (face J) hinv route2228 (by decide +kernel)

/-- n = 3351346 (mod 8388608): B = 31627270713106 (mod 79164837199872), clock 43, endpoint 1015504882130 + 2541865828329 z. -/
def route2229 : Chain :=
  ⟨⟨31627270713106, 79164837199872⟩, 43, [], 43⟩

theorem line2229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31627270713106 79164837199872 :=
  path (face J) hinv route2229 (by decide +kernel)

/-- n = 3351599 (mod 8388608): B = 31629658320658 (mod 79164837199872), clock 43, endpoint 4179347921 + 10460353203 z. -/
def route2230 : Chain :=
  ⟨⟨31629658320658, 79164837199872⟩, 43, [], 43⟩

theorem line2230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31629658320658 79164837199872 :=
  path (face J) hinv route2230 (by decide +kernel)

/-- n = 3351671 (mod 8388608): B = 31630337797906 (mod 79164837199872), clock 43, endpoint 112844817965 + 282429536481 z. -/
def route2231 : Chain :=
  ⟨⟨31630337797906, 79164837199872⟩, 43, [], 43⟩

theorem line2231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31630337797906 79164837199872 :=
  path (face J) hinv route2231 (by decide +kernel)

/-- n = 3351842 (mod 8388608): B = 31631951556370 (mod 79164837199872), clock 43, endpoint 12538952804 + 31381059609 z. -/
def route2232 : Chain :=
  ⟨⟨31631951556370, 79164837199872⟩, 43, [], 43⟩

theorem line2232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31631951556370 79164837199872 :=
  path (face J) hinv route2232 (by decide +kernel)

/-- n = 3352228 (mod 8388608): B = 31635594309394 (mod 79164837199872), clock 43, endpoint 112863571166 + 282429536481 z. -/
def route2233 : Chain :=
  ⟨⟨31635594309394, 79164837199872⟩, 43, [], 43⟩

theorem line2233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31635594309394 79164837199872 :=
  path (face J) hinv route2233 (by decide +kernel)

/-- n = 3352286 (mod 8388608): B = 31636141666066 (mod 79164837199872), clock 43, endpoint 112865523923 + 282429536481 z. -/
def route2234 : Chain :=
  ⟨⟨31636141666066, 79164837199872⟩, 43, [], 43⟩

theorem line2234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31636141666066 79164837199872 :=
  path (face J) hinv route2234 (by decide +kernel)

/-- n = 3352307 (mod 8388608): B = 31636339846930 (mod 79164837199872), clock 43, endpoint 37622076986 + 94143178827 z. -/
def route2235 : Chain :=
  ⟨⟨31636339846930, 79164837199872⟩, 43, [], 43⟩

theorem line2235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31636339846930 79164837199872 :=
  path (face J) hinv route2235 (by decide +kernel)

/-- n = 3352324 (mod 8388608): B = 31636500279058 (mod 79164837199872), clock 43, endpoint 1015801229837 + 2541865828329 z. -/
def route2236 : Chain :=
  ⟨⟨31636500279058, 79164837199872⟩, 43, [], 43⟩

theorem line2236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31636500279058 79164837199872 :=
  path (face J) hinv route2236 (by decide +kernel)

/-- n = 3352329 (mod 8388608): B = 31636547464978 (mod 79164837199872), clock 43, endpoint 12540774629 + 31381059609 z. -/
def route2237 : Chain :=
  ⟨⟨31636547464978, 79164837199872⟩, 43, [], 43⟩

theorem line2237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31636547464978 79164837199872 :=
  path (face J) hinv route2237 (by decide +kernel)

/-- n = 3352379 (mod 8388608): B = 31637019324178 (mod 79164837199872), clock 43, endpoint 112868655068 + 282429536481 z. -/
def route2238 : Chain :=
  ⟨⟨31637019324178, 79164837199872⟩, 43, [], 43⟩

theorem line2238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31637019324178 79164837199872 :=
  path (face J) hinv route2238 (by decide +kernel)

/-- n = 3352434 (mod 8388608): B = 31637538369298 (mod 79164837199872), clock 43, endpoint 12541167425 + 31381059609 z. -/
def route2239 : Chain :=
  ⟨⟨31637538369298, 79164837199872⟩, 43, [], 43⟩

theorem line2239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31637538369298 79164837199872 :=
  path (face J) hinv route2239 (by decide +kernel)

/-- n = 3352518 (mod 8388608): B = 31638331092754 (mod 79164837199872), clock 43, endpoint 112873334951 + 282429536481 z. -/
def route2240 : Chain :=
  ⟨⟨31638331092754, 79164837199872⟩, 43, [], 43⟩

theorem line2240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31638331092754 79164837199872 :=
  path (face J) hinv route2240 (by decide +kernel)

/-- n = 3353383 (mod 8388608): B = 31646494256914 (mod 79164837199872), clock 43, endpoint 338707373897 + 847288609443 z. -/
def route2241 : Chain :=
  ⟨⟨31646494256914, 79164837199872⟩, 43, [], 43⟩

theorem line2241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31646494256914 79164837199872 :=
  path (face J) hinv route2241 (by decide +kernel)

/-- n = 3353934 (mod 8388608): B = 31651694145298 (mod 79164837199872), clock 43, endpoint 112921009157 + 282429536481 z. -/
def route2242 : Chain :=
  ⟨⟨31651694145298, 79164837199872⟩, 43, [], 43⟩

theorem line2242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31651694145298 79164837199872 :=
  path (face J) hinv route2242 (by decide +kernel)

/-- n = 3354045 (mod 8388608): B = 31652741672722 (mod 79164837199872), clock 43, endpoint 338774238992 + 847288609443 z. -/
def route2243 : Chain :=
  ⟨⟨31652741672722, 79164837199872⟩, 43, [], 43⟩

theorem line2243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31652741672722 79164837199872 :=
  path (face J) hinv route2243 (by decide +kernel)

/-- n = 3355085 (mod 8388608): B = 31662556344082 (mod 79164837199872), clock 43, endpoint 12551084588 + 31381059609 z. -/
def route2244 : Chain :=
  ⟨⟨31662556344082, 79164837199872⟩, 43, [], 43⟩

theorem line2244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31662556344082 79164837199872 :=
  path (face J) hinv route2244 (by decide +kernel)

/-- n = 3355195 (mod 8388608): B = 31663594434322 (mod 79164837199872), clock 43, endpoint 37654488263 + 94143178827 z. -/
def route2245 : Chain :=
  ⟨⟨31663594434322, 79164837199872⟩, 43, [], 43⟩

theorem line2245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31663594434322 79164837199872 :=
  path (face J) hinv route2245 (by decide +kernel)

/-- n = 3355222 (mod 8388608): B = 31663849238290 (mod 79164837199872), clock 43, endpoint 112964373830 + 282429536481 z. -/
def route2246 : Chain :=
  ⟨⟨31663849238290, 79164837199872⟩, 43, [], 43⟩

theorem line2246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31663849238290 79164837199872 :=
  path (face J) hinv route2246 (by decide +kernel)

/-- n = 3355280 (mod 8388608): B = 31664396594962 (mod 79164837199872), clock 43, endpoint 112966326587 + 282429536481 z. -/
def route2247 : Chain :=
  ⟨⟨31664396594962, 79164837199872⟩, 43, [], 43⟩

theorem line2247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31664396594962 79164837199872 :=
  path (face J) hinv route2247 (by decide +kernel)

/-- n = 3355455 (mod 8388608): B = 31666048102162 (mod 79164837199872), clock 43, endpoint 112972218527 + 282429536481 z. -/
def route2248 : Chain :=
  ⟨⟨31666048102162, 79164837199872⟩, 43, [], 43⟩

theorem line2248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31666048102162 79164837199872 :=
  path (face J) hinv route2248 (by decide +kernel)

/-- n = 3355891 (mod 8388608): B = 31670162714386 (mod 79164837199872), clock 43, endpoint 37662299291 + 94143178827 z. -/
def route2249 : Chain :=
  ⟨⟨31670162714386, 79164837199872⟩, 43, [], 43⟩

theorem line2249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31670162714386 79164837199872 :=
  path (face J) hinv route2249 (by decide +kernel)

/-- n = 3356260 (mod 8388608): B = 31673645035282 (mod 79164837199872), clock 43, endpoint 338997964340 + 847288609443 z. -/
def route2250 : Chain :=
  ⟨⟨31673645035282, 79164837199872⟩, 43, [], 43⟩

theorem line2250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31673645035282 79164837199872 :=
  path (face J) hinv route2250 (by decide +kernel)

/-- n = 3356411 (mod 8388608): B = 31675070050066 (mod 79164837199872), clock 43, endpoint 339013216046 + 847288609443 z. -/
def route2251 : Chain :=
  ⟨⟨31675070050066, 79164837199872⟩, 43, [], 43⟩

theorem line2251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31675070050066 79164837199872 :=
  path (face J) hinv route2251 (by decide +kernel)

/-- n = 3356603 (mod 8388608): B = 31676881989394 (mod 79164837199872), clock 43, endpoint 113010869648 + 282429536481 z. -/
def route2252 : Chain :=
  ⟨⟨31676881989394, 79164837199872⟩, 43, [], 43⟩

theorem line2252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31676881989394 79164837199872 :=
  path (face J) hinv route2252 (by decide +kernel)

/-- n = 3356604 (mod 8388608): B = 31676891426578 (mod 79164837199872), clock 43, endpoint 113010903317 + 282429536481 z. -/
def route2253 : Chain :=
  ⟨⟨31676891426578, 79164837199872⟩, 43, [], 43⟩

theorem line2253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31676891426578 79164837199872 :=
  path (face J) hinv route2253 (by decide +kernel)

/-- n = 3356750 (mod 8388608): B = 31678269255442 (mod 79164837199872), clock 43, endpoint 12557313209 + 31381059609 z. -/
def route2254 : Chain :=
  ⟨⟨31678269255442, 79164837199872⟩, 43, [], 43⟩

theorem line2254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31678269255442 79164837199872 :=
  path (face J) hinv route2254 (by decide +kernel)

/-- n = 3356956 (mod 8388608): B = 31680213315346 (mod 79164837199872), clock 43, endpoint 339068263592 + 847288609443 z. -/
def route2255 : Chain :=
  ⟨⟨31680213315346, 79164837199872⟩, 43, [], 43⟩

theorem line2255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31680213315346 79164837199872 :=
  path (face J) hinv route2255 (by decide +kernel)

/-- n = 3357447 (mod 8388608): B = 31684846972690 (mod 79164837199872), clock 43, endpoint 12559920626 + 31381059609 z. -/
def route2256 : Chain :=
  ⟨⟨31684846972690, 79164837199872⟩, 43, [], 43⟩

theorem line2256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31684846972690 79164837199872 :=
  path (face J) hinv route2256 (by decide +kernel)

/-- n = 3357453 (mod 8388608): B = 31684903595794 (mod 79164837199872), clock 43, endpoint 12559943072 + 31381059609 z. -/
def route2257 : Chain :=
  ⟨⟨31684903595794, 79164837199872⟩, 43, [], 43⟩

theorem line2257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31684903595794 79164837199872 :=
  path (face J) hinv route2257 (by decide +kernel)

/-- n = 3357969 (mod 8388608): B = 31689773182738 (mod 79164837199872), clock 43, endpoint 12561873383 + 31381059609 z. -/
def route2258 : Chain :=
  ⟨⟨31689773182738, 79164837199872⟩, 43, [], 43⟩

theorem line2258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31689773182738 79164837199872 :=
  path (face J) hinv route2258 (by decide +kernel)

/-- n = 3358249 (mod 8388608): B = 31692415594258 (mod 79164837199872), clock 43, endpoint 12562920839 + 31381059609 z. -/
def route2259 : Chain :=
  ⟨⟨31692415594258, 79164837199872⟩, 43, [], 43⟩

theorem line2259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31692415594258 79164837199872 :=
  path (face J) hinv route2259 (by decide +kernel)

/-- n = 3358355 (mod 8388608): B = 31693415935762 (mod 79164837199872), clock 43, endpoint 113069856377 + 282429536481 z. -/
def route2260 : Chain :=
  ⟨⟨31693415935762, 79164837199872⟩, 43, [], 43⟩

theorem line2260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31693415935762 79164837199872 :=
  path (face J) hinv route2260 (by decide +kernel)

/-- n = 3358379 (mod 8388608): B = 31693642428178 (mod 79164837199872), clock 43, endpoint 113070664415 + 282429536481 z. -/
def route2261 : Chain :=
  ⟨⟨31693642428178, 79164837199872⟩, 43, [], 43⟩

theorem line2261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31693642428178 79164837199872 :=
  path (face J) hinv route2261 (by decide +kernel)

/-- n = 3358537 (mod 8388608): B = 31695133503250 (mod 79164837199872), clock 43, endpoint 37691994665 + 94143178827 z. -/
def route2262 : Chain :=
  ⟨⟨31695133503250, 79164837199872⟩, 43, [], 43⟩

theorem line2262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31695133503250 79164837199872 :=
  path (face J) hinv route2262 (by decide +kernel)

/-- n = 3358561 (mod 8388608): B = 31695359995666 (mod 79164837199872), clock 43, endpoint 12564088004 + 31381059609 z. -/
def route2263 : Chain :=
  ⟨⟨31695359995666, 79164837199872⟩, 43, [], 43⟩

theorem line2263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31695359995666 79164837199872 :=
  path (face J) hinv route2263 (by decide +kernel)

/-- n = 3358708 (mod 8388608): B = 31696747261714 (mod 79164837199872), clock 43, endpoint 3053207014013 + 7625597484987 z. -/
def route2264 : Chain :=
  ⟨⟨31696747261714, 79164837199872⟩, 43, [], 43⟩

theorem line2264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31696747261714 79164837199872 :=
  path (face J) hinv route2264 (by decide +kernel)

/-- n = 3359086 (mod 8388608): B = 31700314517266 (mod 79164837199872), clock 43, endpoint 113094467849 + 282429536481 z. -/
def route2265 : Chain :=
  ⟨⟨31700314517266, 79164837199872⟩, 43, [], 43⟩

theorem line2265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31700314517266 79164837199872 :=
  path (face J) hinv route2265 (by decide +kernel)

/-- n = 3359458 (mod 8388608): B = 31703825149714 (mod 79164837199872), clock 43, endpoint 113106992429 + 282429536481 z. -/
def route2266 : Chain :=
  ⟨⟨31703825149714, 79164837199872⟩, 43, [], 43⟩

theorem line2266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31703825149714 79164837199872 :=
  path (face J) hinv route2266 (by decide +kernel)

/-- n = 3359616 (mod 8388608): B = 31705316224786 (mod 79164837199872), clock 43, endpoint 37704104003 + 94143178827 z. -/
def route2267 : Chain :=
  ⟨⟨31705316224786, 79164837199872⟩, 43, [], 43⟩

theorem line2267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31705316224786 79164837199872 :=
  path (face J) hinv route2267 (by decide +kernel)

/-- n = 3359790 (mod 8388608): B = 31706958294802 (mod 79164837199872), clock 43, endpoint 37706056760 + 94143178827 z. -/
def route2268 : Chain :=
  ⟨⟨31706958294802, 79164837199872⟩, 43, [], 43⟩

theorem line2268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31706958294802 79164837199872 :=
  path (face J) hinv route2268 (by decide +kernel)

/-- n = 3359987 (mod 8388608): B = 31708817420050 (mod 79164837199872), clock 43, endpoint 12569422547 + 31381059609 z. -/
def route2269 : Chain :=
  ⟨⟨31708817420050, 79164837199872⟩, 43, [], 43⟩

theorem line2269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31708817420050 79164837199872 :=
  path (face J) hinv route2269 (by decide +kernel)

/-- n = 3360050 (mod 8388608): B = 31709411962642 (mod 79164837199872), clock 43, endpoint 113126924018 + 282429536481 z. -/
def route2270 : Chain :=
  ⟨⟨31709411962642, 79164837199872⟩, 43, [], 43⟩

theorem line2270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31709411962642 79164837199872 :=
  path (face J) hinv route2270 (by decide +kernel)

/-- n = 3360116 (mod 8388608): B = 31710034816786 (mod 79164837199872), clock 43, endpoint 339387438359 + 847288609443 z. -/
def route2271 : Chain :=
  ⟨⟨31710034816786, 79164837199872⟩, 43, [], 43⟩

theorem line2271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31710034816786 79164837199872 :=
  path (face J) hinv route2271 (by decide +kernel)

/-- n = 3361033 (mod 8388608): B = 31718688714514 (mod 79164837199872), clock 43, endpoint 4191111848 + 10460353203 z. -/
def route2272 : Chain :=
  ⟨⟨31718688714514, 79164837199872⟩, 43, [], 43⟩

theorem line2272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31718688714514 79164837199872 :=
  path (face J) hinv route2272 (by decide +kernel)

/-- n = 3361394 (mod 8388608): B = 31722095537938 (mod 79164837199872), clock 43, endpoint 37724058038 + 94143178827 z. -/
def route2273 : Chain :=
  ⟨⟨31722095537938, 79164837199872⟩, 43, [], 43⟩

theorem line2273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31722095537938 79164837199872 :=
  path (face J) hinv route2273 (by decide +kernel)

/-- n = 3361582 (mod 8388608): B = 31723869728530 (mod 79164837199872), clock 43, endpoint 113178503738 + 282429536481 z. -/
def route2274 : Chain :=
  ⟨⟨31723869728530, 79164837199872⟩, 43, [], 43⟩

theorem line2274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31723869728530 79164837199872 :=
  path (face J) hinv route2274 (by decide +kernel)

/-- n = 3361667 (mod 8388608): B = 31724671889170 (mod 79164837199872), clock 43, endpoint 3055896869465 + 7625597484987 z. -/
def route2275 : Chain :=
  ⟨⟨31724671889170, 79164837199872⟩, 43, [], 43⟩

theorem line2275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31724671889170 79164837199872 :=
  path (face J) hinv route2275 (by decide +kernel)

/-- n = 3361670 (mod 8388608): B = 31724700200722 (mod 79164837199872), clock 43, endpoint 37727155514 + 94143178827 z. -/
def route2276 : Chain :=
  ⟨⟨31724700200722, 79164837199872⟩, 43, [], 43⟩

theorem line2276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31724700200722 79164837199872 :=
  path (face J) hinv route2276 (by decide +kernel)

/-- n = 3361671 (mod 8388608): B = 31724709637906 (mod 79164837199872), clock 43, endpoint 37727166737 + 94143178827 z. -/
def route2277 : Chain :=
  ⟨⟨31724709637906, 79164837199872⟩, 43, [], 43⟩

theorem line2277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31724709637906 79164837199872 :=
  path (face J) hinv route2277 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14Depth23F
