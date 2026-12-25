import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 G: 1796 of 32315 merged classes

Row (2,1) is `B = 82 + 1152 n` (mali's V J map n-70e7a5cbda).
Depth <= 22 merged classes were formalized separately
(UnifiedMergedRow1Depth22 n-a49c92b707 and earlier batches);
these are the minimal equal-clock merged classes at depth 23,
excluding largest subclasses. Residues n mod 8388608 begin
120, 679, 831, 1406, ...
(full list in summary.json of the generating work directory).
Arms `B` and `9B-1` meet at equal clock 30, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 32315/8388608 of row parameter,
pairwise disjoint, disjoint from depth <= 22 classes and from mali's
largest paid row-1 class `n = 121 (mod 512)` (32 excluded
largest subclasses). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1Depth23G
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 2761777 (mod 8388608): B = 3181567186 (mod 9663676416), clock 30, endpoint 382650743 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨3181567186, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3181567186 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 2762256 (mod 8388608): B = 3182118994 (mod 9663676416), clock 30, endpoint 382717109 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨3182118994, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182118994 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2762446 (mod 8388608): B = 3182337874 (mod 9663676416), clock 30, endpoint 382743434 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨3182337874, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182337874 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2762523 (mod 8388608): B = 3182426578 (mod 9663676416), clock 30, endpoint 127584701 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨3182426578, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182426578 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2762598 (mod 8388608): B = 3182512978 (mod 9663676416), clock 30, endpoint 382764494 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨3182512978, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182512978 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2762783 (mod 8388608): B = 3182726098 (mod 9663676416), clock 30, endpoint 382790126 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨3182726098, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182726098 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2762893 (mod 8388608): B = 3182852818 (mod 9663676416), clock 30, endpoint 382805372 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨3182852818, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3182852818 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2763031 (mod 8388608): B = 3183011794 (mod 9663676416), clock 30, endpoint 382824488 + 1162261467 z. -/
def route7 : Chain :=
  ⟨⟨3183011794, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3183011794 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2763103 (mod 8388608): B = 3183094738 (mod 9663676416), clock 30, endpoint 127611488 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨3183094738, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3183094738 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2763715 (mod 8388608): B = 3183799762 (mod 9663676416), clock 30, endpoint 382919258 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨3183799762, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3183799762 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2764047 (mod 8388608): B = 3184182226 (mod 9663676416), clock 30, endpoint 42551696 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨3184182226, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3184182226 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2764299 (mod 8388608): B = 3184472530 (mod 9663676416), clock 30, endpoint 42555575 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨3184472530, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3184472530 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2764818 (mod 8388608): B = 3185070418 (mod 9663676416), clock 30, endpoint 1149216239 + 3486784401 z. -/
def route12 : Chain :=
  ⟨⟨3185070418, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3185070418 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2764977 (mod 8388608): B = 3185253586 (mod 9663676416), clock 30, endpoint 383094110 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨3185253586, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3185253586 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2765051 (mod 8388608): B = 3185338834 (mod 9663676416), clock 30, endpoint 14189051 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨3185338834, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3185338834 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2765325 (mod 8388608): B = 3185654482 (mod 9663676416), clock 30, endpoint 42571370 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨3185654482, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3185654482 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2765763 (mod 8388608): B = 3186159058 (mod 9663676416), clock 30, endpoint 127734338 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨3186159058, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3186159058 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2766099 (mod 8388608): B = 3186546130 (mod 9663676416), clock 30, endpoint 42583286 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨3186546130, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3186546130 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2766648 (mod 8388608): B = 3187178578 (mod 9663676416), clock 30, endpoint 1149976892 + 3486784401 z. -/
def route18 : Chain :=
  ⟨⟨3187178578, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3187178578 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2766958 (mod 8388608): B = 3187535698 (mod 9663676416), clock 30, endpoint 1150105745 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨3187535698, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3187535698 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2766983 (mod 8388608): B = 3187564498 (mod 9663676416), clock 30, endpoint 383372048 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨3187564498, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3187564498 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2767719 (mod 8388608): B = 3188412370 (mod 9663676416), clock 30, endpoint 42608225 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨3188412370, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3188412370 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2767954 (mod 8388608): B = 3188683090 (mod 9663676416), clock 30, endpoint 383506580 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨3188683090, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3188683090 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2768142 (mod 8388608): B = 3188899666 (mod 9663676416), clock 30, endpoint 127844210 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨3188899666, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3188899666 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2768175 (mod 8388608): B = 3188937682 (mod 9663676416), clock 30, endpoint 42615245 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨3188937682, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3188937682 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2768180 (mod 8388608): B = 3188943442 (mod 9663676416), clock 30, endpoint 127845965 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨3188943442, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3188943442 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2768287 (mod 8388608): B = 3189066706 (mod 9663676416), clock 30, endpoint 1150658156 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨3189066706, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3189066706 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2768403 (mod 8388608): B = 3189200338 (mod 9663676416), clock 30, endpoint 42618755 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨3189200338, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3189200338 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 2768522 (mod 8388608): B = 3189337426 (mod 9663676416), clock 30, endpoint 127861760 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨3189337426, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3189337426 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 2768750 (mod 8388608): B = 3189600082 (mod 9663676416), clock 30, endpoint 127872290 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨3189600082, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3189600082 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 2768917 (mod 8388608): B = 3189792466 (mod 9663676416), clock 30, endpoint 127880003 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨3189792466, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3189792466 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 2768952 (mod 8388608): B = 3189832786 (mod 9663676416), clock 30, endpoint 383644856 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨3189832786, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3189832786 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 2769023 (mod 8388608): B = 3189914578 (mod 9663676416), clock 30, endpoint 383654693 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨3189914578, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3189914578 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 2769861 (mod 8388608): B = 3190879954 (mod 9663676416), clock 30, endpoint 42641201 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨3190879954, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3190879954 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 2770082 (mod 8388608): B = 3191134546 (mod 9663676416), clock 30, endpoint 42644603 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨3191134546, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3191134546 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 2770434 (mod 8388608): B = 3191540050 (mod 9663676416), clock 30, endpoint 383850191 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨3191540050, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3191540050 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 2770734 (mod 8388608): B = 3191885650 (mod 9663676416), clock 30, endpoint 127963919 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨3191885650, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3191885650 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 2770776 (mod 8388608): B = 3191934034 (mod 9663676416), clock 30, endpoint 383897576 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨3191934034, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3191934034 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 2770859 (mod 8388608): B = 3192029650 (mod 9663676416), clock 30, endpoint 383909078 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨3192029650, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3192029650 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 2772319 (mod 8388608): B = 3193711570 (mod 9663676416), clock 30, endpoint 384111362 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨3193711570, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3193711570 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 2772911 (mod 8388608): B = 3194393554 (mod 9663676416), clock 30, endpoint 384193388 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨3194393554, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3194393554 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 2773358 (mod 8388608): B = 3194908498 (mod 9663676416), clock 30, endpoint 384255317 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨3194908498, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3194908498 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 2773396 (mod 8388608): B = 3194952274 (mod 9663676416), clock 30, endpoint 384260582 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨3194952274, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3194952274 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 2773607 (mod 8388608): B = 3195195346 (mod 9663676416), clock 30, endpoint 128096606 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨3195195346, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3195195346 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 2773714 (mod 8388608): B = 3195318610 (mod 9663676416), clock 30, endpoint 1152913925 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨3195318610, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3195318610 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 2773738 (mod 8388608): B = 3195346258 (mod 9663676416), clock 30, endpoint 384307967 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨3195346258, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3195346258 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 2773760 (mod 8388608): B = 3195371602 (mod 9663676416), clock 30, endpoint 384311015 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨3195371602, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3195371602 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 2773830 (mod 8388608): B = 3195452242 (mod 9663676416), clock 30, endpoint 42702302 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨3195452242, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3195452242 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 2773966 (mod 8388608): B = 3195608914 (mod 9663676416), clock 30, endpoint 384339557 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨3195608914, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3195608914 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 2774063 (mod 8388608): B = 3195720658 (mod 9663676416), clock 30, endpoint 128117666 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨3195720658, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3195720658 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 2774158 (mod 8388608): B = 3195830098 (mod 9663676416), clock 30, endpoint 384366161 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨3195830098, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3195830098 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 2774626 (mod 8388608): B = 3196369234 (mod 9663676416), clock 30, endpoint 1153293005 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨3196369234, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3196369234 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 2775464 (mod 8388608): B = 3197334610 (mod 9663676416), clock 30, endpoint 42727457 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨3197334610, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3197334610 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 2775889 (mod 8388608): B = 3197824210 (mod 9663676416), clock 30, endpoint 384605993 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨3197824210, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3197824210 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 2775918 (mod 8388608): B = 3197857618 (mod 9663676416), clock 30, endpoint 1153830035 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨3197857618, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3197857618 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 2775981 (mod 8388608): B = 3197930194 (mod 9663676416), clock 30, endpoint 14245139 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨3197930194, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3197930194 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 2776335 (mod 8388608): B = 3198338002 (mod 9663676416), clock 30, endpoint 128222597 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨3198338002, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3198338002 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 2776374 (mod 8388608): B = 3198382930 (mod 9663676416), clock 30, endpoint 1154019575 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨3198382930, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3198382930 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 2777027 (mod 8388608): B = 3199135186 (mod 9663676416), clock 30, endpoint 128254556 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨3199135186, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3199135186 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 2777121 (mod 8388608): B = 3199243474 (mod 9663676416), clock 30, endpoint 14250989 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨3199243474, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3199243474 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 2777191 (mod 8388608): B = 3199324114 (mod 9663676416), clock 30, endpoint 384786389 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨3199324114, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3199324114 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 2777363 (mod 8388608): B = 3199522258 (mod 9663676416), clock 30, endpoint 14252231 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨3199522258, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3199522258 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 2777863 (mod 8388608): B = 3200098258 (mod 9663676416), clock 30, endpoint 128293166 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨3200098258, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3200098258 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 2778023 (mod 8388608): B = 3200282578 (mod 9663676416), clock 30, endpoint 128300555 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨3200282578, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3200282578 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 2778169 (mod 8388608): B = 3200450770 (mod 9663676416), clock 30, endpoint 42769100 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨3200450770, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3200450770 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 2778202 (mod 8388608): B = 3200488786 (mod 9663676416), clock 30, endpoint 384926465 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨3200488786, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3200488786 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 2778217 (mod 8388608): B = 3200506066 (mod 9663676416), clock 30, endpoint 384928544 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨3200506066, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3200506066 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 2778547 (mod 8388608): B = 3200886226 (mod 9663676416), clock 30, endpoint 128324756 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨3200886226, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3200886226 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 2779071 (mod 8388608): B = 3201489874 (mod 9663676416), clock 30, endpoint 385046867 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨3201489874, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3201489874 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 2779294 (mod 8388608): B = 3201746770 (mod 9663676416), clock 30, endpoint 385077764 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨3201746770, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3201746770 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 2781809 (mod 8388608): B = 3204644050 (mod 9663676416), clock 30, endpoint 385426223 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨3204644050, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3204644050 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 2782131 (mod 8388608): B = 3205014994 (mod 9663676416), clock 30, endpoint 385470839 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨3205014994, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3205014994 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 2782179 (mod 8388608): B = 3205070290 (mod 9663676416), clock 30, endpoint 14276945 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨3205070290, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3205070290 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 2782459 (mod 8388608): B = 3205392850 (mod 9663676416), clock 30, endpoint 128505428 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨3205392850, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3205392850 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 2783729 (mod 8388608): B = 3206855890 (mod 9663676416), clock 30, endpoint 1157076731 + 3486784401 z. -/
def route74 : Chain :=
  ⟨⟨3206855890, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3206855890 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 2783786 (mod 8388608): B = 3206921554 (mod 9663676416), clock 30, endpoint 385700141 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨3206921554, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3206921554 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 2783974 (mod 8388608): B = 3207138130 (mod 9663676416), clock 30, endpoint 128575397 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨3207138130, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3207138130 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 2784361 (mod 8388608): B = 3207583954 (mod 9663676416), clock 30, endpoint 128593271 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨3207583954, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3207583954 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 2784622 (mod 8388608): B = 3207884626 (mod 9663676416), clock 30, endpoint 385815971 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨3207884626, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3207884626 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 2784898 (mod 8388608): B = 3208202578 (mod 9663676416), clock 30, endpoint 385854212 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨3208202578, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208202578 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 2784926 (mod 8388608): B = 3208234834 (mod 9663676416), clock 30, endpoint 385858091 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨3208234834, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208234834 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 2785009 (mod 8388608): B = 3208330450 (mod 9663676416), clock 30, endpoint 42874400 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨3208330450, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208330450 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 2785202 (mod 8388608): B = 3208552786 (mod 9663676416), clock 30, endpoint 385896332 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨3208552786, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208552786 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 2785228 (mod 8388608): B = 3208582738 (mod 9663676416), clock 30, endpoint 128633312 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨3208582738, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208582738 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 2785234 (mod 8388608): B = 3208589650 (mod 9663676416), clock 30, endpoint 1157702294 + 3486784401 z. -/
def route84 : Chain :=
  ⟨⟨3208589650, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208589650 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 2785239 (mod 8388608): B = 3208595410 (mod 9663676416), clock 30, endpoint 1157704373 + 3486784401 z. -/
def route85 : Chain :=
  ⟨⟨3208595410, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208595410 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 2785266 (mod 8388608): B = 3208626514 (mod 9663676416), clock 30, endpoint 128635067 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨3208626514, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208626514 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 2785342 (mod 8388608): B = 3208714066 (mod 9663676416), clock 30, endpoint 128638577 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨3208714066, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208714066 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 2785616 (mod 8388608): B = 3209029714 (mod 9663676416), clock 30, endpoint 128651231 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨3209029714, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209029714 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 2785693 (mod 8388608): B = 3209118418 (mod 9663676416), clock 30, endpoint 42884930 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨3209118418, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209118418 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 2785699 (mod 8388608): B = 3209125330 (mod 9663676416), clock 30, endpoint 14295008 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨3209125330, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209125330 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 2785715 (mod 8388608): B = 3209143762 (mod 9663676416), clock 30, endpoint 1157902229 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨3209143762, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209143762 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 2785831 (mod 8388608): B = 3209277394 (mod 9663676416), clock 30, endpoint 1157950442 + 3486784401 z. -/
def route92 : Chain :=
  ⟨⟨3209277394, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209277394 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 2785844 (mod 8388608): B = 3209292370 (mod 9663676416), clock 30, endpoint 128661761 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨3209292370, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209292370 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 2785881 (mod 8388608): B = 3209334994 (mod 9663676416), clock 30, endpoint 385990409 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨3209334994, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209334994 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 2785912 (mod 8388608): B = 3209370706 (mod 9663676416), clock 30, endpoint 128664902 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨3209370706, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209370706 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 2786059 (mod 8388608): B = 3209540050 (mod 9663676416), clock 30, endpoint 42890564 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨3209540050, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209540050 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 2786110 (mod 8388608): B = 3209598802 (mod 9663676416), clock 30, endpoint 128674046 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨3209598802, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209598802 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 2786152 (mod 8388608): B = 3209647186 (mod 9663676416), clock 30, endpoint 386027957 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨3209647186, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3209647186 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 2787067 (mod 8388608): B = 3210701266 (mod 9663676416), clock 30, endpoint 14302028 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨3210701266, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3210701266 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 2787193 (mod 8388608): B = 3210846418 (mod 9663676416), clock 30, endpoint 14302676 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨3210846418, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3210846418 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 2787375 (mod 8388608): B = 3211056082 (mod 9663676416), clock 30, endpoint 386197409 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨3211056082, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3211056082 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 2787429 (mod 8388608): B = 3211118290 (mod 9663676416), clock 30, endpoint 386204888 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨3211118290, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3211118290 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 2787717 (mod 8388608): B = 3211450066 (mod 9663676416), clock 30, endpoint 386244794 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨3211450066, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3211450066 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 2787781 (mod 8388608): B = 3211523794 (mod 9663676416), clock 30, endpoint 128751221 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨3211523794, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3211523794 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 2787966 (mod 8388608): B = 3211736914 (mod 9663676416), clock 30, endpoint 42919922 + 129140163 z. -/
def route105 : Chain :=
  ⟨⟨3211736914, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3211736914 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 2788070 (mod 8388608): B = 3211856722 (mod 9663676416), clock 30, endpoint 386293700 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨3211856722, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3211856722 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 2788998 (mod 8388608): B = 3212925778 (mod 9663676416), clock 30, endpoint 14311937 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨3212925778, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3212925778 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 2789304 (mod 8388608): B = 3213278290 (mod 9663676416), clock 30, endpoint 386464673 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨3213278290, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3213278290 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 2789586 (mod 8388608): B = 3213603154 (mod 9663676416), clock 30, endpoint 42944861 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨3213603154, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3213603154 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 2790026 (mod 8388608): B = 3214110034 (mod 9663676416), clock 30, endpoint 386564708 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨3214110034, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3214110034 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 2790350 (mod 8388608): B = 3214483282 (mod 9663676416), clock 30, endpoint 1159828796 + 3486784401 z. -/
def route111 : Chain :=
  ⟨⟨3214483282, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3214483282 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 2790567 (mod 8388608): B = 3214733266 (mod 9663676416), clock 30, endpoint 1159918994 + 3486784401 z. -/
def route112 : Chain :=
  ⟨⟨3214733266, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3214733266 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 2791170 (mod 8388608): B = 3215427922 (mod 9663676416), clock 30, endpoint 1160169635 + 3486784401 z. -/
def route113 : Chain :=
  ⟨⟨3215427922, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3215427922 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 2791377 (mod 8388608): B = 3215666386 (mod 9663676416), clock 30, endpoint 128917298 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨3215666386, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3215666386 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 2791771 (mod 8388608): B = 3216120274 (mod 9663676416), clock 30, endpoint 128935496 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨3216120274, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3216120274 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 2791864 (mod 8388608): B = 3216227410 (mod 9663676416), clock 30, endpoint 1160458103 + 3486784401 z. -/
def route116 : Chain :=
  ⟨⟨3216227410, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3216227410 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 2792783 (mod 8388608): B = 3217286098 (mod 9663676416), clock 30, endpoint 128982233 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨3217286098, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3217286098 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 2793011 (mod 8388608): B = 3217548754 (mod 9663676416), clock 30, endpoint 128992763 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨3217548754, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3217548754 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 2793279 (mod 8388608): B = 3217857490 (mod 9663676416), clock 30, endpoint 387015419 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨3217857490, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3217857490 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 2793502 (mod 8388608): B = 3218114386 (mod 9663676416), clock 30, endpoint 387046316 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨3218114386, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218114386 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 2793816 (mod 8388608): B = 3218476114 (mod 9663676416), clock 30, endpoint 129029942 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨3218476114, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218476114 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 2793991 (mod 8388608): B = 3218677714 (mod 9663676416), clock 30, endpoint 387114068 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨3218677714, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218677714 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 2794011 (mod 8388608): B = 3218700754 (mod 9663676416), clock 30, endpoint 387116840 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨3218700754, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218700754 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 2794034 (mod 8388608): B = 3218727250 (mod 9663676416), clock 30, endpoint 387120026 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨3218727250, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218727250 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 2794072 (mod 8388608): B = 3218771026 (mod 9663676416), clock 30, endpoint 387125291 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨3218771026, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218771026 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 2794239 (mod 8388608): B = 3218963410 (mod 9663676416), clock 30, endpoint 387148430 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨3218963410, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3218963410 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 2794543 (mod 8388608): B = 3219313618 (mod 9663676416), clock 30, endpoint 387190550 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨3219313618, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3219313618 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 2795367 (mod 8388608): B = 3220262866 (mod 9663676416), clock 30, endpoint 129101573 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨3220262866, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3220262866 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 2795569 (mod 8388608): B = 3220495570 (mod 9663676416), clock 30, endpoint 387332705 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨3220495570, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3220495570 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 2795755 (mod 8388608): B = 3220709842 (mod 9663676416), clock 30, endpoint 129119492 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨3220709842, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3220709842 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 2795823 (mod 8388608): B = 3220788178 (mod 9663676416), clock 30, endpoint 129122633 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨3220788178, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3220788178 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 2795827 (mod 8388608): B = 3220792786 (mod 9663676416), clock 30, endpoint 387368450 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨3220792786, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3220792786 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 2796053 (mod 8388608): B = 3221053138 (mod 9663676416), clock 30, endpoint 43044419 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨3221053138, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221053138 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 2796152 (mod 8388608): B = 3221167186 (mod 9663676416), clock 30, endpoint 387413480 + 1162261467 z. -/
def route134 : Chain :=
  ⟨⟨3221167186, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221167186 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 2796199 (mod 8388608): B = 3221221330 (mod 9663676416), clock 30, endpoint 1162259975 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨3221221330, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221221330 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 2796342 (mod 8388608): B = 3221386066 (mod 9663676416), clock 30, endpoint 387439805 + 1162261467 z. -/
def route136 : Chain :=
  ⟨⟨3221386066, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221386066 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 2796759 (mod 8388608): B = 3221866450 (mod 9663676416), clock 30, endpoint 94161912122 + 282429536481 z. -/
def route137 : Chain :=
  ⟨⟨3221866450, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221866450 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 2796842 (mod 8388608): B = 3221962066 (mod 9663676416), clock 30, endpoint 129169694 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨3221962066, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3221962066 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 2796955 (mod 8388608): B = 3222092242 (mod 9663676416), clock 30, endpoint 387524738 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨3222092242, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3222092242 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 2797027 (mod 8388608): B = 3222175186 (mod 9663676416), clock 30, endpoint 14353139 + 43046721 z. -/
def route140 : Chain :=
  ⟨⟨3222175186, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3222175186 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 2797298 (mod 8388608): B = 3222487378 (mod 9663676416), clock 30, endpoint 129190754 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨3222487378, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3222487378 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 2797619 (mod 8388608): B = 3222857170 (mod 9663676416), clock 30, endpoint 387616736 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨3222857170, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3222857170 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 2797673 (mod 8388608): B = 3222919378 (mod 9663676416), clock 30, endpoint 43069358 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨3222919378, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3222919378 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 2797741 (mod 8388608): B = 3222997714 (mod 9663676416), clock 30, endpoint 14356802 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨3222997714, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3222997714 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 2797763 (mod 8388608): B = 3223023058 (mod 9663676416), clock 30, endpoint 43070744 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨3223023058, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3223023058 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 2797982 (mod 8388608): B = 3223275346 (mod 9663676416), clock 30, endpoint 129222344 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨3223275346, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3223275346 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 2798789 (mod 8388608): B = 3224205010 (mod 9663676416), clock 30, endpoint 43086539 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨3224205010, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3224205010 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 2798975 (mod 8388608): B = 3224419282 (mod 9663676416), clock 30, endpoint 129268205 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨3224419282, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3224419282 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 2799350 (mod 8388608): B = 3224851282 (mod 9663676416), clock 30, endpoint 129285524 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨3224851282, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3224851282 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 2799571 (mod 8388608): B = 3225105874 (mod 9663676416), clock 30, endpoint 1163661572 + 3486784401 z. -/
def route150 : Chain :=
  ⟨⟨3225105874, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3225105874 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 2799576 (mod 8388608): B = 3225111634 (mod 9663676416), clock 30, endpoint 1163663648 + 3486784401 z. -/
def route151 : Chain :=
  ⟨⟨3225111634, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3225111634 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 2799808 (mod 8388608): B = 3225378898 (mod 9663676416), clock 30, endpoint 387920027 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨3225378898, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3225378898 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 2800067 (mod 8388608): B = 3225677266 (mod 9663676416), clock 30, endpoint 43106213 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨3225677266, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3225677266 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 2801040 (mod 8388608): B = 3226798162 (mod 9663676416), clock 30, endpoint 14373731 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨3226798162, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3226798162 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 2801093 (mod 8388608): B = 3226859218 (mod 9663676416), clock 30, endpoint 43122008 + 129140163 z. -/
def route155 : Chain :=
  ⟨⟨3226859218, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3226859218 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 2801098 (mod 8388608): B = 3226864978 (mod 9663676416), clock 30, endpoint 129366254 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨3226864978, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3226864978 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 2801123 (mod 8388608): B = 3226893778 (mod 9663676416), clock 30, endpoint 4791386 + 14348907 z. -/
def route157 : Chain :=
  ⟨⟨3226893778, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3226893778 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 2801370 (mod 8388608): B = 3227178322 (mod 9663676416), clock 30, endpoint 1164409337 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨3227178322, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3227178322 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 2801490 (mod 8388608): B = 3227316562 (mod 9663676416), clock 30, endpoint 388153073 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨3227316562, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3227316562 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 2801497 (mod 8388608): B = 3227324626 (mod 9663676416), clock 30, endpoint 388154045 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨3227324626, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3227324626 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 2801540 (mod 8388608): B = 3227374162 (mod 9663676416), clock 30, endpoint 388160000 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨3227374162, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3227374162 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 2801984 (mod 8388608): B = 3227885650 (mod 9663676416), clock 30, endpoint 388221518 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨3227885650, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3227885650 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 2802246 (mod 8388608): B = 3228187474 (mod 9663676416), clock 30, endpoint 129419273 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨3228187474, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3228187474 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 2802334 (mod 8388608): B = 3228288850 (mod 9663676416), clock 30, endpoint 3494430092 + 10460353203 z. -/
def route164 : Chain :=
  ⟨⟨3228288850, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3228288850 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 2802440 (mod 8388608): B = 3228410962 (mod 9663676416), clock 30, endpoint 388284698 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨3228410962, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3228410962 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 2802744 (mod 8388608): B = 3228761170 (mod 9663676416), clock 30, endpoint 388326818 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨3228761170, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3228761170 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 2802886 (mod 8388608): B = 3228924754 (mod 9663676416), clock 30, endpoint 43149611 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨3228924754, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3228924754 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 2803303 (mod 8388608): B = 3229405138 (mod 9663676416), clock 30, endpoint 1165212803 + 3486784401 z. -/
def route168 : Chain :=
  ⟨⟨3229405138, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3229405138 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 2803636 (mod 8388608): B = 3229788754 (mod 9663676416), clock 30, endpoint 388450406 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨3229788754, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3229788754 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 2804316 (mod 8388608): B = 3230572114 (mod 9663676416), clock 30, endpoint 43171625 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨3230572114, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3230572114 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 2804319 (mod 8388608): B = 3230575570 (mod 9663676416), clock 30, endpoint 1165635110 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨3230575570, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3230575570 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 2804359 (mod 8388608): B = 3230621650 (mod 9663676416), clock 30, endpoint 129516860 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨3230621650, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3230621650 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 2804627 (mod 8388608): B = 3230930386 (mod 9663676416), clock 30, endpoint 43176413 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨3230930386, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3230930386 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 2805149 (mod 8388608): B = 3231531730 (mod 9663676416), clock 30, endpoint 129553346 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨3231531730, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3231531730 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 2805326 (mod 8388608): B = 3231735634 (mod 9663676416), clock 30, endpoint 388684559 + 1162261467 z. -/
def route175 : Chain :=
  ⟨⟨3231735634, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3231735634 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 2805366 (mod 8388608): B = 3231781714 (mod 9663676416), clock 30, endpoint 388690103 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨3231781714, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3231781714 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 2805608 (mod 8388608): B = 3232060498 (mod 9663676416), clock 30, endpoint 43191515 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨3232060498, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3232060498 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 2805727 (mod 8388608): B = 3232197586 (mod 9663676416), clock 30, endpoint 129580040 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨3232197586, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3232197586 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 2806054 (mod 8388608): B = 3232574290 (mod 9663676416), clock 30, endpoint 129595142 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨3232574290, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3232574290 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 2806392 (mod 8388608): B = 3232963666 (mod 9663676416), clock 30, endpoint 388832258 + 1162261467 z. -/
def route180 : Chain :=
  ⟨⟨3232963666, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3232963666 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 2806704 (mod 8388608): B = 3233323090 (mod 9663676416), clock 30, endpoint 388875485 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨3233323090, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3233323090 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 2806786 (mod 8388608): B = 3233417554 (mod 9663676416), clock 30, endpoint 43209650 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨3233417554, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3233417554 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 2807189 (mod 8388608): B = 3233881810 (mod 9663676416), clock 30, endpoint 14405285 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨3233881810, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3233881810 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 2807768 (mod 8388608): B = 3234548818 (mod 9663676416), clock 30, endpoint 1167068711 + 3486784401 z. -/
def route184 : Chain :=
  ⟨⟨3234548818, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234548818 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 2807902 (mod 8388608): B = 3234703186 (mod 9663676416), clock 30, endpoint 43226831 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨3234703186, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234703186 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 2808007 (mod 8388608): B = 3234824146 (mod 9663676416), clock 30, endpoint 129685340 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨3234824146, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234824146 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 2808121 (mod 8388608): B = 3234955474 (mod 9663676416), clock 30, endpoint 129690605 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨3234955474, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3234955474 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 2808753 (mod 8388608): B = 3235683538 (mod 9663676416), clock 30, endpoint 389159378 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨3235683538, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3235683538 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 2808883 (mod 8388608): B = 3235833298 (mod 9663676416), clock 30, endpoint 389177390 + 1162261467 z. -/
def route189 : Chain :=
  ⟨⟨3235833298, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3235833298 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 2808952 (mod 8388608): B = 3235912786 (mod 9663676416), clock 30, endpoint 43242995 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨3235912786, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3235912786 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 2809087 (mod 8388608): B = 3236068306 (mod 9663676416), clock 30, endpoint 1167616964 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨3236068306, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3236068306 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 2809193 (mod 8388608): B = 3236190418 (mod 9663676416), clock 30, endpoint 129740114 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨3236190418, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3236190418 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 2809562 (mod 8388608): B = 3236615506 (mod 9663676416), clock 30, endpoint 389271467 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨3236615506, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3236615506 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 2809866 (mod 8388608): B = 3236965714 (mod 9663676416), clock 30, endpoint 389313587 + 1162261467 z. -/
def route194 : Chain :=
  ⟨⟨3236965714, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3236965714 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 2809991 (mod 8388608): B = 3237109714 (mod 9663676416), clock 30, endpoint 129776969 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨3237109714, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237109714 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 2810279 (mod 8388608): B = 3237441490 (mod 9663676416), clock 30, endpoint 389370809 + 1162261467 z. -/
def route196 : Chain :=
  ⟨⟨3237441490, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237441490 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 2810295 (mod 8388608): B = 3237459922 (mod 9663676416), clock 30, endpoint 129791009 + 387420489 z. -/
def route197 : Chain :=
  ⟨⟨3237459922, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237459922 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 2810322 (mod 8388608): B = 3237491026 (mod 9663676416), clock 30, endpoint 389376767 + 1162261467 z. -/
def route198 : Chain :=
  ⟨⟨3237491026, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237491026 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 2810339 (mod 8388608): B = 3237510610 (mod 9663676416), clock 30, endpoint 129793043 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨3237510610, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237510610 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 2810398 (mod 8388608): B = 3237578578 (mod 9663676416), clock 30, endpoint 389387297 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨3237578578, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237578578 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 2810495 (mod 8388608): B = 3237690322 (mod 9663676416), clock 30, endpoint 14422250 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨3237690322, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237690322 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 2810515 (mod 8388608): B = 3237713362 (mod 9663676416), clock 30, endpoint 129801170 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨3237713362, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237713362 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 2810527 (mod 8388608): B = 3237727186 (mod 9663676416), clock 30, endpoint 389405171 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨3237727186, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237727186 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 2810610 (mod 8388608): B = 3237822802 (mod 9663676416), clock 30, endpoint 389416673 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨3237822802, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3237822802 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 2810930 (mod 8388608): B = 3238191442 (mod 9663676416), clock 30, endpoint 389461007 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨3238191442, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3238191442 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 2811045 (mod 8388608): B = 3238323922 (mod 9663676416), clock 30, endpoint 129825647 + 387420489 z. -/
def route206 : Chain :=
  ⟨⟨3238323922, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3238323922 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 2811059 (mod 8388608): B = 3238340050 (mod 9663676416), clock 30, endpoint 389478881 + 1162261467 z. -/
def route207 : Chain :=
  ⟨⟨3238340050, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3238340050 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 2811237 (mod 8388608): B = 3238545106 (mod 9663676416), clock 30, endpoint 129834515 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨3238545106, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3238545106 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 2811538 (mod 8388608): B = 3238891858 (mod 9663676416), clock 30, endpoint 389545247 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨3238891858, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3238891858 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 2812111 (mod 8388608): B = 3239551954 (mod 9663676416), clock 30, endpoint 129874880 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨3239551954, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3239551954 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 2812311 (mod 8388608): B = 3239782354 (mod 9663676416), clock 30, endpoint 3506871125 + 10460353203 z. -/
def route211 : Chain :=
  ⟨⟨3239782354, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3239782354 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 2813255 (mod 8388608): B = 3240869842 (mod 9663676416), clock 30, endpoint 389783141 + 1162261467 z. -/
def route212 : Chain :=
  ⟨⟨3240869842, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3240869842 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 2813595 (mod 8388608): B = 3241261522 (mod 9663676416), clock 30, endpoint 43314473 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨3241261522, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3241261522 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 2814038 (mod 8388608): B = 3241771858 (mod 9663676416), clock 30, endpoint 389891627 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨3241771858, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3241771858 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 2814315 (mod 8388608): B = 3242090962 (mod 9663676416), clock 30, endpoint 129976670 + 387420489 z. -/
def route215 : Chain :=
  ⟨⟨3242090962, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3242090962 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 2815638 (mod 8388608): B = 3243615058 (mod 9663676416), clock 30, endpoint 130037771 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨3243615058, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3243615058 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 2815738 (mod 8388608): B = 3243730258 (mod 9663676416), clock 30, endpoint 390127166 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨3243730258, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3243730258 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 2815817 (mod 8388608): B = 3243821266 (mod 9663676416), clock 30, endpoint 390138113 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨3243821266, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3243821266 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 2815849 (mod 8388608): B = 3243858130 (mod 9663676416), clock 30, endpoint 1170427637 + 3486784401 z. -/
def route219 : Chain :=
  ⟨⟨3243858130, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3243858130 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 2816195 (mod 8388608): B = 3244256722 (mod 9663676416), clock 30, endpoint 14451500 + 43046721 z. -/
def route220 : Chain :=
  ⟨⟨3244256722, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3244256722 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 2816355 (mod 8388608): B = 3244441042 (mod 9663676416), clock 30, endpoint 43356962 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨3244441042, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3244441042 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 2816436 (mod 8388608): B = 3244534354 (mod 9663676416), clock 30, endpoint 130074626 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨3244534354, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3244534354 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 2816562 (mod 8388608): B = 3244679506 (mod 9663676416), clock 30, endpoint 390241334 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨3244679506, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3244679506 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 2816687 (mod 8388608): B = 3244823506 (mod 9663676416), clock 30, endpoint 43362074 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨3244823506, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3244823506 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 2817008 (mod 8388608): B = 3245193298 (mod 9663676416), clock 30, endpoint 43367015 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨3245193298, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245193298 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 2817039 (mod 8388608): B = 3245229010 (mod 9663676416), clock 30, endpoint 43367492 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨3245229010, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245229010 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 2817090 (mod 8388608): B = 3245287762 (mod 9663676416), clock 30, endpoint 130104830 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨3245287762, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245287762 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 2817221 (mod 8388608): B = 3245438674 (mod 9663676416), clock 30, endpoint 14456765 + 43046721 z. -/
def route228 : Chain :=
  ⟨⟨3245438674, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245438674 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 2817322 (mod 8388608): B = 3245555026 (mod 9663676416), clock 30, endpoint 390346634 + 1162261467 z. -/
def route229 : Chain :=
  ⟨⟨3245555026, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245555026 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 2817381 (mod 8388608): B = 3245622994 (mod 9663676416), clock 30, endpoint 43372757 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨3245622994, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245622994 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 2817495 (mod 8388608): B = 3245754322 (mod 9663676416), clock 30, endpoint 1171111808 + 3486784401 z. -/
def route231 : Chain :=
  ⟨⟨3245754322, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3245754322 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 2817774 (mod 8388608): B = 3246075730 (mod 9663676416), clock 30, endpoint 130136420 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨3246075730, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246075730 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 2817778 (mod 8388608): B = 3246080338 (mod 9663676416), clock 30, endpoint 390409814 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨3246080338, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246080338 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 2817837 (mod 8388608): B = 3246148306 (mod 9663676416), clock 30, endpoint 43379777 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨3246148306, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246148306 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 2817938 (mod 8388608): B = 3246264658 (mod 9663676416), clock 30, endpoint 3513887831 + 10460353203 z. -/
def route235 : Chain :=
  ⟨⟨3246264658, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246264658 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 2817968 (mod 8388608): B = 3246299218 (mod 9663676416), clock 30, endpoint 390436139 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨3246299218, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246299218 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 2818405 (mod 8388608): B = 3246802642 (mod 9663676416), clock 30, endpoint 1171490060 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨3246802642, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246802642 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 2819028 (mod 8388608): B = 3247520338 (mod 9663676416), clock 30, endpoint 130194335 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨3247520338, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3247520338 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 2819207 (mod 8388608): B = 3247726546 (mod 9663676416), clock 30, endpoint 390607805 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨3247726546, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3247726546 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 2819332 (mod 8388608): B = 3247870546 (mod 9663676416), clock 30, endpoint 130208375 + 387420489 z. -/
def route240 : Chain :=
  ⟨⟨3247870546, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3247870546 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 2819511 (mod 8388608): B = 3248076754 (mod 9663676416), clock 30, endpoint 390649925 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨3248076754, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3248076754 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 2819630 (mod 8388608): B = 3248213842 (mod 9663676416), clock 30, endpoint 43407380 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨3248213842, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3248213842 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 2819663 (mod 8388608): B = 3248251858 (mod 9663676416), clock 30, endpoint 390670985 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨3248251858, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3248251858 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 2820647 (mod 8388608): B = 3249385426 (mod 9663676416), clock 30, endpoint 130269107 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨3249385426, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3249385426 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 2820755 (mod 8388608): B = 3249509842 (mod 9663676416), clock 30, endpoint 390822284 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨3249509842, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3249509842 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 2821272 (mod 8388608): B = 3250105426 (mod 9663676416), clock 30, endpoint 390893915 + 1162261467 z. -/
def route246 : Chain :=
  ⟨⟨3250105426, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3250105426 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 2821440 (mod 8388608): B = 3250298962 (mod 9663676416), clock 30, endpoint 43435244 + 129140163 z. -/
def route247 : Chain :=
  ⟨⟨3250298962, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3250298962 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 2821614 (mod 8388608): B = 3250499410 (mod 9663676416), clock 30, endpoint 390941300 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨3250499410, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3250499410 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 2822103 (mod 8388608): B = 3251062738 (mod 9663676416), clock 30, endpoint 3519081470 + 10460353203 z. -/
def route249 : Chain :=
  ⟨⟨3251062738, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3251062738 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 2823021 (mod 8388608): B = 3252120274 (mod 9663676416), clock 30, endpoint 14486528 + 43046721 z. -/
def route250 : Chain :=
  ⟨⟨3252120274, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252120274 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 2823026 (mod 8388608): B = 3252126034 (mod 9663676416), clock 30, endpoint 130378979 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨3252126034, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252126034 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 2823074 (mod 8388608): B = 3252181330 (mod 9663676416), clock 30, endpoint 43460399 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨3252181330, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252181330 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 2823093 (mod 8388608): B = 3252203218 (mod 9663676416), clock 30, endpoint 130382075 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨3252203218, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252203218 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 2823302 (mod 8388608): B = 3252443986 (mod 9663676416), clock 30, endpoint 43463909 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨3252443986, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252443986 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 2823480 (mod 8388608): B = 3252649042 (mod 9663676416), clock 30, endpoint 1173599516 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨3252649042, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252649042 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 2823528 (mod 8388608): B = 3252704338 (mod 9663676416), clock 30, endpoint 1173619469 + 3486784401 z. -/
def route256 : Chain :=
  ⟨⟨3252704338, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252704338 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 2824175 (mod 8388608): B = 3253449682 (mod 9663676416), clock 30, endpoint 14492450 + 43046721 z. -/
def route257 : Chain :=
  ⟨⟨3253449682, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3253449682 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 2824447 (mod 8388608): B = 3253763026 (mod 9663676416), clock 30, endpoint 130444607 + 387420489 z. -/
def route258 : Chain :=
  ⟨⟨3253763026, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3253763026 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 2824453 (mod 8388608): B = 3253769938 (mod 9663676416), clock 30, endpoint 43481630 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨3253769938, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3253769938 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 2824927 (mod 8388608): B = 3254315986 (mod 9663676416), clock 30, endpoint 391400324 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨3254315986, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3254315986 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 2825321 (mod 8388608): B = 3254769874 (mod 9663676416), clock 30, endpoint 130484972 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨3254769874, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3254769874 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 2825751 (mod 8388608): B = 3255265234 (mod 9663676416), clock 30, endpoint 391514492 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨3255265234, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3255265234 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 2825899 (mod 8388608): B = 3255435730 (mod 9663676416), clock 30, endpoint 130511666 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨3255435730, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3255435730 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 2826803 (mod 8388608): B = 3256477138 (mod 9663676416), clock 30, endpoint 130553417 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨3256477138, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3256477138 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 2827247 (mod 8388608): B = 3256988626 (mod 9663676416), clock 30, endpoint 391721771 + 1162261467 z. -/
def route265 : Chain :=
  ⟨⟨3256988626, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3256988626 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 2827371 (mod 8388608): B = 3257131474 (mod 9663676416), clock 30, endpoint 130579649 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨3257131474, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3257131474 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 2827419 (mod 8388608): B = 3257186770 (mod 9663676416), clock 30, endpoint 130581866 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨3257186770, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3257186770 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 2827474 (mod 8388608): B = 3257250130 (mod 9663676416), clock 30, endpoint 391753217 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨3257250130, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3257250130 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 2827480 (mod 8388608): B = 3257257042 (mod 9663676416), clock 30, endpoint 130584683 + 387420489 z. -/
def route269 : Chain :=
  ⟨⟨3257257042, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3257257042 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 2828565 (mod 8388608): B = 3258506962 (mod 9663676416), clock 30, endpoint 130634795 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨3258506962, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3258506962 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 2829709 (mod 8388608): B = 3259824850 (mod 9663676416), clock 30, endpoint 4840283 + 14348907 z. -/
def route271 : Chain :=
  ⟨⟨3259824850, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3259824850 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 2830406 (mod 8388608): B = 3260627794 (mod 9663676416), clock 30, endpoint 130719818 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨3260627794, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3260627794 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 2830895 (mod 8388608): B = 3261191122 (mod 9663676416), clock 30, endpoint 43580801 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨3261191122, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3261191122 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 2831394 (mod 8388608): B = 3261765970 (mod 9663676416), clock 30, endpoint 130765448 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨3261765970, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3261765970 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 2831406 (mod 8388608): B = 3261779794 (mod 9663676416), clock 30, endpoint 392298005 + 1162261467 z. -/
def route275 : Chain :=
  ⟨⟨3261779794, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3261779794 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 2832014 (mod 8388608): B = 3262480210 (mod 9663676416), clock 30, endpoint 3531440207 + 10460353203 z. -/
def route276 : Chain :=
  ⟨⟨3262480210, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3262480210 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 2832147 (mod 8388608): B = 3262633426 (mod 9663676416), clock 30, endpoint 1177202018 + 3486784401 z. -/
def route277 : Chain :=
  ⟨⟨3262633426, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3262633426 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 2832618 (mod 8388608): B = 3263176018 (mod 9663676416), clock 30, endpoint 130821977 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨3263176018, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263176018 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 2832724 (mod 8388608): B = 3263298130 (mod 9663676416), clock 30, endpoint 130826873 + 387420489 z. -/
def route279 : Chain :=
  ⟨⟨3263298130, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263298130 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 2832838 (mod 8388608): B = 3263429458 (mod 9663676416), clock 30, endpoint 130832138 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨3263429458, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263429458 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 2833154 (mod 8388608): B = 3263793490 (mod 9663676416), clock 30, endpoint 392540195 + 1162261467 z. -/
def route281 : Chain :=
  ⟨⟨3263793490, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263793490 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 2833161 (mod 8388608): B = 3263801554 (mod 9663676416), clock 30, endpoint 392541167 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨3263801554, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263801554 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 2833210 (mod 8388608): B = 3263858002 (mod 9663676416), clock 30, endpoint 392547953 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨3263858002, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263858002 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 2833410 (mod 8388608): B = 3264088402 (mod 9663676416), clock 30, endpoint 392575664 + 1162261467 z. -/
def route284 : Chain :=
  ⟨⟨3264088402, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3264088402 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 2833492 (mod 8388608): B = 3264182866 (mod 9663676416), clock 30, endpoint 130862342 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨3264182866, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3264182866 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 2834104 (mod 8388608): B = 3264887890 (mod 9663676416), clock 30, endpoint 1178015456 + 3486784401 z. -/
def route286 : Chain :=
  ⟨⟨3264887890, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3264887890 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 2834274 (mod 8388608): B = 3265083730 (mod 9663676416), clock 30, endpoint 392695373 + 1162261467 z. -/
def route287 : Chain :=
  ⟨⟨3265083730, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3265083730 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 2834550 (mod 8388608): B = 3265401682 (mod 9663676416), clock 30, endpoint 43637069 + 129140163 z. -/
def route288 : Chain :=
  ⟨⟨3265401682, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3265401682 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 2834579 (mod 8388608): B = 3265435090 (mod 9663676416), clock 30, endpoint 1178212898 + 3486784401 z. -/
def route289 : Chain :=
  ⟨⟨3265435090, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3265435090 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 2834776 (mod 8388608): B = 3265662034 (mod 9663676416), clock 30, endpoint 130921643 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨3265662034, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3265662034 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 2835274 (mod 8388608): B = 3266235730 (mod 9663676416), clock 30, endpoint 392833925 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨3266235730, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3266235730 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 2835683 (mod 8388608): B = 3266706898 (mod 9663676416), clock 30, endpoint 43654511 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨3266706898, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3266706898 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 2836738 (mod 8388608): B = 3267922258 (mod 9663676416), clock 30, endpoint 10611992675 + 31381059609 z. -/
def route293 : Chain :=
  ⟨⟨3267922258, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3267922258 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 2837175 (mod 8388608): B = 3268425682 (mod 9663676416), clock 30, endpoint 3537875819 + 10460353203 z. -/
def route294 : Chain :=
  ⟨⟨3268425682, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3268425682 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 2837560 (mod 8388608): B = 3268869202 (mod 9663676416), clock 30, endpoint 393150656 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨3268869202, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3268869202 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 2837991 (mod 8388608): B = 3269365714 (mod 9663676416), clock 30, endpoint 43690043 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨3269365714, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3269365714 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 2838904 (mod 8388608): B = 3270417490 (mod 9663676416), clock 30, endpoint 10620095510 + 31381059609 z. -/
def route297 : Chain :=
  ⟨⟨3270417490, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3270417490 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 2838932 (mod 8388608): B = 3270449746 (mod 9663676416), clock 30, endpoint 1180022249 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨3270449746, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3270449746 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 2838972 (mod 8388608): B = 3270495826 (mod 9663676416), clock 30, endpoint 131115431 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨3270495826, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3270495826 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 2839312 (mod 8388608): B = 3270887506 (mod 9663676416), clock 30, endpoint 1180180199 + 3486784401 z. -/
def route300 : Chain :=
  ⟨⟨3270887506, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3270887506 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 2839360 (mod 8388608): B = 3270942802 (mod 9663676416), clock 30, endpoint 1180200152 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨3270942802, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3270942802 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 2839470 (mod 8388608): B = 3271069522 (mod 9663676416), clock 30, endpoint 1180245872 + 3486784401 z. -/
def route302 : Chain :=
  ⟨⟨3271069522, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3271069522 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 2840286 (mod 8388608): B = 3272009554 (mod 9663676416), clock 30, endpoint 131176118 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨3272009554, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3272009554 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 2840366 (mod 8388608): B = 3272101714 (mod 9663676416), clock 30, endpoint 1180618301 + 3486784401 z. -/
def route304 : Chain :=
  ⟨⟨3272101714, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3272101714 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 2840607 (mod 8388608): B = 3272379346 (mod 9663676416), clock 30, endpoint 393572825 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨3272379346, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3272379346 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 2840640 (mod 8388608): B = 3272417362 (mod 9663676416), clock 30, endpoint 393577397 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨3272417362, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3272417362 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 2841123 (mod 8388608): B = 3272973778 (mod 9663676416), clock 30, endpoint 131214773 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨3272973778, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3272973778 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 2841191 (mod 8388608): B = 3273052114 (mod 9663676416), clock 30, endpoint 131217914 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨3273052114, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273052114 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 2841329 (mod 8388608): B = 3273211090 (mod 9663676416), clock 30, endpoint 393672860 + 1162261467 z. -/
def route309 : Chain :=
  ⟨⟨3273211090, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273211090 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 2841383 (mod 8388608): B = 3273273298 (mod 9663676416), clock 30, endpoint 393680342 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨3273273298, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273273298 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 2841703 (mod 8388608): B = 3273641938 (mod 9663676416), clock 30, endpoint 14582396 + 43046721 z. -/
def route311 : Chain :=
  ⟨⟨3273641938, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273641938 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 2841735 (mod 8388608): B = 3273678802 (mod 9663676416), clock 30, endpoint 393729113 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨3273678802, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273678802 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 2841913 (mod 8388608): B = 3273883858 (mod 9663676416), clock 30, endpoint 131251259 + 387420489 z. -/
def route313 : Chain :=
  ⟨⟨3273883858, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273883858 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 2841919 (mod 8388608): B = 3273890770 (mod 9663676416), clock 30, endpoint 1181263817 + 3486784401 z. -/
def route314 : Chain :=
  ⟨⟨3273890770, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3273890770 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 2842035 (mod 8388608): B = 3274024402 (mod 9663676416), clock 30, endpoint 131256893 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨3274024402, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274024402 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 2842062 (mod 8388608): B = 3274055506 (mod 9663676416), clock 30, endpoint 393774419 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨3274055506, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274055506 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 2842191 (mod 8388608): B = 3274204114 (mod 9663676416), clock 30, endpoint 393792293 + 1162261467 z. -/
def route317 : Chain :=
  ⟨⟨3274204114, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274204114 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 2842217 (mod 8388608): B = 3274234066 (mod 9663676416), clock 30, endpoint 131265299 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨3274234066, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274234066 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 2842366 (mod 8388608): B = 3274405714 (mod 9663676416), clock 30, endpoint 393816539 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨3274405714, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274405714 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 2842453 (mod 8388608): B = 3274505938 (mod 9663676416), clock 30, endpoint 131276198 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨3274505938, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274505938 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 2842643 (mod 8388608): B = 3274724818 (mod 9663676416), clock 30, endpoint 131284973 + 387420489 z. -/
def route321 : Chain :=
  ⟨⟨3274724818, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274724818 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 2842757 (mod 8388608): B = 3274856146 (mod 9663676416), clock 30, endpoint 131290238 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨3274856146, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274856146 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 2842863 (mod 8388608): B = 3274978258 (mod 9663676416), clock 30, endpoint 131295134 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨3274978258, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3274978258 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 2843046 (mod 8388608): B = 3275189074 (mod 9663676416), clock 30, endpoint 131303585 + 387420489 z. -/
def route324 : Chain :=
  ⟨⟨3275189074, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3275189074 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 2843175 (mod 8388608): B = 3275337682 (mod 9663676416), clock 30, endpoint 131309543 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨3275337682, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3275337682 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 2843549 (mod 8388608): B = 3275768530 (mod 9663676416), clock 30, endpoint 43775606 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨3275768530, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3275768530 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 2843831 (mod 8388608): B = 3276093394 (mod 9663676416), clock 30, endpoint 1182058553 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨3276093394, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3276093394 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 2844539 (mod 8388608): B = 3276909010 (mod 9663676416), clock 30, endpoint 131372543 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨3276909010, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3276909010 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 2844718 (mod 8388608): B = 3277115218 (mod 9663676416), clock 30, endpoint 131380805 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨3277115218, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3277115218 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 2844923 (mod 8388608): B = 3277351378 (mod 9663676416), clock 30, endpoint 14598920 + 43046721 z. -/
def route330 : Chain :=
  ⟨⟨3277351378, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3277351378 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 2845022 (mod 8388608): B = 3277465426 (mod 9663676416), clock 30, endpoint 131394845 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨3277465426, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3277465426 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 2845060 (mod 8388608): B = 3277509202 (mod 9663676416), clock 30, endpoint 1182569402 + 3486784401 z. -/
def route332 : Chain :=
  ⟨⟨3277509202, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3277509202 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 2845231 (mod 8388608): B = 3277706194 (mod 9663676416), clock 30, endpoint 394213493 + 1162261467 z. -/
def route333 : Chain :=
  ⟨⟨3277706194, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3277706194 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 2845445 (mod 8388608): B = 3277952722 (mod 9663676416), clock 30, endpoint 131414381 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨3277952722, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3277952722 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 2845951 (mod 8388608): B = 3278535634 (mod 9663676416), clock 30, endpoint 394313249 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨3278535634, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3278535634 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 2846065 (mod 8388608): B = 3278666962 (mod 9663676416), clock 30, endpoint 394329044 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨3278666962, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3278666962 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 2846533 (mod 8388608): B = 3279206098 (mod 9663676416), clock 30, endpoint 14607182 + 43046721 z. -/
def route337 : Chain :=
  ⟨⟨3279206098, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3279206098 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 2847527 (mod 8388608): B = 3280351186 (mod 9663676416), clock 30, endpoint 3550784465 + 10460353203 z. -/
def route338 : Chain :=
  ⟨⟨3280351186, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3280351186 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 2848458 (mod 8388608): B = 3281423698 (mod 9663676416), clock 30, endpoint 1183981799 + 3486784401 z. -/
def route339 : Chain :=
  ⟨⟨3281423698, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281423698 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 2848520 (mod 8388608): B = 3281495122 (mod 9663676416), clock 30, endpoint 394669190 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨3281495122, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281495122 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 2848568 (mod 8388608): B = 3281550418 (mod 9663676416), clock 30, endpoint 394675841 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨3281550418, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281550418 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 2848678 (mod 8388608): B = 3281677138 (mod 9663676416), clock 30, endpoint 131563694 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨3281677138, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281677138 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 2848910 (mod 8388608): B = 3281944402 (mod 9663676416), clock 30, endpoint 394723226 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨3281944402, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3281944402 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 2849194 (mod 8388608): B = 3282271570 (mod 9663676416), clock 30, endpoint 394762574 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨3282271570, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3282271570 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 2849438 (mod 8388608): B = 3282552658 (mod 9663676416), clock 30, endpoint 131598794 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨3282552658, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3282552658 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 2849584 (mod 8388608): B = 3282720850 (mod 9663676416), clock 30, endpoint 43868513 + 129140163 z. -/
def route346 : Chain :=
  ⟨⟨3282720850, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3282720850 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 2850019 (mod 8388608): B = 3283221970 (mod 9663676416), clock 30, endpoint 394876883 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨3283221970, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3283221970 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 2850111 (mod 8388608): B = 3283327954 (mod 9663676416), clock 30, endpoint 394889627 + 1162261467 z. -/
def route348 : Chain :=
  ⟨⟨3283327954, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3283327954 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 2850586 (mod 8388608): B = 3283875154 (mod 9663676416), clock 30, endpoint 1184866316 + 3486784401 z. -/
def route349 : Chain :=
  ⟨⟨3283875154, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3283875154 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 2851095 (mod 8388608): B = 3284461522 (mod 9663676416), clock 30, endpoint 1185077891 + 3486784401 z. -/
def route350 : Chain :=
  ⟨⟨3284461522, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3284461522 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 2851439 (mod 8388608): B = 3284857810 (mod 9663676416), clock 30, endpoint 43897070 + 129140163 z. -/
def route351 : Chain :=
  ⟨⟨3284857810, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3284857810 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 2851636 (mod 8388608): B = 3285084754 (mod 9663676416), clock 30, endpoint 43900103 + 129140163 z. -/
def route352 : Chain :=
  ⟨⟨3285084754, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3285084754 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 2851859 (mod 8388608): B = 3285341650 (mod 9663676416), clock 30, endpoint 395131817 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨3285341650, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3285341650 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 2851896 (mod 8388608): B = 3285384274 (mod 9663676416), clock 30, endpoint 1185410828 + 3486784401 z. -/
def route354 : Chain :=
  ⟨⟨3285384274, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3285384274 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 2852034 (mod 8388608): B = 3285543250 (mod 9663676416), clock 30, endpoint 395156063 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨3285543250, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3285543250 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 2852566 (mod 8388608): B = 3286156114 (mod 9663676416), clock 30, endpoint 395229773 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨3286156114, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3286156114 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 2853445 (mod 8388608): B = 3287168722 (mod 9663676416), clock 30, endpoint 14642651 + 43046721 z. -/
def route357 : Chain :=
  ⟨⟨3287168722, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3287168722 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 2853604 (mod 8388608): B = 3287351890 (mod 9663676416), clock 30, endpoint 395373590 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨3287351890, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3287351890 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 2854090 (mod 8388608): B = 3287911762 (mod 9663676416), clock 30, endpoint 1186322780 + 3486784401 z. -/
def route359 : Chain :=
  ⟨⟨3287911762, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3287911762 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 2854130 (mod 8388608): B = 3287957842 (mod 9663676416), clock 30, endpoint 43938497 + 129140163 z. -/
def route360 : Chain :=
  ⟨⟨3287957842, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3287957842 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 2854840 (mod 8388608): B = 3288775762 (mod 9663676416), clock 30, endpoint 1186634522 + 3486784401 z. -/
def route361 : Chain :=
  ⟨⟨3288775762, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3288775762 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 2855144 (mod 8388608): B = 3289125970 (mod 9663676416), clock 30, endpoint 1186760882 + 3486784401 z. -/
def route362 : Chain :=
  ⟨⟨3289125970, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3289125970 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 2856275 (mod 8388608): B = 3290428882 (mod 9663676416), clock 30, endpoint 3561692978 + 10460353203 z. -/
def route363 : Chain :=
  ⟨⟨3290428882, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3290428882 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 2856578 (mod 8388608): B = 3290777938 (mod 9663676416), clock 30, endpoint 1187356934 + 3486784401 z. -/
def route364 : Chain :=
  ⟨⟨3290777938, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3290777938 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 2856766 (mod 8388608): B = 3290994514 (mod 9663676416), clock 30, endpoint 43979078 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨3290994514, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3290994514 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 2856902 (mod 8388608): B = 3291151186 (mod 9663676416), clock 30, endpoint 1187491610 + 3486784401 z. -/
def route366 : Chain :=
  ⟨⟨3291151186, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3291151186 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 2857030 (mod 8388608): B = 3291298642 (mod 9663676416), clock 30, endpoint 131949425 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨3291298642, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3291298642 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 2857259 (mod 8388608): B = 3291562450 (mod 9663676416), clock 30, endpoint 131960000 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨3291562450, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3291562450 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 2857307 (mod 8388608): B = 3291617746 (mod 9663676416), clock 30, endpoint 14662469 + 43046721 z. -/
def route369 : Chain :=
  ⟨⟨3291617746, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3291617746 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 2857449 (mod 8388608): B = 3291781330 (mod 9663676416), clock 30, endpoint 131968775 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨3291781330, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3291781330 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 2857785 (mod 8388608): B = 3292168402 (mod 9663676416), clock 30, endpoint 43994765 + 129140163 z. -/
def route371 : Chain :=
  ⟨⟨3292168402, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292168402 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 2857816 (mod 8388608): B = 3292204114 (mod 9663676416), clock 30, endpoint 43995242 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨3292204114, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292204114 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 2858074 (mod 8388608): B = 3292501330 (mod 9663676416), clock 30, endpoint 395992919 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨3292501330, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292501330 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 2858247 (mod 8388608): B = 3292700626 (mod 9663676416), clock 30, endpoint 132005630 + 387420489 z. -/
def route374 : Chain :=
  ⟨⟨3292700626, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292700626 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 2858498 (mod 8388608): B = 3292989778 (mod 9663676416), clock 30, endpoint 1188155000 + 3486784401 z. -/
def route375 : Chain :=
  ⟨⟨3292989778, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3292989778 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 2858616 (mod 8388608): B = 3293125714 (mod 9663676416), clock 30, endpoint 396068015 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨3293125714, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3293125714 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 2858654 (mod 8388608): B = 3293169490 (mod 9663676416), clock 30, endpoint 396073280 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨3293169490, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3293169490 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 2859038 (mod 8388608): B = 3293611858 (mod 9663676416), clock 30, endpoint 1188379451 + 3486784401 z. -/
def route378 : Chain :=
  ⟨⟨3293611858, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3293611858 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 2859106 (mod 8388608): B = 3293690194 (mod 9663676416), clock 30, endpoint 132045302 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨3293690194, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3293690194 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 2859239 (mod 8388608): B = 3293843410 (mod 9663676416), clock 30, endpoint 396154334 + 1162261467 z. -/
def route380 : Chain :=
  ⟨⟨3293843410, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3293843410 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 2859480 (mod 8388608): B = 3294121042 (mod 9663676416), clock 30, endpoint 396187724 + 1162261467 z. -/
def route381 : Chain :=
  ⟨⟨3294121042, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3294121042 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 2859923 (mod 8388608): B = 3294631378 (mod 9663676416), clock 30, endpoint 396249104 + 1162261467 z. -/
def route382 : Chain :=
  ⟨⟨3294631378, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3294631378 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 2859949 (mod 8388608): B = 3294661330 (mod 9663676416), clock 30, endpoint 132084236 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨3294661330, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3294661330 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 2860211 (mod 8388608): B = 3294963154 (mod 9663676416), clock 30, endpoint 1188867017 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨3294963154, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3294963154 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 2860854 (mod 8388608): B = 3295703890 (mod 9663676416), clock 30, endpoint 132126032 + 387420489 z. -/
def route385 : Chain :=
  ⟨⟨3295703890, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3295703890 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 2861291 (mod 8388608): B = 3296207314 (mod 9663676416), clock 30, endpoint 396438644 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨3296207314, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3296207314 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 2861381 (mod 8388608): B = 3296310994 (mod 9663676416), clock 30, endpoint 14683376 + 43046721 z. -/
def route387 : Chain :=
  ⟨⟨3296310994, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3296310994 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 2861935 (mod 8388608): B = 3296949202 (mod 9663676416), clock 30, endpoint 396527870 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨3296949202, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3296949202 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 2861975 (mod 8388608): B = 3296995282 (mod 9663676416), clock 30, endpoint 396533414 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨3296995282, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3296995282 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 2862117 (mod 8388608): B = 3297158866 (mod 9663676416), clock 30, endpoint 44061455 + 129140163 z. -/
def route390 : Chain :=
  ⟨⟨3297158866, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3297158866 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 2862459 (mod 8388608): B = 3297552850 (mod 9663676416), clock 30, endpoint 44066720 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨3297552850, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3297552850 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 2862900 (mod 8388608): B = 3298060882 (mod 9663676416), clock 30, endpoint 14691170 + 43046721 z. -/
def route392 : Chain :=
  ⟨⟨3298060882, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3298060882 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 2863217 (mod 8388608): B = 3298426066 (mod 9663676416), clock 30, endpoint 396705494 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨3298426066, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3298426066 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 2863461 (mod 8388608): B = 3298707154 (mod 9663676416), clock 30, endpoint 132246434 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨3298707154, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3298707154 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 2863559 (mod 8388608): B = 3298820050 (mod 9663676416), clock 30, endpoint 396752879 + 1162261467 z. -/
def route395 : Chain :=
  ⟨⟨3298820050, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3298820050 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 2863769 (mod 8388608): B = 3299061970 (mod 9663676416), clock 30, endpoint 396781976 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨3299061970, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3299061970 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 2864434 (mod 8388608): B = 3299828050 (mod 9663676416), clock 30, endpoint 132291371 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨3299828050, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3299828050 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 2864547 (mod 8388608): B = 3299958226 (mod 9663676416), clock 30, endpoint 132296591 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨3299958226, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3299958226 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 2864853 (mod 8388608): B = 3300310738 (mod 9663676416), clock 30, endpoint 44103575 + 129140163 z. -/
def route399 : Chain :=
  ⟨⟨3300310738, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3300310738 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 2865042 (mod 8388608): B = 3300528466 (mod 9663676416), clock 30, endpoint 132319451 + 387420489 z. -/
def route400 : Chain :=
  ⟨⟨3300528466, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3300528466 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 2865216 (mod 8388608): B = 3300728914 (mod 9663676416), clock 30, endpoint 396982460 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨3300728914, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3300728914 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 2865270 (mod 8388608): B = 3300791122 (mod 9663676416), clock 30, endpoint 132329981 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨3300791122, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3300791122 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 2865477 (mod 8388608): B = 3301029586 (mod 9663676416), clock 30, endpoint 4901465 + 14348907 z. -/
def route403 : Chain :=
  ⟨⟨3301029586, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301029586 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 2865509 (mod 8388608): B = 3301066450 (mod 9663676416), clock 30, endpoint 397023059 + 1162261467 z. -/
def route404 : Chain :=
  ⟨⟨3301066450, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301066450 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 2865528 (mod 8388608): B = 3301088338 (mod 9663676416), clock 30, endpoint 132341897 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨3301088338, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301088338 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 2865573 (mod 8388608): B = 3301140178 (mod 9663676416), clock 30, endpoint 132343976 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨3301140178, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301140178 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 2865903 (mod 8388608): B = 3301520338 (mod 9663676416), clock 30, endpoint 44119739 + 129140163 z. -/
def route407 : Chain :=
  ⟨⟨3301520338, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301520338 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 2865976 (mod 8388608): B = 3301604434 (mod 9663676416), clock 30, endpoint 397087760 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨3301604434, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301604434 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 2866131 (mod 8388608): B = 3301782994 (mod 9663676416), clock 30, endpoint 44123249 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨3301782994, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3301782994 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 2866855 (mod 8388608): B = 3302617042 (mod 9663676416), clock 30, endpoint 397209548 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨3302617042, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3302617042 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 2866927 (mod 8388608): B = 3302699986 (mod 9663676416), clock 30, endpoint 1191658574 + 3486784401 z. -/
def route411 : Chain :=
  ⟨⟨3302699986, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3302699986 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 2866929 (mod 8388608): B = 3302702290 (mod 9663676416), clock 30, endpoint 44135534 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨3302702290, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3302702290 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 2867269 (mod 8388608): B = 3303093970 (mod 9663676416), clock 30, endpoint 10726206563 + 31381059609 z. -/
def route413 : Chain :=
  ⟨⟨3303093970, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3303093970 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 2867613 (mod 8388608): B = 3303490258 (mod 9663676416), clock 30, endpoint 44146064 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨3303490258, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3303490258 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 2867816 (mod 8388608): B = 3303724114 (mod 9663676416), clock 30, endpoint 132447566 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨3303724114, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3303724114 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 2868371 (mod 8388608): B = 3304363474 (mod 9663676416), clock 30, endpoint 132473198 + 387420489 z. -/
def route416 : Chain :=
  ⟨⟨3304363474, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3304363474 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 2868436 (mod 8388608): B = 3304438354 (mod 9663676416), clock 30, endpoint 397428599 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨3304438354, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3304438354 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 2868466 (mod 8388608): B = 3304472914 (mod 9663676416), clock 30, endpoint 397432757 + 1162261467 z. -/
def route418 : Chain :=
  ⟨⟨3304472914, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3304472914 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 2868746 (mod 8388608): B = 3304795474 (mod 9663676416), clock 30, endpoint 44163506 + 129140163 z. -/
def route419 : Chain :=
  ⟨⟨3304795474, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3304795474 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 2869034 (mod 8388608): B = 3305127250 (mod 9663676416), clock 30, endpoint 397511453 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨3305127250, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3305127250 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 2869055 (mod 8388608): B = 3305151442 (mod 9663676416), clock 30, endpoint 132504788 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨3305151442, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3305151442 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 2869599 (mod 8388608): B = 3305778130 (mod 9663676416), clock 30, endpoint 3578307617 + 10460353203 z. -/
def route422 : Chain :=
  ⟨⟨3305778130, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3305778130 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 2869726 (mod 8388608): B = 3305924434 (mod 9663676416), clock 30, endpoint 14726198 + 43046721 z. -/
def route423 : Chain :=
  ⟨⟨3305924434, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3305924434 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 2870739 (mod 8388608): B = 3307091410 (mod 9663676416), clock 30, endpoint 3579729167 + 10460353203 z. -/
def route424 : Chain :=
  ⟨⟨3307091410, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3307091410 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 2872487 (mod 8388608): B = 3309105106 (mod 9663676416), clock 30, endpoint 397989875 + 1162261467 z. -/
def route425 : Chain :=
  ⟨⟨3309105106, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309105106 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 2872718 (mod 8388608): B = 3309371218 (mod 9663676416), clock 30, endpoint 1194065639 + 3486784401 z. -/
def route426 : Chain :=
  ⟨⟨3309371218, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309371218 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 2872863 (mod 8388608): B = 3309538258 (mod 9663676416), clock 30, endpoint 132680657 + 387420489 z. -/
def route427 : Chain :=
  ⟨⟨3309538258, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309538258 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 2872931 (mod 8388608): B = 3309616594 (mod 9663676416), clock 30, endpoint 132683798 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨3309616594, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309616594 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 2873192 (mod 8388608): B = 3309917266 (mod 9663676416), clock 30, endpoint 44231951 + 129140163 z. -/
def route429 : Chain :=
  ⟨⟨3309917266, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309917266 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 2873688 (mod 8388608): B = 3310488658 (mod 9663676416), clock 30, endpoint 398156276 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨3310488658, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3310488658 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 2873703 (mod 8388608): B = 3310505938 (mod 9663676416), clock 30, endpoint 398158355 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨3310505938, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3310505938 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 2873813 (mod 8388608): B = 3310632658 (mod 9663676416), clock 30, endpoint 132724532 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨3310632658, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3310632658 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 2874068 (mod 8388608): B = 3310926418 (mod 9663676416), clock 30, endpoint 398208926 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨3310926418, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3310926418 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 2874079 (mod 8388608): B = 3310939090 (mod 9663676416), clock 30, endpoint 132736817 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨3310939090, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3310939090 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 2874280 (mod 8388608): B = 3311170642 (mod 9663676416), clock 30, endpoint 398238302 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨3311170642, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311170642 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 2874414 (mod 8388608): B = 3311325010 (mod 9663676416), clock 30, endpoint 1194770594 + 3486784401 z. -/
def route436 : Chain :=
  ⟨⟨3311325010, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311325010 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 2874535 (mod 8388608): B = 3311464402 (mod 9663676416), clock 30, endpoint 132757877 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨3311464402, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311464402 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 2874693 (mod 8388608): B = 3311646418 (mod 9663676416), clock 30, endpoint 132765176 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨3311646418, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311646418 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 2874984 (mod 8388608): B = 3311981650 (mod 9663676416), clock 30, endpoint 1195007519 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨3311981650, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311981650 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 2875089 (mod 8388608): B = 3312102610 (mod 9663676416), clock 30, endpoint 398350388 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨3312102610, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312102610 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 2875223 (mod 8388608): B = 3312256978 (mod 9663676416), clock 30, endpoint 398368955 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨3312256978, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312256978 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 2875450 (mod 8388608): B = 3312518482 (mod 9663676416), clock 30, endpoint 1195201214 + 3486784401 z. -/
def route442 : Chain :=
  ⟨⟨3312518482, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312518482 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 2875508 (mod 8388608): B = 3312585298 (mod 9663676416), clock 30, endpoint 132802814 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨3312585298, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312585298 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 2875550 (mod 8388608): B = 3312633682 (mod 9663676416), clock 30, endpoint 398414261 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨3312633682, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3312633682 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 2877393 (mod 8388608): B = 3314756818 (mod 9663676416), clock 30, endpoint 132889871 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨3314756818, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3314756818 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 2877425 (mod 8388608): B = 3314793682 (mod 9663676416), clock 30, endpoint 398674046 + 1162261467 z. -/
def route446 : Chain :=
  ⟨⟨3314793682, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3314793682 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 2877807 (mod 8388608): B = 3315233746 (mod 9663676416), clock 30, endpoint 398726975 + 1162261467 z. -/
def route447 : Chain :=
  ⟨⟨3315233746, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3315233746 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 2878639 (mod 8388608): B = 3316192210 (mod 9663676416), clock 30, endpoint 14771936 + 43046721 z. -/
def route448 : Chain :=
  ⟨⟨3316192210, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3316192210 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 2878885 (mod 8388608): B = 3316475602 (mod 9663676416), clock 30, endpoint 44319593 + 129140163 z. -/
def route449 : Chain :=
  ⟨⟨3316475602, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3316475602 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 2878966 (mod 8388608): B = 3316568914 (mod 9663676416), clock 30, endpoint 132962519 + 387420489 z. -/
def route450 : Chain :=
  ⟨⟨3316568914, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3316568914 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 2879818 (mod 8388608): B = 3317550418 (mod 9663676416), clock 30, endpoint 1197016805 + 3486784401 z. -/
def route451 : Chain :=
  ⟨⟨3317550418, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3317550418 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 2880612 (mod 8388608): B = 3318465106 (mod 9663676416), clock 30, endpoint 399115613 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨3318465106, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3318465106 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 2880709 (mod 8388608): B = 3318576850 (mod 9663676416), clock 30, endpoint 44347673 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨3318576850, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3318576850 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 2880738 (mod 8388608): B = 3318610258 (mod 9663676416), clock 30, endpoint 399133070 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨3318610258, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3318610258 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 2880910 (mod 8388608): B = 3318808402 (mod 9663676416), clock 30, endpoint 1197470702 + 3486784401 z. -/
def route455 : Chain :=
  ⟨⟨3318808402, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3318808402 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 2881176 (mod 8388608): B = 3319114834 (mod 9663676416), clock 30, endpoint 1197581267 + 3486784401 z. -/
def route456 : Chain :=
  ⟨⟨3319114834, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319114834 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 2881330 (mod 8388608): B = 3319292242 (mod 9663676416), clock 30, endpoint 133071698 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨3319292242, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319292242 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 2881520 (mod 8388608): B = 3319511122 (mod 9663676416), clock 30, endpoint 133080473 + 387420489 z. -/
def route458 : Chain :=
  ⟨⟨3319511122, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319511122 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 2881646 (mod 8388608): B = 3319656274 (mod 9663676416), clock 30, endpoint 3593329877 + 10460353203 z. -/
def route459 : Chain :=
  ⟨⟨3319656274, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319656274 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 2881683 (mod 8388608): B = 3319698898 (mod 9663676416), clock 30, endpoint 399264005 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨3319698898, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319698898 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 2881702 (mod 8388608): B = 3319720786 (mod 9663676416), clock 30, endpoint 133088879 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨3319720786, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319720786 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 2881747 (mod 8388608): B = 3319772626 (mod 9663676416), clock 30, endpoint 133090958 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨3319772626, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319772626 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 2881824 (mod 8388608): B = 3319861330 (mod 9663676416), clock 30, endpoint 133094513 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨3319861330, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319861330 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 2881862 (mod 8388608): B = 3319905106 (mod 9663676416), clock 30, endpoint 133096268 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨3319905106, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319905106 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 2881942 (mod 8388608): B = 3319997266 (mod 9663676416), clock 30, endpoint 399299888 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨3319997266, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3319997266 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 2882031 (mod 8388608): B = 3320099794 (mod 9663676416), clock 30, endpoint 14789342 + 43046721 z. -/
def route466 : Chain :=
  ⟨⟨3320099794, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320099794 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 2882307 (mod 8388608): B = 3320417746 (mod 9663676416), clock 30, endpoint 399350459 + 1162261467 z. -/
def route467 : Chain :=
  ⟨⟨3320417746, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320417746 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 2882318 (mod 8388608): B = 3320430418 (mod 9663676416), clock 30, endpoint 133117328 + 387420489 z. -/
def route468 : Chain :=
  ⟨⟨3320430418, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320430418 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 2882698 (mod 8388608): B = 3320868178 (mod 9663676416), clock 30, endpoint 133134878 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨3320868178, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320868178 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 2882773 (mod 8388608): B = 3320954578 (mod 9663676416), clock 30, endpoint 133138343 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨3320954578, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3320954578 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 2883666 (mod 8388608): B = 3321983314 (mod 9663676416), clock 30, endpoint 44393195 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨3321983314, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3321983314 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 2884020 (mod 8388608): B = 3322391122 (mod 9663676416), clock 30, endpoint 133195934 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨3322391122, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3322391122 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 2884866 (mod 8388608): B = 3323365714 (mod 9663676416), clock 30, endpoint 399705014 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨3323365714, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323365714 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 2884868 (mod 8388608): B = 3323368018 (mod 9663676416), clock 30, endpoint 399705293 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨3323368018, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323368018 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 2884942 (mod 8388608): B = 3323453266 (mod 9663676416), clock 30, endpoint 399715544 + 1162261467 z. -/
def route475 : Chain :=
  ⟨⟨3323453266, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323453266 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 2885078 (mod 8388608): B = 3323609938 (mod 9663676416), clock 30, endpoint 399734387 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨3323609938, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323609938 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 2885262 (mod 8388608): B = 3323821906 (mod 9663676416), clock 30, endpoint 44417765 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨3323821906, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323821906 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 2885374 (mod 8388608): B = 3323950930 (mod 9663676416), clock 30, endpoint 10793935766 + 31381059609 z. -/
def route478 : Chain :=
  ⟨⟨3323950930, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3323950930 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 2885418 (mod 8388608): B = 3324001618 (mod 9663676416), clock 30, endpoint 1199344484 + 3486784401 z. -/
def route479 : Chain :=
  ⟨⟨3324001618, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3324001618 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 2885556 (mod 8388608): B = 3324160594 (mod 9663676416), clock 30, endpoint 133266872 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨3324160594, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3324160594 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 2886248 (mod 8388608): B = 3324957778 (mod 9663676416), clock 30, endpoint 1199689481 + 3486784401 z. -/
def route481 : Chain :=
  ⟨⟨3324957778, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3324957778 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 2886384 (mod 8388608): B = 3325114450 (mod 9663676416), clock 30, endpoint 14811680 + 43046721 z. -/
def route482 : Chain :=
  ⟨⟨3325114450, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3325114450 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 2886808 (mod 8388608): B = 3325602898 (mod 9663676416), clock 30, endpoint 1199922248 + 3486784401 z. -/
def route483 : Chain :=
  ⟨⟨3325602898, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3325602898 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 2887198 (mod 8388608): B = 3326052178 (mod 9663676416), clock 30, endpoint 1200084356 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨3326052178, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3326052178 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 2887540 (mod 8388608): B = 3326446162 (mod 9663676416), clock 30, endpoint 1200226511 + 3486784401 z. -/
def route485 : Chain :=
  ⟨⟨3326446162, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3326446162 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 2887623 (mod 8388608): B = 3326541778 (mod 9663676416), clock 30, endpoint 133362335 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨3326541778, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3326541778 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 2888323 (mod 8388608): B = 3327348178 (mod 9663676416), clock 30, endpoint 1200551969 + 3486784401 z. -/
def route487 : Chain :=
  ⟨⟨3327348178, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327348178 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 2888421 (mod 8388608): B = 3327461074 (mod 9663676416), clock 30, endpoint 133399190 + 387420489 z. -/
def route488 : Chain :=
  ⟨⟨3327461074, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327461074 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 2888494 (mod 8388608): B = 3327545170 (mod 9663676416), clock 30, endpoint 400207682 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨3327545170, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327545170 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 2888530 (mod 8388608): B = 3327586642 (mod 9663676416), clock 30, endpoint 44468075 + 129140163 z. -/
def route490 : Chain :=
  ⟨⟨3327586642, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327586642 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 2888619 (mod 8388608): B = 3327689170 (mod 9663676416), clock 30, endpoint 133408334 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨3327689170, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327689170 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 2888629 (mod 8388608): B = 3327700690 (mod 9663676416), clock 30, endpoint 14823200 + 43046721 z. -/
def route492 : Chain :=
  ⟨⟨3327700690, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327700690 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 2888727 (mod 8388608): B = 3327813586 (mod 9663676416), clock 30, endpoint 400239965 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨3327813586, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327813586 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 2888877 (mod 8388608): B = 3327986386 (mod 9663676416), clock 30, endpoint 133420250 + 387420489 z. -/
def route494 : Chain :=
  ⟨⟨3327986386, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3327986386 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 2889024 (mod 8388608): B = 3328155730 (mod 9663676416), clock 30, endpoint 44475680 + 129140163 z. -/
def route495 : Chain :=
  ⟨⟨3328155730, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3328155730 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 2889151 (mod 8388608): B = 3328302034 (mod 9663676416), clock 30, endpoint 133432904 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨3328302034, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3328302034 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 2889265 (mod 8388608): B = 3328433362 (mod 9663676416), clock 30, endpoint 133438169 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨3328433362, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3328433362 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 2889535 (mod 8388608): B = 3328744402 (mod 9663676416), clock 30, endpoint 400351916 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨3328744402, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3328744402 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 2890067 (mod 8388608): B = 3329357266 (mod 9663676416), clock 30, endpoint 400425626 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨3329357266, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3329357266 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 2890151 (mod 8388608): B = 3329454034 (mod 9663676416), clock 30, endpoint 3603935369 + 10460353203 z. -/
def route500 : Chain :=
  ⟨⟨3329454034, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3329454034 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 2890166 (mod 8388608): B = 3329471314 (mod 9663676416), clock 30, endpoint 400439342 + 1162261467 z. -/
def route501 : Chain :=
  ⟨⟨3329471314, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3329471314 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 2890194 (mod 8388608): B = 3329503570 (mod 9663676416), clock 30, endpoint 400443221 + 1162261467 z. -/
def route502 : Chain :=
  ⟨⟨3329503570, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3329503570 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 2890322 (mod 8388608): B = 3329651026 (mod 9663676416), clock 30, endpoint 1201382867 + 3486784401 z. -/
def route503 : Chain :=
  ⟨⟨3329651026, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3329651026 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 2890481 (mod 8388608): B = 3329834194 (mod 9663676416), clock 30, endpoint 133494329 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨3329834194, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3329834194 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 2890807 (mod 8388608): B = 3330209746 (mod 9663676416), clock 30, endpoint 400528154 + 1162261467 z. -/
def route505 : Chain :=
  ⟨⟨3330209746, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3330209746 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 2891112 (mod 8388608): B = 3330561106 (mod 9663676416), clock 30, endpoint 133523471 + 387420489 z. -/
def route506 : Chain :=
  ⟨⟨3330561106, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3330561106 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 2891283 (mod 8388608): B = 3330758098 (mod 9663676416), clock 30, endpoint 400594106 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨3330758098, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3330758098 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 2891397 (mod 8388608): B = 3330889426 (mod 9663676416), clock 30, endpoint 400609901 + 1162261467 z. -/
def route508 : Chain :=
  ⟨⟨3330889426, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3330889426 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 2891509 (mod 8388608): B = 3331018450 (mod 9663676416), clock 30, endpoint 44513936 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨3331018450, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3331018450 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 2891566 (mod 8388608): B = 3331084114 (mod 9663676416), clock 30, endpoint 1201899944 + 3486784401 z. -/
def route510 : Chain :=
  ⟨⟨3331084114, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3331084114 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 2891621 (mod 8388608): B = 3331147474 (mod 9663676416), clock 30, endpoint 133546979 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨3331147474, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3331147474 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 2891725 (mod 8388608): B = 3331267282 (mod 9663676416), clock 30, endpoint 133551782 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨3331267282, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3331267282 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 2893119 (mod 8388608): B = 3332873170 (mod 9663676416), clock 30, endpoint 10822909142 + 31381059609 z. -/
def route513 : Chain :=
  ⟨⟨3332873170, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3332873170 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 2893267 (mod 8388608): B = 3333043666 (mod 9663676416), clock 30, endpoint 400868993 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨3333043666, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3333043666 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 2893445 (mod 8388608): B = 3333248722 (mod 9663676416), clock 30, endpoint 133631219 + 387420489 z. -/
def route515 : Chain :=
  ⟨⟨3333248722, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3333248722 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 2893553 (mod 8388608): B = 3333373138 (mod 9663676416), clock 30, endpoint 44545403 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨3333373138, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3333373138 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 2893639 (mod 8388608): B = 3333472210 (mod 9663676416), clock 30, endpoint 400920536 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨3333472210, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3333472210 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 2893967 (mod 8388608): B = 3333850066 (mod 9663676416), clock 30, endpoint 133655327 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨3333850066, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3333850066 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 2894101 (mod 8388608): B = 3334004434 (mod 9663676416), clock 30, endpoint 14851280 + 43046721 z. -/
def route519 : Chain :=
  ⟨⟨3334004434, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3334004434 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 2894783 (mod 8388608): B = 3334790098 (mod 9663676416), clock 30, endpoint 133693013 + 387420489 z. -/
def route520 : Chain :=
  ⟨⟨3334790098, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3334790098 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 2894843 (mod 8388608): B = 3334859218 (mod 9663676416), clock 30, endpoint 133695785 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨3334859218, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3334859218 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 2895011 (mod 8388608): B = 3335052754 (mod 9663676416), clock 30, endpoint 133703543 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨3335052754, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3335052754 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 2895368 (mod 8388608): B = 3335464018 (mod 9663676416), clock 30, endpoint 133720031 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨3335464018, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3335464018 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 2895475 (mod 8388608): B = 3335587282 (mod 9663676416), clock 30, endpoint 1203524750 + 3486784401 z. -/
def route524 : Chain :=
  ⟨⟨3335587282, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3335587282 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 2895703 (mod 8388608): B = 3335849938 (mod 9663676416), clock 30, endpoint 1203619520 + 3486784401 z. -/
def route525 : Chain :=
  ⟨⟨3335849938, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3335849938 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 2896085 (mod 8388608): B = 3336290002 (mod 9663676416), clock 30, endpoint 44584382 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨3336290002, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3336290002 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 2896130 (mod 8388608): B = 3336341842 (mod 9663676416), clock 30, endpoint 401265668 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨3336341842, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3336341842 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 2896211 (mod 8388608): B = 3336435154 (mod 9663676416), clock 30, endpoint 133758965 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨3336435154, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3336435154 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 2896824 (mod 8388608): B = 3337141330 (mod 9663676416), clock 30, endpoint 401361824 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨3337141330, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337141330 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 2897160 (mod 8388608): B = 3337528402 (mod 9663676416), clock 30, endpoint 1204225130 + 3486784401 z. -/
def route530 : Chain :=
  ⟨⟨3337528402, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337528402 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 2897162 (mod 8388608): B = 3337530706 (mod 9663676416), clock 30, endpoint 133802885 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨3337530706, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337530706 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 2897339 (mod 8388608): B = 3337734610 (mod 9663676416), clock 30, endpoint 44603687 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨3337734610, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3337734610 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 2897759 (mod 8388608): B = 3338218450 (mod 9663676416), clock 30, endpoint 401491370 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨3338218450, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3338218450 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 2897774 (mod 8388608): B = 3338235730 (mod 9663676416), clock 30, endpoint 401493449 + 1162261467 z. -/
def route534 : Chain :=
  ⟨⟨3338235730, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3338235730 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 2898210 (mod 8388608): B = 3338738002 (mod 9663676416), clock 30, endpoint 401553857 + 1162261467 z. -/
def route535 : Chain :=
  ⟨⟨3338738002, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3338738002 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 2898367 (mod 8388608): B = 3338918866 (mod 9663676416), clock 30, endpoint 401575610 + 1162261467 z. -/
def route536 : Chain :=
  ⟨⟨3338918866, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3338918866 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 2898686 (mod 8388608): B = 3339286354 (mod 9663676416), clock 30, endpoint 401619809 + 1162261467 z. -/
def route537 : Chain :=
  ⟨⟨3339286354, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3339286354 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 2899054 (mod 8388608): B = 3339710290 (mod 9663676416), clock 30, endpoint 1205012384 + 3486784401 z. -/
def route538 : Chain :=
  ⟨⟨3339710290, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3339710290 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 2899279 (mod 8388608): B = 3339969490 (mod 9663676416), clock 30, endpoint 401701970 + 1162261467 z. -/
def route539 : Chain :=
  ⟨⟨3339969490, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3339969490 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 2899498 (mod 8388608): B = 3340221778 (mod 9663676416), clock 30, endpoint 44636924 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨3340221778, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3340221778 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 2899631 (mod 8388608): B = 3340374994 (mod 9663676416), clock 30, endpoint 133916915 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨3340374994, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3340374994 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 2899763 (mod 8388608): B = 3340527058 (mod 9663676416), clock 30, endpoint 401769029 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨3340527058, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3340527058 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 2899916 (mod 8388608): B = 3340703314 (mod 9663676416), clock 30, endpoint 44643359 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨3340703314, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3340703314 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 2900408 (mod 8388608): B = 3341270098 (mod 9663676416), clock 30, endpoint 10850176658 + 31381059609 z. -/
def route544 : Chain :=
  ⟨⟨3341270098, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3341270098 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 2900633 (mod 8388608): B = 3341529298 (mod 9663676416), clock 30, endpoint 133963190 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨3341529298, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3341529298 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 2901078 (mod 8388608): B = 3342041938 (mod 9663676416), clock 30, endpoint 401951225 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨3342041938, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3342041938 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 2901192 (mod 8388608): B = 3342173266 (mod 9663676416), clock 30, endpoint 401967020 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨3342173266, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3342173266 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 2901442 (mod 8388608): B = 3342461266 (mod 9663676416), clock 30, endpoint 402001658 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨3342461266, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3342461266 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 2902270 (mod 8388608): B = 3343415122 (mod 9663676416), clock 30, endpoint 1206349139 + 3486784401 z. -/
def route549 : Chain :=
  ⟨⟨3343415122, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3343415122 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 2902598 (mod 8388608): B = 3343792978 (mod 9663676416), clock 30, endpoint 402161825 + 1162261467 z. -/
def route550 : Chain :=
  ⟨⟨3343792978, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3343792978 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 2903087 (mod 8388608): B = 3344356306 (mod 9663676416), clock 30, endpoint 3620066195 + 10460353203 z. -/
def route551 : Chain :=
  ⟨⟨3344356306, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3344356306 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 2903613 (mod 8388608): B = 3344962258 (mod 9663676416), clock 30, endpoint 44700275 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨3344962258, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3344962258 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 2903678 (mod 8388608): B = 3345037138 (mod 9663676416), clock 30, endpoint 44701274 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨3345037138, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3345037138 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 2904025 (mod 8388608): B = 3345436882 (mod 9663676416), clock 30, endpoint 134119847 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨3345436882, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3345436882 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 2904709 (mod 8388608): B = 3346224850 (mod 9663676416), clock 30, endpoint 134151437 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨3346224850, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3346224850 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 2904878 (mod 8388608): B = 3346419538 (mod 9663676416), clock 30, endpoint 1207433171 + 3486784401 z. -/
def route556 : Chain :=
  ⟨⟨3346419538, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3346419538 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 2904999 (mod 8388608): B = 3346558930 (mod 9663676416), clock 30, endpoint 402494489 + 1162261467 z. -/
def route557 : Chain :=
  ⟨⟨3346558930, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3346558930 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 2905291 (mod 8388608): B = 3346895314 (mod 9663676416), clock 30, endpoint 402534947 + 1162261467 z. -/
def route558 : Chain :=
  ⟨⟨3346895314, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3346895314 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 2905409 (mod 8388608): B = 3347031250 (mod 9663676416), clock 30, endpoint 1207653887 + 3486784401 z. -/
def route559 : Chain :=
  ⟨⟨3347031250, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3347031250 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 2905667 (mod 8388608): B = 3347328466 (mod 9663676416), clock 30, endpoint 134195681 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨3347328466, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3347328466 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 2906154 (mod 8388608): B = 3347889490 (mod 9663676416), clock 30, endpoint 1207963550 + 3486784401 z. -/
def route561 : Chain :=
  ⟨⟨3347889490, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3347889490 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 2906191 (mod 8388608): B = 3347932114 (mod 9663676416), clock 30, endpoint 134219882 + 387420489 z. -/
def route562 : Chain :=
  ⟨⟨3347932114, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3347932114 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 2906307 (mod 8388608): B = 3348065746 (mod 9663676416), clock 30, endpoint 44741747 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨3348065746, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348065746 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 2906601 (mod 8388608): B = 3348404434 (mod 9663676416), clock 30, endpoint 402716450 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨3348404434, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348404434 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 2906602 (mod 8388608): B = 3348405586 (mod 9663676416), clock 30, endpoint 134238863 + 387420489 z. -/
def route565 : Chain :=
  ⟨⟨3348405586, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348405586 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 2906887 (mod 8388608): B = 3348733906 (mod 9663676416), clock 30, endpoint 402756077 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨3348733906, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348733906 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 2906944 (mod 8388608): B = 3348799570 (mod 9663676416), clock 30, endpoint 134254658 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨3348799570, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348799570 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 2907058 (mod 8388608): B = 3348930898 (mod 9663676416), clock 30, endpoint 134259923 + 387420489 z. -/
def route568 : Chain :=
  ⟨⟨3348930898, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348930898 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 2907096 (mod 8388608): B = 3348974674 (mod 9663676416), clock 30, endpoint 134261678 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨3348974674, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3348974674 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 2907166 (mod 8388608): B = 3349055314 (mod 9663676416), clock 30, endpoint 402794732 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨3349055314, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3349055314 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 2908251 (mod 8388608): B = 3350305234 (mod 9663676416), clock 30, endpoint 14923892 + 43046721 z. -/
def route571 : Chain :=
  ⟨⟨3350305234, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350305234 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 2908421 (mod 8388608): B = 3350501074 (mod 9663676416), clock 30, endpoint 44774291 + 129140163 z. -/
def route572 : Chain :=
  ⟨⟨3350501074, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350501074 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 2908497 (mod 8388608): B = 3350588626 (mod 9663676416), clock 30, endpoint 44775461 + 129140163 z. -/
def route573 : Chain :=
  ⟨⟨3350588626, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3350588626 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 2908920 (mod 8388608): B = 3351075922 (mod 9663676416), clock 30, endpoint 134345918 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨3351075922, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3351075922 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 2909279 (mod 8388608): B = 3351489490 (mod 9663676416), clock 30, endpoint 403087493 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨3351489490, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3351489490 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 2909475 (mod 8388608): B = 3351715282 (mod 9663676416), clock 30, endpoint 134371550 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨3351715282, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3351715282 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 2909499 (mod 8388608): B = 3351742930 (mod 9663676416), clock 30, endpoint 44790887 + 129140163 z. -/
def route577 : Chain :=
  ⟨⟨3351742930, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3351742930 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 2909523 (mod 8388608): B = 3351770578 (mod 9663676416), clock 30, endpoint 44791256 + 129140163 z. -/
def route578 : Chain :=
  ⟨⟨3351770578, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3351770578 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 2910055 (mod 8388608): B = 3352383442 (mod 9663676416), clock 30, endpoint 44799446 + 129140163 z. -/
def route579 : Chain :=
  ⟨⟨3352383442, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3352383442 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 2910167 (mod 8388608): B = 3352512466 (mod 9663676416), clock 30, endpoint 1209631583 + 3486784401 z. -/
def route580 : Chain :=
  ⟨⟨3352512466, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3352512466 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 2910425 (mod 8388608): B = 3352809682 (mod 9663676416), clock 30, endpoint 134415425 + 387420489 z. -/
def route581 : Chain :=
  ⟨⟨3352809682, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3352809682 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 2910435 (mod 8388608): B = 3352821202 (mod 9663676416), clock 30, endpoint 44805296 + 129140163 z. -/
def route582 : Chain :=
  ⟨⟨3352821202, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3352821202 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 2910516 (mod 8388608): B = 3352914514 (mod 9663676416), clock 30, endpoint 134419628 + 387420489 z. -/
def route583 : Chain :=
  ⟨⟨3352914514, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3352914514 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 2911482 (mod 8388608): B = 3354027346 (mod 9663676416), clock 30, endpoint 1210178171 + 3486784401 z. -/
def route584 : Chain :=
  ⟨⟨3354027346, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3354027346 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 2911917 (mod 8388608): B = 3354528466 (mod 9663676416), clock 30, endpoint 44828111 + 129140163 z. -/
def route585 : Chain :=
  ⟨⟨3354528466, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3354528466 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 2911962 (mod 8388608): B = 3354580306 (mod 9663676416), clock 30, endpoint 403459229 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨3354580306, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3354580306 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 2911998 (mod 8388608): B = 3354621778 (mod 9663676416), clock 30, endpoint 134488073 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨3354621778, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3354621778 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 2912021 (mod 8388608): B = 3354648274 (mod 9663676416), clock 30, endpoint 44829713 + 129140163 z. -/
def route588 : Chain :=
  ⟨⟨3354648274, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3354648274 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 2912166 (mod 8388608): B = 3354815314 (mod 9663676416), clock 30, endpoint 1210462481 + 3486784401 z. -/
def route589 : Chain :=
  ⟨⟨3354815314, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3354815314 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 2912500 (mod 8388608): B = 3355200082 (mod 9663676416), clock 30, endpoint 134511257 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨3355200082, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355200082 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 2912669 (mod 8388608): B = 3355394770 (mod 9663676416), clock 30, endpoint 14946563 + 43046721 z. -/
def route591 : Chain :=
  ⟨⟨3355394770, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355394770 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 2912820 (mod 8388608): B = 3355568722 (mod 9663676416), clock 30, endpoint 403578107 + 1162261467 z. -/
def route592 : Chain :=
  ⟨⟨3355568722, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355568722 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 2912918 (mod 8388608): B = 3355681618 (mod 9663676416), clock 30, endpoint 134530562 + 387420489 z. -/
def route593 : Chain :=
  ⟨⟨3355681618, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355681618 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 2913108 (mod 8388608): B = 3355900498 (mod 9663676416), clock 30, endpoint 134539337 + 387420489 z. -/
def route594 : Chain :=
  ⟨⟨3355900498, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3355900498 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 2913285 (mod 8388608): B = 3356104402 (mod 9663676416), clock 30, endpoint 44849171 + 129140163 z. -/
def route595 : Chain :=
  ⟨⟨3356104402, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3356104402 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 2913602 (mod 8388608): B = 3356469586 (mod 9663676416), clock 30, endpoint 134562152 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨3356469586, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3356469586 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 2913667 (mod 8388608): B = 3356544466 (mod 9663676416), clock 30, endpoint 403695461 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨3356544466, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3356544466 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 2914095 (mod 8388608): B = 3357037522 (mod 9663676416), clock 30, endpoint 134584922 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨3357037522, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3357037522 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 2914352 (mod 8388608): B = 3357333586 (mod 9663676416), clock 30, endpoint 134596790 + 387420489 z. -/
def route599 : Chain :=
  ⟨⟨3357333586, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3357333586 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 2914590 (mod 8388608): B = 3357607762 (mod 9663676416), clock 30, endpoint 134607782 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨3357607762, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3357607762 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 2914742 (mod 8388608): B = 3357782866 (mod 9663676416), clock 30, endpoint 134614802 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨3357782866, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3357782866 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 2914757 (mod 8388608): B = 3357800146 (mod 9663676416), clock 30, endpoint 44871833 + 129140163 z. -/
def route602 : Chain :=
  ⟨⟨3357800146, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3357800146 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 2914879 (mod 8388608): B = 3357940690 (mod 9663676416), clock 30, endpoint 134621129 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨3357940690, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3357940690 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 2914921 (mod 8388608): B = 3357989074 (mod 9663676416), clock 30, endpoint 403869206 + 1162261467 z. -/
def route604 : Chain :=
  ⟨⟨3357989074, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3357989074 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 2914925 (mod 8388608): B = 3357993682 (mod 9663676416), clock 30, endpoint 4986047 + 14348907 z. -/
def route605 : Chain :=
  ⟨⟨3357993682, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3357993682 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 2915848 (mod 8388608): B = 3359056978 (mod 9663676416), clock 30, endpoint 403997645 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨3359056978, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3359056978 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 2915975 (mod 8388608): B = 3359203282 (mod 9663676416), clock 30, endpoint 404015240 + 1162261467 z. -/
def route607 : Chain :=
  ⟨⟨3359203282, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3359203282 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 2916431 (mod 8388608): B = 3359728594 (mod 9663676416), clock 30, endpoint 404078420 + 1162261467 z. -/
def route608 : Chain :=
  ⟨⟨3359728594, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3359728594 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 2916682 (mod 8388608): B = 3360017746 (mod 9663676416), clock 30, endpoint 404113196 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨3360017746, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3360017746 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 2916758 (mod 8388608): B = 3360105298 (mod 9663676416), clock 30, endpoint 404123726 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨3360105298, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3360105298 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 2916788 (mod 8388608): B = 3360139858 (mod 9663676416), clock 30, endpoint 44903099 + 129140163 z. -/
def route611 : Chain :=
  ⟨⟨3360139858, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3360139858 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 2916855 (mod 8388608): B = 3360217042 (mod 9663676416), clock 30, endpoint 134712389 + 387420489 z. -/
def route612 : Chain :=
  ⟨⟨3360217042, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3360217042 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 2917235 (mod 8388608): B = 3360654802 (mod 9663676416), clock 30, endpoint 134729939 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨3360654802, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3360654802 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 2917480 (mod 8388608): B = 3360937042 (mod 9663676416), clock 30, endpoint 404223761 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨3360937042, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3360937042 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 2917736 (mod 8388608): B = 3361231954 (mod 9663676416), clock 30, endpoint 134753078 + 387420489 z. -/
def route615 : Chain :=
  ⟨⟨3361231954, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3361231954 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 2917822 (mod 8388608): B = 3361331026 (mod 9663676416), clock 30, endpoint 404271146 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨3361331026, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3361331026 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 2918254 (mod 8388608): B = 3361828690 (mod 9663676416), clock 30, endpoint 1212993002 + 3486784401 z. -/
def route617 : Chain :=
  ⟨⟨3361828690, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3361828690 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 2918415 (mod 8388608): B = 3362014162 (mod 9663676416), clock 30, endpoint 44928146 + 129140163 z. -/
def route618 : Chain :=
  ⟨⟨3362014162, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3362014162 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 2919662 (mod 8388608): B = 3363450706 (mod 9663676416), clock 30, endpoint 44947343 + 129140163 z. -/
def route619 : Chain :=
  ⟨⟨3363450706, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3363450706 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 2919774 (mod 8388608): B = 3363579730 (mod 9663676416), clock 30, endpoint 1213624802 + 3486784401 z. -/
def route620 : Chain :=
  ⟨⟨3363579730, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3363579730 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 2920999 (mod 8388608): B = 3364990930 (mod 9663676416), clock 30, endpoint 404711327 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨3364990930, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3364990930 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 2921111 (mod 8388608): B = 3365119954 (mod 9663676416), clock 30, endpoint 134908949 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨3365119954, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365119954 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 2921195 (mod 8388608): B = 3365216722 (mod 9663676416), clock 30, endpoint 134912828 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨3365216722, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365216722 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 2921351 (mod 8388608): B = 3365396434 (mod 9663676416), clock 30, endpoint 404760098 + 1162261467 z. -/
def route624 : Chain :=
  ⟨⟨3365396434, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365396434 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 2921450 (mod 8388608): B = 3365510482 (mod 9663676416), clock 30, endpoint 404773814 + 1162261467 z. -/
def route625 : Chain :=
  ⟨⟨3365510482, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365510482 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 2921530 (mod 8388608): B = 3365602642 (mod 9663676416), clock 30, endpoint 1214354693 + 3486784401 z. -/
def route626 : Chain :=
  ⟨⟨3365602642, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365602642 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 2921602 (mod 8388608): B = 3365685586 (mod 9663676416), clock 30, endpoint 404794874 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨3365685586, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365685586 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 2921807 (mod 8388608): B = 3365921746 (mod 9663676416), clock 30, endpoint 404823278 + 1162261467 z. -/
def route628 : Chain :=
  ⟨⟨3365921746, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3365921746 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 2921944 (mod 8388608): B = 3366079570 (mod 9663676416), clock 30, endpoint 404842259 + 1162261467 z. -/
def route629 : Chain :=
  ⟨⟨3366079570, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3366079570 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 2921982 (mod 8388608): B = 3366123346 (mod 9663676416), clock 30, endpoint 404847524 + 1162261467 z. -/
def route630 : Chain :=
  ⟨⟨3366123346, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3366123346 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 2922031 (mod 8388608): B = 3366179794 (mod 9663676416), clock 30, endpoint 134951438 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨3366179794, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3366179794 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 2922035 (mod 8388608): B = 3366184402 (mod 9663676416), clock 30, endpoint 404854868 + 1162261467 z. -/
def route632 : Chain :=
  ⟨⟨3366184402, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3366184402 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 2922335 (mod 8388608): B = 3366530002 (mod 9663676416), clock 30, endpoint 134965478 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨3366530002, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3366530002 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 2922411 (mod 8388608): B = 3366617554 (mod 9663676416), clock 30, endpoint 134968988 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨3366617554, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3366617554 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 2922601 (mod 8388608): B = 3366836434 (mod 9663676416), clock 30, endpoint 134977763 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨3366836434, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3366836434 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 2923087 (mod 8388608): B = 3367396306 (mod 9663676416), clock 30, endpoint 135000209 + 387420489 z. -/
def route636 : Chain :=
  ⟨⟨3367396306, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3367396306 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 2923346 (mod 8388608): B = 3367694674 (mod 9663676416), clock 30, endpoint 135012170 + 387420489 z. -/
def route637 : Chain :=
  ⟨⟨3367694674, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3367694674 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 2924747 (mod 8388608): B = 3369308626 (mod 9663676416), clock 30, endpoint 45025625 + 129140163 z. -/
def route638 : Chain :=
  ⟨⟨3369308626, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3369308626 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 2924785 (mod 8388608): B = 3369352402 (mod 9663676416), clock 30, endpoint 45026210 + 129140163 z. -/
def route639 : Chain :=
  ⟨⟨3369352402, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3369352402 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 2925203 (mod 8388608): B = 3369833938 (mod 9663676416), clock 30, endpoint 45032645 + 129140163 z. -/
def route640 : Chain :=
  ⟨⟨3369833938, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3369833938 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 2925445 (mod 8388608): B = 3370112722 (mod 9663676416), clock 30, endpoint 45036371 + 129140163 z. -/
def route641 : Chain :=
  ⟨⟨3370112722, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3370112722 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 2925663 (mod 8388608): B = 3370363858 (mod 9663676416), clock 30, endpoint 1216072604 + 3486784401 z. -/
def route642 : Chain :=
  ⟨⟨3370363858, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3370363858 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 2925703 (mod 8388608): B = 3370409938 (mod 9663676416), clock 30, endpoint 405363077 + 1162261467 z. -/
def route643 : Chain :=
  ⟨⟨3370409938, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3370409938 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 2925719 (mod 8388608): B = 3370428370 (mod 9663676416), clock 30, endpoint 405365294 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨3370428370, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3370428370 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 2926322 (mod 8388608): B = 3371123026 (mod 9663676416), clock 30, endpoint 3649039571 + 10460353203 z. -/
def route645 : Chain :=
  ⟨⟨3371123026, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3371123026 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 2926671 (mod 8388608): B = 3371525074 (mod 9663676416), clock 30, endpoint 405497198 + 1162261467 z. -/
def route646 : Chain :=
  ⟨⟨3371525074, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3371525074 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 2926690 (mod 8388608): B = 3371546962 (mod 9663676416), clock 30, endpoint 135166610 + 387420489 z. -/
def route647 : Chain :=
  ⟨⟨3371546962, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3371546962 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 2926702 (mod 8388608): B = 3371560786 (mod 9663676416), clock 30, endpoint 405501491 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨3371560786, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3371560786 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 2926958 (mod 8388608): B = 3371855698 (mod 9663676416), clock 30, endpoint 405536960 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨3371855698, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3371855698 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 2927407 (mod 8388608): B = 3372372946 (mod 9663676416), clock 30, endpoint 45066575 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨3372372946, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3372372946 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 2927471 (mod 8388608): B = 3372446674 (mod 9663676416), clock 30, endpoint 1216824113 + 3486784401 z. -/
def route651 : Chain :=
  ⟨⟨3372446674, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3372446674 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 2927512 (mod 8388608): B = 3372493906 (mod 9663676416), clock 30, endpoint 405613718 + 1162261467 z. -/
def route652 : Chain :=
  ⟨⟨3372493906, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3372493906 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 2928104 (mod 8388608): B = 3373175890 (mod 9663676416), clock 30, endpoint 135231914 + 387420489 z. -/
def route653 : Chain :=
  ⟨⟨3373175890, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3373175890 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 2928598 (mod 8388608): B = 3373744978 (mod 9663676416), clock 30, endpoint 135254729 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨3373744978, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3373744978 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 2929231 (mod 8388608): B = 3374474194 (mod 9663676416), clock 30, endpoint 45094655 + 129140163 z. -/
def route655 : Chain :=
  ⟨⟨3374474194, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3374474194 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 2929243 (mod 8388608): B = 3374488018 (mod 9663676416), clock 30, endpoint 135284519 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨3374488018, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3374488018 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 2929304 (mod 8388608): B = 3374558290 (mod 9663676416), clock 30, endpoint 405862004 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨3374558290, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3374558290 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 2929464 (mod 8388608): B = 3374742610 (mod 9663676416), clock 30, endpoint 135294725 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨3374742610, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3374742610 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 2930255 (mod 8388608): B = 3375653842 (mod 9663676416), clock 30, endpoint 1217981306 + 3486784401 z. -/
def route659 : Chain :=
  ⟨⟨3375653842, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3375653842 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 2930536 (mod 8388608): B = 3375977554 (mod 9663676416), clock 30, endpoint 135344234 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨3375977554, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3375977554 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 2930797 (mod 8388608): B = 3376278226 (mod 9663676416), clock 30, endpoint 45118763 + 129140163 z. -/
def route661 : Chain :=
  ⟨⟨3376278226, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3376278226 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 2931026 (mod 8388608): B = 3376542034 (mod 9663676416), clock 30, endpoint 406100591 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨3376542034, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3376542034 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 2931373 (mod 8388608): B = 3376941778 (mod 9663676416), clock 30, endpoint 45127631 + 129140163 z. -/
def route663 : Chain :=
  ⟨⟨3376941778, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3376941778 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 2932319 (mod 8388608): B = 3378031570 (mod 9663676416), clock 30, endpoint 3656517653 + 10460353203 z. -/
def route664 : Chain :=
  ⟨⟨3378031570, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3378031570 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 2932649 (mod 8388608): B = 3378411730 (mod 9663676416), clock 30, endpoint 1218976391 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨3378411730, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3378411730 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 2932839 (mod 8388608): B = 3378630610 (mod 9663676416), clock 30, endpoint 135450596 + 387420489 z. -/
def route666 : Chain :=
  ⟨⟨3378630610, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3378630610 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 2932846 (mod 8388608): B = 3378638674 (mod 9663676416), clock 30, endpoint 3657174806 + 10460353203 z. -/
def route667 : Chain :=
  ⟨⟨3378638674, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3378638674 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 2933048 (mod 8388608): B = 3378871378 (mod 9663676416), clock 30, endpoint 406380746 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨3378871378, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3378871378 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 2933568 (mod 8388608): B = 3379470418 (mod 9663676416), clock 30, endpoint 135484265 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨3379470418, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3379470418 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 2933864 (mod 8388608): B = 3379811410 (mod 9663676416), clock 30, endpoint 1219481408 + 3486784401 z. -/
def route670 : Chain :=
  ⟨⟨3379811410, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3379811410 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 2933898 (mod 8388608): B = 3379850578 (mod 9663676416), clock 30, endpoint 45166502 + 129140163 z. -/
def route671 : Chain :=
  ⟨⟨3379850578, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3379850578 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 2934349 (mod 8388608): B = 3380370130 (mod 9663676416), clock 30, endpoint 135520334 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨3380370130, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3380370130 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 2935955 (mod 8388608): B = 3382220242 (mod 9663676416), clock 30, endpoint 135594506 + 387420489 z. -/
def route673 : Chain :=
  ⟨⟨3382220242, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3382220242 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 2936259 (mod 8388608): B = 3382570450 (mod 9663676416), clock 30, endpoint 135608546 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨3382570450, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3382570450 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 2936632 (mod 8388608): B = 3383000146 (mod 9663676416), clock 30, endpoint 1220631950 + 3486784401 z. -/
def route675 : Chain :=
  ⟨⟨3383000146, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3383000146 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 2936862 (mod 8388608): B = 3383265106 (mod 9663676416), clock 30, endpoint 1220727548 + 3486784401 z. -/
def route676 : Chain :=
  ⟨⟨3383265106, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3383265106 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 2936943 (mod 8388608): B = 3383358418 (mod 9663676416), clock 30, endpoint 135640136 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨3383358418, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3383358418 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 2937171 (mod 8388608): B = 3383621074 (mod 9663676416), clock 30, endpoint 135650666 + 387420489 z. -/
def route678 : Chain :=
  ⟨⟨3383621074, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3383621074 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 2937255 (mod 8388608): B = 3383717842 (mod 9663676416), clock 30, endpoint 135654545 + 387420489 z. -/
def route679 : Chain :=
  ⟨⟨3383717842, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3383717842 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 2937285 (mod 8388608): B = 3383752402 (mod 9663676416), clock 30, endpoint 135655931 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨3383752402, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3383752402 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 2937445 (mod 8388608): B = 3383936722 (mod 9663676416), clock 30, endpoint 135663320 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨3383936722, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3383936722 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 2937814 (mod 8388608): B = 3384361810 (mod 9663676416), clock 30, endpoint 407041085 + 1162261467 z. -/
def route682 : Chain :=
  ⟨⟨3384361810, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3384361810 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 2937855 (mod 8388608): B = 3384409042 (mod 9663676416), clock 30, endpoint 135682256 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨3384409042, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3384409042 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 2937890 (mod 8388608): B = 3384449362 (mod 9663676416), clock 30, endpoint 407051615 + 1162261467 z. -/
def route684 : Chain :=
  ⟨⟨3384449362, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3384449362 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 2938083 (mod 8388608): B = 3384671698 (mod 9663676416), clock 30, endpoint 135692786 + 387420489 z. -/
def route685 : Chain :=
  ⟨⟨3384671698, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3384671698 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 2938570 (mod 8388608): B = 3385232722 (mod 9663676416), clock 30, endpoint 135715277 + 387420489 z. -/
def route686 : Chain :=
  ⟨⟨3385232722, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3385232722 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 2938584 (mod 8388608): B = 3385248850 (mod 9663676416), clock 30, endpoint 1221443309 + 3486784401 z. -/
def route687 : Chain :=
  ⟨⟨3385248850, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3385248850 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 2938836 (mod 8388608): B = 3385539154 (mod 9663676416), clock 30, endpoint 135727562 + 387420489 z. -/
def route688 : Chain :=
  ⟨⟨3385539154, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3385539154 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 2938878 (mod 8388608): B = 3385587538 (mod 9663676416), clock 30, endpoint 407188505 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨3385587538, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3385587538 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 2939269 (mod 8388608): B = 3386037970 (mod 9663676416), clock 30, endpoint 135747560 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨3386037970, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3386037970 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 2939477 (mod 8388608): B = 3386277586 (mod 9663676416), clock 30, endpoint 45252389 + 129140163 z. -/
def route691 : Chain :=
  ⟨⟨3386277586, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3386277586 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 2939480 (mod 8388608): B = 3386281042 (mod 9663676416), clock 30, endpoint 1221815738 + 3486784401 z. -/
def route692 : Chain :=
  ⟨⟨3386281042, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3386281042 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 2939591 (mod 8388608): B = 3386408914 (mod 9663676416), clock 30, endpoint 45254144 + 129140163 z. -/
def route693 : Chain :=
  ⟨⟨3386408914, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3386408914 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 2940009 (mod 8388608): B = 3386890450 (mod 9663676416), clock 30, endpoint 45260579 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨3386890450, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3386890450 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 2940251 (mod 8388608): B = 3387169234 (mod 9663676416), clock 30, endpoint 45264305 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨3387169234, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3387169234 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 2940579 (mod 8388608): B = 3387547090 (mod 9663676416), clock 30, endpoint 45269354 + 129140163 z. -/
def route696 : Chain :=
  ⟨⟨3387547090, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3387547090 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 2940799 (mod 8388608): B = 3387800530 (mod 9663676416), clock 30, endpoint 15090914 + 43046721 z. -/
def route697 : Chain :=
  ⟨⟨3387800530, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3387800530 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 2941085 (mod 8388608): B = 3388130002 (mod 9663676416), clock 30, endpoint 135831431 + 387420489 z. -/
def route698 : Chain :=
  ⟨⟨3388130002, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3388130002 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 2941263 (mod 8388608): B = 3388335058 (mod 9663676416), clock 30, endpoint 45279884 + 129140163 z. -/
def route699 : Chain :=
  ⟨⟨3388335058, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3388335058 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 2941541 (mod 8388608): B = 3388655314 (mod 9663676416), clock 30, endpoint 135852491 + 387420489 z. -/
def route700 : Chain :=
  ⟨⟨3388655314, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3388655314 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 2942449 (mod 8388608): B = 3389701330 (mod 9663676416), clock 30, endpoint 1223049824 + 3486784401 z. -/
def route701 : Chain :=
  ⟨⟨3389701330, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3389701330 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 2942515 (mod 8388608): B = 3389777362 (mod 9663676416), clock 30, endpoint 1223077259 + 3486784401 z. -/
def route702 : Chain :=
  ⟨⟨3389777362, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3389777362 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 2942634 (mod 8388608): B = 3389914450 (mod 9663676416), clock 30, endpoint 1223126720 + 3486784401 z. -/
def route703 : Chain :=
  ⟨⟨3389914450, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3389914450 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 2942833 (mod 8388608): B = 3390143698 (mod 9663676416), clock 30, endpoint 407736479 + 1162261467 z. -/
def route704 : Chain :=
  ⟨⟨3390143698, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3390143698 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 2942961 (mod 8388608): B = 3390291154 (mod 9663676416), clock 30, endpoint 1223262641 + 3486784401 z. -/
def route705 : Chain :=
  ⟨⟨3390291154, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3390291154 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 2943192 (mod 8388608): B = 3390557266 (mod 9663676416), clock 30, endpoint 407786219 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨3390557266, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3390557266 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 2943854 (mod 8388608): B = 3391319890 (mod 9663676416), clock 30, endpoint 407877941 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨3391319890, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3391319890 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 2943923 (mod 8388608): B = 3391399378 (mod 9663676416), clock 30, endpoint 45320834 + 129140163 z. -/
def route708 : Chain :=
  ⟨⟨3391399378, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3391399378 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 2943936 (mod 8388608): B = 3391414354 (mod 9663676416), clock 30, endpoint 135963101 + 387420489 z. -/
def route709 : Chain :=
  ⟨⟨3391414354, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3391414354 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 2944066 (mod 8388608): B = 3391564114 (mod 9663676416), clock 30, endpoint 407907314 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨3391564114, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3391564114 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 2944658 (mod 8388608): B = 3392246098 (mod 9663676416), clock 30, endpoint 135996446 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨3392246098, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392246098 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 2944782 (mod 8388608): B = 3392388946 (mod 9663676416), clock 30, endpoint 15111353 + 43046721 z. -/
def route712 : Chain :=
  ⟨⟨3392388946, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392388946 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 2945039 (mod 8388608): B = 3392685010 (mod 9663676416), clock 30, endpoint 45338015 + 129140163 z. -/
def route713 : Chain :=
  ⟨⟨3392685010, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392685010 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 2945076 (mod 8388608): B = 3392727634 (mod 9663676416), clock 30, endpoint 136015751 + 387420489 z. -/
def route714 : Chain :=
  ⟨⟨3392727634, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392727634 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 2945266 (mod 8388608): B = 3392946514 (mod 9663676416), clock 30, endpoint 136024526 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨3392946514, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392946514 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 2945342 (mod 8388608): B = 3393034066 (mod 9663676416), clock 30, endpoint 136028036 + 387420489 z. -/
def route716 : Chain :=
  ⟨⟨3393034066, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3393034066 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 2945521 (mod 8388608): B = 3393240274 (mod 9663676416), clock 30, endpoint 408108908 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨3393240274, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3393240274 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 2946368 (mod 8388608): B = 3394216018 (mod 9663676416), clock 30, endpoint 136075421 + 387420489 z. -/
def route718 : Chain :=
  ⟨⟨3394216018, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3394216018 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 2946431 (mod 8388608): B = 3394288594 (mod 9663676416), clock 30, endpoint 45359444 + 129140163 z. -/
def route719 : Chain :=
  ⟨⟨3394288594, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3394288594 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 2946661 (mod 8388608): B = 3394553554 (mod 9663676416), clock 30, endpoint 408266858 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨3394553554, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3394553554 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 2946927 (mod 8388608): B = 3394859986 (mod 9663676416), clock 30, endpoint 408303713 + 1162261467 z. -/
def route721 : Chain :=
  ⟨⟨3394859986, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3394859986 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 2947282 (mod 8388608): B = 3395268946 (mod 9663676416), clock 30, endpoint 3675176084 + 10460353203 z. -/
def route722 : Chain :=
  ⟨⟨3395268946, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3395268946 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 2947336 (mod 8388608): B = 3395331154 (mod 9663676416), clock 30, endpoint 45373376 + 129140163 z. -/
def route723 : Chain :=
  ⟨⟨3395331154, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3395331154 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 2947412 (mod 8388608): B = 3395418706 (mod 9663676416), clock 30, endpoint 45374546 + 129140163 z. -/
def route724 : Chain :=
  ⟨⟨3395418706, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3395418706 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 2947482 (mod 8388608): B = 3395499346 (mod 9663676416), clock 30, endpoint 408380609 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨3395499346, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3395499346 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 2947607 (mod 8388608): B = 3395643346 (mod 9663676416), clock 30, endpoint 136132643 + 387420489 z. -/
def route726 : Chain :=
  ⟨⟨3395643346, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3395643346 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 2947622 (mod 8388608): B = 3395660626 (mod 9663676416), clock 30, endpoint 136133336 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨3395660626, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3395660626 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 2947854 (mod 8388608): B = 3395927890 (mod 9663676416), clock 30, endpoint 408432152 + 1162261467 z. -/
def route728 : Chain :=
  ⟨⟨3395927890, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3395927890 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 2948362 (mod 8388608): B = 3396513106 (mod 9663676416), clock 30, endpoint 45389171 + 129140163 z. -/
def route729 : Chain :=
  ⟨⟨3396513106, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3396513106 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 2948536 (mod 8388608): B = 3396713554 (mod 9663676416), clock 30, endpoint 408526643 + 1162261467 z. -/
def route730 : Chain :=
  ⟨⟨3396713554, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3396713554 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 2949030 (mod 8388608): B = 3397282642 (mod 9663676416), clock 30, endpoint 408595088 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨3397282642, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3397282642 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 2949104 (mod 8388608): B = 3397367890 (mod 9663676416), clock 30, endpoint 136201781 + 387420489 z. -/
def route732 : Chain :=
  ⟨⟨3397367890, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3397367890 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 2949139 (mod 8388608): B = 3397408210 (mod 9663676416), clock 30, endpoint 3677491712 + 10460353203 z. -/
def route733 : Chain :=
  ⟨⟨3397408210, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3397408210 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 2949462 (mod 8388608): B = 3397780306 (mod 9663676416), clock 30, endpoint 1225964828 + 3486784401 z. -/
def route734 : Chain :=
  ⟨⟨3397780306, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3397780306 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 2949464 (mod 8388608): B = 3397782610 (mod 9663676416), clock 30, endpoint 45406136 + 129140163 z. -/
def route735 : Chain :=
  ⟨⟨3397782610, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3397782610 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 2949805 (mod 8388608): B = 3398175442 (mod 9663676416), clock 30, endpoint 15137129 + 43046721 z. -/
def route736 : Chain :=
  ⟨⟨3398175442, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3398175442 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 2949958 (mod 8388608): B = 3398351698 (mod 9663676416), clock 30, endpoint 45413741 + 129140163 z. -/
def route737 : Chain :=
  ⟨⟨3398351698, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3398351698 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 2949970 (mod 8388608): B = 3398365522 (mod 9663676416), clock 30, endpoint 136241777 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨3398365522, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3398365522 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 2950478 (mod 8388608): B = 3398950738 (mod 9663676416), clock 30, endpoint 1226387135 + 3486784401 z. -/
def route739 : Chain :=
  ⟨⟨3398950738, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3398950738 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 2950826 (mod 8388608): B = 3399351634 (mod 9663676416), clock 30, endpoint 1226531783 + 3486784401 z. -/
def route740 : Chain :=
  ⟨⟨3399351634, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3399351634 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 2950963 (mod 8388608): B = 3399509458 (mod 9663676416), clock 30, endpoint 408862910 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨3399509458, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3399509458 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 2951110 (mod 8388608): B = 3399678802 (mod 9663676416), clock 30, endpoint 136294427 + 387420489 z. -/
def route742 : Chain :=
  ⟨⟨3399678802, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3399678802 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 2951863 (mod 8388608): B = 3400546258 (mod 9663676416), clock 30, endpoint 1226962820 + 3486784401 z. -/
def route743 : Chain :=
  ⟨⟨3400546258, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3400546258 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 2951979 (mod 8388608): B = 3400679890 (mod 9663676416), clock 30, endpoint 45444854 + 129140163 z. -/
def route744 : Chain :=
  ⟨⟨3400679890, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3400679890 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 2952359 (mod 8388608): B = 3401117650 (mod 9663676416), clock 30, endpoint 409056329 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨3401117650, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3401117650 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 2952663 (mod 8388608): B = 3401467858 (mod 9663676416), clock 30, endpoint 409098449 + 1162261467 z. -/
def route746 : Chain :=
  ⟨⟨3401467858, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3401467858 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 2952827 (mod 8388608): B = 3401656786 (mod 9663676416), clock 30, endpoint 136373726 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨3401656786, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3401656786 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 2952877 (mod 8388608): B = 3401714386 (mod 9663676416), clock 30, endpoint 409128104 + 1162261467 z. -/
def route748 : Chain :=
  ⟨⟨3401714386, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3401714386 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 2952897 (mod 8388608): B = 3401737426 (mod 9663676416), clock 30, endpoint 136376957 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨3401737426, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3401737426 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 2953325 (mod 8388608): B = 3402230482 (mod 9663676416), clock 30, endpoint 15155192 + 43046721 z. -/
def route750 : Chain :=
  ⟨⟨3402230482, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402230482 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 2953383 (mod 8388608): B = 3402297298 (mod 9663676416), clock 30, endpoint 136399403 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨3402297298, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402297298 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 2953459 (mod 8388608): B = 3402384850 (mod 9663676416), clock 30, endpoint 136402913 + 387420489 z. -/
def route752 : Chain :=
  ⟨⟨3402384850, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402384850 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 2953471 (mod 8388608): B = 3402398674 (mod 9663676416), clock 30, endpoint 409210400 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨3402398674, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3402398674 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 2954075 (mod 8388608): B = 3403094482 (mod 9663676416), clock 30, endpoint 136431362 + 387420489 z. -/
def route754 : Chain :=
  ⟨⟨3403094482, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3403094482 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 2954151 (mod 8388608): B = 3403182034 (mod 9663676416), clock 30, endpoint 136434872 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨3403182034, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3403182034 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 2954195 (mod 8388608): B = 3403232722 (mod 9663676416), clock 30, endpoint 136436906 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨3403232722, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3403232722 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 2954217 (mod 8388608): B = 3403258066 (mod 9663676416), clock 30, endpoint 136437920 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨3403258066, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3403258066 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 2954879 (mod 8388608): B = 3404020690 (mod 9663676416), clock 30, endpoint 136468496 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨3404020690, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3404020690 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 2957009 (mod 8388608): B = 3406474450 (mod 9663676416), clock 30, endpoint 136566866 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨3406474450, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3406474450 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 2957115 (mod 8388608): B = 3406596562 (mod 9663676416), clock 30, endpoint 15174641 + 43046721 z. -/
def route760 : Chain :=
  ⟨⟨3406596562, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3406596562 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 2957931 (mod 8388608): B = 3407536594 (mod 9663676416), clock 30, endpoint 45536483 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨3407536594, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3407536594 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 2958339 (mod 8388608): B = 3408006610 (mod 9663676416), clock 30, endpoint 136628291 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨3408006610, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3408006610 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 2959040 (mod 8388608): B = 3408814162 (mod 9663676416), clock 30, endpoint 409981997 + 1162261467 z. -/
def route763 : Chain :=
  ⟨⟨3408814162, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3408814162 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 2959252 (mod 8388608): B = 3409058386 (mod 9663676416), clock 30, endpoint 410011370 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨3409058386, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3409058386 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 2959413 (mod 8388608): B = 3409243858 (mod 9663676416), clock 30, endpoint 45559298 + 129140163 z. -/
def route765 : Chain :=
  ⟨⟨3409243858, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3409243858 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 2959639 (mod 8388608): B = 3409504210 (mod 9663676416), clock 30, endpoint 1230194972 + 3486784401 z. -/
def route766 : Chain :=
  ⟨⟨3409504210, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3409504210 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 2959673 (mod 8388608): B = 3409543378 (mod 9663676416), clock 30, endpoint 410069702 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨3409543378, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3409543378 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 2959800 (mod 8388608): B = 3409689682 (mod 9663676416), clock 30, endpoint 410087297 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨3409689682, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3409689682 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 2960178 (mod 8388608): B = 3410125138 (mod 9663676416), clock 30, endpoint 136713224 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨3410125138, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410125138 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 2960224 (mod 8388608): B = 3410178130 (mod 9663676416), clock 30, endpoint 136715348 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨3410178130, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410178130 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 2960323 (mod 8388608): B = 3410292178 (mod 9663676416), clock 30, endpoint 1230479282 + 3486784401 z. -/
def route771 : Chain :=
  ⟨⟨3410292178, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410292178 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 2960680 (mod 8388608): B = 3410703442 (mod 9663676416), clock 30, endpoint 136736408 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨3410703442, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410703442 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 2960832 (mod 8388608): B = 3410878546 (mod 9663676416), clock 30, endpoint 136743428 + 387420489 z. -/
def route773 : Chain :=
  ⟨⟨3410878546, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410878546 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 2960854 (mod 8388608): B = 3410903890 (mod 9663676416), clock 30, endpoint 410233331 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨3410903890, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3410903890 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 2960946 (mod 8388608): B = 3411009874 (mod 9663676416), clock 30, endpoint 136748693 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨3411009874, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411009874 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 2961440 (mod 8388608): B = 3411578962 (mod 9663676416), clock 30, endpoint 136771508 + 387420489 z. -/
def route776 : Chain :=
  ⟨⟨3411578962, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411578962 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 2961546 (mod 8388608): B = 3411701074 (mod 9663676416), clock 30, endpoint 136776404 + 387420489 z. -/
def route777 : Chain :=
  ⟨⟨3411701074, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411701074 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 2961554 (mod 8388608): B = 3411710290 (mod 9663676416), clock 30, endpoint 136776773 + 387420489 z. -/
def route778 : Chain :=
  ⟨⟨3411710290, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411710290 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 2961655 (mod 8388608): B = 3411826642 (mod 9663676416), clock 30, endpoint 45593813 + 129140163 z. -/
def route779 : Chain :=
  ⟨⟨3411826642, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3411826642 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 2961869 (mod 8388608): B = 3412073170 (mod 9663676416), clock 30, endpoint 410373965 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨3412073170, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3412073170 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 2962417 (mod 8388608): B = 3412704466 (mod 9663676416), clock 30, endpoint 410449889 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨3412704466, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3412704466 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 2962421 (mod 8388608): B = 3412709074 (mod 9663676416), clock 30, endpoint 5067290 + 14348907 z. -/
def route782 : Chain :=
  ⟨⟨3412709074, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3412709074 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 2964112 (mod 8388608): B = 3414657106 (mod 9663676416), clock 30, endpoint 410684735 + 1162261467 z. -/
def route783 : Chain :=
  ⟨⟨3414657106, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3414657106 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 2964330 (mod 8388608): B = 3414908242 (mod 9663676416), clock 30, endpoint 410714939 + 1162261467 z. -/
def route784 : Chain :=
  ⟨⟨3414908242, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3414908242 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 2964712 (mod 8388608): B = 3415348306 (mod 9663676416), clock 30, endpoint 410767868 + 1162261467 z. -/
def route785 : Chain :=
  ⟨⟨3415348306, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3415348306 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 2964786 (mod 8388608): B = 3415433554 (mod 9663676416), clock 30, endpoint 410778119 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨3415433554, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3415433554 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 2964982 (mod 8388608): B = 3415659346 (mod 9663676416), clock 30, endpoint 136935092 + 387420489 z. -/
def route787 : Chain :=
  ⟨⟨3415659346, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3415659346 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 2965066 (mod 8388608): B = 3415756114 (mod 9663676416), clock 30, endpoint 1232450741 + 3486784401 z. -/
def route788 : Chain :=
  ⟨⟨3415756114, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3415756114 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 2965293 (mod 8388608): B = 3416017618 (mod 9663676416), clock 30, endpoint 136949456 + 387420489 z. -/
def route789 : Chain :=
  ⟨⟨3416017618, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3416017618 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 2965522 (mod 8388608): B = 3416281426 (mod 9663676416), clock 30, endpoint 1232640281 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨3416281426, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3416281426 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 2965790 (mod 8388608): B = 3416590162 (mod 9663676416), clock 30, endpoint 45657470 + 129140163 z. -/
def route791 : Chain :=
  ⟨⟨3416590162, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3416590162 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 2966322 (mod 8388608): B = 3417203026 (mod 9663676416), clock 30, endpoint 45665660 + 129140163 z. -/
def route792 : Chain :=
  ⟨⟨3417203026, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3417203026 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 2966446 (mod 8388608): B = 3417345874 (mod 9663676416), clock 30, endpoint 1233024347 + 3486784401 z. -/
def route793 : Chain :=
  ⟨⟨3417345874, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3417345874 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 2966555 (mod 8388608): B = 3417471442 (mod 9663676416), clock 30, endpoint 137007740 + 387420489 z. -/
def route794 : Chain :=
  ⟨⟨3417471442, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3417471442 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 2966593 (mod 8388608): B = 3417515218 (mod 9663676416), clock 30, endpoint 137009495 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨3417515218, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3417515218 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 2966757 (mod 8388608): B = 3417704146 (mod 9663676416), clock 30, endpoint 3699460856 + 10460353203 z. -/
def route796 : Chain :=
  ⟨⟨3417704146, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3417704146 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 2967042 (mod 8388608): B = 3418032466 (mod 9663676416), clock 30, endpoint 1233272081 + 3486784401 z. -/
def route797 : Chain :=
  ⟨⟨3418032466, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3418032466 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 2967384 (mod 8388608): B = 3418426450 (mod 9663676416), clock 30, endpoint 1233414236 + 3486784401 z. -/
def route798 : Chain :=
  ⟨⟨3418426450, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3418426450 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 2967559 (mod 8388608): B = 3418628050 (mod 9663676416), clock 30, endpoint 1233486974 + 3486784401 z. -/
def route799 : Chain :=
  ⟨⟨3418628050, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3418628050 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 2968151 (mod 8388608): B = 3419310034 (mod 9663676416), clock 30, endpoint 137081450 + 387420489 z. -/
def route800 : Chain :=
  ⟨⟨3419310034, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3419310034 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 2968691 (mod 8388608): B = 3419932114 (mod 9663676416), clock 30, endpoint 137106389 + 387420489 z. -/
def route801 : Chain :=
  ⟨⟨3419932114, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3419932114 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 2969288 (mod 8388608): B = 3420619858 (mod 9663676416), clock 30, endpoint 411401882 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨3420619858, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3420619858 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 2969863 (mod 8388608): B = 3421282258 (mod 9663676416), clock 30, endpoint 45720173 + 129140163 z. -/
def route803 : Chain :=
  ⟨⟨3421282258, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3421282258 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 2970019 (mod 8388608): B = 3421461970 (mod 9663676416), clock 30, endpoint 45722576 + 129140163 z. -/
def route804 : Chain :=
  ⟨⟨3421461970, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3421461970 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 2970021 (mod 8388608): B = 3421464274 (mod 9663676416), clock 30, endpoint 137167814 + 387420489 z. -/
def route805 : Chain :=
  ⟨⟨3421464274, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3421464274 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 2970215 (mod 8388608): B = 3421687762 (mod 9663676416), clock 30, endpoint 411530321 + 1162261467 z. -/
def route806 : Chain :=
  ⟨⟨3421687762, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3421687762 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 2970277 (mod 8388608): B = 3421759186 (mod 9663676416), clock 30, endpoint 137179637 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨3421759186, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3421759186 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 2970770 (mod 8388608): B = 3422327122 (mod 9663676416), clock 30, endpoint 411607217 + 1162261467 z. -/
def route808 : Chain :=
  ⟨⟨3422327122, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3422327122 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 2971718 (mod 8388608): B = 3423419218 (mod 9663676416), clock 30, endpoint 45748730 + 129140163 z. -/
def route809 : Chain :=
  ⟨⟨3423419218, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3423419218 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 2971834 (mod 8388608): B = 3423552850 (mod 9663676416), clock 30, endpoint 1235263907 + 3486784401 z. -/
def route810 : Chain :=
  ⟨⟨3423552850, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3423552850 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 2971925 (mod 8388608): B = 3423657682 (mod 9663676416), clock 30, endpoint 411767246 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨3423657682, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3423657682 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 2972184 (mod 8388608): B = 3423956050 (mod 9663676416), clock 30, endpoint 3706228163 + 10460353203 z. -/
def route812 : Chain :=
  ⟨⟨3423956050, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3423956050 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 2972457 (mod 8388608): B = 3424270546 (mod 9663676416), clock 30, endpoint 411840956 + 1162261467 z. -/
def route813 : Chain :=
  ⟨⟨3424270546, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3424270546 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 2972602 (mod 8388608): B = 3424437586 (mod 9663676416), clock 30, endpoint 411861044 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨3424437586, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3424437586 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 2972894 (mod 8388608): B = 3424773970 (mod 9663676416), clock 30, endpoint 137300501 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨3424773970, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3424773970 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 2972895 (mod 8388608): B = 3424775122 (mod 9663676416), clock 30, endpoint 411901640 + 1162261467 z. -/
def route816 : Chain :=
  ⟨⟨3424775122, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3424775122 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 2974065 (mod 8388608): B = 3426122962 (mod 9663676416), clock 30, endpoint 1236191240 + 3486784401 z. -/
def route817 : Chain :=
  ⟨⟨3426122962, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3426122962 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 2974167 (mod 8388608): B = 3426240466 (mod 9663676416), clock 30, endpoint 412077881 + 1162261467 z. -/
def route818 : Chain :=
  ⟨⟨3426240466, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3426240466 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 2975599 (mod 8388608): B = 3427890130 (mod 9663676416), clock 30, endpoint 137425430 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨3427890130, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3427890130 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 2975759 (mod 8388608): B = 3428074450 (mod 9663676416), clock 30, endpoint 137432819 + 387420489 z. -/
def route820 : Chain :=
  ⟨⟨3428074450, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3428074450 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 2975794 (mod 8388608): B = 3428114770 (mod 9663676416), clock 30, endpoint 412303304 + 1162261467 z. -/
def route821 : Chain :=
  ⟨⟨3428114770, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3428114770 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 2975838 (mod 8388608): B = 3428165458 (mod 9663676416), clock 30, endpoint 5090240 + 14348907 z. -/
def route822 : Chain :=
  ⟨⟨3428165458, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3428165458 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 2975853 (mod 8388608): B = 3428182738 (mod 9663676416), clock 30, endpoint 45812387 + 129140163 z. -/
def route823 : Chain :=
  ⟨⟨3428182738, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3428182738 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 2976664 (mod 8388608): B = 3429117010 (mod 9663676416), clock 30, endpoint 137474615 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨3429117010, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429117010 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 2976675 (mod 8388608): B = 3429129682 (mod 9663676416), clock 30, endpoint 412425371 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨3429129682, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429129682 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 2976881 (mod 8388608): B = 3429366994 (mod 9663676416), clock 30, endpoint 412453910 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨3429366994, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429366994 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 2977038 (mod 8388608): B = 3429547858 (mod 9663676416), clock 30, endpoint 45830630 + 129140163 z. -/
def route827 : Chain :=
  ⟨⟨3429547858, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429547858 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 2977045 (mod 8388608): B = 3429555922 (mod 9663676416), clock 30, endpoint 45830738 + 129140163 z. -/
def route828 : Chain :=
  ⟨⟨3429555922, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429555922 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 2977170 (mod 8388608): B = 3429699922 (mod 9663676416), clock 30, endpoint 3712445561 + 10460353203 z. -/
def route829 : Chain :=
  ⟨⟨3429699922, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429699922 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 2977234 (mod 8388608): B = 3429773650 (mod 9663676416), clock 30, endpoint 137500940 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨3429773650, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429773650 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 2977375 (mod 8388608): B = 3429936082 (mod 9663676416), clock 30, endpoint 412522355 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨3429936082, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3429936082 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 2977618 (mod 8388608): B = 3430216018 (mod 9663676416), clock 30, endpoint 412556024 + 1162261467 z. -/
def route832 : Chain :=
  ⟨⟨3430216018, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3430216018 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 2977639 (mod 8388608): B = 3430240210 (mod 9663676416), clock 30, endpoint 45839882 + 129140163 z. -/
def route833 : Chain :=
  ⟨⟨3430240210, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3430240210 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 2977826 (mod 8388608): B = 3430455634 (mod 9663676416), clock 30, endpoint 412584842 + 1162261467 z. -/
def route834 : Chain :=
  ⟨⟨3430455634, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3430455634 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 2977907 (mod 8388608): B = 3430548946 (mod 9663676416), clock 30, endpoint 412596065 + 1162261467 z. -/
def route835 : Chain :=
  ⟨⟨3430548946, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3430548946 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 2978435 (mod 8388608): B = 3431157202 (mod 9663676416), clock 30, endpoint 137556407 + 387420489 z. -/
def route836 : Chain :=
  ⟨⟨3431157202, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3431157202 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 2979161 (mod 8388608): B = 3431993554 (mod 9663676416), clock 30, endpoint 412769810 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨3431993554, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3431993554 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 2979271 (mod 8388608): B = 3432120274 (mod 9663676416), clock 30, endpoint 137595017 + 387420489 z. -/
def route838 : Chain :=
  ⟨⟨3432120274, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432120274 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 2979304 (mod 8388608): B = 3432158290 (mod 9663676416), clock 30, endpoint 45865514 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨3432158290, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432158290 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 2979507 (mod 8388608): B = 3432392146 (mod 9663676416), clock 30, endpoint 1238453246 + 3486784401 z. -/
def route840 : Chain :=
  ⟨⟨3432392146, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3432392146 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 2980279 (mod 8388608): B = 3433281490 (mod 9663676416), clock 30, endpoint 1238774132 + 3486784401 z. -/
def route841 : Chain :=
  ⟨⟨3433281490, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3433281490 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 2980694 (mod 8388608): B = 3433759570 (mod 9663676416), clock 30, endpoint 412982210 + 1162261467 z. -/
def route842 : Chain :=
  ⟨⟨3433759570, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3433759570 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 2981018 (mod 8388608): B = 3434132818 (mod 9663676416), clock 30, endpoint 1239081302 + 3486784401 z. -/
def route843 : Chain :=
  ⟨⟨3434132818, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3434132818 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 2981430 (mod 8388608): B = 3434607442 (mod 9663676416), clock 30, endpoint 1239252554 + 3486784401 z. -/
def route844 : Chain :=
  ⟨⟨3434607442, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3434607442 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 2982247 (mod 8388608): B = 3435548626 (mod 9663676416), clock 30, endpoint 3718776440 + 10460353203 z. -/
def route845 : Chain :=
  ⟨⟨3435548626, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3435548626 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 2982294 (mod 8388608): B = 3435602770 (mod 9663676416), clock 30, endpoint 1239611681 + 3486784401 z. -/
def route846 : Chain :=
  ⟨⟨3435602770, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3435602770 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 2983391 (mod 8388608): B = 3436866514 (mod 9663676416), clock 30, endpoint 1240067657 + 3486784401 z. -/
def route847 : Chain :=
  ⟨⟨3436866514, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3436866514 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 2983757 (mod 8388608): B = 3437288146 (mod 9663676416), clock 30, endpoint 45934067 + 129140163 z. -/
def route848 : Chain :=
  ⟨⟨3437288146, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3437288146 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 2984067 (mod 8388608): B = 3437645266 (mod 9663676416), clock 30, endpoint 137816516 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨3437645266, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3437645266 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 2984273 (mod 8388608): B = 3437882578 (mod 9663676416), clock 30, endpoint 413478089 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨3437882578, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3437882578 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 2984778 (mod 8388608): B = 3438464338 (mod 9663676416), clock 30, endpoint 413548058 + 1162261467 z. -/
def route851 : Chain :=
  ⟨⟨3438464338, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3438464338 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 2985006 (mod 8388608): B = 3438726994 (mod 9663676416), clock 30, endpoint 413579648 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨3438726994, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3438726994 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 2985576 (mod 8388608): B = 3439383634 (mod 9663676416), clock 30, endpoint 413658623 + 1162261467 z. -/
def route853 : Chain :=
  ⟨⟨3439383634, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3439383634 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 2985701 (mod 8388608): B = 3439527634 (mod 9663676416), clock 30, endpoint 137891981 + 387420489 z. -/
def route854 : Chain :=
  ⟨⟨3439527634, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3439527634 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 2985774 (mod 8388608): B = 3439611730 (mod 9663676416), clock 30, endpoint 1241058167 + 3486784401 z. -/
def route855 : Chain :=
  ⟨⟨3439611730, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3439611730 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 2986047 (mod 8388608): B = 3439926226 (mod 9663676416), clock 30, endpoint 413723882 + 1162261467 z. -/
def route856 : Chain :=
  ⟨⟨3439926226, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3439926226 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 2986195 (mod 8388608): B = 3440096722 (mod 9663676416), clock 30, endpoint 137914796 + 387420489 z. -/
def route857 : Chain :=
  ⟨⟨3440096722, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3440096722 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 2986370 (mod 8388608): B = 3440298322 (mod 9663676416), clock 30, endpoint 137922878 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨3440298322, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3440298322 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 2986378 (mod 8388608): B = 3440307538 (mod 9663676416), clock 30, endpoint 1241309225 + 3486784401 z. -/
def route859 : Chain :=
  ⟨⟨3440307538, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3440307538 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 2986835 (mod 8388608): B = 3440834002 (mod 9663676416), clock 30, endpoint 45981452 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨3440834002, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3440834002 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 2986938 (mod 8388608): B = 3440952658 (mod 9663676416), clock 30, endpoint 1241541992 + 3486784401 z. -/
def route861 : Chain :=
  ⟨⟨3440952658, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3440952658 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 2987049 (mod 8388608): B = 3441080530 (mod 9663676416), clock 30, endpoint 45984746 + 129140163 z. -/
def route862 : Chain :=
  ⟨⟨3441080530, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3441080530 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 2987358 (mod 8388608): B = 3441436498 (mod 9663676416), clock 30, endpoint 137968508 + 387420489 z. -/
def route863 : Chain :=
  ⟨⟨3441436498, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3441436498 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 2987947 (mod 8388608): B = 3442115026 (mod 9663676416), clock 30, endpoint 413987132 + 1162261467 z. -/
def route864 : Chain :=
  ⟨⟨3442115026, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3442115026 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 2989503 (mod 8388608): B = 3443907538 (mod 9663676416), clock 30, endpoint 414202718 + 1162261467 z. -/
def route865 : Chain :=
  ⟨⟨3443907538, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3443907538 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 2989721 (mod 8388608): B = 3444158674 (mod 9663676416), clock 30, endpoint 138077642 + 387420489 z. -/
def route866 : Chain :=
  ⟨⟨3444158674, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3444158674 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 2990483 (mod 8388608): B = 3445036498 (mod 9663676416), clock 30, endpoint 46037612 + 129140163 z. -/
def route867 : Chain :=
  ⟨⟨3445036498, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3445036498 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 2990697 (mod 8388608): B = 3445283026 (mod 9663676416), clock 30, endpoint 46040906 + 129140163 z. -/
def route868 : Chain :=
  ⟨⟨3445283026, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3445283026 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 2990735 (mod 8388608): B = 3445326802 (mod 9663676416), clock 30, endpoint 46041491 + 129140163 z. -/
def route869 : Chain :=
  ⟨⟨3445326802, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3445326802 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 2991089 (mod 8388608): B = 3445734610 (mod 9663676416), clock 30, endpoint 138140822 + 387420489 z. -/
def route870 : Chain :=
  ⟨⟨3445734610, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3445734610 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 2991432 (mod 8388608): B = 3446129746 (mod 9663676416), clock 30, endpoint 138156662 + 387420489 z. -/
def route871 : Chain :=
  ⟨⟨3446129746, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3446129746 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 2992040 (mod 8388608): B = 3446830162 (mod 9663676416), clock 30, endpoint 138184742 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨3446830162, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3446830162 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 2992116 (mod 8388608): B = 3446917714 (mod 9663676416), clock 30, endpoint 138188252 + 387420489 z. -/
def route873 : Chain :=
  ⟨⟨3446917714, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3446917714 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 2992414 (mod 8388608): B = 3447261010 (mod 9663676416), clock 30, endpoint 414606044 + 1162261467 z. -/
def route874 : Chain :=
  ⟨⟨3447261010, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3447261010 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 2992494 (mod 8388608): B = 3447353170 (mod 9663676416), clock 30, endpoint 1243851383 + 3486784401 z. -/
def route875 : Chain :=
  ⟨⟨3447353170, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3447353170 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 2992541 (mod 8388608): B = 3447407314 (mod 9663676416), clock 30, endpoint 15356432 + 43046721 z. -/
def route876 : Chain :=
  ⟨⟨3447407314, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3447407314 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 2992952 (mod 8388608): B = 3447880786 (mod 9663676416), clock 30, endpoint 138226862 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨3447880786, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3447880786 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 2993108 (mod 8388608): B = 3448060498 (mod 9663676416), clock 30, endpoint 414702200 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨3448060498, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448060498 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 2993186 (mod 8388608): B = 3448150354 (mod 9663676416), clock 30, endpoint 414713006 + 1162261467 z. -/
def route879 : Chain :=
  ⟨⟨3448150354, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448150354 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 2993197 (mod 8388608): B = 3448163026 (mod 9663676416), clock 30, endpoint 15359798 + 43046721 z. -/
def route880 : Chain :=
  ⟨⟨3448163026, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448163026 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 2993284 (mod 8388608): B = 3448263250 (mod 9663676416), clock 30, endpoint 138242195 + 387420489 z. -/
def route881 : Chain :=
  ⟨⟨3448263250, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448263250 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 2993511 (mod 8388608): B = 3448524754 (mod 9663676416), clock 30, endpoint 414758036 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨3448524754, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448524754 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 2993909 (mod 8388608): B = 3448983250 (mod 9663676416), clock 30, endpoint 15363452 + 43046721 z. -/
def route883 : Chain :=
  ⟨⟨3448983250, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3448983250 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 2994206 (mod 8388608): B = 3449325394 (mod 9663676416), clock 30, endpoint 138284777 + 387420489 z. -/
def route884 : Chain :=
  ⟨⟨3449325394, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3449325394 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 2994582 (mod 8388608): B = 3449758546 (mod 9663676416), clock 30, endpoint 414906425 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨3449758546, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3449758546 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 2994611 (mod 8388608): B = 3449791954 (mod 9663676416), clock 30, endpoint 46101161 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨3449791954, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3449791954 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 2994803 (mod 8388608): B = 3450013138 (mod 9663676416), clock 30, endpoint 414937046 + 1162261467 z. -/
def route887 : Chain :=
  ⟨⟨3450013138, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3450013138 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 2994808 (mod 8388608): B = 3450018898 (mod 9663676416), clock 30, endpoint 46104194 + 129140163 z. -/
def route888 : Chain :=
  ⟨⟨3450018898, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3450018898 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 2994814 (mod 8388608): B = 3450025810 (mod 9663676416), clock 30, endpoint 138312857 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨3450025810, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3450025810 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 2995776 (mod 8388608): B = 3451134034 (mod 9663676416), clock 30, endpoint 415071857 + 1162261467 z. -/
def route890 : Chain :=
  ⟨⟨3451134034, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3451134034 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 2996086 (mod 8388608): B = 3451491154 (mod 9663676416), clock 30, endpoint 46123868 + 129140163 z. -/
def route891 : Chain :=
  ⟨⟨3451491154, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3451491154 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 2996146 (mod 8388608): B = 3451560274 (mod 9663676416), clock 30, endpoint 415123121 + 1162261467 z. -/
def route892 : Chain :=
  ⟨⟨3451560274, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3451560274 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 2996526 (mod 8388608): B = 3451998034 (mod 9663676416), clock 30, endpoint 415175771 + 1162261467 z. -/
def route893 : Chain :=
  ⟨⟨3451998034, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3451998034 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 2996542 (mod 8388608): B = 3452016466 (mod 9663676416), clock 30, endpoint 46130888 + 129140163 z. -/
def route894 : Chain :=
  ⟨⟨3452016466, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3452016466 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 2996792 (mod 8388608): B = 3452304466 (mod 9663676416), clock 30, endpoint 415212626 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨3452304466, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3452304466 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 2996920 (mod 8388608): B = 3452451922 (mod 9663676416), clock 30, endpoint 1245691082 + 3486784401 z. -/
def route896 : Chain :=
  ⟨⟨3452451922, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3452451922 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 2997340 (mod 8388608): B = 3452935762 (mod 9663676416), clock 30, endpoint 46143173 + 129140163 z. -/
def route897 : Chain :=
  ⟨⟨3452935762, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3452935762 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 2997642 (mod 8388608): B = 3453283666 (mod 9663676416), clock 30, endpoint 1245991187 + 3486784401 z. -/
def route898 : Chain :=
  ⟨⟨3453283666, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3453283666 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 2998100 (mod 8388608): B = 3453811282 (mod 9663676416), clock 30, endpoint 46154873 + 129140163 z. -/
def route899 : Chain :=
  ⟨⟨3453811282, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3453811282 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 2999048 (mod 8388608): B = 3454903378 (mod 9663676416), clock 30, endpoint 1246575602 + 3486784401 z. -/
def route900 : Chain :=
  ⟨⟨3454903378, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3454903378 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 2999910 (mod 8388608): B = 3455896402 (mod 9663676416), clock 30, endpoint 415644635 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨3455896402, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3455896402 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 3000233 (mod 8388608): B = 3456268498 (mod 9663676416), clock 30, endpoint 138563129 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨3456268498, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3456268498 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 3000271 (mod 8388608): B = 3456312274 (mod 9663676416), clock 30, endpoint 138564884 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨3456312274, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3456312274 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 3000583 (mod 8388608): B = 3456671698 (mod 9663676416), clock 30, endpoint 138579293 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨3456671698, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3456671698 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 3000914 (mod 8388608): B = 3457053010 (mod 9663676416), clock 30, endpoint 415783739 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨3457053010, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3457053010 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 3001104 (mod 8388608): B = 3457271890 (mod 9663676416), clock 30, endpoint 415810064 + 1162261467 z. -/
def route906 : Chain :=
  ⟨⟨3457271890, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3457271890 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 3001294 (mod 8388608): B = 3457490770 (mod 9663676416), clock 30, endpoint 415836389 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨3457490770, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3457490770 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 3001299 (mod 8388608): B = 3457496530 (mod 9663676416), clock 30, endpoint 46204121 + 129140163 z. -/
def route908 : Chain :=
  ⟨⟨3457496530, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3457496530 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 3001495 (mod 8388608): B = 3457722322 (mod 9663676416), clock 30, endpoint 138621413 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨3457722322, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3457722322 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 3002049 (mod 8388608): B = 3458360530 (mod 9663676416), clock 30, endpoint 415940996 + 1162261467 z. -/
def route910 : Chain :=
  ⟨⟨3458360530, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3458360530 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 3002117 (mod 8388608): B = 3458438866 (mod 9663676416), clock 30, endpoint 15405572 + 43046721 z. -/
def route911 : Chain :=
  ⟨⟨3458438866, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3458438866 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 3002133 (mod 8388608): B = 3458457298 (mod 9663676416), clock 30, endpoint 1247857913 + 3486784401 z. -/
def route912 : Chain :=
  ⟨⟨3458457298, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3458457298 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 3002392 (mod 8388608): B = 3458755666 (mod 9663676416), clock 30, endpoint 138662840 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨3458755666, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3458755666 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 3002895 (mod 8388608): B = 3459335122 (mod 9663676416), clock 30, endpoint 46228691 + 129140163 z. -/
def route914 : Chain :=
  ⟨⟨3459335122, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3459335122 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 3003015 (mod 8388608): B = 3459473362 (mod 9663676416), clock 30, endpoint 138691613 + 387420489 z. -/
def route915 : Chain :=
  ⟨⟨3459473362, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3459473362 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 3003190 (mod 8388608): B = 3459674962 (mod 9663676416), clock 30, endpoint 138699695 + 387420489 z. -/
def route916 : Chain :=
  ⟨⟨3459674962, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3459674962 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 3003551 (mod 8388608): B = 3460090834 (mod 9663676416), clock 30, endpoint 416149103 + 1162261467 z. -/
def route917 : Chain :=
  ⟨⟨3460090834, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3460090834 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 3004805 (mod 8388608): B = 3461535442 (mod 9663676416), clock 30, endpoint 416322848 + 1162261467 z. -/
def route918 : Chain :=
  ⟨⟨3461535442, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3461535442 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 3004863 (mod 8388608): B = 3461602258 (mod 9663676416), clock 30, endpoint 416330882 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨3461602258, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3461602258 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 3005085 (mod 8388608): B = 3461858002 (mod 9663676416), clock 30, endpoint 46262405 + 129140163 z. -/
def route920 : Chain :=
  ⟨⟨3461858002, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3461858002 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 3005279 (mod 8388608): B = 3462081490 (mod 9663676416), clock 30, endpoint 1249165559 + 3486784401 z. -/
def route921 : Chain :=
  ⟨⟨3462081490, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3462081490 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 3005830 (mod 8388608): B = 3462716242 (mod 9663676416), clock 30, endpoint 15424625 + 43046721 z. -/
def route922 : Chain :=
  ⟨⟨3462716242, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3462716242 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 3005883 (mod 8388608): B = 3462777298 (mod 9663676416), clock 30, endpoint 46274690 + 129140163 z. -/
def route923 : Chain :=
  ⟨⟨3462777298, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3462777298 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 3006225 (mod 8388608): B = 3463171282 (mod 9663676416), clock 30, endpoint 46279955 + 129140163 z. -/
def route924 : Chain :=
  ⟨⟨3463171282, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3463171282 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 3007028 (mod 8388608): B = 3464096338 (mod 9663676416), clock 30, endpoint 138876950 + 387420489 z. -/
def route925 : Chain :=
  ⟨⟨3464096338, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464096338 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 3007090 (mod 8388608): B = 3464167762 (mod 9663676416), clock 30, endpoint 416639438 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨3464167762, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464167762 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 3007135 (mod 8388608): B = 3464219602 (mod 9663676416), clock 30, endpoint 1249937021 + 3486784401 z. -/
def route927 : Chain :=
  ⟨⟨3464219602, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464219602 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 3007377 (mod 8388608): B = 3464498386 (mod 9663676416), clock 30, endpoint 138893069 + 387420489 z. -/
def route928 : Chain :=
  ⟨⟨3464498386, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464498386 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 3007486 (mod 8388608): B = 3464623954 (mod 9663676416), clock 30, endpoint 416694305 + 1162261467 z. -/
def route929 : Chain :=
  ⟨⟨3464623954, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464623954 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 3007783 (mod 8388608): B = 3464966098 (mod 9663676416), clock 30, endpoint 46303940 + 129140163 z. -/
def route930 : Chain :=
  ⟨⟨3464966098, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3464966098 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 3008510 (mod 8388608): B = 3465803602 (mod 9663676416), clock 30, endpoint 138945395 + 387420489 z. -/
def route931 : Chain :=
  ⟨⟨3465803602, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3465803602 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 3008670 (mod 8388608): B = 3465987922 (mod 9663676416), clock 30, endpoint 138952784 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨3465987922, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3465987922 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 3008830 (mod 8388608): B = 3466172242 (mod 9663676416), clock 30, endpoint 1250641559 + 3486784401 z. -/
def route933 : Chain :=
  ⟨⟨3466172242, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3466172242 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 3008838 (mod 8388608): B = 3466181458 (mod 9663676416), clock 30, endpoint 416881628 + 1162261467 z. -/
def route934 : Chain :=
  ⟨⟨3466181458, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3466181458 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 3009582 (mod 8388608): B = 3467038546 (mod 9663676416), clock 30, endpoint 138994904 + 387420489 z. -/
def route935 : Chain :=
  ⟨⟨3467038546, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3467038546 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 3009586 (mod 8388608): B = 3467043154 (mod 9663676416), clock 30, endpoint 416985266 + 1162261467 z. -/
def route936 : Chain :=
  ⟨⟨3467043154, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3467043154 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 3009749 (mod 8388608): B = 3467230930 (mod 9663676416), clock 30, endpoint 46334207 + 129140163 z. -/
def route937 : Chain :=
  ⟨⟨3467230930, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3467230930 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 3010205 (mod 8388608): B = 3467756242 (mod 9663676416), clock 30, endpoint 139023677 + 387420489 z. -/
def route938 : Chain :=
  ⟨⟨3467756242, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3467756242 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 3010425 (mod 8388608): B = 3468009682 (mod 9663676416), clock 30, endpoint 15448205 + 43046721 z. -/
def route939 : Chain :=
  ⟨⟨3468009682, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468009682 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 3010455 (mod 8388608): B = 3468044242 (mod 9663676416), clock 30, endpoint 139035224 + 387420489 z. -/
def route940 : Chain :=
  ⟨⟨3468044242, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468044242 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 3010711 (mod 8388608): B = 3468339154 (mod 9663676416), clock 30, endpoint 417141137 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨3468339154, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468339154 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 3010967 (mod 8388608): B = 3468634066 (mod 9663676416), clock 30, endpoint 417176606 + 1162261467 z. -/
def route942 : Chain :=
  ⟨⟨3468634066, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468634066 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 3011166 (mod 8388608): B = 3468863314 (mod 9663676416), clock 30, endpoint 1251612533 + 3486784401 z. -/
def route943 : Chain :=
  ⟨⟨3468863314, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3468863314 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 3011638 (mod 8388608): B = 3469407058 (mod 9663676416), clock 30, endpoint 417269576 + 1162261467 z. -/
def route944 : Chain :=
  ⟨⟨3469407058, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3469407058 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 3011766 (mod 8388608): B = 3469554514 (mod 9663676416), clock 30, endpoint 46365257 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨3469554514, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3469554514 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 3011811 (mod 8388608): B = 3469606354 (mod 9663676416), clock 30, endpoint 46365950 + 129140163 z. -/
def route946 : Chain :=
  ⟨⟨3469606354, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3469606354 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 3011864 (mod 8388608): B = 3469667410 (mod 9663676416), clock 30, endpoint 417300887 + 1162261467 z. -/
def route947 : Chain :=
  ⟨⟨3469667410, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3469667410 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 3011978 (mod 8388608): B = 3469798738 (mod 9663676416), clock 30, endpoint 417316682 + 1162261467 z. -/
def route948 : Chain :=
  ⟨⟨3469798738, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3469798738 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 3012336 (mod 8388608): B = 3470211154 (mod 9663676416), clock 30, endpoint 46374032 + 129140163 z. -/
def route949 : Chain :=
  ⟨⟨3470211154, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3470211154 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 3012550 (mod 8388608): B = 3470457682 (mod 9663676416), clock 30, endpoint 417395936 + 1162261467 z. -/
def route950 : Chain :=
  ⟨⟨3470457682, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3470457682 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 3013075 (mod 8388608): B = 3471062482 (mod 9663676416), clock 30, endpoint 3757218068 + 10460353203 z. -/
def route951 : Chain :=
  ⟨⟨3471062482, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3471062482 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 3013664 (mod 8388608): B = 3471741010 (mod 9663676416), clock 30, endpoint 1252650845 + 3486784401 z. -/
def route952 : Chain :=
  ⟨⟨3471741010, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3471741010 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 3013911 (mod 8388608): B = 3472025554 (mod 9663676416), clock 30, endpoint 3758260538 + 10460353203 z. -/
def route953 : Chain :=
  ⟨⟨3472025554, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3472025554 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 3014610 (mod 8388608): B = 3472830802 (mod 9663676416), clock 30, endpoint 1253044055 + 3486784401 z. -/
def route954 : Chain :=
  ⟨⟨3472830802, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3472830802 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 3015110 (mod 8388608): B = 3473406802 (mod 9663676416), clock 30, endpoint 46416737 + 129140163 z. -/
def route955 : Chain :=
  ⟨⟨3473406802, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3473406802 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 3015231 (mod 8388608): B = 3473546194 (mod 9663676416), clock 30, endpoint 417767393 + 1162261467 z. -/
def route956 : Chain :=
  ⟨⟨3473546194, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3473546194 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 3015471 (mod 8388608): B = 3473822674 (mod 9663676416), clock 30, endpoint 139266884 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨3473822674, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3473822674 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 3015806 (mod 8388608): B = 3474208594 (mod 9663676416), clock 30, endpoint 139282355 + 387420489 z. -/
def route958 : Chain :=
  ⟨⟨3474208594, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474208594 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 3016103 (mod 8388608): B = 3474550738 (mod 9663676416), clock 30, endpoint 139296071 + 387420489 z. -/
def route959 : Chain :=
  ⟨⟨3474550738, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474550738 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 3016241 (mod 8388608): B = 3474709714 (mod 9663676416), clock 30, endpoint 417907331 + 1162261467 z. -/
def route960 : Chain :=
  ⟨⟨3474709714, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474709714 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 3016343 (mod 8388608): B = 3474827218 (mod 9663676416), clock 30, endpoint 417921464 + 1162261467 z. -/
def route961 : Chain :=
  ⟨⟨3474827218, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474827218 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 3016415 (mod 8388608): B = 3474910162 (mod 9663676416), clock 30, endpoint 139310480 + 387420489 z. -/
def route962 : Chain :=
  ⟨⟨3474910162, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474910162 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 3016491 (mod 8388608): B = 3474997714 (mod 9663676416), clock 30, endpoint 139313990 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨3474997714, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3474997714 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 3016706 (mod 8388608): B = 3475245394 (mod 9663676416), clock 30, endpoint 46441307 + 129140163 z. -/
def route964 : Chain :=
  ⟨⟨3475245394, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475245394 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 3016746 (mod 8388608): B = 3475291474 (mod 9663676416), clock 30, endpoint 417977300 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨3475291474, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475291474 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 3016755 (mod 8388608): B = 3475301842 (mod 9663676416), clock 30, endpoint 1253935640 + 3486784401 z. -/
def route966 : Chain :=
  ⟨⟨3475301842, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475301842 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 3016936 (mod 8388608): B = 3475510354 (mod 9663676416), clock 30, endpoint 418003625 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨3475510354, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475510354 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 3017023 (mod 8388608): B = 3475610578 (mod 9663676416), clock 30, endpoint 139338560 + 387420489 z. -/
def route968 : Chain :=
  ⟨⟨3475610578, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475610578 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 3017126 (mod 8388608): B = 3475729234 (mod 9663676416), clock 30, endpoint 418029950 + 1162261467 z. -/
def route969 : Chain :=
  ⟨⟨3475729234, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475729234 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 3017255 (mod 8388608): B = 3475877842 (mod 9663676416), clock 30, endpoint 418047824 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨3475877842, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475877842 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 3017306 (mod 8388608): B = 3475936594 (mod 9663676416), clock 30, endpoint 418054889 + 1162261467 z. -/
def route971 : Chain :=
  ⟨⟨3475936594, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475936594 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 3017359 (mod 8388608): B = 3475997650 (mod 9663676416), clock 30, endpoint 46451360 + 129140163 z. -/
def route972 : Chain :=
  ⟨⟨3475997650, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3475997650 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 3017434 (mod 8388608): B = 3476084050 (mod 9663676416), clock 30, endpoint 1254217871 + 3486784401 z. -/
def route973 : Chain :=
  ⟨⟨3476084050, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3476084050 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 3017471 (mod 8388608): B = 3476126674 (mod 9663676416), clock 30, endpoint 139359251 + 387420489 z. -/
def route974 : Chain :=
  ⟨⟨3476126674, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3476126674 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 3017701 (mod 8388608): B = 3476391634 (mod 9663676416), clock 30, endpoint 418109618 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨3476391634, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3476391634 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 3018163 (mod 8388608): B = 3476923858 (mod 9663676416), clock 30, endpoint 139391210 + 387420489 z. -/
def route976 : Chain :=
  ⟨⟨3476923858, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3476923858 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 3018452 (mod 8388608): B = 3477256786 (mod 9663676416), clock 30, endpoint 139404557 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨3477256786, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3477256786 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 3018712 (mod 8388608): B = 3477556306 (mod 9663676416), clock 30, endpoint 418249694 + 1162261467 z. -/
def route978 : Chain :=
  ⟨⟨3477556306, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3477556306 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 3018771 (mod 8388608): B = 3477624274 (mod 9663676416), clock 30, endpoint 3764320814 + 10460353203 z. -/
def route979 : Chain :=
  ⟨⟨3477624274, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3477624274 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 3019158 (mod 8388608): B = 3478070098 (mod 9663676416), clock 30, endpoint 418311488 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨3478070098, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3478070098 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 3019731 (mod 8388608): B = 3478730194 (mod 9663676416), clock 30, endpoint 15495959 + 43046721 z. -/
def route981 : Chain :=
  ⟨⟨3478730194, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3478730194 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 3020415 (mod 8388608): B = 3479518162 (mod 9663676416), clock 30, endpoint 15499469 + 43046721 z. -/
def route982 : Chain :=
  ⟨⟨3479518162, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3479518162 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 3020451 (mod 8388608): B = 3479559634 (mod 9663676416), clock 30, endpoint 46498961 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨3479559634, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3479559634 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 3020711 (mod 8388608): B = 3479859154 (mod 9663676416), clock 30, endpoint 418526660 + 1162261467 z. -/
def route984 : Chain :=
  ⟨⟨3479859154, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3479859154 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 3021061 (mod 8388608): B = 3480262354 (mod 9663676416), clock 30, endpoint 5167595 + 14348907 z. -/
def route985 : Chain :=
  ⟨⟨3480262354, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3480262354 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 3021121 (mod 8388608): B = 3480331474 (mod 9663676416), clock 30, endpoint 46509275 + 129140163 z. -/
def route986 : Chain :=
  ⟨⟨3480331474, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3480331474 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 3021314 (mod 8388608): B = 3480553810 (mod 9663676416), clock 30, endpoint 3767491865 + 10460353203 z. -/
def route987 : Chain :=
  ⟨⟨3480553810, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3480553810 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 3022311 (mod 8388608): B = 3481702354 (mod 9663676416), clock 30, endpoint 139582784 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨3481702354, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3481702354 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 3022708 (mod 8388608): B = 3482159698 (mod 9663676416), clock 30, endpoint 139601117 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨3482159698, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3482159698 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 3023083 (mod 8388608): B = 3482591698 (mod 9663676416), clock 30, endpoint 46539479 + 129140163 z. -/
def route990 : Chain :=
  ⟨⟨3482591698, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3482591698 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 3023430 (mod 8388608): B = 3482991442 (mod 9663676416), clock 30, endpoint 139634462 + 387420489 z. -/
def route991 : Chain :=
  ⟨⟨3482991442, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3482991442 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 3023552 (mod 8388608): B = 3483131986 (mod 9663676416), clock 30, endpoint 139640096 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨3483131986, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3483131986 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 3023682 (mod 8388608): B = 3483281746 (mod 9663676416), clock 30, endpoint 418938299 + 1162261467 z. -/
def route993 : Chain :=
  ⟨⟨3483281746, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3483281746 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 3023893 (mod 8388608): B = 3483524818 (mod 9663676416), clock 30, endpoint 139655846 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨3483524818, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3483524818 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 3023910 (mod 8388608): B = 3483544402 (mod 9663676416), clock 30, endpoint 418969889 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨3483544402, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3483544402 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 3024027 (mod 8388608): B = 3483679186 (mod 9663676416), clock 30, endpoint 418986101 + 1162261467 z. -/
def route996 : Chain :=
  ⟨⟨3483679186, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3483679186 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 3024088 (mod 8388608): B = 3483749458 (mod 9663676416), clock 30, endpoint 418994552 + 1162261467 z. -/
def route997 : Chain :=
  ⟨⟨3483749458, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3483749458 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 3024451 (mod 8388608): B = 3484167634 (mod 9663676416), clock 30, endpoint 46560539 + 129140163 z. -/
def route998 : Chain :=
  ⟨⟨3484167634, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3484167634 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 3024576 (mod 8388608): B = 3484311634 (mod 9663676416), clock 30, endpoint 1257186494 + 3486784401 z. -/
def route999 : Chain :=
  ⟨⟨3484311634, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3484311634 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 3024616 (mod 8388608): B = 3484357714 (mod 9663676416), clock 30, endpoint 139689236 + 387420489 z. -/
def route1000 : Chain :=
  ⟨⟨3484357714, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3484357714 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 3024988 (mod 8388608): B = 3484786258 (mod 9663676416), clock 30, endpoint 139706417 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨3484786258, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3484786258 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 3025327 (mod 8388608): B = 3485176786 (mod 9663676416), clock 30, endpoint 419166218 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨3485176786, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3485176786 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 3025832 (mod 8388608): B = 3485758546 (mod 9663676416), clock 30, endpoint 139745396 + 387420489 z. -/
def route1003 : Chain :=
  ⟨⟨3485758546, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3485758546 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 3026087 (mod 8388608): B = 3486052306 (mod 9663676416), clock 30, endpoint 419271518 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨3486052306, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3486052306 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 3026470 (mod 8388608): B = 3486493522 (mod 9663676416), clock 30, endpoint 139774862 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨3486493522, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3486493522 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 3026478 (mod 8388608): B = 3486502738 (mod 9663676416), clock 30, endpoint 139775231 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨3486502738, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3486502738 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 3026695 (mod 8388608): B = 3486752722 (mod 9663676416), clock 30, endpoint 419355758 + 1162261467 z. -/
def route1007 : Chain :=
  ⟨⟨3486752722, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3486752722 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 3026782 (mod 8388608): B = 3486852946 (mod 9663676416), clock 30, endpoint 139789271 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨3486852946, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3486852946 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 3026999 (mod 8388608): B = 3487102930 (mod 9663676416), clock 30, endpoint 419397878 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨3487102930, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3487102930 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 3027014 (mod 8388608): B = 3487120210 (mod 9663676416), clock 30, endpoint 419399957 + 1162261467 z. -/
def route1010 : Chain :=
  ⟨⟨3487120210, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3487120210 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 3027098 (mod 8388608): B = 3487216978 (mod 9663676416), clock 30, endpoint 419411594 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨3487216978, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3487216978 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 3027587 (mod 8388608): B = 3487780306 (mod 9663676416), clock 30, endpoint 419479346 + 1162261467 z. -/
def route1012 : Chain :=
  ⟨⟨3487780306, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3487780306 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 3027636 (mod 8388608): B = 3487836754 (mod 9663676416), clock 30, endpoint 46609571 + 129140163 z. -/
def route1013 : Chain :=
  ⟨⟨3487836754, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3487836754 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 3027668 (mod 8388608): B = 3487873618 (mod 9663676416), clock 30, endpoint 419490569 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨3487873618, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3487873618 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 3027826 (mod 8388608): B = 3488055634 (mod 9663676416), clock 30, endpoint 46612496 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨3488055634, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488055634 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 3027939 (mod 8388608): B = 3488185810 (mod 9663676416), clock 30, endpoint 15538079 + 43046721 z. -/
def route1016 : Chain :=
  ⟨⟨3488185810, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488185810 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 3028206 (mod 8388608): B = 3488493394 (mod 9663676416), clock 30, endpoint 46618346 + 129140163 z. -/
def route1017 : Chain :=
  ⟨⟨3488493394, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488493394 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 3028266 (mod 8388608): B = 3488562514 (mod 9663676416), clock 30, endpoint 419573423 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨3488562514, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488562514 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 3028287 (mod 8388608): B = 3488586706 (mod 9663676416), clock 30, endpoint 139858778 + 387420489 z. -/
def route1019 : Chain :=
  ⟨⟨3488586706, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488586706 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 3028434 (mod 8388608): B = 3488756050 (mod 9663676416), clock 30, endpoint 46621856 + 129140163 z. -/
def route1020 : Chain :=
  ⟨⟨3488756050, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488756050 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 3028440 (mod 8388608): B = 3488762962 (mod 9663676416), clock 30, endpoint 419597531 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨3488762962, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3488762962 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 3028666 (mod 8388608): B = 3489023314 (mod 9663676416), clock 30, endpoint 1258886531 + 3486784401 z. -/
def route1022 : Chain :=
  ⟨⟨3489023314, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3489023314 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 3028820 (mod 8388608): B = 3489200722 (mod 9663676416), clock 30, endpoint 419650181 + 1162261467 z. -/
def route1023 : Chain :=
  ⟨⟨3489200722, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3489200722 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 3029534 (mod 8388608): B = 3490023250 (mod 9663676416), clock 30, endpoint 1259247323 + 3486784401 z. -/
def route1024 : Chain :=
  ⟨⟨3490023250, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3490023250 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 3029866 (mod 8388608): B = 3490405714 (mod 9663676416), clock 30, endpoint 1259385320 + 3486784401 z. -/
def route1025 : Chain :=
  ⟨⟨3490405714, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3490405714 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 3030038 (mod 8388608): B = 3490603858 (mod 9663676416), clock 30, endpoint 1259456813 + 3486784401 z. -/
def route1026 : Chain :=
  ⟨⟨3490603858, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3490603858 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 3030270 (mod 8388608): B = 3490871122 (mod 9663676416), clock 30, endpoint 139950362 + 387420489 z. -/
def route1027 : Chain :=
  ⟨⟨3490871122, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3490871122 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 3030322 (mod 8388608): B = 3490931026 (mod 9663676416), clock 30, endpoint 1259574860 + 3486784401 z. -/
def route1028 : Chain :=
  ⟨⟨3490931026, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3490931026 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 3030942 (mod 8388608): B = 3491645266 (mod 9663676416), clock 30, endpoint 46660466 + 129140163 z. -/
def route1029 : Chain :=
  ⟨⟨3491645266, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3491645266 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 3031175 (mod 8388608): B = 3491913682 (mod 9663676416), clock 30, endpoint 139992158 + 387420489 z. -/
def route1030 : Chain :=
  ⟨⟨3491913682, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3491913682 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 3031182 (mod 8388608): B = 3491921746 (mod 9663676416), clock 30, endpoint 139992482 + 387420489 z. -/
def route1031 : Chain :=
  ⟨⟨3491921746, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3491921746 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 3031238 (mod 8388608): B = 3491986258 (mod 9663676416), clock 30, endpoint 15555008 + 43046721 z. -/
def route1032 : Chain :=
  ⟨⟨3491986258, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3491986258 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 3031251 (mod 8388608): B = 3492001234 (mod 9663676416), clock 30, endpoint 139995668 + 387420489 z. -/
def route1033 : Chain :=
  ⟨⟨3492001234, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3492001234 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 3031650 (mod 8388608): B = 3492460882 (mod 9663676416), clock 30, endpoint 420042284 + 1162261467 z. -/
def route1034 : Chain :=
  ⟨⟨3492460882, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3492460882 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 3031913 (mod 8388608): B = 3492763858 (mod 9663676416), clock 30, endpoint 1260236171 + 3486784401 z. -/
def route1035 : Chain :=
  ⟨⟨3492763858, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3492763858 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 3032277 (mod 8388608): B = 3493183186 (mod 9663676416), clock 30, endpoint 140043053 + 387420489 z. -/
def route1036 : Chain :=
  ⟨⟨3493183186, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3493183186 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 3032323 (mod 8388608): B = 3493236178 (mod 9663676416), clock 30, endpoint 140045177 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨3493236178, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3493236178 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 3032361 (mod 8388608): B = 3493279954 (mod 9663676416), clock 30, endpoint 140046932 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨3493279954, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3493279954 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 3033433 (mod 8388608): B = 3494514898 (mod 9663676416), clock 30, endpoint 1260867971 + 3486784401 z. -/
def route1039 : Chain :=
  ⟨⟨3494514898, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3494514898 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 3034132 (mod 8388608): B = 3495320146 (mod 9663676416), clock 30, endpoint 140128724 + 387420489 z. -/
def route1040 : Chain :=
  ⟨⟨3495320146, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3495320146 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 3034216 (mod 8388608): B = 3495416914 (mod 9663676416), clock 30, endpoint 1261193429 + 3486784401 z. -/
def route1041 : Chain :=
  ⟨⟨3495416914, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3495416914 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 3034451 (mod 8388608): B = 3495687634 (mod 9663676416), clock 30, endpoint 140143457 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨3495687634, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3495687634 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 3034455 (mod 8388608): B = 3495692242 (mod 9663676416), clock 30, endpoint 420430925 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨3495692242, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3495692242 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 3034734 (mod 8388608): B = 3496013650 (mod 9663676416), clock 30, endpoint 420469580 + 1162261467 z. -/
def route1044 : Chain :=
  ⟨⟨3496013650, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3496013650 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 3034932 (mod 8388608): B = 3496241746 (mod 9663676416), clock 30, endpoint 46721891 + 129140163 z. -/
def route1045 : Chain :=
  ⟨⟨3496241746, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3496241746 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 3034983 (mod 8388608): B = 3496300498 (mod 9663676416), clock 30, endpoint 140168027 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨3496300498, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3496300498 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 3035015 (mod 8388608): B = 3496337362 (mod 9663676416), clock 30, endpoint 46723169 + 129140163 z. -/
def route1047 : Chain :=
  ⟨⟨3496337362, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3496337362 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 3035347 (mod 8388608): B = 3496719826 (mod 9663676416), clock 30, endpoint 420554513 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨3496719826, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3496719826 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 3036439 (mod 8388608): B = 3497977810 (mod 9663676416), clock 30, endpoint 420705812 + 1162261467 z. -/
def route1049 : Chain :=
  ⟨⟨3497977810, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3497977810 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 3036818 (mod 8388608): B = 3498414418 (mod 9663676416), clock 30, endpoint 1262274968 + 3486784401 z. -/
def route1050 : Chain :=
  ⟨⟨3498414418, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3498414418 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 3037205 (mod 8388608): B = 3498860242 (mod 9663676416), clock 30, endpoint 46756883 + 129140163 z. -/
def route1051 : Chain :=
  ⟨⟨3498860242, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3498860242 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 3037279 (mod 8388608): B = 3498945490 (mod 9663676416), clock 30, endpoint 1262466587 + 3486784401 z. -/
def route1052 : Chain :=
  ⟨⟨3498945490, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3498945490 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 3037735 (mod 8388608): B = 3499470802 (mod 9663676416), clock 30, endpoint 1262656127 + 3486784401 z. -/
def route1053 : Chain :=
  ⟨⟨3499470802, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3499470802 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 3038459 (mod 8388608): B = 3500304850 (mod 9663676416), clock 30, endpoint 46776188 + 129140163 z. -/
def route1054 : Chain :=
  ⟨⟨3500304850, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3500304850 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 3038535 (mod 8388608): B = 3500392402 (mod 9663676416), clock 30, endpoint 46777358 + 129140163 z. -/
def route1055 : Chain :=
  ⟨⟨3500392402, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3500392402 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 3038656 (mod 8388608): B = 3500531794 (mod 9663676416), clock 30, endpoint 421012982 + 1162261467 z. -/
def route1056 : Chain :=
  ⟨⟨3500531794, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3500531794 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 3038868 (mod 8388608): B = 3500776018 (mod 9663676416), clock 30, endpoint 421042355 + 1162261467 z. -/
def route1057 : Chain :=
  ⟨⟨3500776018, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3500776018 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 3038936 (mod 8388608): B = 3500854354 (mod 9663676416), clock 30, endpoint 1263155330 + 3486784401 z. -/
def route1058 : Chain :=
  ⟨⟨3500854354, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3500854354 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 3039476 (mod 8388608): B = 3501476434 (mod 9663676416), clock 30, endpoint 421126595 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨3501476434, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3501476434 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 3039832 (mod 8388608): B = 3501886546 (mod 9663676416), clock 30, endpoint 140391974 + 387420489 z. -/
def route1060 : Chain :=
  ⟨⟨3501886546, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3501886546 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 3041029 (mod 8388608): B = 3503265490 (mod 9663676416), clock 30, endpoint 421341770 + 1162261467 z. -/
def route1061 : Chain :=
  ⟨⟨3503265490, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3503265490 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 3041081 (mod 8388608): B = 3503325394 (mod 9663676416), clock 30, endpoint 46816553 + 129140163 z. -/
def route1062 : Chain :=
  ⟨⟨3503325394, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3503325394 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 3041562 (mod 8388608): B = 3503879506 (mod 9663676416), clock 30, endpoint 421415615 + 1162261467 z. -/
def route1063 : Chain :=
  ⟨⟨3503879506, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3503879506 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 3042119 (mod 8388608): B = 3504521170 (mod 9663676416), clock 30, endpoint 140497598 + 387420489 z. -/
def route1064 : Chain :=
  ⟨⟨3504521170, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3504521170 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 3042960 (mod 8388608): B = 3505490002 (mod 9663676416), clock 30, endpoint 421609313 + 1162261467 z. -/
def route1065 : Chain :=
  ⟨⟨3505490002, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3505490002 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 3043188 (mod 8388608): B = 3505752658 (mod 9663676416), clock 30, endpoint 421640903 + 1162261467 z. -/
def route1066 : Chain :=
  ⟨⟨3505752658, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3505752658 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 3043283 (mod 8388608): B = 3505862098 (mod 9663676416), clock 30, endpoint 140551355 + 387420489 z. -/
def route1067 : Chain :=
  ⟨⟨3505862098, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3505862098 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 3043770 (mod 8388608): B = 3506423122 (mod 9663676416), clock 30, endpoint 1265164616 + 3486784401 z. -/
def route1068 : Chain :=
  ⟨⟨3506423122, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3506423122 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 3043842 (mod 8388608): B = 3506506066 (mod 9663676416), clock 30, endpoint 421731515 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨3506506066, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3506506066 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 3044184 (mod 8388608): B = 3506900050 (mod 9663676416), clock 30, endpoint 421778900 + 1162261467 z. -/
def route1070 : Chain :=
  ⟨⟨3506900050, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3506900050 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 3044402 (mod 8388608): B = 3507151186 (mod 9663676416), clock 30, endpoint 421809104 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨3507151186, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3507151186 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 3044650 (mod 8388608): B = 3507436882 (mod 9663676416), clock 30, endpoint 1265530394 + 3486784401 z. -/
def route1072 : Chain :=
  ⟨⟨3507436882, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3507436882 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 3044795 (mod 8388608): B = 3507603922 (mod 9663676416), clock 30, endpoint 140621186 + 387420489 z. -/
def route1073 : Chain :=
  ⟨⟨3507603922, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3507603922 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 3045043 (mod 8388608): B = 3507889618 (mod 9663676416), clock 30, endpoint 3797081246 + 10460353203 z. -/
def route1074 : Chain :=
  ⟨⟨3507889618, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3507889618 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 3045109 (mod 8388608): B = 3507965650 (mod 9663676416), clock 30, endpoint 46878563 + 129140163 z. -/
def route1075 : Chain :=
  ⟨⟨3507965650, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3507965650 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 3045382 (mod 8388608): B = 3508280146 (mod 9663676416), clock 30, endpoint 46882766 + 129140163 z. -/
def route1076 : Chain :=
  ⟨⟨3508280146, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3508280146 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 3045406 (mod 8388608): B = 3508307794 (mod 9663676416), clock 30, endpoint 46883135 + 129140163 z. -/
def route1077 : Chain :=
  ⟨⟨3508307794, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3508307794 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 3045480 (mod 8388608): B = 3508393042 (mod 9663676416), clock 30, endpoint 1265875391 + 3486784401 z. -/
def route1078 : Chain :=
  ⟨⟨3508393042, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3508393042 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 3045603 (mod 8388608): B = 3508534738 (mod 9663676416), clock 30, endpoint 46886168 + 129140163 z. -/
def route1079 : Chain :=
  ⟨⟨3508534738, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3508534738 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 3045822 (mod 8388608): B = 3508787026 (mod 9663676416), clock 30, endpoint 1266017546 + 3486784401 z. -/
def route1080 : Chain :=
  ⟨⟨3508787026, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3508787026 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 3045943 (mod 8388608): B = 3508926418 (mod 9663676416), clock 30, endpoint 140674205 + 387420489 z. -/
def route1081 : Chain :=
  ⟨⟨3508926418, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3508926418 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 3046726 (mod 8388608): B = 3509828434 (mod 9663676416), clock 30, endpoint 140710367 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨3509828434, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3509828434 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 3046843 (mod 8388608): B = 3509963218 (mod 9663676416), clock 30, endpoint 422147315 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨3509963218, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3509963218 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 3047289 (mod 8388608): B = 3510477010 (mod 9663676416), clock 30, endpoint 46912124 + 129140163 z. -/
def route1084 : Chain :=
  ⟨⟨3510477010, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3510477010 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 3047555 (mod 8388608): B = 3510783442 (mod 9663676416), clock 30, endpoint 1266737879 + 3486784401 z. -/
def route1085 : Chain :=
  ⟨⟨3510783442, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3510783442 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 3047601 (mod 8388608): B = 3510836434 (mod 9663676416), clock 30, endpoint 422252333 + 1162261467 z. -/
def route1086 : Chain :=
  ⟨⟨3510836434, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3510836434 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 3048235 (mod 8388608): B = 3511566802 (mod 9663676416), clock 30, endpoint 422340176 + 1162261467 z. -/
def route1087 : Chain :=
  ⟨⟨3511566802, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3511566802 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 3048459 (mod 8388608): B = 3511824850 (mod 9663676416), clock 30, endpoint 140790404 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨3511824850, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3511824850 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 3048497 (mod 8388608): B = 3511868626 (mod 9663676416), clock 30, endpoint 140792159 + 387420489 z. -/
def route1089 : Chain :=
  ⟨⟨3511868626, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3511868626 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 3048679 (mod 8388608): B = 3512078290 (mod 9663676416), clock 30, endpoint 140800565 + 387420489 z. -/
def route1090 : Chain :=
  ⟨⟨3512078290, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512078290 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 3048681 (mod 8388608): B = 3512080594 (mod 9663676416), clock 30, endpoint 46933553 + 129140163 z. -/
def route1091 : Chain :=
  ⟨⟨3512080594, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512080594 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 3048795 (mod 8388608): B = 3512211922 (mod 9663676416), clock 30, endpoint 46935308 + 129140163 z. -/
def route1092 : Chain :=
  ⟨⟨3512211922, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512211922 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 3048942 (mod 8388608): B = 3512381266 (mod 9663676416), clock 30, endpoint 422438132 + 1162261467 z. -/
def route1093 : Chain :=
  ⟨⟨3512381266, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512381266 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 3049208 (mod 8388608): B = 3512687698 (mod 9663676416), clock 30, endpoint 422474987 + 1162261467 z. -/
def route1094 : Chain :=
  ⟨⟨3512687698, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512687698 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 3049295 (mod 8388608): B = 3512787922 (mod 9663676416), clock 30, endpoint 140829014 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨3512787922, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512787922 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 3049410 (mod 8388608): B = 3512920402 (mod 9663676416), clock 30, endpoint 422502974 + 1162261467 z. -/
def route1096 : Chain :=
  ⟨⟨3512920402, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512920402 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 3049599 (mod 8388608): B = 3513138130 (mod 9663676416), clock 30, endpoint 140843054 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨3513138130, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513138130 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 3049613 (mod 8388608): B = 3513154258 (mod 9663676416), clock 30, endpoint 15649301 + 43046721 z. -/
def route1098 : Chain :=
  ⟨⟨3513154258, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513154258 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 3049705 (mod 8388608): B = 3513260242 (mod 9663676416), clock 30, endpoint 140847950 + 387420489 z. -/
def route1099 : Chain :=
  ⟨⟨3513260242, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513260242 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 3049907 (mod 8388608): B = 3513492946 (mod 9663676416), clock 30, endpoint 422571836 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨3513492946, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513492946 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 3049941 (mod 8388608): B = 3513532114 (mod 9663676416), clock 30, endpoint 140858849 + 387420489 z. -/
def route1101 : Chain :=
  ⟨⟨3513532114, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513532114 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 3050131 (mod 8388608): B = 3513750994 (mod 9663676416), clock 30, endpoint 140867624 + 387420489 z. -/
def route1102 : Chain :=
  ⟨⟨3513750994, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513750994 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 3050238 (mod 8388608): B = 3513874258 (mod 9663676416), clock 30, endpoint 1267853087 + 3486784401 z. -/
def route1103 : Chain :=
  ⟨⟨3513874258, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3513874258 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 3050853 (mod 8388608): B = 3514582738 (mod 9663676416), clock 30, endpoint 140900969 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨3514582738, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3514582738 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 3050878 (mod 8388608): B = 3514611538 (mod 9663676416), clock 30, endpoint 46967375 + 129140163 z. -/
def route1105 : Chain :=
  ⟨⟨3514611538, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3514611538 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 3051765 (mod 8388608): B = 3515633362 (mod 9663676416), clock 30, endpoint 15660344 + 43046721 z. -/
def route1106 : Chain :=
  ⟨⟨3515633362, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3515633362 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 3051859 (mod 8388608): B = 3515741650 (mod 9663676416), clock 30, endpoint 46982477 + 129140163 z. -/
def route1107 : Chain :=
  ⟨⟨3515741650, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3515741650 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 3051864 (mod 8388608): B = 3515747410 (mod 9663676416), clock 30, endpoint 140947661 + 387420489 z. -/
def route1108 : Chain :=
  ⟨⟨3515747410, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3515747410 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 3051914 (mod 8388608): B = 3515805010 (mod 9663676416), clock 30, endpoint 3805649183 + 10460353203 z. -/
def route1109 : Chain :=
  ⟨⟨3515805010, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3515805010 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 3052467 (mod 8388608): B = 3516442066 (mod 9663676416), clock 30, endpoint 46991837 + 129140163 z. -/
def route1110 : Chain :=
  ⟨⟨3516442066, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3516442066 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 3052695 (mod 8388608): B = 3516704722 (mod 9663676416), clock 30, endpoint 46995347 + 129140163 z. -/
def route1111 : Chain :=
  ⟨⟨3516704722, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3516704722 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 3052821 (mod 8388608): B = 3516849874 (mod 9663676416), clock 30, endpoint 140991860 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨3516849874, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3516849874 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 3053391 (mod 8388608): B = 3517506514 (mod 9663676416), clock 30, endpoint 141018185 + 387420489 z. -/
def route1113 : Chain :=
  ⟨⟨3517506514, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3517506514 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 3053847 (mod 8388608): B = 3518031826 (mod 9663676416), clock 30, endpoint 141039245 + 387420489 z. -/
def route1114 : Chain :=
  ⟨⟨3518031826, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3518031826 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 3054531 (mod 8388608): B = 3518819794 (mod 9663676416), clock 30, endpoint 141070835 + 387420489 z. -/
def route1115 : Chain :=
  ⟨⟨3518819794, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3518819794 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 3054937 (mod 8388608): B = 3519287506 (mod 9663676416), clock 30, endpoint 47029862 + 129140163 z. -/
def route1116 : Chain :=
  ⟨⟨3519287506, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519287506 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 3055431 (mod 8388608): B = 3519856594 (mod 9663676416), clock 30, endpoint 47037467 + 129140163 z. -/
def route1117 : Chain :=
  ⟨⟨3519856594, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519856594 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 3055507 (mod 8388608): B = 3519944146 (mod 9663676416), clock 30, endpoint 47038637 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨3519944146, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3519944146 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 3055574 (mod 8388608): B = 3520021330 (mod 9663676416), clock 30, endpoint 423357011 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨3520021330, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520021330 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 3055854 (mod 8388608): B = 3520343890 (mod 9663676416), clock 30, endpoint 141131936 + 387420489 z. -/
def route1120 : Chain :=
  ⟨⟨3520343890, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520343890 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 3055898 (mod 8388608): B = 3520394578 (mod 9663676416), clock 30, endpoint 1270205705 + 3486784401 z. -/
def route1121 : Chain :=
  ⟨⟨3520394578, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520394578 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 3056166 (mod 8388608): B = 3520703314 (mod 9663676416), clock 30, endpoint 141146345 + 387420489 z. -/
def route1122 : Chain :=
  ⟨⟨3520703314, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520703314 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 3056226 (mod 8388608): B = 3520772434 (mod 9663676416), clock 30, endpoint 423447347 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨3520772434, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520772434 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 3056280 (mod 8388608): B = 3520834642 (mod 9663676416), clock 30, endpoint 141151610 + 387420489 z. -/
def route1124 : Chain :=
  ⟨⟨3520834642, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3520834642 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 3056497 (mod 8388608): B = 3521084626 (mod 9663676416), clock 30, endpoint 423484895 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨3521084626, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3521084626 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 3056530 (mod 8388608): B = 3521122642 (mod 9663676416), clock 30, endpoint 423489467 + 1162261467 z. -/
def route1126 : Chain :=
  ⟨⟨3521122642, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3521122642 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 3056550 (mod 8388608): B = 3521145682 (mod 9663676416), clock 30, endpoint 423492239 + 1162261467 z. -/
def route1127 : Chain :=
  ⟨⟨3521145682, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3521145682 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 3056991 (mod 8388608): B = 3521653714 (mod 9663676416), clock 30, endpoint 423553340 + 1162261467 z. -/
def route1128 : Chain :=
  ⟨⟨3521653714, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3521653714 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 3058279 (mod 8388608): B = 3523137490 (mod 9663676416), clock 30, endpoint 1271195390 + 3486784401 z. -/
def route1129 : Chain :=
  ⟨⟨3523137490, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3523137490 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 3058555 (mod 8388608): B = 3523455442 (mod 9663676416), clock 30, endpoint 47085563 + 129140163 z. -/
def route1130 : Chain :=
  ⟨⟨3523455442, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3523455442 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 3058738 (mod 8388608): B = 3523666258 (mod 9663676416), clock 30, endpoint 1271386172 + 3486784401 z. -/
def route1131 : Chain :=
  ⟨⟨3523666258, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3523666258 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 3058826 (mod 8388608): B = 3523767634 (mod 9663676416), clock 30, endpoint 141269195 + 387420489 z. -/
def route1132 : Chain :=
  ⟨⟨3523767634, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3523767634 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 3059347 (mod 8388608): B = 3524367826 (mod 9663676416), clock 30, endpoint 423879770 + 1162261467 z. -/
def route1133 : Chain :=
  ⟨⟨3524367826, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3524367826 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 3059518 (mod 8388608): B = 3524564818 (mod 9663676416), clock 30, endpoint 47100386 + 129140163 z. -/
def route1134 : Chain :=
  ⟨⟨3524564818, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3524564818 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 3059603 (mod 8388608): B = 3524662738 (mod 9663676416), clock 30, endpoint 15700565 + 43046721 z. -/
def route1135 : Chain :=
  ⟨⟨3524662738, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3524662738 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 3060120 (mod 8388608): B = 3525258322 (mod 9663676416), clock 30, endpoint 423986870 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨3525258322, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3525258322 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 3060407 (mod 8388608): B = 3525588946 (mod 9663676416), clock 30, endpoint 141342212 + 387420489 z. -/
def route1137 : Chain :=
  ⟨⟨3525588946, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3525588946 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 3060462 (mod 8388608): B = 3525652306 (mod 9663676416), clock 30, endpoint 424034255 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨3525652306, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3525652306 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 3061198 (mod 8388608): B = 3526500178 (mod 9663676416), clock 30, endpoint 1272408689 + 3486784401 z. -/
def route1139 : Chain :=
  ⟨⟨3526500178, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3526500178 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 3061250 (mod 8388608): B = 3526560082 (mod 9663676416), clock 30, endpoint 141381146 + 387420489 z. -/
def route1140 : Chain :=
  ⟨⟨3526560082, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3526560082 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 3061402 (mod 8388608): B = 3526735186 (mod 9663676416), clock 30, endpoint 424164494 + 1162261467 z. -/
def route1141 : Chain :=
  ⟨⟨3526735186, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3526735186 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 3061407 (mod 8388608): B = 3526740946 (mod 9663676416), clock 30, endpoint 3817486685 + 10460353203 z. -/
def route1142 : Chain :=
  ⟨⟨3526740946, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3526740946 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 3061556 (mod 8388608): B = 3526912594 (mod 9663676416), clock 30, endpoint 47131760 + 129140163 z. -/
def route1143 : Chain :=
  ⟨⟨3526912594, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3526912594 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 3061682 (mod 8388608): B = 3527057746 (mod 9663676416), clock 30, endpoint 1272609866 + 3486784401 z. -/
def route1144 : Chain :=
  ⟨⟨3527057746, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3527057746 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 3061998 (mod 8388608): B = 3527421778 (mod 9663676416), clock 30, endpoint 47138564 + 129140163 z. -/
def route1145 : Chain :=
  ⟨⟨3527421778, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3527421778 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 3062110 (mod 8388608): B = 3527550802 (mod 9663676416), clock 30, endpoint 1272787769 + 3486784401 z. -/
def route1146 : Chain :=
  ⟨⟨3527550802, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3527550802 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 3062190 (mod 8388608): B = 3527642962 (mod 9663676416), clock 30, endpoint 3818463059 + 10460353203 z. -/
def route1147 : Chain :=
  ⟨⟨3527642962, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3527642962 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 3062376 (mod 8388608): B = 3527857234 (mod 9663676416), clock 30, endpoint 1272898334 + 3486784401 z. -/
def route1148 : Chain :=
  ⟨⟨3527857234, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3527857234 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 3062874 (mod 8388608): B = 3528430930 (mod 9663676416), clock 30, endpoint 424368443 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨3528430930, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3528430930 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 3063487 (mod 8388608): B = 3529137106 (mod 9663676416), clock 30, endpoint 47161487 + 129140163 z. -/
def route1150 : Chain :=
  ⟨⟨3529137106, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3529137106 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 3063518 (mod 8388608): B = 3529172818 (mod 9663676416), clock 30, endpoint 47161964 + 129140163 z. -/
def route1151 : Chain :=
  ⟨⟨3529172818, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3529172818 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 3063827 (mod 8388608): B = 3529528786 (mod 9663676416), clock 30, endpoint 1273501451 + 3486784401 z. -/
def route1152 : Chain :=
  ⟨⟨3529528786, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3529528786 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 3063873 (mod 8388608): B = 3529581778 (mod 9663676416), clock 30, endpoint 141502286 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨3529581778, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3529581778 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 3064067 (mod 8388608): B = 3529805266 (mod 9663676416), clock 30, endpoint 424533737 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨3529805266, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3529805266 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 3064435 (mod 8388608): B = 3530229202 (mod 9663676416), clock 30, endpoint 141528242 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨3530229202, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3530229202 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 3064587 (mod 8388608): B = 3530404306 (mod 9663676416), clock 30, endpoint 141535262 + 387420489 z. -/
def route1156 : Chain :=
  ⟨⟨3530404306, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3530404306 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 3064658 (mod 8388608): B = 3530486098 (mod 9663676416), clock 30, endpoint 47179514 + 129140163 z. -/
def route1157 : Chain :=
  ⟨⟨3530486098, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3530486098 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 3064747 (mod 8388608): B = 3530588626 (mod 9663676416), clock 30, endpoint 141542651 + 387420489 z. -/
def route1158 : Chain :=
  ⟨⟨3530588626, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3530588626 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 3064979 (mod 8388608): B = 3530855890 (mod 9663676416), clock 30, endpoint 424660097 + 1162261467 z. -/
def route1159 : Chain :=
  ⟨⟨3530855890, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3530855890 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 3065362 (mod 8388608): B = 3531297106 (mod 9663676416), clock 30, endpoint 3822418451 + 10460353203 z. -/
def route1160 : Chain :=
  ⟨⟨3531297106, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3531297106 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 3065496 (mod 8388608): B = 3531451474 (mod 9663676416), clock 30, endpoint 424731728 + 1162261467 z. -/
def route1161 : Chain :=
  ⟨⟨3531451474, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3531451474 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 3065994 (mod 8388608): B = 3532025170 (mod 9663676416), clock 30, endpoint 1274402180 + 3486784401 z. -/
def route1162 : Chain :=
  ⟨⟨3532025170, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3532025170 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 3066328 (mod 8388608): B = 3532409938 (mod 9663676416), clock 30, endpoint 141615668 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨3532409938, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3532409938 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 3066403 (mod 8388608): B = 3532496338 (mod 9663676416), clock 30, endpoint 424857395 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨3532496338, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3532496338 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 3066457 (mod 8388608): B = 3532558546 (mod 9663676416), clock 30, endpoint 141621626 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨3532558546, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3532558546 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 3067354 (mod 8388608): B = 3533591890 (mod 9663676416), clock 30, endpoint 141663053 + 387420489 z. -/
def route1166 : Chain :=
  ⟨⟨3533591890, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3533591890 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 3067615 (mod 8388608): B = 3533892562 (mod 9663676416), clock 30, endpoint 47225036 + 129140163 z. -/
def route1167 : Chain :=
  ⟨⟨3533892562, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3533892562 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 3068261 (mod 8388608): B = 3534636754 (mod 9663676416), clock 30, endpoint 47234981 + 129140163 z. -/
def route1168 : Chain :=
  ⟨⟨3534636754, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3534636754 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 3068511 (mod 8388608): B = 3534924754 (mod 9663676416), clock 30, endpoint 425149463 + 1162261467 z. -/
def route1169 : Chain :=
  ⟨⟨3534924754, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3534924754 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 3068557 (mod 8388608): B = 3534977746 (mod 9663676416), clock 30, endpoint 5248838 + 14348907 z. -/
def route1170 : Chain :=
  ⟨⟨3534977746, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3534977746 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 3068777 (mod 8388608): B = 3535231186 (mod 9663676416), clock 30, endpoint 425186318 + 1162261467 z. -/
def route1171 : Chain :=
  ⟨⟨3535231186, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3535231186 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 3068869 (mod 8388608): B = 3535337170 (mod 9663676416), clock 30, endpoint 47244341 + 129140163 z. -/
def route1172 : Chain :=
  ⟨⟨3535337170, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3535337170 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 3070401 (mod 8388608): B = 3537102034 (mod 9663676416), clock 30, endpoint 425411327 + 1162261467 z. -/
def route1173 : Chain :=
  ⟨⟨3537102034, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3537102034 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 3070798 (mod 8388608): B = 3537559378 (mod 9663676416), clock 30, endpoint 425466332 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨3537559378, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3537559378 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 3070995 (mod 8388608): B = 3537786322 (mod 9663676416), clock 30, endpoint 1276480883 + 3486784401 z. -/
def route1175 : Chain :=
  ⟨⟨3537786322, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3537786322 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 3071232 (mod 8388608): B = 3538059346 (mod 9663676416), clock 30, endpoint 47280719 + 129140163 z. -/
def route1176 : Chain :=
  ⟨⟨3538059346, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3538059346 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 3071389 (mod 8388608): B = 3538240210 (mod 9663676416), clock 30, endpoint 141849407 + 387420489 z. -/
def route1177 : Chain :=
  ⟨⟨3538240210, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3538240210 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 3071578 (mod 8388608): B = 3538457938 (mod 9663676416), clock 30, endpoint 1276723208 + 3486784401 z. -/
def route1178 : Chain :=
  ⟨⟨3538457938, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3538457938 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 3071831 (mod 8388608): B = 3538749394 (mod 9663676416), clock 30, endpoint 1276828373 + 3486784401 z. -/
def route1179 : Chain :=
  ⟨⟨3538749394, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3538749394 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 3072110 (mod 8388608): B = 3539070802 (mod 9663676416), clock 30, endpoint 1276944338 + 3486784401 z. -/
def route1180 : Chain :=
  ⟨⟨3539070802, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3539070802 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 3072338 (mod 8388608): B = 3539333458 (mod 9663676416), clock 30, endpoint 1277039108 + 3486784401 z. -/
def route1181 : Chain :=
  ⟨⟨3539333458, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3539333458 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 3073046 (mod 8388608): B = 3540149074 (mod 9663676416), clock 30, endpoint 425777798 + 1162261467 z. -/
def route1182 : Chain :=
  ⟨⟨3540149074, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3540149074 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 3073279 (mod 8388608): B = 3540417490 (mod 9663676416), clock 30, endpoint 425810081 + 1162261467 z. -/
def route1183 : Chain :=
  ⟨⟨3540417490, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3540417490 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 3073698 (mod 8388608): B = 3540900178 (mod 9663676416), clock 30, endpoint 141956045 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨3540900178, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3540900178 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 3073913 (mod 8388608): B = 3541147858 (mod 9663676416), clock 30, endpoint 5258000 + 14348907 z. -/
def route1185 : Chain :=
  ⟨⟨3541147858, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3541147858 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 3074050 (mod 8388608): B = 3541305682 (mod 9663676416), clock 30, endpoint 141972302 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨3541305682, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3541305682 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 3074310 (mod 8388608): B = 3541605202 (mod 9663676416), clock 30, endpoint 47328104 + 129140163 z. -/
def route1187 : Chain :=
  ⟨⟨3541605202, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3541605202 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 3075702 (mod 8388608): B = 3543208786 (mod 9663676416), clock 30, endpoint 47349533 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨3543208786, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3543208786 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 3076345 (mod 8388608): B = 3543949522 (mod 9663676416), clock 30, endpoint 142078295 + 387420489 z. -/
def route1189 : Chain :=
  ⟨⟨3543949522, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3543949522 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 3076504 (mod 8388608): B = 3544132690 (mod 9663676416), clock 30, endpoint 1278770735 + 3486784401 z. -/
def route1190 : Chain :=
  ⟨⟨3544132690, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3544132690 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 3076750 (mod 8388608): B = 3544416082 (mod 9663676416), clock 30, endpoint 426290996 + 1162261467 z. -/
def route1191 : Chain :=
  ⟨⟨3544416082, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3544416082 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 3076802 (mod 8388608): B = 3544475986 (mod 9663676416), clock 30, endpoint 1278894602 + 3486784401 z. -/
def route1192 : Chain :=
  ⟨⟨3544475986, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3544475986 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 3077246 (mod 8388608): B = 3544987474 (mod 9663676416), clock 30, endpoint 426359720 + 1162261467 z. -/
def route1193 : Chain :=
  ⟨⟨3544987474, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3544987474 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 3077258 (mod 8388608): B = 3545001298 (mod 9663676416), clock 30, endpoint 1279084142 + 3486784401 z. -/
def route1194 : Chain :=
  ⟨⟨3545001298, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3545001298 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 3077514 (mod 8388608): B = 3545296210 (mod 9663676416), clock 30, endpoint 1279190549 + 3486784401 z. -/
def route1195 : Chain :=
  ⟨⟨3545296210, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3545296210 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 3077982 (mod 8388608): B = 3545835346 (mod 9663676416), clock 30, endpoint 47384633 + 129140163 z. -/
def route1196 : Chain :=
  ⟨⟨3545835346, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3545835346 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 3078550 (mod 8388608): B = 3546489682 (mod 9663676416), clock 30, endpoint 1279621172 + 3486784401 z. -/
def route1197 : Chain :=
  ⟨⟨3546489682, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3546489682 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 3079203 (mod 8388608): B = 3547241938 (mod 9663676416), clock 30, endpoint 142210289 + 387420489 z. -/
def route1198 : Chain :=
  ⟨⟨3547241938, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547241938 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 3079214 (mod 8388608): B = 3547254610 (mod 9663676416), clock 30, endpoint 1279897166 + 3486784401 z. -/
def route1199 : Chain :=
  ⟨⟨3547254610, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547254610 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 3079286 (mod 8388608): B = 3547337554 (mod 9663676416), clock 30, endpoint 426642365 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨3547337554, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547337554 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 3079431 (mod 8388608): B = 3547504594 (mod 9663676416), clock 30, endpoint 142220819 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨3547504594, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547504594 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 3079743 (mod 8388608): B = 3547864018 (mod 9663676416), clock 30, endpoint 142235228 + 387420489 z. -/
def route1202 : Chain :=
  ⟨⟨3547864018, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3547864018 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 3079988 (mod 8388608): B = 3548146258 (mod 9663676416), clock 30, endpoint 15805172 + 43046721 z. -/
def route1203 : Chain :=
  ⟨⟨3548146258, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548146258 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 3080039 (mod 8388608): B = 3548205010 (mod 9663676416), clock 30, endpoint 142248899 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨3548205010, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548205010 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 3080115 (mod 8388608): B = 3548292562 (mod 9663676416), clock 30, endpoint 142252409 + 387420489 z. -/
def route1205 : Chain :=
  ⟨⟨3548292562, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548292562 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 3080231 (mod 8388608): B = 3548426194 (mod 9663676416), clock 30, endpoint 426773297 + 1162261467 z. -/
def route1206 : Chain :=
  ⟨⟨3548426194, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548426194 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 3080302 (mod 8388608): B = 3548507986 (mod 9663676416), clock 30, endpoint 426783134 + 1162261467 z. -/
def route1207 : Chain :=
  ⟨⟨3548507986, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548507986 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 3080530 (mod 8388608): B = 3548770642 (mod 9663676416), clock 30, endpoint 426814724 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨3548770642, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548770642 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 3080634 (mod 8388608): B = 3548890450 (mod 9663676416), clock 30, endpoint 426829133 + 1162261467 z. -/
def route1209 : Chain :=
  ⟨⟨3548890450, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548890450 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 3080723 (mod 8388608): B = 3548992978 (mod 9663676416), clock 30, endpoint 142280489 + 387420489 z. -/
def route1210 : Chain :=
  ⟨⟨3548992978, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3548992978 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 3080767 (mod 8388608): B = 3549043666 (mod 9663676416), clock 30, endpoint 1280542682 + 3486784401 z. -/
def route1211 : Chain :=
  ⟨⟨3549043666, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3549043666 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 3080834 (mod 8388608): B = 3549120850 (mod 9663676416), clock 30, endpoint 426856844 + 1162261467 z. -/
def route1212 : Chain :=
  ⟨⟨3549120850, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3549120850 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 3080873 (mod 8388608): B = 3549165778 (mod 9663676416), clock 30, endpoint 142287416 + 387420489 z. -/
def route1213 : Chain :=
  ⟨⟨3549165778, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3549165778 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 3081007 (mod 8388608): B = 3549320146 (mod 9663676416), clock 30, endpoint 15810401 + 43046721 z. -/
def route1214 : Chain :=
  ⟨⟨3549320146, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3549320146 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 3081370 (mod 8388608): B = 3549738322 (mod 9663676416), clock 30, endpoint 1280793323 + 3486784401 z. -/
def route1215 : Chain :=
  ⟨⟨3549738322, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3549738322 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 3082122 (mod 8388608): B = 3550604626 (mod 9663676416), clock 30, endpoint 142345100 + 387420489 z. -/
def route1216 : Chain :=
  ⟨⟨3550604626, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3550604626 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 3082261 (mod 8388608): B = 3550764754 (mod 9663676416), clock 30, endpoint 15816836 + 43046721 z. -/
def route1217 : Chain :=
  ⟨⟨3550764754, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3550764754 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 3083870 (mod 8388608): B = 3552618322 (mod 9663676416), clock 30, endpoint 142425830 + 387420489 z. -/
def route1218 : Chain :=
  ⟨⟨3552618322, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3552618322 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 3083935 (mod 8388608): B = 3552693202 (mod 9663676416), clock 30, endpoint 427286495 + 1162261467 z. -/
def route1219 : Chain :=
  ⟨⟨3552693202, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3552693202 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 3084326 (mod 8388608): B = 3553143634 (mod 9663676416), clock 30, endpoint 142446890 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨3553143634, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3553143634 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 3084737 (mod 8388608): B = 3553617106 (mod 9663676416), clock 30, endpoint 1282192841 + 3486784401 z. -/
def route1221 : Chain :=
  ⟨⟨3553617106, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3553617106 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 3084997 (mod 8388608): B = 3553916626 (mod 9663676416), clock 30, endpoint 15830876 + 43046721 z. -/
def route1222 : Chain :=
  ⟨⟨3553916626, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3553916626 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 3085303 (mod 8388608): B = 3554269138 (mod 9663676416), clock 30, endpoint 427476035 + 1162261467 z. -/
def route1223 : Chain :=
  ⟨⟨3554269138, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3554269138 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 3085530 (mod 8388608): B = 3554530642 (mod 9663676416), clock 30, endpoint 3847567367 + 10460353203 z. -/
def route1224 : Chain :=
  ⟨⟨3554530642, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3554530642 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 3085589 (mod 8388608): B = 3554598610 (mod 9663676416), clock 30, endpoint 47501741 + 129140163 z. -/
def route1225 : Chain :=
  ⟨⟨3554598610, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3554598610 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 3085846 (mod 8388608): B = 3554894674 (mod 9663676416), clock 30, endpoint 142517090 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨3554894674, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3554894674 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 3086247 (mod 8388608): B = 3555356626 (mod 9663676416), clock 30, endpoint 1282820483 + 3486784401 z. -/
def route1227 : Chain :=
  ⟨⟨3555356626, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3555356626 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 3086259 (mod 8388608): B = 3555370450 (mod 9663676416), clock 30, endpoint 47512055 + 129140163 z. -/
def route1228 : Chain :=
  ⟨⟨3555370450, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3555370450 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 3086598 (mod 8388608): B = 3555760978 (mod 9663676416), clock 30, endpoint 142551821 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨3555760978, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3555760978 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 3087416 (mod 8388608): B = 3556703314 (mod 9663676416), clock 30, endpoint 427768796 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨3556703314, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3556703314 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 3087454 (mod 8388608): B = 3556747090 (mod 9663676416), clock 30, endpoint 427774061 + 1162261467 z. -/
def route1231 : Chain :=
  ⟨⟨3556747090, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3556747090 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 3087526 (mod 8388608): B = 3556830034 (mod 9663676416), clock 30, endpoint 142594679 + 387420489 z. -/
def route1232 : Chain :=
  ⟨⟨3556830034, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3556830034 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 3087752 (mod 8388608): B = 3557090386 (mod 9663676416), clock 30, endpoint 1283446046 + 3486784401 z. -/
def route1233 : Chain :=
  ⟨⟨3557090386, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3557090386 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 3087847 (mod 8388608): B = 3557199826 (mod 9663676416), clock 30, endpoint 15845501 + 43046721 z. -/
def route1234 : Chain :=
  ⟨⟨3557199826, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3557199826 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 3088005 (mod 8388608): B = 3557381842 (mod 9663676416), clock 30, endpoint 1283551211 + 3486784401 z. -/
def route1235 : Chain :=
  ⟨⟨3557381842, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3557381842 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 3088042 (mod 8388608): B = 3557424466 (mod 9663676416), clock 30, endpoint 427855529 + 1162261467 z. -/
def route1236 : Chain :=
  ⟨⟨3557424466, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3557424466 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 3088126 (mod 8388608): B = 3557521234 (mod 9663676416), clock 30, endpoint 142622390 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨3557521234, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3557521234 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 3088286 (mod 8388608): B = 3557705554 (mod 9663676416), clock 30, endpoint 142629779 + 387420489 z. -/
def route1238 : Chain :=
  ⟨⟨3557705554, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3557705554 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 3088772 (mod 8388608): B = 3558265426 (mod 9663676416), clock 30, endpoint 142652225 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨3558265426, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3558265426 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 3088805 (mod 8388608): B = 3558303442 (mod 9663676416), clock 30, endpoint 47551250 + 129140163 z. -/
def route1240 : Chain :=
  ⟨⟨3558303442, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3558303442 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 3088871 (mod 8388608): B = 3558379474 (mod 9663676416), clock 30, endpoint 142656797 + 387420489 z. -/
def route1241 : Chain :=
  ⟨⟨3558379474, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3558379474 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 3089263 (mod 8388608): B = 3558831058 (mod 9663676416), clock 30, endpoint 428024702 + 1162261467 z. -/
def route1242 : Chain :=
  ⟨⟨3558831058, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3558831058 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 3089334 (mod 8388608): B = 3558912850 (mod 9663676416), clock 30, endpoint 428034539 + 1162261467 z. -/
def route1243 : Chain :=
  ⟨⟨3558912850, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3558912850 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 3089415 (mod 8388608): B = 3559006162 (mod 9663676416), clock 30, endpoint 428045762 + 1162261467 z. -/
def route1244 : Chain :=
  ⟨⟨3559006162, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3559006162 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 3090186 (mod 8388608): B = 3559894354 (mod 9663676416), clock 30, endpoint 142717529 + 387420489 z. -/
def route1245 : Chain :=
  ⟨⟨3559894354, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3559894354 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 3090583 (mod 8388608): B = 3560351698 (mod 9663676416), clock 30, endpoint 428207591 + 1162261467 z. -/
def route1246 : Chain :=
  ⟨⟨3560351698, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3560351698 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 3090863 (mod 8388608): B = 3560674258 (mod 9663676416), clock 30, endpoint 1284739157 + 3486784401 z. -/
def route1247 : Chain :=
  ⟨⟨3560674258, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3560674258 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 3090963 (mod 8388608): B = 3560789458 (mod 9663676416), clock 30, endpoint 428260241 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨3560789458, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3560789458 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 3091049 (mod 8388608): B = 3560888530 (mod 9663676416), clock 30, endpoint 428272157 + 1162261467 z. -/
def route1249 : Chain :=
  ⟨⟨3560888530, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3560888530 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 3091290 (mod 8388608): B = 3561166162 (mod 9663676416), clock 30, endpoint 428305547 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨3561166162, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561166162 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 3091368 (mod 8388608): B = 3561256018 (mod 9663676416), clock 30, endpoint 428316356 + 1162261467 z. -/
def route1251 : Chain :=
  ⟨⟨3561256018, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561256018 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 3091480 (mod 8388608): B = 3561385042 (mod 9663676416), clock 30, endpoint 428331872 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨3561385042, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561385042 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 3091898 (mod 8388608): B = 3561866578 (mod 9663676416), clock 30, endpoint 428389787 + 1162261467 z. -/
def route1253 : Chain :=
  ⟨⟨3561866578, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3561866578 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 3092147 (mod 8388608): B = 3562153426 (mod 9663676416), clock 30, endpoint 142808096 + 387420489 z. -/
def route1254 : Chain :=
  ⟨⟨3562153426, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562153426 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 3092202 (mod 8388608): B = 3562216786 (mod 9663676416), clock 30, endpoint 428431907 + 1162261467 z. -/
def route1255 : Chain :=
  ⟨⟨3562216786, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562216786 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 3092216 (mod 8388608): B = 3562232914 (mod 9663676416), clock 30, endpoint 11567713862 + 31381059609 z. -/
def route1256 : Chain :=
  ⟨⟨3562232914, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562232914 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 3092293 (mod 8388608): B = 3562321618 (mod 9663676416), clock 30, endpoint 15868316 + 43046721 z. -/
def route1257 : Chain :=
  ⟨⟨3562321618, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562321618 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 3092527 (mod 8388608): B = 3562591186 (mod 9663676416), clock 30, endpoint 142825646 + 387420489 z. -/
def route1258 : Chain :=
  ⟨⟨3562591186, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3562591186 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 3093099 (mod 8388608): B = 3563250130 (mod 9663676416), clock 30, endpoint 47617355 + 129140163 z. -/
def route1259 : Chain :=
  ⟨⟨3563250130, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3563250130 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 3093424 (mod 8388608): B = 3563624530 (mod 9663676416), clock 30, endpoint 142867073 + 387420489 z. -/
def route1260 : Chain :=
  ⟨⟨3563624530, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3563624530 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 3094226 (mod 8388608): B = 3564548434 (mod 9663676416), clock 30, endpoint 1286137010 + 3486784401 z. -/
def route1261 : Chain :=
  ⟨⟨3564548434, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3564548434 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 3094382 (mod 8388608): B = 3564728146 (mod 9663676416), clock 30, endpoint 1286201855 + 3486784401 z. -/
def route1262 : Chain :=
  ⟨⟨3564728146, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3564728146 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 3094840 (mod 8388608): B = 3565255762 (mod 9663676416), clock 30, endpoint 47644157 + 129140163 z. -/
def route1263 : Chain :=
  ⟨⟨3565255762, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3565255762 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 3095035 (mod 8388608): B = 3565480402 (mod 9663676416), clock 30, endpoint 142941476 + 387420489 z. -/
def route1264 : Chain :=
  ⟨⟨3565480402, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3565480402 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 3095215 (mod 8388608): B = 3565687762 (mod 9663676416), clock 30, endpoint 142949792 + 387420489 z. -/
def route1265 : Chain :=
  ⟨⟨3565687762, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3565687762 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 3095471 (mod 8388608): B = 3565982674 (mod 9663676416), clock 30, endpoint 15884624 + 43046721 z. -/
def route1266 : Chain :=
  ⟨⟨3565982674, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3565982674 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 3095667 (mod 8388608): B = 3566208466 (mod 9663676416), clock 30, endpoint 428911991 + 1162261467 z. -/
def route1267 : Chain :=
  ⟨⟨3566208466, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3566208466 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 3096094 (mod 8388608): B = 3566700370 (mod 9663676416), clock 30, endpoint 1286913458 + 3486784401 z. -/
def route1268 : Chain :=
  ⟨⟨3566700370, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3566700370 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 3096599 (mod 8388608): B = 3567282130 (mod 9663676416), clock 30, endpoint 1287123365 + 3486784401 z. -/
def route1269 : Chain :=
  ⟨⟨3567282130, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3567282130 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 3096633 (mod 8388608): B = 3567321298 (mod 9663676416), clock 30, endpoint 47671760 + 129140163 z. -/
def route1270 : Chain :=
  ⟨⟨3567321298, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3567321298 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 3096753 (mod 8388608): B = 3567459538 (mod 9663676416), clock 30, endpoint 143020820 + 387420489 z. -/
def route1271 : Chain :=
  ⟨⟨3567459538, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3567459538 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 3097178 (mod 8388608): B = 3567949138 (mod 9663676416), clock 30, endpoint 3862092089 + 10460353203 z. -/
def route1272 : Chain :=
  ⟨⟨3567949138, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3567949138 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 3097239 (mod 8388608): B = 3568019410 (mod 9663676416), clock 30, endpoint 143043266 + 387420489 z. -/
def route1273 : Chain :=
  ⟨⟨3568019410, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3568019410 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 3098007 (mod 8388608): B = 3568904146 (mod 9663676416), clock 30, endpoint 143078735 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨3568904146, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3568904146 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 3098790 (mod 8388608): B = 3569806162 (mod 9663676416), clock 30, endpoint 143114897 + 387420489 z. -/
def route1275 : Chain :=
  ⟨⟨3569806162, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3569806162 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 3098823 (mod 8388608): B = 3569844178 (mod 9663676416), clock 30, endpoint 47705474 + 129140163 z. -/
def route1276 : Chain :=
  ⟨⟨3569844178, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3569844178 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 3099059 (mod 8388608): B = 3570116050 (mod 9663676416), clock 30, endpoint 1288145882 + 3486784401 z. -/
def route1277 : Chain :=
  ⟨⟨3570116050, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3570116050 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 3099119 (mod 8388608): B = 3570185170 (mod 9663676416), clock 30, endpoint 15903344 + 43046721 z. -/
def route1278 : Chain :=
  ⟨⟨3570185170, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3570185170 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 3099583 (mod 8388608): B = 3570719698 (mod 9663676416), clock 30, endpoint 47717174 + 129140163 z. -/
def route1279 : Chain :=
  ⟨⟨3570719698, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3570719698 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 3100221 (mod 8388608): B = 3571454674 (mod 9663676416), clock 30, endpoint 5303000 + 14348907 z. -/
def route1280 : Chain :=
  ⟨⟨3571454674, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3571454674 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 3100257 (mod 8388608): B = 3571496146 (mod 9663676416), clock 30, endpoint 143182649 + 387420489 z. -/
def route1281 : Chain :=
  ⟨⟨3571496146, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3571496146 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 3100830 (mod 8388608): B = 3572156242 (mod 9663676416), clock 30, endpoint 1288882010 + 3486784401 z. -/
def route1282 : Chain :=
  ⟨⟨3572156242, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3572156242 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 3100951 (mod 8388608): B = 3572295634 (mod 9663676416), clock 30, endpoint 47738234 + 129140163 z. -/
def route1283 : Chain :=
  ⟨⟨3572295634, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3572295634 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 3101673 (mod 8388608): B = 3573127378 (mod 9663676416), clock 30, endpoint 47749349 + 129140163 z. -/
def route1284 : Chain :=
  ⟨⟨3573127378, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3573127378 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 3102065 (mod 8388608): B = 3573578962 (mod 9663676416), clock 30, endpoint 429798449 + 1162261467 z. -/
def route1285 : Chain :=
  ⟨⟨3573578962, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3573578962 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 3102094 (mod 8388608): B = 3573612370 (mod 9663676416), clock 30, endpoint 1289407400 + 3486784401 z. -/
def route1286 : Chain :=
  ⟨⟨3573612370, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3573612370 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 3102821 (mod 8388608): B = 3574449874 (mod 9663676416), clock 30, endpoint 1289709584 + 3486784401 z. -/
def route1287 : Chain :=
  ⟨⟨3574449874, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3574449874 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 3102927 (mod 8388608): B = 3574571986 (mod 9663676416), clock 30, endpoint 47768654 + 129140163 z. -/
def route1288 : Chain :=
  ⟨⟨3574571986, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3574571986 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 3103046 (mod 8388608): B = 3574709074 (mod 9663676416), clock 30, endpoint 143311457 + 387420489 z. -/
def route1289 : Chain :=
  ⟨⟨3574709074, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3574709074 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 3103130 (mod 8388608): B = 3574805842 (mod 9663676416), clock 30, endpoint 143315336 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨3574805842, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3574805842 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 3103383 (mod 8388608): B = 3575097298 (mod 9663676416), clock 30, endpoint 47775674 + 129140163 z. -/
def route1291 : Chain :=
  ⟨⟨3575097298, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3575097298 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 3103495 (mod 8388608): B = 3575226322 (mod 9663676416), clock 30, endpoint 1289989739 + 3486784401 z. -/
def route1292 : Chain :=
  ⟨⟨3575226322, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3575226322 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 3103542 (mod 8388608): B = 3575280466 (mod 9663676416), clock 30, endpoint 430003091 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨3575280466, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3575280466 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 3103666 (mod 8388608): B = 3575423314 (mod 9663676416), clock 30, endpoint 430020272 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨3575423314, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3575423314 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 3104002 (mod 8388608): B = 3575810386 (mod 9663676416), clock 30, endpoint 1290200474 + 3486784401 z. -/
def route1295 : Chain :=
  ⟨⟨3575810386, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3575810386 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 3104192 (mod 8388608): B = 3576029266 (mod 9663676416), clock 30, endpoint 1290279449 + 3486784401 z. -/
def route1296 : Chain :=
  ⟨⟨3576029266, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576029266 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 3104254 (mod 8388608): B = 3576100690 (mod 9663676416), clock 30, endpoint 430101740 + 1162261467 z. -/
def route1297 : Chain :=
  ⟨⟨3576100690, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576100690 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 3104616 (mod 8388608): B = 3576517714 (mod 9663676416), clock 30, endpoint 430151897 + 1162261467 z. -/
def route1298 : Chain :=
  ⟨⟨3576517714, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576517714 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 3104753 (mod 8388608): B = 3576675538 (mod 9663676416), clock 30, endpoint 430170878 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨3576675538, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3576675538 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 3105528 (mod 8388608): B = 3577568338 (mod 9663676416), clock 30, endpoint 430278257 + 1162261467 z. -/
def route1300 : Chain :=
  ⟨⟨3577568338, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3577568338 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 3105630 (mod 8388608): B = 3577685842 (mod 9663676416), clock 30, endpoint 143430797 + 387420489 z. -/
def route1301 : Chain :=
  ⟨⟨3577685842, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3577685842 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 3105631 (mod 8388608): B = 3577686994 (mod 9663676416), clock 30, endpoint 1290877580 + 3486784401 z. -/
def route1302 : Chain :=
  ⟨⟨3577686994, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3577686994 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 3106067 (mod 8388608): B = 3578189266 (mod 9663676416), clock 30, endpoint 430352939 + 1162261467 z. -/
def route1303 : Chain :=
  ⟨⟨3578189266, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3578189266 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 3106263 (mod 8388608): B = 3578415058 (mod 9663676416), clock 30, endpoint 430380092 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨3578415058, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3578415058 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 3106462 (mod 8388608): B = 3578644306 (mod 9663676416), clock 30, endpoint 1291222991 + 3486784401 z. -/
def route1305 : Chain :=
  ⟨⟨3578644306, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3578644306 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 3106839 (mod 8388608): B = 3579078610 (mod 9663676416), clock 30, endpoint 143486633 + 387420489 z. -/
def route1306 : Chain :=
  ⟨⟨3579078610, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3579078610 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 3106975 (mod 8388608): B = 3579235282 (mod 9663676416), clock 30, endpoint 430478741 + 1162261467 z. -/
def route1307 : Chain :=
  ⟨⟨3579235282, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3579235282 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 3106978 (mod 8388608): B = 3579238738 (mod 9663676416), clock 30, endpoint 15943673 + 43046721 z. -/
def route1308 : Chain :=
  ⟨⟨3579238738, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3579238738 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 3108034 (mod 8388608): B = 3580455250 (mod 9663676416), clock 30, endpoint 430625468 + 1162261467 z. -/
def route1309 : Chain :=
  ⟨⟨3580455250, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3580455250 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 3108282 (mod 8388608): B = 3580740946 (mod 9663676416), clock 30, endpoint 1291979486 + 3486784401 z. -/
def route1310 : Chain :=
  ⟨⟨3580740946, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3580740946 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 3108354 (mod 8388608): B = 3580823890 (mod 9663676416), clock 30, endpoint 47852201 + 129140163 z. -/
def route1311 : Chain :=
  ⟨⟨3580823890, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3580823890 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 3108434 (mod 8388608): B = 3580916050 (mod 9663676416), clock 30, endpoint 1292042666 + 3486784401 z. -/
def route1312 : Chain :=
  ⟨⟨3580916050, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3580916050 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 3108929 (mod 8388608): B = 3581486290 (mod 9663676416), clock 30, endpoint 143583158 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨3581486290, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3581486290 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 3109093 (mod 8388608): B = 3581675218 (mod 9663676416), clock 30, endpoint 3876949757 + 10460353203 z. -/
def route1314 : Chain :=
  ⟨⟨3581675218, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3581675218 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 3109112 (mod 8388608): B = 3581697106 (mod 9663676416), clock 30, endpoint 1292324483 + 3486784401 z. -/
def route1315 : Chain :=
  ⟨⟨3581697106, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3581697106 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 3110031 (mod 8388608): B = 3582755794 (mod 9663676416), clock 30, endpoint 143634053 + 387420489 z. -/
def route1316 : Chain :=
  ⟨⟨3582755794, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3582755794 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 3110286 (mod 8388608): B = 3583049554 (mod 9663676416), clock 30, endpoint 1292812463 + 3486784401 z. -/
def route1317 : Chain :=
  ⟨⟨3583049554, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3583049554 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 3110335 (mod 8388608): B = 3583106002 (mod 9663676416), clock 30, endpoint 143648093 + 387420489 z. -/
def route1318 : Chain :=
  ⟨⟨3583106002, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3583106002 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 3110449 (mod 8388608): B = 3583237330 (mod 9663676416), clock 30, endpoint 143653358 + 387420489 z. -/
def route1319 : Chain :=
  ⟨⟨3583237330, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3583237330 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 3110520 (mod 8388608): B = 3583319122 (mod 9663676416), clock 30, endpoint 47885546 + 129140163 z. -/
def route1320 : Chain :=
  ⟨⟨3583319122, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3583319122 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 3111004 (mod 8388608): B = 3583876690 (mod 9663676416), clock 30, endpoint 143678990 + 387420489 z. -/
def route1321 : Chain :=
  ⟨⟨3583876690, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3583876690 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 3111551 (mod 8388608): B = 3584506834 (mod 9663676416), clock 30, endpoint 143704253 + 387420489 z. -/
def route1322 : Chain :=
  ⟨⟨3584506834, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3584506834 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 3112040 (mod 8388608): B = 3585070162 (mod 9663676416), clock 30, endpoint 47908946 + 129140163 z. -/
def route1323 : Chain :=
  ⟨⟨3585070162, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3585070162 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 3112259 (mod 8388608): B = 3585322450 (mod 9663676416), clock 30, endpoint 431210852 + 1162261467 z. -/
def route1324 : Chain :=
  ⟨⟨3585322450, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3585322450 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 3112455 (mod 8388608): B = 3585548242 (mod 9663676416), clock 30, endpoint 431238008 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨3585548242, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3585548242 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 3112536 (mod 8388608): B = 3585641554 (mod 9663676416), clock 30, endpoint 431249231 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨3585641554, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3585641554 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 3112557 (mod 8388608): B = 3585665746 (mod 9663676416), clock 30, endpoint 15972302 + 43046721 z. -/
def route1327 : Chain :=
  ⟨⟨3585665746, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3585665746 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 3112840 (mod 8388608): B = 3585991762 (mod 9663676416), clock 30, endpoint 431291351 + 1162261467 z. -/
def route1328 : Chain :=
  ⟨⟨3585991762, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3585991762 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 3112916 (mod 8388608): B = 3586079314 (mod 9663676416), clock 30, endpoint 431301881 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨3586079314, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586079314 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 3113262 (mod 8388608): B = 3586477906 (mod 9663676416), clock 30, endpoint 1294049459 + 3486784401 z. -/
def route1330 : Chain :=
  ⟨⟨3586477906, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586477906 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 3113383 (mod 8388608): B = 3586617298 (mod 9663676416), clock 30, endpoint 143788862 + 387420489 z. -/
def route1331 : Chain :=
  ⟨⟨3586617298, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586617298 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 3113421 (mod 8388608): B = 3586661074 (mod 9663676416), clock 30, endpoint 143790617 + 387420489 z. -/
def route1332 : Chain :=
  ⟨⟨3586661074, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586661074 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 3113463 (mod 8388608): B = 3586709458 (mod 9663676416), clock 30, endpoint 431377670 + 1162261467 z. -/
def route1333 : Chain :=
  ⟨⟨3586709458, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586709458 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 3113490 (mod 8388608): B = 3586740562 (mod 9663676416), clock 30, endpoint 1294144229 + 3486784401 z. -/
def route1334 : Chain :=
  ⟨⟨3586740562, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586740562 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 3113524 (mod 8388608): B = 3586779730 (mod 9663676416), clock 30, endpoint 431386121 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨3586779730, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586779730 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 3113566 (mod 8388608): B = 3586828114 (mod 9663676416), clock 30, endpoint 1294175819 + 3486784401 z. -/
def route1336 : Chain :=
  ⟨⟨3586828114, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3586828114 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 3113831 (mod 8388608): B = 3587133394 (mod 9663676416), clock 30, endpoint 143809553 + 387420489 z. -/
def route1337 : Chain :=
  ⟨⟨3587133394, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587133394 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 3113899 (mod 8388608): B = 3587211730 (mod 9663676416), clock 30, endpoint 431438078 + 1162261467 z. -/
def route1338 : Chain :=
  ⟨⟨3587211730, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587211730 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 3113925 (mod 8388608): B = 3587241682 (mod 9663676416), clock 30, endpoint 15979322 + 43046721 z. -/
def route1339 : Chain :=
  ⟨⟨3587241682, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587241682 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 3113938 (mod 8388608): B = 3587256658 (mod 9663676416), clock 30, endpoint 143814494 + 387420489 z. -/
def route1340 : Chain :=
  ⟨⟨3587256658, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587256658 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 3113967 (mod 8388608): B = 3587290066 (mod 9663676416), clock 30, endpoint 15979538 + 43046721 z. -/
def route1341 : Chain :=
  ⟨⟨3587290066, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587290066 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 3114291 (mod 8388608): B = 3587663314 (mod 9663676416), clock 30, endpoint 431492390 + 1162261467 z. -/
def route1342 : Chain :=
  ⟨⟨3587663314, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587663314 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 3114447 (mod 8388608): B = 3587843026 (mod 9663676416), clock 30, endpoint 143838002 + 387420489 z. -/
def route1343 : Chain :=
  ⟨⟨3587843026, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3587843026 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 3114622 (mod 8388608): B = 3588044626 (mod 9663676416), clock 30, endpoint 143846084 + 387420489 z. -/
def route1344 : Chain :=
  ⟨⟨3588044626, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3588044626 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 3114745 (mod 8388608): B = 3588186322 (mod 9663676416), clock 30, endpoint 47950589 + 129140163 z. -/
def route1345 : Chain :=
  ⟨⟨3588186322, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3588186322 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 3115087 (mod 8388608): B = 3588580306 (mod 9663676416), clock 30, endpoint 47955854 + 129140163 z. -/
def route1346 : Chain :=
  ⟨⟨3588580306, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3588580306 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 3115762 (mod 8388608): B = 3589357906 (mod 9663676416), clock 30, endpoint 143898734 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨3589357906, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3589357906 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 3115971 (mod 8388608): B = 3589598674 (mod 9663676416), clock 30, endpoint 431725160 + 1162261467 z. -/
def route1348 : Chain :=
  ⟨⟨3589598674, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3589598674 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 3115990 (mod 8388608): B = 3589620562 (mod 9663676416), clock 30, endpoint 143909264 + 387420489 z. -/
def route1349 : Chain :=
  ⟨⟨3589620562, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3589620562 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 3116273 (mod 8388608): B = 3589946578 (mod 9663676416), clock 30, endpoint 431767001 + 1162261467 z. -/
def route1350 : Chain :=
  ⟨⟨3589946578, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3589946578 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 3116461 (mod 8388608): B = 3590163154 (mod 9663676416), clock 30, endpoint 15992336 + 43046721 z. -/
def route1351 : Chain :=
  ⟨⟨3590163154, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3590163154 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 3116707 (mod 8388608): B = 3590446546 (mod 9663676416), clock 30, endpoint 47980793 + 129140163 z. -/
def route1352 : Chain :=
  ⟨⟨3590446546, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3590446546 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 3116895 (mod 8388608): B = 3590663122 (mod 9663676416), clock 30, endpoint 1295559542 + 3486784401 z. -/
def route1353 : Chain :=
  ⟨⟨3590663122, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3590663122 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 3117403 (mod 8388608): B = 3591248338 (mod 9663676416), clock 30, endpoint 143974523 + 387420489 z. -/
def route1354 : Chain :=
  ⟨⟨3591248338, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3591248338 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 3117517 (mod 8388608): B = 3591379666 (mod 9663676416), clock 30, endpoint 143979788 + 387420489 z. -/
def route1355 : Chain :=
  ⟨⟨3591379666, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3591379666 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 3117524 (mod 8388608): B = 3591387730 (mod 9663676416), clock 30, endpoint 143980112 + 387420489 z. -/
def route1356 : Chain :=
  ⟨⟨3591387730, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3591387730 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 3118270 (mod 8388608): B = 3592247122 (mod 9663676416), clock 30, endpoint 144014564 + 387420489 z. -/
def route1357 : Chain :=
  ⟨⟨3592247122, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3592247122 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 3118484 (mod 8388608): B = 3592493650 (mod 9663676416), clock 30, endpoint 432073340 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨3592493650, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3592493650 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 3118531 (mod 8388608): B = 3592547794 (mod 9663676416), clock 30, endpoint 48008873 + 129140163 z. -/
def route1359 : Chain :=
  ⟨⟨3592547794, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3592547794 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 3118643 (mod 8388608): B = 3592676818 (mod 9663676416), clock 30, endpoint 1296286112 + 3486784401 z. -/
def route1360 : Chain :=
  ⟨⟨3592676818, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3592676818 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 3118840 (mod 8388608): B = 3592903762 (mod 9663676416), clock 30, endpoint 144040889 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨3592903762, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3592903762 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 3119055 (mod 8388608): B = 3593151442 (mod 9663676416), clock 30, endpoint 16005647 + 43046721 z. -/
def route1362 : Chain :=
  ⟨⟨3593151442, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593151442 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 3119106 (mod 8388608): B = 3593210194 (mod 9663676416), clock 30, endpoint 144053174 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨3593210194, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593210194 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 3119114 (mod 8388608): B = 3593219410 (mod 9663676416), clock 30, endpoint 144053543 + 387420489 z. -/
def route1364 : Chain :=
  ⟨⟨3593219410, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593219410 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 3119755 (mod 8388608): B = 3593957842 (mod 9663676416), clock 30, endpoint 48027716 + 129140163 z. -/
def route1365 : Chain :=
  ⟨⟨3593957842, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3593957842 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 3119950 (mod 8388608): B = 3594182482 (mod 9663676416), clock 30, endpoint 144092153 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨3594182482, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594182482 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 3120216 (mod 8388608): B = 3594488914 (mod 9663676416), clock 30, endpoint 144104438 + 387420489 z. -/
def route1367 : Chain :=
  ⟨⟨3594488914, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594488914 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 3120254 (mod 8388608): B = 3594532690 (mod 9663676416), clock 30, endpoint 144106193 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨3594532690, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594532690 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 3120330 (mod 8388608): B = 3594620242 (mod 9663676416), clock 30, endpoint 144109703 + 387420489 z. -/
def route1369 : Chain :=
  ⟨⟨3594620242, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594620242 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 3120448 (mod 8388608): B = 3594756178 (mod 9663676416), clock 30, endpoint 432345458 + 1162261467 z. -/
def route1370 : Chain :=
  ⟨⟨3594756178, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594756178 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 3120542 (mod 8388608): B = 3594864466 (mod 9663676416), clock 30, endpoint 432358481 + 1162261467 z. -/
def route1371 : Chain :=
  ⟨⟨3594864466, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594864466 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 3120562 (mod 8388608): B = 3594887506 (mod 9663676416), clock 30, endpoint 1297083755 + 3486784401 z. -/
def route1372 : Chain :=
  ⟨⟨3594887506, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3594887506 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 3120778 (mod 8388608): B = 3595136338 (mod 9663676416), clock 30, endpoint 144130394 + 387420489 z. -/
def route1373 : Chain :=
  ⟨⟨3595136338, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3595136338 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 3121330 (mod 8388608): B = 3595772242 (mod 9663676416), clock 30, endpoint 432467660 + 1162261467 z. -/
def route1374 : Chain :=
  ⟨⟨3595772242, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3595772242 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 3121368 (mod 8388608): B = 3595816018 (mod 9663676416), clock 30, endpoint 432472925 + 1162261467 z. -/
def route1375 : Chain :=
  ⟨⟨3595816018, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3595816018 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 3121495 (mod 8388608): B = 3595962322 (mod 9663676416), clock 30, endpoint 48054503 + 129140163 z. -/
def route1376 : Chain :=
  ⟨⟨3595962322, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3595962322 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 3121546 (mod 8388608): B = 3596021074 (mod 9663676416), clock 30, endpoint 144165863 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨3596021074, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596021074 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 3121588 (mod 8388608): B = 3596069458 (mod 9663676416), clock 30, endpoint 432503408 + 1162261467 z. -/
def route1378 : Chain :=
  ⟨⟨3596069458, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596069458 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 3122025 (mod 8388608): B = 3596572882 (mod 9663676416), clock 30, endpoint 144187985 + 387420489 z. -/
def route1379 : Chain :=
  ⟨⟨3596572882, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596572882 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 3122374 (mod 8388608): B = 3596974930 (mod 9663676416), clock 30, endpoint 144204104 + 387420489 z. -/
def route1380 : Chain :=
  ⟨⟨3596974930, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3596974930 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 3122514 (mod 8388608): B = 3597136210 (mod 9663676416), clock 30, endpoint 48070190 + 129140163 z. -/
def route1381 : Chain :=
  ⟨⟨3597136210, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3597136210 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 3122527 (mod 8388608): B = 3597151186 (mod 9663676416), clock 30, endpoint 1297900523 + 3486784401 z. -/
def route1382 : Chain :=
  ⟨⟨3597151186, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3597151186 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 3123040 (mod 8388608): B = 3597742162 (mod 9663676416), clock 30, endpoint 432704585 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨3597742162, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3597742162 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 3123055 (mod 8388608): B = 3597759442 (mod 9663676416), clock 30, endpoint 432706664 + 1162261467 z. -/
def route1384 : Chain :=
  ⟨⟨3597759442, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3597759442 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 3123258 (mod 8388608): B = 3597993298 (mod 9663676416), clock 30, endpoint 432734789 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨3597993298, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3597993298 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 3123367 (mod 8388608): B = 3598118866 (mod 9663676416), clock 30, endpoint 35052741191 + 94143178827 z. -/
def route1386 : Chain :=
  ⟨⟨3598118866, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3598118866 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 3123518 (mod 8388608): B = 3598292818 (mod 9663676416), clock 30, endpoint 432770813 + 1162261467 z. -/
def route1387 : Chain :=
  ⟨⟨3598292818, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3598292818 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 3123885 (mod 8388608): B = 3598715602 (mod 9663676416), clock 30, endpoint 16030433 + 43046721 z. -/
def route1388 : Chain :=
  ⟨⟨3598715602, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3598715602 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 3123904 (mod 8388608): B = 3598737490 (mod 9663676416), clock 30, endpoint 432824294 + 1162261467 z. -/
def route1389 : Chain :=
  ⟨⟨3598737490, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3598737490 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 3124176 (mod 8388608): B = 3599050834 (mod 9663676416), clock 30, endpoint 144287327 + 387420489 z. -/
def route1390 : Chain :=
  ⟨⟨3599050834, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3599050834 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 3124266 (mod 8388608): B = 3599154514 (mod 9663676416), clock 30, endpoint 1298623349 + 3486784401 z. -/
def route1391 : Chain :=
  ⟨⟨3599154514, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3599154514 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 3124526 (mod 8388608): B = 3599454034 (mod 9663676416), clock 30, endpoint 1298731421 + 3486784401 z. -/
def route1392 : Chain :=
  ⟨⟨3599454034, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3599454034 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 3125136 (mod 8388608): B = 3600156754 (mod 9663676416), clock 30, endpoint 48110555 + 129140163 z. -/
def route1393 : Chain :=
  ⟨⟨3600156754, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3600156754 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 3126009 (mod 8388608): B = 3601162450 (mod 9663676416), clock 30, endpoint 16041332 + 43046721 z. -/
def route1394 : Chain :=
  ⟨⟨3601162450, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3601162450 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 3126658 (mod 8388608): B = 3601910098 (mod 9663676416), clock 30, endpoint 433205867 + 1162261467 z. -/
def route1395 : Chain :=
  ⟨⟨3601910098, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3601910098 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 3126699 (mod 8388608): B = 3601957330 (mod 9663676416), clock 30, endpoint 144403850 + 387420489 z. -/
def route1396 : Chain :=
  ⟨⟨3601957330, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3601957330 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 3126851 (mod 8388608): B = 3602132434 (mod 9663676416), clock 30, endpoint 144410870 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨3602132434, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3602132434 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 3127302 (mod 8388608): B = 3602651986 (mod 9663676416), clock 30, endpoint 48143900 + 129140163 z. -/
def route1398 : Chain :=
  ⟨⟨3602651986, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3602651986 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 3127391 (mod 8388608): B = 3602754514 (mod 9663676416), clock 30, endpoint 144435809 + 387420489 z. -/
def route1399 : Chain :=
  ⟨⟨3602754514, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3602754514 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 3127657 (mod 8388608): B = 3603060946 (mod 9663676416), clock 30, endpoint 144448094 + 387420489 z. -/
def route1400 : Chain :=
  ⟨⟨3603060946, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3603060946 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 3128037 (mod 8388608): B = 3603498706 (mod 9663676416), clock 30, endpoint 144465644 + 387420489 z. -/
def route1401 : Chain :=
  ⟨⟨3603498706, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3603498706 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 3128216 (mod 8388608): B = 3603704914 (mod 9663676416), clock 30, endpoint 433421732 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨3603704914, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3603704914 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 3128287 (mod 8388608): B = 3603786706 (mod 9663676416), clock 30, endpoint 433431569 + 1162261467 z. -/
def route1403 : Chain :=
  ⟨⟨3603786706, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3603786706 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 3128421 (mod 8388608): B = 3603941074 (mod 9663676416), clock 30, endpoint 433450136 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨3603941074, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3603941074 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 3128743 (mod 8388608): B = 3604312018 (mod 9663676416), clock 30, endpoint 433494749 + 1162261467 z. -/
def route1405 : Chain :=
  ⟨⟨3604312018, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3604312018 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 3128786 (mod 8388608): B = 3604361554 (mod 9663676416), clock 30, endpoint 433500707 + 1162261467 z. -/
def route1406 : Chain :=
  ⟨⟨3604361554, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3604361554 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 3128824 (mod 8388608): B = 3604405330 (mod 9663676416), clock 30, endpoint 433505972 + 1162261467 z. -/
def route1407 : Chain :=
  ⟨⟨3604405330, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3604405330 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 3129042 (mod 8388608): B = 3604656466 (mod 9663676416), clock 30, endpoint 433536176 + 1162261467 z. -/
def route1408 : Chain :=
  ⟨⟨3604656466, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3604656466 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 3129081 (mod 8388608): B = 3604701394 (mod 9663676416), clock 30, endpoint 433541585 + 1162261467 z. -/
def route1409 : Chain :=
  ⟨⟨3604701394, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3604701394 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 3129415 (mod 8388608): B = 3605086162 (mod 9663676416), clock 30, endpoint 16058810 + 43046721 z. -/
def route1410 : Chain :=
  ⟨⟨3605086162, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3605086162 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 3129447 (mod 8388608): B = 3605123026 (mod 9663676416), clock 30, endpoint 433592291 + 1162261467 z. -/
def route1411 : Chain :=
  ⟨⟨3605123026, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3605123026 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 3129470 (mod 8388608): B = 3605149522 (mod 9663676416), clock 30, endpoint 433595477 + 1162261467 z. -/
def route1412 : Chain :=
  ⟨⟨3605149522, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3605149522 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 3129774 (mod 8388608): B = 3605499730 (mod 9663676416), clock 30, endpoint 433637597 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨3605499730, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3605499730 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 3129926 (mod 8388608): B = 3605674834 (mod 9663676416), clock 30, endpoint 433658657 + 1162261467 z. -/
def route1414 : Chain :=
  ⟨⟨3605674834, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3605674834 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 3130112 (mod 8388608): B = 3605889106 (mod 9663676416), clock 30, endpoint 144561476 + 387420489 z. -/
def route1415 : Chain :=
  ⟨⟨3605889106, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3605889106 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 3130583 (mod 8388608): B = 3606431698 (mod 9663676416), clock 30, endpoint 144583229 + 387420489 z. -/
def route1416 : Chain :=
  ⟨⟨3606431698, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3606431698 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 3130745 (mod 8388608): B = 3606618322 (mod 9663676416), clock 30, endpoint 1785071 + 4782969 z. -/
def route1417 : Chain :=
  ⟨⟨3606618322, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3606618322 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 3130910 (mod 8388608): B = 3606808402 (mod 9663676416), clock 30, endpoint 144598331 + 387420489 z. -/
def route1418 : Chain :=
  ⟨⟨3606808402, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3606808402 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 3131627 (mod 8388608): B = 3607634386 (mod 9663676416), clock 30, endpoint 48210482 + 129140163 z. -/
def route1419 : Chain :=
  ⟨⟨3607634386, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3607634386 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 3132145 (mod 8388608): B = 3608231122 (mod 9663676416), clock 30, endpoint 433966106 + 1162261467 z. -/
def route1420 : Chain :=
  ⟨⟨3608231122, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3608231122 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 3132241 (mod 8388608): B = 3608341714 (mod 9663676416), clock 30, endpoint 433979405 + 1162261467 z. -/
def route1421 : Chain :=
  ⟨⟨3608341714, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3608341714 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 3132287 (mod 8388608): B = 3608394706 (mod 9663676416), clock 30, endpoint 48220643 + 129140163 z. -/
def route1422 : Chain :=
  ⟨⟨3608394706, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3608394706 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 3132480 (mod 8388608): B = 3608617042 (mod 9663676416), clock 30, endpoint 3906112673 + 10460353203 z. -/
def route1423 : Chain :=
  ⟨⟨3608617042, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3608617042 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 3132643 (mod 8388608): B = 3608804818 (mod 9663676416), clock 30, endpoint 48226124 + 129140163 z. -/
def route1424 : Chain :=
  ⟨⟨3608804818, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3608804818 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 3132675 (mod 8388608): B = 3608841682 (mod 9663676416), clock 30, endpoint 434039537 + 1162261467 z. -/
def route1425 : Chain :=
  ⟨⟨3608841682, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3608841682 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 3133358 (mod 8388608): B = 3609628498 (mod 9663676416), clock 30, endpoint 11721622529 + 31381059609 z. -/
def route1426 : Chain :=
  ⟨⟨3609628498, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3609628498 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 3133720 (mod 8388608): B = 3610045522 (mod 9663676416), clock 30, endpoint 1302552971 + 3486784401 z. -/
def route1427 : Chain :=
  ⟨⟨3610045522, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3610045522 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 3134313 (mod 8388608): B = 3610728658 (mod 9663676416), clock 30, endpoint 1302799457 + 3486784401 z. -/
def route1428 : Chain :=
  ⟨⟨3610728658, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3610728658 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 3134437 (mod 8388608): B = 3610871506 (mod 9663676416), clock 30, endpoint 1302851000 + 3486784401 z. -/
def route1429 : Chain :=
  ⟨⟨3610871506, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3610871506 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 3134591 (mod 8388608): B = 3611048914 (mod 9663676416), clock 30, endpoint 48256112 + 129140163 z. -/
def route1430 : Chain :=
  ⟨⟨3611048914, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3611048914 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 3134659 (mod 8388608): B = 3611127250 (mod 9663676416), clock 30, endpoint 16085720 + 43046721 z. -/
def route1431 : Chain :=
  ⟨⟨3611127250, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3611127250 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 3135190 (mod 8388608): B = 3611738962 (mod 9663676416), clock 30, endpoint 434387996 + 1162261467 z. -/
def route1432 : Chain :=
  ⟨⟨3611738962, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3611738962 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 3135541 (mod 8388608): B = 3612143314 (mod 9663676416), clock 30, endpoint 48270737 + 129140163 z. -/
def route1433 : Chain :=
  ⟨⟨3612143314, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612143314 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 3135744 (mod 8388608): B = 3612377170 (mod 9663676416), clock 30, endpoint 144821585 + 387420489 z. -/
def route1434 : Chain :=
  ⟨⟨3612377170, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612377170 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 3135782 (mod 8388608): B = 3612420946 (mod 9663676416), clock 30, endpoint 144823340 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨3612420946, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612420946 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 3136146 (mod 8388608): B = 3612840274 (mod 9663676416), clock 30, endpoint 434520452 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨3612840274, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612840274 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 3136166 (mod 8388608): B = 3612863314 (mod 9663676416), clock 30, endpoint 434523224 + 1162261467 z. -/
def route1437 : Chain :=
  ⟨⟨3612863314, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612863314 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 3136270 (mod 8388608): B = 3612983122 (mod 9663676416), clock 30, endpoint 48281960 + 129140163 z. -/
def route1438 : Chain :=
  ⟨⟨3612983122, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3612983122 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 3136607 (mod 8388608): B = 3613371346 (mod 9663676416), clock 30, endpoint 434584325 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨3613371346, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3613371346 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 3136873 (mod 8388608): B = 3613677778 (mod 9663676416), clock 30, endpoint 434621180 + 1162261467 z. -/
def route1440 : Chain :=
  ⟨⟨3613677778, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3613677778 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 3137063 (mod 8388608): B = 3613896658 (mod 9663676416), clock 30, endpoint 434647505 + 1162261467 z. -/
def route1441 : Chain :=
  ⟨⟨3613896658, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3613896658 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 3137327 (mod 8388608): B = 3614200786 (mod 9663676416), clock 30, endpoint 48298232 + 129140163 z. -/
def route1442 : Chain :=
  ⟨⟨3614200786, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3614200786 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 3137667 (mod 8388608): B = 3614592466 (mod 9663676416), clock 30, endpoint 144910397 + 387420489 z. -/
def route1443 : Chain :=
  ⟨⟨3614592466, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3614592466 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 3137671 (mod 8388608): B = 3614597074 (mod 9663676416), clock 30, endpoint 434731745 + 1162261467 z. -/
def route1444 : Chain :=
  ⟨⟨3614597074, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3614597074 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 3137975 (mod 8388608): B = 3614947282 (mod 9663676416), clock 30, endpoint 434773865 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨3614947282, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3614947282 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 3138324 (mod 8388608): B = 3615349330 (mod 9663676416), clock 30, endpoint 434822219 + 1162261467 z. -/
def route1446 : Chain :=
  ⟨⟨3615349330, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3615349330 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 3138469 (mod 8388608): B = 3615516370 (mod 9663676416), clock 30, endpoint 434842310 + 1162261467 z. -/
def route1447 : Chain :=
  ⟨⟨3615516370, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3615516370 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 3138545 (mod 8388608): B = 3615603922 (mod 9663676416), clock 30, endpoint 434852840 + 1162261467 z. -/
def route1448 : Chain :=
  ⟨⟨3615603922, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3615603922 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 3138611 (mod 8388608): B = 3615679954 (mod 9663676416), clock 30, endpoint 434861984 + 1162261467 z. -/
def route1449 : Chain :=
  ⟨⟨3615679954, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3615679954 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 3139736 (mod 8388608): B = 3616975954 (mod 9663676416), clock 30, endpoint 435017855 + 1162261467 z. -/
def route1450 : Chain :=
  ⟨⟨3616975954, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3616975954 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 3140023 (mod 8388608): B = 3617306578 (mod 9663676416), clock 30, endpoint 145019207 + 387420489 z. -/
def route1451 : Chain :=
  ⟨⟨3617306578, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3617306578 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 3140174 (mod 8388608): B = 3617480530 (mod 9663676416), clock 30, endpoint 1305235622 + 3486784401 z. -/
def route1452 : Chain :=
  ⟨⟨3617480530, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3617480530 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 3140814 (mod 8388608): B = 3618217810 (mod 9663676416), clock 30, endpoint 1305501644 + 3486784401 z. -/
def route1453 : Chain :=
  ⟨⟨3618217810, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3618217810 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 3141158 (mod 8388608): B = 3618614098 (mod 9663676416), clock 30, endpoint 48357209 + 129140163 z. -/
def route1454 : Chain :=
  ⟨⟨3618614098, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3618614098 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 3142303 (mod 8388608): B = 3619933138 (mod 9663676416), clock 30, endpoint 145124507 + 387420489 z. -/
def route1455 : Chain :=
  ⟨⟨3619933138, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3619933138 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 3143231 (mod 8388608): B = 3621002194 (mod 9663676416), clock 30, endpoint 1306506287 + 3486784401 z. -/
def route1456 : Chain :=
  ⟨⟨3621002194, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3621002194 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 3143467 (mod 8388608): B = 3621274066 (mod 9663676416), clock 30, endpoint 435534794 + 1162261467 z. -/
def route1457 : Chain :=
  ⟨⟨3621274066, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3621274066 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 3143476 (mod 8388608): B = 3621284434 (mod 9663676416), clock 30, endpoint 48392894 + 129140163 z. -/
def route1458 : Chain :=
  ⟨⟨3621284434, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3621284434 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 3143785 (mod 8388608): B = 3621640402 (mod 9663676416), clock 30, endpoint 145192952 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨3621640402, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3621640402 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 3143787 (mod 8388608): B = 3621642706 (mod 9663676416), clock 30, endpoint 48397682 + 129140163 z. -/
def route1460 : Chain :=
  ⟨⟨3621642706, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3621642706 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 3144010 (mod 8388608): B = 3621899602 (mod 9663676416), clock 30, endpoint 435610028 + 1162261467 z. -/
def route1461 : Chain :=
  ⟨⟨3621899602, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3621899602 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 3144238 (mod 8388608): B = 3622162258 (mod 9663676416), clock 30, endpoint 435641618 + 1162261467 z. -/
def route1462 : Chain :=
  ⟨⟨3622162258, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3622162258 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 3144335 (mod 8388608): B = 3622274002 (mod 9663676416), clock 30, endpoint 16135373 + 43046721 z. -/
def route1463 : Chain :=
  ⟨⟨3622274002, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3622274002 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 3144500 (mod 8388608): B = 3622464082 (mod 9663676416), clock 30, endpoint 1307033759 + 3486784401 z. -/
def route1464 : Chain :=
  ⟨⟨3622464082, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3622464082 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 3144699 (mod 8388608): B = 3622693330 (mod 9663676416), clock 30, endpoint 48411722 + 129140163 z. -/
def route1465 : Chain :=
  ⟨⟨3622693330, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3622693330 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 3145227 (mod 8388608): B = 3623301586 (mod 9663676416), clock 30, endpoint 145259549 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨3623301586, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3623301586 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 3145323 (mod 8388608): B = 3623412178 (mod 9663676416), clock 30, endpoint 5380148 + 14348907 z. -/
def route1467 : Chain :=
  ⟨⟨3623412178, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3623412178 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 3145351 (mod 8388608): B = 3623444434 (mod 9663676416), clock 30, endpoint 145265276 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨3623444434, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3623444434 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 3145426 (mod 8388608): B = 3623530834 (mod 9663676416), clock 30, endpoint 1307418653 + 3486784401 z. -/
def route1469 : Chain :=
  ⟨⟨3623530834, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3623530834 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 3145528 (mod 8388608): B = 3623648338 (mod 9663676416), clock 30, endpoint 48424484 + 129140163 z. -/
def route1470 : Chain :=
  ⟨⟨3623648338, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3623648338 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 3145720 (mod 8388608): B = 3623869522 (mod 9663676416), clock 30, endpoint 435846953 + 1162261467 z. -/
def route1471 : Chain :=
  ⟨⟨3623869522, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3623869522 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 3145792 (mod 8388608): B = 3623952466 (mod 9663676416), clock 30, endpoint 145285643 + 387420489 z. -/
def route1472 : Chain :=
  ⟨⟨3623952466, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3623952466 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 3146170 (mod 8388608): B = 3624387922 (mod 9663676416), clock 30, endpoint 1307727902 + 3486784401 z. -/
def route1473 : Chain :=
  ⟨⟨3624387922, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3624387922 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 3146322 (mod 8388608): B = 3624563026 (mod 9663676416), clock 30, endpoint 1307791082 + 3486784401 z. -/
def route1474 : Chain :=
  ⟨⟨3624563026, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3624563026 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 3146457 (mod 8388608): B = 3624718546 (mod 9663676416), clock 30, endpoint 435949067 + 1162261467 z. -/
def route1475 : Chain :=
  ⟨⟨3624718546, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3624718546 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 3146787 (mod 8388608): B = 3625098706 (mod 9663676416), clock 30, endpoint 145331597 + 387420489 z. -/
def route1476 : Chain :=
  ⟨⟨3625098706, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3625098706 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 3147749 (mod 8388608): B = 3626206930 (mod 9663676416), clock 30, endpoint 436128077 + 1162261467 z. -/
def route1477 : Chain :=
  ⟨⟨3626206930, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3626206930 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 3148041 (mod 8388608): B = 3626543314 (mod 9663676416), clock 30, endpoint 145389512 + 387420489 z. -/
def route1478 : Chain :=
  ⟨⟨3626543314, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3626543314 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 3148127 (mod 8388608): B = 3626642386 (mod 9663676416), clock 30, endpoint 436180448 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨3626642386, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3626642386 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 3148143 (mod 8388608): B = 3626660818 (mod 9663676416), clock 30, endpoint 48464741 + 129140163 z. -/
def route1480 : Chain :=
  ⟨⟨3626660818, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3626660818 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 3148225 (mod 8388608): B = 3626755282 (mod 9663676416), clock 30, endpoint 436194026 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨3626755282, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3626755282 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 3148254 (mod 8388608): B = 3626788690 (mod 9663676416), clock 30, endpoint 48466451 + 129140163 z. -/
def route1482 : Chain :=
  ⟨⟨3626788690, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3626788690 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 3148323 (mod 8388608): B = 3626868178 (mod 9663676416), clock 30, endpoint 145402535 + 387420489 z. -/
def route1483 : Chain :=
  ⟨⟨3626868178, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3626868178 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 3149015 (mod 8388608): B = 3627665362 (mod 9663676416), clock 30, endpoint 1308910448 + 3486784401 z. -/
def route1484 : Chain :=
  ⟨⟨3627665362, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3627665362 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 3149167 (mod 8388608): B = 3627840466 (mod 9663676416), clock 30, endpoint 11780762654 + 31381059609 z. -/
def route1485 : Chain :=
  ⟨⟨3627840466, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3627840466 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 3149739 (mod 8388608): B = 3628499410 (mod 9663676416), clock 30, endpoint 48489311 + 129140163 z. -/
def route1486 : Chain :=
  ⟨⟨3628499410, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628499410 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 3149929 (mod 8388608): B = 3628718290 (mod 9663676416), clock 30, endpoint 48492236 + 129140163 z. -/
def route1487 : Chain :=
  ⟨⟨3628718290, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628718290 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 3150017 (mod 8388608): B = 3628819666 (mod 9663676416), clock 30, endpoint 436442312 + 1162261467 z. -/
def route1488 : Chain :=
  ⟨⟨3628819666, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628819666 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 3150195 (mod 8388608): B = 3629024722 (mod 9663676416), clock 30, endpoint 48496331 + 129140163 z. -/
def route1489 : Chain :=
  ⟨⟨3629024722, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3629024722 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 3150683 (mod 8388608): B = 3629586898 (mod 9663676416), clock 30, endpoint 436534589 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨3629586898, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3629586898 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 3150870 (mod 8388608): B = 3629802322 (mod 9663676416), clock 30, endpoint 436560497 + 1162261467 z. -/
def route1491 : Chain :=
  ⟨⟨3629802322, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3629802322 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 3151014 (mod 8388608): B = 3629968210 (mod 9663676416), clock 30, endpoint 1309741346 + 3486784401 z. -/
def route1492 : Chain :=
  ⟨⟨3629968210, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3629968210 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 3151074 (mod 8388608): B = 3630037330 (mod 9663676416), clock 30, endpoint 145529588 + 387420489 z. -/
def route1493 : Chain :=
  ⟨⟨3630037330, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630037330 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 3151454 (mod 8388608): B = 3630475090 (mod 9663676416), clock 30, endpoint 145547138 + 387420489 z. -/
def route1494 : Chain :=
  ⟨⟨3630475090, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630475090 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 3151462 (mod 8388608): B = 3630484306 (mod 9663676416), clock 30, endpoint 145547507 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨3630484306, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630484306 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 3151639 (mod 8388608): B = 3630688210 (mod 9663676416), clock 30, endpoint 48518561 + 129140163 z. -/
def route1496 : Chain :=
  ⟨⟨3630688210, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630688210 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 3151646 (mod 8388608): B = 3630696274 (mod 9663676416), clock 30, endpoint 436668014 + 1162261467 z. -/
def route1497 : Chain :=
  ⟨⟨3630696274, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630696274 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 3151791 (mod 8388608): B = 3630863314 (mod 9663676416), clock 30, endpoint 48520901 + 129140163 z. -/
def route1498 : Chain :=
  ⟨⟨3630863314, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630863314 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 3151826 (mod 8388608): B = 3630903634 (mod 9663676416), clock 30, endpoint 436692953 + 1162261467 z. -/
def route1499 : Chain :=
  ⟨⟨3630903634, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630903634 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 3151831 (mod 8388608): B = 3630909394 (mod 9663676416), clock 30, endpoint 436693646 + 1162261467 z. -/
def route1500 : Chain :=
  ⟨⟨3630909394, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3630909394 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 3151966 (mod 8388608): B = 3631064914 (mod 9663676416), clock 30, endpoint 16174532 + 43046721 z. -/
def route1501 : Chain :=
  ⟨⟨3631064914, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3631064914 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 3151998 (mod 8388608): B = 3631101778 (mod 9663676416), clock 30, endpoint 436716785 + 1162261467 z. -/
def route1502 : Chain :=
  ⟨⟨3631101778, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3631101778 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 3152182 (mod 8388608): B = 3631313746 (mod 9663676416), clock 30, endpoint 1310226833 + 3486784401 z. -/
def route1503 : Chain :=
  ⟨⟨3631313746, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3631313746 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 3152454 (mod 8388608): B = 3631627090 (mod 9663676416), clock 30, endpoint 436779965 + 1162261467 z. -/
def route1504 : Chain :=
  ⟨⟨3631627090, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3631627090 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 3152879 (mod 8388608): B = 3632116690 (mod 9663676416), clock 30, endpoint 436838852 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨3632116690, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3632116690 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 3152898 (mod 8388608): B = 3632138578 (mod 9663676416), clock 30, endpoint 145613828 + 387420489 z. -/
def route1506 : Chain :=
  ⟨⟨3632138578, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3632138578 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 3153047 (mod 8388608): B = 3632310226 (mod 9663676416), clock 30, endpoint 436862126 + 1162261467 z. -/
def route1507 : Chain :=
  ⟨⟨3632310226, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3632310226 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 3153146 (mod 8388608): B = 3632424274 (mod 9663676416), clock 30, endpoint 436875842 + 1162261467 z. -/
def route1508 : Chain :=
  ⟨⟨3632424274, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3632424274 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 3153438 (mod 8388608): B = 3632760658 (mod 9663676416), clock 30, endpoint 145638767 + 387420489 z. -/
def route1509 : Chain :=
  ⟨⟨3632760658, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3632760658 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 3154061 (mod 8388608): B = 3633478354 (mod 9663676416), clock 30, endpoint 145667540 + 387420489 z. -/
def route1510 : Chain :=
  ⟨⟨3633478354, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3633478354 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 3155204 (mod 8388608): B = 3634795090 (mod 9663676416), clock 30, endpoint 48573443 + 129140163 z. -/
def route1511 : Chain :=
  ⟨⟨3634795090, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3634795090 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 3155722 (mod 8388608): B = 3635391826 (mod 9663676416), clock 30, endpoint 437232755 + 1162261467 z. -/
def route1512 : Chain :=
  ⟨⟨3635391826, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3635391826 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 3155758 (mod 8388608): B = 3635433298 (mod 9663676416), clock 30, endpoint 437237741 + 1162261467 z. -/
def route1513 : Chain :=
  ⟨⟨3635433298, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3635433298 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 3156083 (mod 8388608): B = 3635807698 (mod 9663676416), clock 30, endpoint 145760924 + 387420489 z. -/
def route1514 : Chain :=
  ⟨⟨3635807698, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3635807698 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 3156627 (mod 8388608): B = 3636434386 (mod 9663676416), clock 30, endpoint 3936223289 + 10460353203 z. -/
def route1515 : Chain :=
  ⟨⟨3636434386, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3636434386 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 3156826 (mod 8388608): B = 3636663634 (mod 9663676416), clock 30, endpoint 1312157144 + 3486784401 z. -/
def route1516 : Chain :=
  ⟨⟨3636663634, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3636663634 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 3157790 (mod 8388608): B = 3637774162 (mod 9663676416), clock 30, endpoint 3937673513 + 10460353203 z. -/
def route1517 : Chain :=
  ⟨⟨3637774162, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3637774162 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 3158049 (mod 8388608): B = 3638072530 (mod 9663676416), clock 30, endpoint 145851722 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨3638072530, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3638072530 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 3158629 (mod 8388608): B = 3638740690 (mod 9663676416), clock 30, endpoint 145878509 + 387420489 z. -/
def route1519 : Chain :=
  ⟨⟨3638740690, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3638740690 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 3158664 (mod 8388608): B = 3638781010 (mod 9663676416), clock 30, endpoint 437640374 + 1162261467 z. -/
def route1520 : Chain :=
  ⟨⟨3638781010, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3638781010 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 3158865 (mod 8388608): B = 3639012562 (mod 9663676416), clock 30, endpoint 145889408 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨3639012562, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3639012562 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 3159096 (mod 8388608): B = 3639278674 (mod 9663676416), clock 30, endpoint 1313100686 + 3486784401 z. -/
def route1522 : Chain :=
  ⟨⟨3639278674, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3639278674 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 3159211 (mod 8388608): B = 3639411154 (mod 9663676416), clock 30, endpoint 437716163 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨3639411154, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3639411154 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 3159283 (mod 8388608): B = 3639494098 (mod 9663676416), clock 30, endpoint 145908713 + 387420489 z. -/
def route1524 : Chain :=
  ⟨⟨3639494098, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3639494098 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 3159959 (mod 8388608): B = 3640272850 (mod 9663676416), clock 30, endpoint 145939934 + 387420489 z. -/
def route1525 : Chain :=
  ⟨⟨3640272850, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3640272850 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 3160043 (mod 8388608): B = 3640369618 (mod 9663676416), clock 30, endpoint 145943813 + 387420489 z. -/
def route1526 : Chain :=
  ⟨⟨3640369618, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3640369618 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 3160250 (mod 8388608): B = 3640608082 (mod 9663676416), clock 30, endpoint 437860118 + 1162261467 z. -/
def route1527 : Chain :=
  ⟨⟨3640608082, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3640608082 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 3160298 (mod 8388608): B = 3640663378 (mod 9663676416), clock 30, endpoint 437866769 + 1162261467 z. -/
def route1528 : Chain :=
  ⟨⟨3640663378, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3640663378 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 3160374 (mod 8388608): B = 3640750930 (mod 9663676416), clock 30, endpoint 437877299 + 1162261467 z. -/
def route1529 : Chain :=
  ⟨⟨3640750930, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3640750930 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 3160706 (mod 8388608): B = 3641133394 (mod 9663676416), clock 30, endpoint 437923298 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨3641133394, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641133394 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 3160727 (mod 8388608): B = 3641157586 (mod 9663676416), clock 30, endpoint 145975403 + 387420489 z. -/
def route1531 : Chain :=
  ⟨⟨3641157586, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641157586 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 3160751 (mod 8388608): B = 3641185234 (mod 9663676416), clock 30, endpoint 16219613 + 43046721 z. -/
def route1532 : Chain :=
  ⟨⟨3641185234, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641185234 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 3160917 (mod 8388608): B = 3641376466 (mod 9663676416), clock 30, endpoint 145984178 + 387420489 z. -/
def route1533 : Chain :=
  ⟨⟨3641376466, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641376466 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 3160997 (mod 8388608): B = 3641468626 (mod 9663676416), clock 30, endpoint 437963618 + 1162261467 z. -/
def route1534 : Chain :=
  ⟨⟨3641468626, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641468626 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 3161221 (mod 8388608): B = 3641726674 (mod 9663676416), clock 30, endpoint 145998218 + 387420489 z. -/
def route1535 : Chain :=
  ⟨⟨3641726674, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641726674 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 3161258 (mod 8388608): B = 3641769298 (mod 9663676416), clock 30, endpoint 1313999336 + 3486784401 z. -/
def route1536 : Chain :=
  ⟨⟨3641769298, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3641769298 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 3161877 (mod 8388608): B = 3642482386 (mod 9663676416), clock 30, endpoint 16225391 + 43046721 z. -/
def route1537 : Chain :=
  ⟨⟨3642482386, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3642482386 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 3161998 (mod 8388608): B = 3642621778 (mod 9663676416), clock 30, endpoint 438102308 + 1162261467 z. -/
def route1538 : Chain :=
  ⟨⟨3642621778, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3642621778 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 3162154 (mod 8388608): B = 3642801490 (mod 9663676416), clock 30, endpoint 1314371765 + 3486784401 z. -/
def route1539 : Chain :=
  ⟨⟨3642801490, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3642801490 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 3162295 (mod 8388608): B = 3642963922 (mod 9663676416), clock 30, endpoint 1314430373 + 3486784401 z. -/
def route1540 : Chain :=
  ⟨⟨3642963922, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3642963922 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 3162783 (mod 8388608): B = 3643526098 (mod 9663676416), clock 30, endpoint 438211073 + 1162261467 z. -/
def route1541 : Chain :=
  ⟨⟨3643526098, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3643526098 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 3162797 (mod 8388608): B = 3643542226 (mod 9663676416), clock 30, endpoint 438213017 + 1162261467 z. -/
def route1542 : Chain :=
  ⟨⟨3643542226, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3643542226 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 3163175 (mod 8388608): B = 3643977682 (mod 9663676416), clock 30, endpoint 11833165361 + 31381059609 z. -/
def route1543 : Chain :=
  ⟨⟨3643977682, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3643977682 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 3163291 (mod 8388608): B = 3644111314 (mod 9663676416), clock 30, endpoint 48697940 + 129140163 z. -/
def route1544 : Chain :=
  ⟨⟨3644111314, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3644111314 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 3163609 (mod 8388608): B = 3644477650 (mod 9663676416), clock 30, endpoint 48702836 + 129140163 z. -/
def route1545 : Chain :=
  ⟨⟨3644477650, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3644477650 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 3163764 (mod 8388608): B = 3644656210 (mod 9663676416), clock 30, endpoint 3945122921 + 10460353203 z. -/
def route1546 : Chain :=
  ⟨⟨3644656210, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3644656210 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 3163861 (mod 8388608): B = 3644767954 (mod 9663676416), clock 30, endpoint 48706715 + 129140163 z. -/
def route1547 : Chain :=
  ⟨⟨3644767954, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3644767954 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 3165837 (mod 8388608): B = 3647044306 (mod 9663676416), clock 30, endpoint 48737135 + 129140163 z. -/
def route1548 : Chain :=
  ⟨⟨3647044306, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647044306 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 3166208 (mod 8388608): B = 3647471698 (mod 9663676416), clock 30, endpoint 438685613 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨3647471698, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647471698 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 3166260 (mod 8388608): B = 3647531602 (mod 9663676416), clock 30, endpoint 146230940 + 387420489 z. -/
def route1550 : Chain :=
  ⟨⟨3647531602, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647531602 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 3166360 (mod 8388608): B = 3647646802 (mod 9663676416), clock 30, endpoint 438706673 + 1162261467 z. -/
def route1551 : Chain :=
  ⟨⟨3647646802, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647646802 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 3166374 (mod 8388608): B = 3647662930 (mod 9663676416), clock 30, endpoint 146236205 + 387420489 z. -/
def route1552 : Chain :=
  ⟨⟨3647662930, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647662930 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 3166381 (mod 8388608): B = 3647670994 (mod 9663676416), clock 30, endpoint 146236529 + 387420489 z. -/
def route1553 : Chain :=
  ⟨⟨3647670994, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647670994 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 3166597 (mod 8388608): B = 3647919826 (mod 9663676416), clock 30, endpoint 48748835 + 129140163 z. -/
def route1554 : Chain :=
  ⟨⟨3647919826, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647919826 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 3166627 (mod 8388608): B = 3647954386 (mod 9663676416), clock 30, endpoint 5416589 + 14348907 z. -/
def route1555 : Chain :=
  ⟨⟨3647954386, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3647954386 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 3166738 (mod 8388608): B = 3648082258 (mod 9663676416), clock 30, endpoint 1316277137 + 3486784401 z. -/
def route1556 : Chain :=
  ⟨⟨3648082258, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3648082258 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 3167324 (mod 8388608): B = 3648757330 (mod 9663676416), clock 30, endpoint 146280080 + 387420489 z. -/
def route1557 : Chain :=
  ⟨⟨3648757330, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3648757330 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 3167407 (mod 8388608): B = 3648852946 (mod 9663676416), clock 30, endpoint 146283914 + 387420489 z. -/
def route1558 : Chain :=
  ⟨⟨3648852946, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3648852946 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 3167623 (mod 8388608): B = 3649101778 (mod 9663676416), clock 30, endpoint 48764630 + 129140163 z. -/
def route1559 : Chain :=
  ⟨⟨3649101778, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3649101778 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 3167672 (mod 8388608): B = 3649158226 (mod 9663676416), clock 30, endpoint 1316665361 + 3486784401 z. -/
def route1560 : Chain :=
  ⟨⟨3649158226, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3649158226 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 3168168 (mod 8388608): B = 3649729618 (mod 9663676416), clock 30, endpoint 146319059 + 387420489 z. -/
def route1561 : Chain :=
  ⟨⟨3649729618, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3649729618 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 3168408 (mod 8388608): B = 3650006098 (mod 9663676416), clock 30, endpoint 3950913854 + 10460353203 z. -/
def route1562 : Chain :=
  ⟨⟨3650006098, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3650006098 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 3168510 (mod 8388608): B = 3650123602 (mod 9663676416), clock 30, endpoint 146334854 + 387420489 z. -/
def route1563 : Chain :=
  ⟨⟨3650123602, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3650123602 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 3168739 (mod 8388608): B = 3650387410 (mod 9663676416), clock 30, endpoint 48781811 + 129140163 z. -/
def route1564 : Chain :=
  ⟨⟨3650387410, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3650387410 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 3169080 (mod 8388608): B = 3650780242 (mod 9663676416), clock 30, endpoint 146361179 + 387420489 z. -/
def route1565 : Chain :=
  ⟨⟨3650780242, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3650780242 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 3169095 (mod 8388608): B = 3650797522 (mod 9663676416), clock 30, endpoint 48787292 + 129140163 z. -/
def route1566 : Chain :=
  ⟨⟨3650797522, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3650797522 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 3169384 (mod 8388608): B = 3651130450 (mod 9663676416), clock 30, endpoint 146375219 + 387420489 z. -/
def route1567 : Chain :=
  ⟨⟨3651130450, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3651130450 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 3169502 (mod 8388608): B = 3651266386 (mod 9663676416), clock 30, endpoint 439142006 + 1162261467 z. -/
def route1568 : Chain :=
  ⟨⟨3651266386, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3651266386 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 3169715 (mod 8388608): B = 3651511762 (mod 9663676416), clock 30, endpoint 439171517 + 1162261467 z. -/
def route1569 : Chain :=
  ⟨⟨3651511762, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3651511762 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 3170100 (mod 8388608): B = 3651955282 (mod 9663676416), clock 30, endpoint 48802763 + 129140163 z. -/
def route1570 : Chain :=
  ⟨⟨3651955282, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3651955282 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 3170131 (mod 8388608): B = 3651990994 (mod 9663676416), clock 30, endpoint 48803240 + 129140163 z. -/
def route1571 : Chain :=
  ⟨⟨3651990994, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3651990994 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 3170323 (mod 8388608): B = 3652212178 (mod 9663676416), clock 30, endpoint 439255757 + 1162261467 z. -/
def route1572 : Chain :=
  ⟨⟨3652212178, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3652212178 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 3170547 (mod 8388608): B = 3652470226 (mod 9663676416), clock 30, endpoint 146428931 + 387420489 z. -/
def route1573 : Chain :=
  ⟨⟨3652470226, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3652470226 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 3171177 (mod 8388608): B = 3653195986 (mod 9663676416), clock 30, endpoint 439374080 + 1162261467 z. -/
def route1574 : Chain :=
  ⟨⟨3653195986, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3653195986 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 3171687 (mod 8388608): B = 3653783506 (mod 9663676416), clock 30, endpoint 146481581 + 387420489 z. -/
def route1575 : Chain :=
  ⟨⟨3653783506, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3653783506 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 3171823 (mod 8388608): B = 3653940178 (mod 9663676416), clock 30, endpoint 16276430 + 43046721 z. -/
def route1576 : Chain :=
  ⟨⟨3653940178, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3653940178 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 3171954 (mod 8388608): B = 3654091090 (mod 9663676416), clock 30, endpoint 439481735 + 1162261467 z. -/
def route1577 : Chain :=
  ⟨⟨3654091090, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3654091090 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 3172198 (mod 8388608): B = 3654372178 (mod 9663676416), clock 30, endpoint 439515542 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨3654372178, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3654372178 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 3172440 (mod 8388608): B = 3654650962 (mod 9663676416), clock 30, endpoint 1318647215 + 3486784401 z. -/
def route1579 : Chain :=
  ⟨⟨3654650962, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3654650962 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 3172713 (mod 8388608): B = 3654965458 (mod 9663676416), clock 30, endpoint 146528966 + 387420489 z. -/
def route1580 : Chain :=
  ⟨⟨3654965458, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3654965458 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 3173000 (mod 8388608): B = 3655296082 (mod 9663676416), clock 30, endpoint 1318879982 + 3486784401 z. -/
def route1581 : Chain :=
  ⟨⟨3655296082, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3655296082 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 3173822 (mod 8388608): B = 3656243026 (mod 9663676416), clock 30, endpoint 439740551 + 1162261467 z. -/
def route1582 : Chain :=
  ⟨⟨3656243026, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3656243026 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 3174226 (mod 8388608): B = 3656708434 (mod 9663676416), clock 30, endpoint 1319389580 + 3486784401 z. -/
def route1583 : Chain :=
  ⟨⟨3656708434, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3656708434 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 3174309 (mod 8388608): B = 3656804050 (mod 9663676416), clock 30, endpoint 146602676 + 387420489 z. -/
def route1584 : Chain :=
  ⟨⟨3656804050, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3656804050 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 3174359 (mod 8388608): B = 3656861650 (mod 9663676416), clock 30, endpoint 439814954 + 1162261467 z. -/
def route1585 : Chain :=
  ⟨⟨3656861650, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3656861650 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 3174849 (mod 8388608): B = 3657426130 (mod 9663676416), clock 30, endpoint 146627615 + 387420489 z. -/
def route1586 : Chain :=
  ⟨⟨3657426130, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3657426130 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 3175152 (mod 8388608): B = 3657775186 (mod 9663676416), clock 30, endpoint 146641610 + 387420489 z. -/
def route1587 : Chain :=
  ⟨⟨3657775186, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3657775186 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 3175381 (mod 8388608): B = 3658038994 (mod 9663676416), clock 30, endpoint 146652185 + 387420489 z. -/
def route1588 : Chain :=
  ⟨⟨3658038994, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3658038994 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 3175791 (mod 8388608): B = 3658511314 (mod 9663676416), clock 30, endpoint 146671121 + 387420489 z. -/
def route1589 : Chain :=
  ⟨⟨3658511314, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3658511314 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 3175831 (mod 8388608): B = 3658557394 (mod 9663676416), clock 30, endpoint 440018903 + 1162261467 z. -/
def route1590 : Chain :=
  ⟨⟨3658557394, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3658557394 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 3176358 (mod 8388608): B = 3659164498 (mod 9663676416), clock 30, endpoint 440091920 + 1162261467 z. -/
def route1591 : Chain :=
  ⟨⟨3659164498, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659164498 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 3176363 (mod 8388608): B = 3659170258 (mod 9663676416), clock 30, endpoint 48899180 + 129140163 z. -/
def route1592 : Chain :=
  ⟨⟨3659170258, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659170258 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 3176369 (mod 8388608): B = 3659177170 (mod 9663676416), clock 30, endpoint 146697815 + 387420489 z. -/
def route1593 : Chain :=
  ⟨⟨3659177170, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659177170 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 3176586 (mod 8388608): B = 3659427154 (mod 9663676416), clock 30, endpoint 440123510 + 1162261467 z. -/
def route1594 : Chain :=
  ⟨⟨3659427154, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659427154 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 3176703 (mod 8388608): B = 3659561938 (mod 9663676416), clock 30, endpoint 146713241 + 387420489 z. -/
def route1595 : Chain :=
  ⟨⟨3659561938, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659561938 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 3176711 (mod 8388608): B = 3659571154 (mod 9663676416), clock 30, endpoint 146713610 + 387420489 z. -/
def route1596 : Chain :=
  ⟨⟨3659571154, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659571154 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 3176746 (mod 8388608): B = 3659611474 (mod 9663676416), clock 30, endpoint 1320437033 + 3486784401 z. -/
def route1597 : Chain :=
  ⟨⟨3659611474, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659611474 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 3176861 (mod 8388608): B = 3659743954 (mod 9663676416), clock 30, endpoint 48906848 + 129140163 z. -/
def route1598 : Chain :=
  ⟨⟨3659743954, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659743954 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 3176869 (mod 8388608): B = 3659753170 (mod 9663676416), clock 30, endpoint 146720909 + 387420489 z. -/
def route1599 : Chain :=
  ⟨⟨3659753170, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3659753170 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 3177118 (mod 8388608): B = 3660040018 (mod 9663676416), clock 30, endpoint 440197220 + 1162261467 z. -/
def route1600 : Chain :=
  ⟨⟨3660040018, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3660040018 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 3177273 (mod 8388608): B = 3660218578 (mod 9663676416), clock 30, endpoint 146739566 + 387420489 z. -/
def route1601 : Chain :=
  ⟨⟨3660218578, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3660218578 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 3177608 (mod 8388608): B = 3660604498 (mod 9663676416), clock 30, endpoint 146755037 + 387420489 z. -/
def route1602 : Chain :=
  ⟨⟨3660604498, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3660604498 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 3178059 (mod 8388608): B = 3661124050 (mod 9663676416), clock 30, endpoint 48925289 + 129140163 z. -/
def route1603 : Chain :=
  ⟨⟨3661124050, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3661124050 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 3178579 (mod 8388608): B = 3661723090 (mod 9663676416), clock 30, endpoint 146799884 + 387420489 z. -/
def route1604 : Chain :=
  ⟨⟨3661723090, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3661723090 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 3178725 (mod 8388608): B = 3661891282 (mod 9663676416), clock 30, endpoint 146806625 + 387420489 z. -/
def route1605 : Chain :=
  ⟨⟨3661891282, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3661891282 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 3179026 (mod 8388608): B = 3662238034 (mod 9663676416), clock 30, endpoint 3964154195 + 10460353203 z. -/
def route1606 : Chain :=
  ⟨⟨3662238034, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3662238034 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 3179318 (mod 8388608): B = 3662574418 (mod 9663676416), clock 30, endpoint 146834012 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨3662574418, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3662574418 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 3179555 (mod 8388608): B = 3662847442 (mod 9663676416), clock 30, endpoint 48948320 + 129140163 z. -/
def route1608 : Chain :=
  ⟨⟨3662847442, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3662847442 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 3179589 (mod 8388608): B = 3662886610 (mod 9663676416), clock 30, endpoint 16316282 + 43046721 z. -/
def route1609 : Chain :=
  ⟨⟨3662886610, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3662886610 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 3179983 (mod 8388608): B = 3663340498 (mod 9663676416), clock 30, endpoint 440594174 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨3663340498, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3663340498 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 3180139 (mod 8388608): B = 3663520210 (mod 9663676416), clock 30, endpoint 48957311 + 129140163 z. -/
def route1611 : Chain :=
  ⟨⟨3663520210, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3663520210 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 3180439 (mod 8388608): B = 3663865810 (mod 9663676416), clock 30, endpoint 440657354 + 1162261467 z. -/
def route1612 : Chain :=
  ⟨⟨3663865810, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3663865810 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 3180660 (mod 8388608): B = 3664120402 (mod 9663676416), clock 30, endpoint 3966191750 + 10460353203 z. -/
def route1613 : Chain :=
  ⟨⟨3664120402, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3664120402 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 3181809 (mod 8388608): B = 3665444050 (mod 9663676416), clock 30, endpoint 1322541506 + 3486784401 z. -/
def route1614 : Chain :=
  ⟨⟨3665444050, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3665444050 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 3182011 (mod 8388608): B = 3665676754 (mod 9663676416), clock 30, endpoint 48986129 + 129140163 z. -/
def route1615 : Chain :=
  ⟨⟨3665676754, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3665676754 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 3182099 (mod 8388608): B = 3665778130 (mod 9663676416), clock 30, endpoint 146962451 + 387420489 z. -/
def route1616 : Chain :=
  ⟨⟨3665778130, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3665778130 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 3182149 (mod 8388608): B = 3665835730 (mod 9663676416), clock 30, endpoint 3968048513 + 10460353203 z. -/
def route1617 : Chain :=
  ⟨⟨3665835730, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3665835730 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 3182168 (mod 8388608): B = 3665857618 (mod 9663676416), clock 30, endpoint 146965637 + 387420489 z. -/
def route1618 : Chain :=
  ⟨⟨3665857618, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3665857618 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 3182213 (mod 8388608): B = 3665909458 (mod 9663676416), clock 30, endpoint 146967716 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨3665909458, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3665909458 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 3182251 (mod 8388608): B = 3665953234 (mod 9663676416), clock 30, endpoint 440908409 + 1162261467 z. -/
def route1620 : Chain :=
  ⟨⟨3665953234, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3665953234 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 3182442 (mod 8388608): B = 3666173266 (mod 9663676416), clock 30, endpoint 146978291 + 387420489 z. -/
def route1621 : Chain :=
  ⟨⟨3666173266, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666173266 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 3182474 (mod 8388608): B = 3666210130 (mod 9663676416), clock 30, endpoint 440939306 + 1162261467 z. -/
def route1622 : Chain :=
  ⟨⟨3666210130, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666210130 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 3182655 (mod 8388608): B = 3666418642 (mod 9663676416), clock 30, endpoint 1322893154 + 3486784401 z. -/
def route1623 : Chain :=
  ⟨⟨3666418642, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666418642 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 3182702 (mod 8388608): B = 3666472786 (mod 9663676416), clock 30, endpoint 440970896 + 1162261467 z. -/
def route1624 : Chain :=
  ⟨⟨3666472786, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666472786 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 3182746 (mod 8388608): B = 3666523474 (mod 9663676416), clock 30, endpoint 146992331 + 387420489 z. -/
def route1625 : Chain :=
  ⟨⟨3666523474, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666523474 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 3182750 (mod 8388608): B = 3666528082 (mod 9663676416), clock 30, endpoint 440977547 + 1162261467 z. -/
def route1626 : Chain :=
  ⟨⟨3666528082, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666528082 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 3182867 (mod 8388608): B = 3666662866 (mod 9663676416), clock 30, endpoint 16333103 + 43046721 z. -/
def route1627 : Chain :=
  ⟨⟨3666662866, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666662866 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 3183060 (mod 8388608): B = 3666885202 (mod 9663676416), clock 30, endpoint 16334093 + 43046721 z. -/
def route1628 : Chain :=
  ⟨⟨3666885202, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3666885202 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 3183680 (mod 8388608): B = 3667599442 (mod 9663676416), clock 30, endpoint 441106400 + 1162261467 z. -/
def route1629 : Chain :=
  ⟨⟨3667599442, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3667599442 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 3183863 (mod 8388608): B = 3667810258 (mod 9663676416), clock 30, endpoint 147043919 + 387420489 z. -/
def route1630 : Chain :=
  ⟨⟨3667810258, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3667810258 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 3183966 (mod 8388608): B = 3667928914 (mod 9663676416), clock 30, endpoint 441146027 + 1162261467 z. -/
def route1631 : Chain :=
  ⟨⟨3667928914, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3667928914 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 3184004 (mod 8388608): B = 3667972690 (mod 9663676416), clock 30, endpoint 441151292 + 1162261467 z. -/
def route1632 : Chain :=
  ⟨⟨3667972690, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3667972690 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 3184342 (mod 8388608): B = 3668362066 (mod 9663676416), clock 30, endpoint 147066041 + 387420489 z. -/
def route1633 : Chain :=
  ⟨⟨3668362066, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3668362066 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 3184798 (mod 8388608): B = 3668887378 (mod 9663676416), clock 30, endpoint 147087101 + 387420489 z. -/
def route1634 : Chain :=
  ⟨⟨3668887378, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3668887378 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 3185619 (mod 8388608): B = 3669833170 (mod 9663676416), clock 30, endpoint 1324125164 + 3486784401 z. -/
def route1635 : Chain :=
  ⟨⟨3669833170, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3669833170 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 3186786 (mod 8388608): B = 3671177554 (mod 9663676416), clock 30, endpoint 441536744 + 1162261467 z. -/
def route1636 : Chain :=
  ⟨⟨3671177554, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3671177554 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 3186819 (mod 8388608): B = 3671215570 (mod 9663676416), clock 30, endpoint 441541316 + 1162261467 z. -/
def route1637 : Chain :=
  ⟨⟨3671215570, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3671215570 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 3186943 (mod 8388608): B = 3671358418 (mod 9663676416), clock 30, endpoint 441558497 + 1162261467 z. -/
def route1638 : Chain :=
  ⟨⟨3671358418, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3671358418 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 3187878 (mod 8388608): B = 3672435538 (mod 9663676416), clock 30, endpoint 441688043 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨3672435538, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3672435538 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 3188464 (mod 8388608): B = 3673110610 (mod 9663676416), clock 30, endpoint 49085471 + 129140163 z. -/
def route1640 : Chain :=
  ⟨⟨3673110610, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3673110610 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 3188724 (mod 8388608): B = 3673410130 (mod 9663676416), clock 30, endpoint 441805259 + 1162261467 z. -/
def route1641 : Chain :=
  ⟨⟨3673410130, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3673410130 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 3189556 (mod 8388608): B = 3674368594 (mod 9663676416), clock 30, endpoint 147306845 + 387420489 z. -/
def route1642 : Chain :=
  ⟨⟨3674368594, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3674368594 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 3189716 (mod 8388608): B = 3674552914 (mod 9663676416), clock 30, endpoint 1325828108 + 3486784401 z. -/
def route1643 : Chain :=
  ⟨⟨3674552914, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3674552914 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 3190947 (mod 8388608): B = 3675971026 (mod 9663676416), clock 30, endpoint 147371087 + 387420489 z. -/
def route1644 : Chain :=
  ⟨⟨3675971026, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3675971026 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 3191205 (mod 8388608): B = 3676268242 (mod 9663676416), clock 30, endpoint 147383003 + 387420489 z. -/
def route1645 : Chain :=
  ⟨⟨3676268242, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3676268242 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 3191395 (mod 8388608): B = 3676487122 (mod 9663676416), clock 30, endpoint 147391778 + 387420489 z. -/
def route1646 : Chain :=
  ⟨⟨3676487122, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3676487122 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 3191604 (mod 8388608): B = 3676727890 (mod 9663676416), clock 30, endpoint 442204292 + 1162261467 z. -/
def route1647 : Chain :=
  ⟨⟨3676727890, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3676727890 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 3191962 (mod 8388608): B = 3677140306 (mod 9663676416), clock 30, endpoint 442253891 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨3677140306, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3677140306 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 3192231 (mod 8388608): B = 3677450194 (mod 9663676416), clock 30, endpoint 147430388 + 387420489 z. -/
def route1649 : Chain :=
  ⟨⟨3677450194, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3677450194 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 3192456 (mod 8388608): B = 3677709394 (mod 9663676416), clock 30, endpoint 442322336 + 1162261467 z. -/
def route1650 : Chain :=
  ⟨⟨3677709394, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3677709394 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 3192543 (mod 8388608): B = 3677809618 (mod 9663676416), clock 30, endpoint 147444797 + 387420489 z. -/
def route1651 : Chain :=
  ⟨⟨3677809618, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3677809618 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 3192722 (mod 8388608): B = 3678015826 (mod 9663676416), clock 30, endpoint 442359191 + 1162261467 z. -/
def route1652 : Chain :=
  ⟨⟨3678015826, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3678015826 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 3192878 (mod 8388608): B = 3678195538 (mod 9663676416), clock 30, endpoint 1327142414 + 3486784401 z. -/
def route1653 : Chain :=
  ⟨⟨3678195538, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3678195538 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 3192978 (mod 8388608): B = 3678310738 (mod 9663676416), clock 30, endpoint 442394660 + 1162261467 z. -/
def route1654 : Chain :=
  ⟨⟨3678310738, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3678310738 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 3193174 (mod 8388608): B = 3678536530 (mod 9663676416), clock 30, endpoint 147473939 + 387420489 z. -/
def route1655 : Chain :=
  ⟨⟨3678536530, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3678536530 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 3193221 (mod 8388608): B = 3678590674 (mod 9663676416), clock 30, endpoint 49158704 + 129140163 z. -/
def route1656 : Chain :=
  ⟨⟨3678590674, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3678590674 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 3193455 (mod 8388608): B = 3678860242 (mod 9663676416), clock 30, endpoint 147486917 + 387420489 z. -/
def route1657 : Chain :=
  ⟨⟨3678860242, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3678860242 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 3193690 (mod 8388608): B = 3679130962 (mod 9663676416), clock 30, endpoint 442493309 + 1162261467 z. -/
def route1658 : Chain :=
  ⟨⟨3679130962, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3679130962 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 3193911 (mod 8388608): B = 3679385554 (mod 9663676416), clock 30, endpoint 147507977 + 387420489 z. -/
def route1659 : Chain :=
  ⟨⟨3679385554, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3679385554 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 3194200 (mod 8388608): B = 3679718482 (mod 9663676416), clock 30, endpoint 147521324 + 387420489 z. -/
def route1660 : Chain :=
  ⟨⟨3679718482, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3679718482 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 3194245 (mod 8388608): B = 3679770322 (mod 9663676416), clock 30, endpoint 147523403 + 387420489 z. -/
def route1661 : Chain :=
  ⟨⟨3679770322, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3679770322 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 3194447 (mod 8388608): B = 3680003026 (mod 9663676416), clock 30, endpoint 442598195 + 1162261467 z. -/
def route1662 : Chain :=
  ⟨⟨3680003026, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3680003026 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 3195815 (mod 8388608): B = 3681578962 (mod 9663676416), clock 30, endpoint 442787735 + 1162261467 z. -/
def route1663 : Chain :=
  ⟨⟨3681578962, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3681578962 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 3195897 (mod 8388608): B = 3681673426 (mod 9663676416), clock 30, endpoint 5466656 + 14348907 z. -/
def route1664 : Chain :=
  ⟨⟨3681673426, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3681673426 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 3197886 (mod 8388608): B = 3683964754 (mod 9663676416), clock 30, endpoint 147691559 + 387420489 z. -/
def route1665 : Chain :=
  ⟨⟨3683964754, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3683964754 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 3198297 (mod 8388608): B = 3684438226 (mod 9663676416), clock 30, endpoint 1329394862 + 3486784401 z. -/
def route1666 : Chain :=
  ⟨⟨3684438226, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3684438226 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 3198480 (mod 8388608): B = 3684649042 (mod 9663676416), clock 30, endpoint 443156975 + 1162261467 z. -/
def route1667 : Chain :=
  ⟨⟨3684649042, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3684649042 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 3198610 (mod 8388608): B = 3684798802 (mod 9663676416), clock 30, endpoint 443174987 + 1162261467 z. -/
def route1668 : Chain :=
  ⟨⟨3684798802, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3684798802 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 3198882 (mod 8388608): B = 3685112146 (mod 9663676416), clock 30, endpoint 147737558 + 387420489 z. -/
def route1669 : Chain :=
  ⟨⟨3685112146, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3685112146 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 3198996 (mod 8388608): B = 3685243474 (mod 9663676416), clock 30, endpoint 147742823 + 387420489 z. -/
def route1670 : Chain :=
  ⟨⟨3685243474, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3685243474 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 3199000 (mod 8388608): B = 3685248082 (mod 9663676416), clock 30, endpoint 443229023 + 1162261467 z. -/
def route1671 : Chain :=
  ⟨⟨3685248082, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3685248082 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 3199414 (mod 8388608): B = 3685725010 (mod 9663676416), clock 30, endpoint 147762128 + 387420489 z. -/
def route1672 : Chain :=
  ⟨⟨3685725010, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3685725010 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 3199794 (mod 8388608): B = 3686162770 (mod 9663676416), clock 30, endpoint 147779678 + 387420489 z. -/
def route1673 : Chain :=
  ⟨⟨3686162770, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3686162770 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 3199798 (mod 8388608): B = 3686167378 (mod 9663676416), clock 30, endpoint 443339588 + 1162261467 z. -/
def route1674 : Chain :=
  ⟨⟨3686167378, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3686167378 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 3200414 (mod 8388608): B = 3686877010 (mod 9663676416), clock 30, endpoint 3990824417 + 10460353203 z. -/
def route1675 : Chain :=
  ⟨⟨3686877010, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3686877010 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 3200620 (mod 8388608): B = 3687114322 (mod 9663676416), clock 30, endpoint 147817826 + 387420489 z. -/
def route1676 : Chain :=
  ⟨⟨3687114322, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3687114322 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 3200824 (mod 8388608): B = 3687349330 (mod 9663676416), clock 30, endpoint 443481743 + 1162261467 z. -/
def route1677 : Chain :=
  ⟨⟨3687349330, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3687349330 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 3201265 (mod 8388608): B = 3687857362 (mod 9663676416), clock 30, endpoint 443542844 + 1162261467 z. -/
def route1678 : Chain :=
  ⟨⟨3687857362, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3687857362 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 3201656 (mod 8388608): B = 3688307794 (mod 9663676416), clock 30, endpoint 147865673 + 387420489 z. -/
def route1679 : Chain :=
  ⟨⟨3688307794, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3688307794 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 3201871 (mod 8388608): B = 3688555474 (mod 9663676416), clock 30, endpoint 49291868 + 129140163 z. -/
def route1680 : Chain :=
  ⟨⟨3688555474, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3688555474 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 3203123 (mod 8388608): B = 3689997778 (mod 9663676416), clock 30, endpoint 147933425 + 387420489 z. -/
def route1681 : Chain :=
  ⟨⟨3689997778, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3689997778 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 3203188 (mod 8388608): B = 3690072658 (mod 9663676416), clock 30, endpoint 443809280 + 1162261467 z. -/
def route1682 : Chain :=
  ⟨⟨3690072658, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690072658 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 3203346 (mod 8388608): B = 3690254674 (mod 9663676416), clock 30, endpoint 49314575 + 129140163 z. -/
def route1683 : Chain :=
  ⟨⟨3690254674, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690254674 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 3203382 (mod 8388608): B = 3690296146 (mod 9663676416), clock 30, endpoint 11983576286 + 31381059609 z. -/
def route1684 : Chain :=
  ⟨⟨3690296146, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690296146 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 3203384 (mod 8388608): B = 3690298450 (mod 9663676416), clock 30, endpoint 49315160 + 129140163 z. -/
def route1685 : Chain :=
  ⟨⟨3690298450, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690298450 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 3203406 (mod 8388608): B = 3690323794 (mod 9663676416), clock 30, endpoint 443839484 + 1162261467 z. -/
def route1686 : Chain :=
  ⟨⟨3690323794, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690323794 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 3203482 (mod 8388608): B = 3690411346 (mod 9663676416), clock 30, endpoint 443850014 + 1162261467 z. -/
def route1687 : Chain :=
  ⟨⟨3690411346, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690411346 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 3203634 (mod 8388608): B = 3690586450 (mod 9663676416), clock 30, endpoint 443871074 + 1162261467 z. -/
def route1688 : Chain :=
  ⟨⟨3690586450, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690586450 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 3203762 (mod 8388608): B = 3690733906 (mod 9663676416), clock 30, endpoint 1331666426 + 3486784401 z. -/
def route1689 : Chain :=
  ⟨⟨3690733906, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690733906 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 3203845 (mod 8388608): B = 3690829522 (mod 9663676416), clock 30, endpoint 1331700932 + 3486784401 z. -/
def route1690 : Chain :=
  ⟨⟨3690829522, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690829522 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 3203902 (mod 8388608): B = 3690895186 (mod 9663676416), clock 30, endpoint 443908208 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨3690895186, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690895186 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 3203954 (mod 8388608): B = 3690955090 (mod 9663676416), clock 30, endpoint 49323935 + 129140163 z. -/
def route1692 : Chain :=
  ⟨⟨3690955090, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3690955090 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 3204230 (mod 8388608): B = 3691273042 (mod 9663676416), clock 30, endpoint 147984551 + 387420489 z. -/
def route1693 : Chain :=
  ⟨⟨3691273042, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3691273042 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 3204485 (mod 8388608): B = 3691566802 (mod 9663676416), clock 30, endpoint 443988983 + 1162261467 z. -/
def route1694 : Chain :=
  ⟨⟨3691566802, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3691566802 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 3204712 (mod 8388608): B = 3691828306 (mod 9663676416), clock 30, endpoint 1332061301 + 3486784401 z. -/
def route1695 : Chain :=
  ⟨⟨3691828306, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3691828306 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 3205046 (mod 8388608): B = 3692213074 (mod 9663676416), clock 30, endpoint 148022237 + 387420489 z. -/
def route1696 : Chain :=
  ⟨⟨3692213074, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3692213074 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 3206087 (mod 8388608): B = 3693412306 (mod 9663676416), clock 30, endpoint 148070315 + 387420489 z. -/
def route1697 : Chain :=
  ⟨⟨3693412306, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3693412306 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 3206139 (mod 8388608): B = 3693472210 (mod 9663676416), clock 30, endpoint 148072718 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨3693472210, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3693472210 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 3206695 (mod 8388608): B = 3694112722 (mod 9663676416), clock 30, endpoint 148098395 + 387420489 z. -/
def route1699 : Chain :=
  ⟨⟨3694112722, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3694112722 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 3206963 (mod 8388608): B = 3694421458 (mod 9663676416), clock 30, endpoint 444332315 + 1162261467 z. -/
def route1700 : Chain :=
  ⟨⟨3694421458, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3694421458 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 3207186 (mod 8388608): B = 3694678354 (mod 9663676416), clock 30, endpoint 444363212 + 1162261467 z. -/
def route1701 : Chain :=
  ⟨⟨3694678354, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3694678354 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 3207539 (mod 8388608): B = 3695085010 (mod 9663676416), clock 30, endpoint 148137374 + 387420489 z. -/
def route1702 : Chain :=
  ⟨⟨3695085010, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3695085010 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 3207923 (mod 8388608): B = 3695527378 (mod 9663676416), clock 30, endpoint 444465326 + 1162261467 z. -/
def route1703 : Chain :=
  ⟨⟨3695527378, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3695527378 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 3208174 (mod 8388608): B = 3695816530 (mod 9663676416), clock 30, endpoint 444500102 + 1162261467 z. -/
def route1704 : Chain :=
  ⟨⟨3695816530, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3695816530 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 3208410 (mod 8388608): B = 3696088402 (mod 9663676416), clock 30, endpoint 1333598399 + 3486784401 z. -/
def route1705 : Chain :=
  ⟨⟨3696088402, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696088402 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 3208527 (mod 8388608): B = 3696223186 (mod 9663676416), clock 30, endpoint 148183004 + 387420489 z. -/
def route1706 : Chain :=
  ⟨⟨3696223186, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696223186 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 3208630 (mod 8388608): B = 3696341842 (mod 9663676416), clock 30, endpoint 444563282 + 1162261467 z. -/
def route1707 : Chain :=
  ⟨⟨3696341842, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696341842 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 3208742 (mod 8388608): B = 3696470866 (mod 9663676416), clock 30, endpoint 49397645 + 129140163 z. -/
def route1708 : Chain :=
  ⟨⟨3696470866, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696470866 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 3208917 (mod 8388608): B = 3696672466 (mod 9663676416), clock 30, endpoint 16466780 + 43046721 z. -/
def route1709 : Chain :=
  ⟨⟨3696672466, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696672466 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 3209167 (mod 8388608): B = 3696960466 (mod 9663676416), clock 30, endpoint 49404188 + 129140163 z. -/
def route1710 : Chain :=
  ⟨⟨3696960466, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3696960466 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 3209396 (mod 8388608): B = 3697224274 (mod 9663676416), clock 30, endpoint 49407713 + 129140163 z. -/
def route1711 : Chain :=
  ⟨⟨3697224274, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3697224274 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 3209462 (mod 8388608): B = 3697300306 (mod 9663676416), clock 30, endpoint 148226186 + 387420489 z. -/
def route1712 : Chain :=
  ⟨⟨3697300306, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3697300306 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 3209542 (mod 8388608): B = 3697392466 (mod 9663676416), clock 30, endpoint 444689642 + 1162261467 z. -/
def route1713 : Chain :=
  ⟨⟨3697392466, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3697392466 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 3209614 (mod 8388608): B = 3697475410 (mod 9663676416), clock 30, endpoint 148233206 + 387420489 z. -/
def route1714 : Chain :=
  ⟨⟨3697475410, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3697475410 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 3209774 (mod 8388608): B = 3697659730 (mod 9663676416), clock 30, endpoint 1334165357 + 3486784401 z. -/
def route1715 : Chain :=
  ⟨⟨3697659730, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3697659730 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 3211141 (mod 8388608): B = 3699234514 (mod 9663676416), clock 30, endpoint 148303730 + 387420489 z. -/
def route1716 : Chain :=
  ⟨⟨3699234514, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3699234514 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 3211146 (mod 8388608): B = 3699240274 (mod 9663676416), clock 30, endpoint 4004206913 + 10460353203 z. -/
def route1717 : Chain :=
  ⟨⟨3699240274, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3699240274 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 3212395 (mod 8388608): B = 3700679122 (mod 9663676416), clock 30, endpoint 148361645 + 387420489 z. -/
def route1718 : Chain :=
  ⟨⟨3700679122, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3700679122 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 3212818 (mod 8388608): B = 3701166418 (mod 9663676416), clock 30, endpoint 445143539 + 1162261467 z. -/
def route1719 : Chain :=
  ⟨⟨3701166418, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3701166418 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 3213704 (mod 8388608): B = 3702187090 (mod 9663676416), clock 30, endpoint 445266296 + 1162261467 z. -/
def route1720 : Chain :=
  ⟨⟨3702187090, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3702187090 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 3214008 (mod 8388608): B = 3702537298 (mod 9663676416), clock 30, endpoint 445308416 + 1162261467 z. -/
def route1721 : Chain :=
  ⟨⟨3702537298, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3702537298 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 3214189 (mod 8388608): B = 3702745810 (mod 9663676416), clock 30, endpoint 16493834 + 43046721 z. -/
def route1722 : Chain :=
  ⟨⟨3702745810, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3702745810 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 3214328 (mod 8388608): B = 3702905938 (mod 9663676416), clock 30, endpoint 445352753 + 1162261467 z. -/
def route1723 : Chain :=
  ⟨⟨3702905938, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3702905938 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 3214562 (mod 8388608): B = 3703175506 (mod 9663676416), clock 30, endpoint 148461725 + 387420489 z. -/
def route1724 : Chain :=
  ⟨⟨3703175506, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3703175506 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 3214858 (mod 8388608): B = 3703516498 (mod 9663676416), clock 30, endpoint 148475396 + 387420489 z. -/
def route1725 : Chain :=
  ⟨⟨3703516498, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3703516498 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 3215262 (mod 8388608): B = 3703981906 (mod 9663676416), clock 30, endpoint 445482161 + 1162261467 z. -/
def route1726 : Chain :=
  ⟨⟨3703981906, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3703981906 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 3215284 (mod 8388608): B = 3704007250 (mod 9663676416), clock 30, endpoint 148495070 + 387420489 z. -/
def route1727 : Chain :=
  ⟨⟨3704007250, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704007250 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 3215352 (mod 8388608): B = 3704085586 (mod 9663676416), clock 30, endpoint 148498211 + 387420489 z. -/
def route1728 : Chain :=
  ⟨⟨3704085586, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704085586 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 3215512 (mod 8388608): B = 3704269906 (mod 9663676416), clock 30, endpoint 148505600 + 387420489 z. -/
def route1729 : Chain :=
  ⟨⟨3704269906, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704269906 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 3215575 (mod 8388608): B = 3704342482 (mod 9663676416), clock 30, endpoint 49502837 + 129140163 z. -/
def route1730 : Chain :=
  ⟨⟨3704342482, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704342482 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 3215626 (mod 8388608): B = 3704401234 (mod 9663676416), clock 30, endpoint 148510865 + 387420489 z. -/
def route1731 : Chain :=
  ⟨⟨3704401234, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704401234 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 3215668 (mod 8388608): B = 3704449618 (mod 9663676416), clock 30, endpoint 445538414 + 1162261467 z. -/
def route1732 : Chain :=
  ⟨⟨3704449618, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704449618 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 3216018 (mod 8388608): B = 3704852818 (mod 9663676416), clock 30, endpoint 4010282156 + 10460353203 z. -/
def route1733 : Chain :=
  ⟨⟨3704852818, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704852818 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 3216223 (mod 8388608): B = 3705088978 (mod 9663676416), clock 30, endpoint 445615310 + 1162261467 z. -/
def route1734 : Chain :=
  ⟨⟨3705088978, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3705088978 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 3216272 (mod 8388608): B = 3705145426 (mod 9663676416), clock 30, endpoint 148540700 + 387420489 z. -/
def route1735 : Chain :=
  ⟨⟨3705145426, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3705145426 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 3216454 (mod 8388608): B = 3705355090 (mod 9663676416), clock 30, endpoint 148549106 + 387420489 z. -/
def route1736 : Chain :=
  ⟨⟨3705355090, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3705355090 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 3216831 (mod 8388608): B = 3705789394 (mod 9663676416), clock 30, endpoint 445699550 + 1162261467 z. -/
def route1737 : Chain :=
  ⟨⟨3705789394, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3705789394 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 3216935 (mod 8388608): B = 3705909202 (mod 9663676416), clock 30, endpoint 445713959 + 1162261467 z. -/
def route1738 : Chain :=
  ⟨⟨3705909202, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3705909202 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 3216945 (mod 8388608): B = 3705920722 (mod 9663676416), clock 30, endpoint 445715345 + 1162261467 z. -/
def route1739 : Chain :=
  ⟨⟨3705920722, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3705920722 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 3217150 (mod 8388608): B = 3706156882 (mod 9663676416), clock 30, endpoint 445743749 + 1162261467 z. -/
def route1740 : Chain :=
  ⟨⟨3706156882, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3706156882 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 3217320 (mod 8388608): B = 3706352722 (mod 9663676416), clock 30, endpoint 445767302 + 1162261467 z. -/
def route1741 : Chain :=
  ⟨⟨3706352722, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3706352722 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 3217367 (mod 8388608): B = 3706406866 (mod 9663676416), clock 30, endpoint 1337321441 + 3486784401 z. -/
def route1742 : Chain :=
  ⟨⟨3706406866, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3706406866 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 3217777 (mod 8388608): B = 3706879186 (mod 9663676416), clock 30, endpoint 148610207 + 387420489 z. -/
def route1743 : Chain :=
  ⟨⟨3706879186, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3706879186 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 3217847 (mod 8388608): B = 3706959826 (mod 9663676416), clock 30, endpoint 445840319 + 1162261467 z. -/
def route1744 : Chain :=
  ⟨⟨3706959826, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3706959826 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 3218152 (mod 8388608): B = 3707311186 (mod 9663676416), clock 30, endpoint 49542509 + 129140163 z. -/
def route1745 : Chain :=
  ⟨⟨3707311186, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3707311186 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 3218259 (mod 8388608): B = 3707434450 (mod 9663676416), clock 30, endpoint 445897406 + 1162261467 z. -/
def route1746 : Chain :=
  ⟨⟨3707434450, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3707434450 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 3218311 (mod 8388608): B = 3707494354 (mod 9663676416), clock 30, endpoint 49544957 + 129140163 z. -/
def route1747 : Chain :=
  ⟨⟨3707494354, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3707494354 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 3218608 (mod 8388608): B = 3707836498 (mod 9663676416), clock 30, endpoint 49549529 + 129140163 z. -/
def route1748 : Chain :=
  ⟨⟨3707836498, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3707836498 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 3218792 (mod 8388608): B = 3708048466 (mod 9663676416), clock 30, endpoint 445971251 + 1162261467 z. -/
def route1749 : Chain :=
  ⟨⟨3708048466, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3708048466 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 3219162 (mod 8388608): B = 3708474706 (mod 9663676416), clock 30, endpoint 446022515 + 1162261467 z. -/
def route1750 : Chain :=
  ⟨⟨3708474706, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3708474706 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 3219336 (mod 8388608): B = 3708675154 (mod 9663676416), clock 30, endpoint 446046623 + 1162261467 z. -/
def route1751 : Chain :=
  ⟨⟨3708675154, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3708675154 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 3219466 (mod 8388608): B = 3708824914 (mod 9663676416), clock 30, endpoint 446064635 + 1162261467 z. -/
def route1752 : Chain :=
  ⟨⟨3708824914, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3708824914 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 3219866 (mod 8388608): B = 3709285714 (mod 9663676416), clock 30, endpoint 1338360167 + 3486784401 z. -/
def route1753 : Chain :=
  ⟨⟨3709285714, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3709285714 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 3220318 (mod 8388608): B = 3709806418 (mod 9663676416), clock 30, endpoint 49575854 + 129140163 z. -/
def route1754 : Chain :=
  ⟨⟨3709806418, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3709806418 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 3221002 (mod 8388608): B = 3710594386 (mod 9663676416), clock 30, endpoint 49586384 + 129140163 z. -/
def route1755 : Chain :=
  ⟨⟨3710594386, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3710594386 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 3221154 (mod 8388608): B = 3710769490 (mod 9663676416), clock 30, endpoint 49588724 + 129140163 z. -/
def route1756 : Chain :=
  ⟨⟨3710769490, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3710769490 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 3221332 (mod 8388608): B = 3710974546 (mod 9663676416), clock 30, endpoint 1338969521 + 3486784401 z. -/
def route1757 : Chain :=
  ⟨⟨3710974546, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3710974546 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 3221774 (mod 8388608): B = 3711483730 (mod 9663676416), clock 30, endpoint 446384414 + 1162261467 z. -/
def route1758 : Chain :=
  ⟨⟨3711483730, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3711483730 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 3222618 (mod 8388608): B = 3712456018 (mod 9663676416), clock 30, endpoint 1339504055 + 3486784401 z. -/
def route1759 : Chain :=
  ⟨⟨3712456018, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3712456018 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 3222648 (mod 8388608): B = 3712490578 (mod 9663676416), clock 30, endpoint 148835171 + 387420489 z. -/
def route1760 : Chain :=
  ⟨⟨3712490578, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3712490578 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 3222771 (mod 8388608): B = 3712632274 (mod 9663676416), clock 30, endpoint 1339567652 + 3486784401 z. -/
def route1761 : Chain :=
  ⟨⟨3712632274, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3712632274 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 3223653 (mod 8388608): B = 3713648338 (mod 9663676416), clock 30, endpoint 446644754 + 1162261467 z. -/
def route1762 : Chain :=
  ⟨⟨3713648338, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3713648338 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 3223854 (mod 8388608): B = 3713879890 (mod 9663676416), clock 30, endpoint 446672603 + 1162261467 z. -/
def route1763 : Chain :=
  ⟨⟨3713879890, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3713879890 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 3224120 (mod 8388608): B = 3714186322 (mod 9663676416), clock 30, endpoint 446709458 + 1162261467 z. -/
def route1764 : Chain :=
  ⟨⟨3714186322, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714186322 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 3224199 (mod 8388608): B = 3714277330 (mod 9663676416), clock 30, endpoint 148906802 + 387420489 z. -/
def route1765 : Chain :=
  ⟨⟨3714277330, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714277330 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 3224315 (mod 8388608): B = 3714410962 (mod 9663676416), clock 30, endpoint 49637387 + 129140163 z. -/
def route1766 : Chain :=
  ⟨⟨3714410962, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714410962 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 3224435 (mod 8388608): B = 3714549202 (mod 9663676416), clock 30, endpoint 148917701 + 387420489 z. -/
def route1767 : Chain :=
  ⟨⟨3714549202, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714549202 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 3224462 (mod 8388608): B = 3714580306 (mod 9663676416), clock 30, endpoint 446756843 + 1162261467 z. -/
def route1768 : Chain :=
  ⟨⟨3714580306, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714580306 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 3224655 (mod 8388608): B = 3714802642 (mod 9663676416), clock 30, endpoint 148927862 + 387420489 z. -/
def route1769 : Chain :=
  ⟨⟨3714802642, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714802642 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 3224743 (mod 8388608): B = 3714904018 (mod 9663676416), clock 30, endpoint 446795777 + 1162261467 z. -/
def route1770 : Chain :=
  ⟨⟨3714904018, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3714904018 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 3224959 (mod 8388608): B = 3715152850 (mod 9663676416), clock 30, endpoint 148941902 + 387420489 z. -/
def route1771 : Chain :=
  ⟨⟨3715152850, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3715152850 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 3225142 (mod 8388608): B = 3715363666 (mod 9663676416), clock 30, endpoint 148950353 + 387420489 z. -/
def route1772 : Chain :=
  ⟨⟨3715363666, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3715363666 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 3225294 (mod 8388608): B = 3715538770 (mod 9663676416), clock 30, endpoint 148957373 + 387420489 z. -/
def route1773 : Chain :=
  ⟨⟨3715538770, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3715538770 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 3225391 (mod 8388608): B = 3715650514 (mod 9663676416), clock 30, endpoint 148961855 + 387420489 z. -/
def route1774 : Chain :=
  ⟨⟨3715650514, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3715650514 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 3225786 (mod 8388608): B = 3716105554 (mod 9663676416), clock 30, endpoint 1340820857 + 3486784401 z. -/
def route1775 : Chain :=
  ⟨⟨3716105554, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716105554 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 3225795 (mod 8388608): B = 3716115922 (mod 9663676416), clock 30, endpoint 148980512 + 387420489 z. -/
def route1776 : Chain :=
  ⟨⟨3716115922, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716115922 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 3225858 (mod 8388608): B = 3716188498 (mod 9663676416), clock 30, endpoint 446950262 + 1162261467 z. -/
def route1777 : Chain :=
  ⟨⟨3716188498, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716188498 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 3226228 (mod 8388608): B = 3716614738 (mod 9663676416), clock 30, endpoint 447001526 + 1162261467 z. -/
def route1778 : Chain :=
  ⟨⟨3716614738, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716614738 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 3226238 (mod 8388608): B = 3716626258 (mod 9663676416), clock 30, endpoint 447002912 + 1162261467 z. -/
def route1779 : Chain :=
  ⟨⟨3716626258, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716626258 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 3226352 (mod 8388608): B = 3716757586 (mod 9663676416), clock 30, endpoint 16556249 + 43046721 z. -/
def route1780 : Chain :=
  ⟨⟨3716757586, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3716757586 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 3226694 (mod 8388608): B = 3717151570 (mod 9663676416), clock 30, endpoint 447066092 + 1162261467 z. -/
def route1781 : Chain :=
  ⟨⟨3717151570, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3717151570 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 3227743 (mod 8388608): B = 3718360018 (mod 9663676416), clock 30, endpoint 447211433 + 1162261467 z. -/
def route1782 : Chain :=
  ⟨⟨3718360018, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3718360018 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 3228227 (mod 8388608): B = 3718917586 (mod 9663676416), clock 30, endpoint 149092832 + 387420489 z. -/
def route1783 : Chain :=
  ⟨⟨3718917586, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3718917586 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 3228593 (mod 8388608): B = 3719339218 (mod 9663676416), clock 30, endpoint 1341987608 + 3486784401 z. -/
def route1784 : Chain :=
  ⟨⟨3719339218, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3719339218 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 3228678 (mod 8388608): B = 3719437138 (mod 9663676416), clock 30, endpoint 49704554 + 129140163 z. -/
def route1785 : Chain :=
  ⟨⟨3719437138, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3719437138 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 3228688 (mod 8388608): B = 3719448658 (mod 9663676416), clock 30, endpoint 447342365 + 1162261467 z. -/
def route1786 : Chain :=
  ⟨⟨3719448658, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3719448658 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 3229937 (mod 8388608): B = 3720887506 (mod 9663676416), clock 30, endpoint 149171807 + 387420489 z. -/
def route1787 : Chain :=
  ⟨⟨3720887506, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3720887506 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 3230030 (mod 8388608): B = 3720994642 (mod 9663676416), clock 30, endpoint 447528302 + 1162261467 z. -/
def route1788 : Chain :=
  ⟨⟨3720994642, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3720994642 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 3230120 (mod 8388608): B = 3721098322 (mod 9663676416), clock 30, endpoint 149180258 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨3721098322, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721098322 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 3230227 (mod 8388608): B = 3721221586 (mod 9663676416), clock 30, endpoint 1342666793 + 3486784401 z. -/
def route1790 : Chain :=
  ⟨⟨3721221586, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721221586 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 3230578 (mod 8388608): B = 3721625938 (mod 9663676416), clock 30, endpoint 49733804 + 129140163 z. -/
def route1791 : Chain :=
  ⟨⟨3721625938, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721625938 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 3230735 (mod 8388608): B = 3721806802 (mod 9663676416), clock 30, endpoint 149208662 + 387420489 z. -/
def route1792 : Chain :=
  ⟨⟨3721806802, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721806802 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 3230752 (mod 8388608): B = 3721826386 (mod 9663676416), clock 30, endpoint 447628337 + 1162261467 z. -/
def route1793 : Chain :=
  ⟨⟨3721826386, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721826386 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 3230810 (mod 8388608): B = 3721893202 (mod 9663676416), clock 30, endpoint 1342909118 + 3486784401 z. -/
def route1794 : Chain :=
  ⟨⟨3721893202, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721893202 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 3231032 (mod 8388608): B = 3722148946 (mod 9663676416), clock 30, endpoint 149222378 + 387420489 z. -/
def route1795 : Chain :=
  ⟨⟨3722148946, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3722148946 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23G
