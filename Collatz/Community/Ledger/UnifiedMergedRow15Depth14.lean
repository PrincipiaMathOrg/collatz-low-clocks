import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15) depth 14: 72 merged classes

Row (2,15) is `B = 6582034 + 18874368 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately (credited, not
duplicated); these are the minimal equal-clock merged classes at
depth 14: n = 44, 48, 385, 432, 564, 717, 948, 1160, 1808, 2077, 2192, 2536, 2604, 2636, 2819, 2920, 3184, 3224, 3805, 4137, 4253, 5536, 5672, 5892, 5909, 6140, 6309, 6780, 7136, 7384, 7728, 7797, 8469, 8480, 8628, 8701, 8728, 8924, 8969, 9416, 9861, 9872, 10216, 10648, 10757, 10872, 10941, 11072, 11324, 11557, 11701, 11868, 12012, 13029, 13133, 13157, 13227, 13340, 13556, 13984, 14645, 14800, 14936, 14956, 15093, 15101, 15228, 15393, 15589, 15733, 15900, 16189 mod 16384.
Arms `B` and `9B-1` meet at equal clock 35, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 72/16384 of row
parameter, pairwise disjoint, disjoint from depth <= 13 classes and
from mali's largest paid row-15 class `n = 2 (mod 4)` (8
further minimal depth-14 classes are subclasses of it and excluded).
Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow15Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 44 (mod 16384): B = 837054226 (mod 309237645312), clock 35, endpoint 9438140 + 3486784401 z. -/
def route0 : Chain :=
  ⟨⟨837054226, 309237645312⟩, 35, [], 35⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 837054226 309237645312 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 48 (mod 16384): B = 912551698 (mod 309237645312), clock 35, endpoint 3429803 + 1162261467 z. -/
def route1 : Chain :=
  ⟨⟨912551698, 309237645312⟩, 35, [], 35⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912551698 309237645312 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 385 (mod 16384): B = 7273213714 (mod 309237645312), clock 35, endpoint 9112061 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨7273213714, 309237645312⟩, 35, [], 35⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7273213714 309237645312 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 432 (mod 16384): B = 8160309010 (mod 309237645312), clock 35, endpoint 92010917 + 3486784401 z. -/
def route3 : Chain :=
  ⟨⟨8160309010, 309237645312⟩, 35, [], 35⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8160309010 309237645312 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 564 (mod 16384): B = 10651725586 (mod 309237645312), clock 35, endpoint 13344743 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨10651725586, 309237645312⟩, 35, [], 35⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10651725586 309237645312 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 717 (mod 16384): B = 13539503890 (mod 309237645312), clock 35, endpoint 152663597 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨13539503890, 309237645312⟩, 35, [], 35⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13539503890 309237645312 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 948 (mod 16384): B = 17899482898 (mod 309237645312), clock 35, endpoint 67274732 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨17899482898, 309237645312⟩, 35, [], 35⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17899482898 309237645312 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1160 (mod 16384): B = 21900848914 (mod 309237645312), clock 35, endpoint 740823833 + 10460353203 z. -/
def route7 : Chain :=
  ⟨⟨21900848914, 309237645312⟩, 35, [], 35⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21900848914 309237645312 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1808 (mod 16384): B = 34131439378 (mod 309237645312), clock 35, endpoint 42760703 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨34131439378, 309237645312⟩, 35, [], 35⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34131439378 309237645312 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2077 (mod 16384): B = 39208644370 (mod 309237645312), clock 35, endpoint 442093943 + 3486784401 z. -/
def route9 : Chain :=
  ⟨⟨39208644370, 309237645312⟩, 35, [], 35⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39208644370 309237645312 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2192 (mod 16384): B = 41379196690 (mod 309237645312), clock 35, endpoint 155522612 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨41379196690, 309237645312⟩, 35, [], 35⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41379196690 309237645312 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2536 (mod 16384): B = 47871979282 (mod 309237645312), clock 35, endpoint 179925563 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨47871979282, 309237645312⟩, 35, [], 35⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47871979282 309237645312 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2604 (mod 16384): B = 49155436306 (mod 309237645312), clock 35, endpoint 184749401 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨49155436306, 309237645312⟩, 35, [], 35⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49155436306 309237645312 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2636 (mod 16384): B = 49759416082 (mod 309237645312), clock 35, endpoint 561058328 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨49759416082, 309237645312⟩, 35, [], 35⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49759416082 309237645312 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2819 (mod 16384): B = 53213425426 (mod 309237645312), clock 35, endpoint 22222361 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨53213425426, 309237645312⟩, 35, [], 35⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53213425426 309237645312 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2920 (mod 16384): B = 55119736594 (mod 309237645312), clock 35, endpoint 621498197 + 3486784401 z. -/
def route15 : Chain :=
  ⟨⟨55119736594, 309237645312⟩, 35, [], 35⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55119736594 309237645312 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3184 (mod 16384): B = 60102569746 (mod 309237645312), clock 35, endpoint 75297971 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨60102569746, 309237645312⟩, 35, [], 35⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60102569746 309237645312 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3224 (mod 16384): B = 60857544466 (mod 309237645312), clock 35, endpoint 228731465 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨60857544466, 309237645312⟩, 35, [], 35⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60857544466 309237645312 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3805 (mod 16384): B = 71823552274 (mod 309237645312), clock 35, endpoint 809840735 + 3486784401 z. -/
def route18 : Chain :=
  ⟨⟨71823552274, 309237645312⟩, 35, [], 35⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71823552274 309237645312 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4137 (mod 16384): B = 78089842450 (mod 309237645312), clock 35, endpoint 293498597 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨78089842450, 309237645312⟩, 35, [], 35⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78089842450 309237645312 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4253 (mod 16384): B = 80279269138 (mod 309237645312), clock 35, endpoint 905182496 + 3486784401 z. -/
def route20 : Chain :=
  ⟨⟨80279269138, 309237645312⟩, 35, [], 35⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80279269138 309237645312 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5536 (mod 16384): B = 104495083282 (mod 309237645312), clock 35, endpoint 392741993 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨104495083282, 309237645312⟩, 35, [], 35⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104495083282 309237645312 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5672 (mod 16384): B = 107061997330 (mod 309237645312), clock 35, endpoint 134129891 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨107061997330, 309237645312⟩, 35, [], 35⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107061997330 309237645312 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5892 (mod 16384): B = 111214358290 (mod 309237645312), clock 35, endpoint 417996209 + 1162261467 z. -/
def route23 : Chain :=
  ⟨⟨111214358290, 309237645312⟩, 35, [], 35⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111214358290 309237645312 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5909 (mod 16384): B = 111535222546 (mod 309237645312), clock 35, endpoint 1257606506 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨111535222546, 309237645312⟩, 35, [], 35⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111535222546 309237645312 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6140 (mod 16384): B = 115895201554 (mod 309237645312), clock 35, endpoint 145196345 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨115895201554, 309237645312⟩, 35, [], 35⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115895201554 309237645312 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6309 (mod 16384): B = 119084969746 (mod 309237645312), clock 35, endpoint 1342733078 + 3486784401 z. -/
def route26 : Chain :=
  ⟨⟨119084969746, 309237645312⟩, 35, [], 35⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119084969746 309237645312 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6780 (mod 16384): B = 127974797074 (mod 309237645312), clock 35, endpoint 480989873 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨127974797074, 309237645312⟩, 35, [], 35⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127974797074 309237645312 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 7136 (mod 16384): B = 134694072082 (mod 309237645312), clock 35, endpoint 506244089 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨134694072082, 309237645312⟩, 35, [], 35⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134694072082 309237645312 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 7384 (mod 16384): B = 139374915346 (mod 309237645312), clock 35, endpoint 174612305 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨139374915346, 309237645312⟩, 35, [], 35⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139374915346 309237645312 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7728 (mod 16384): B = 145867697938 (mod 309237645312), clock 35, endpoint 182746622 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨145867697938, 309237645312⟩, 35, [], 35⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145867697938 309237645312 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7797 (mod 16384): B = 147170029330 (mod 309237645312), clock 35, endpoint 1659403928 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨147170029330, 309237645312⟩, 35, [], 35⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147170029330 309237645312 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 8469 (mod 16384): B = 159853604626 (mod 309237645312), clock 35, endpoint 600805523 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨159853604626, 309237645312⟩, 35, [], 35⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159853604626 309237645312 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8480 (mod 16384): B = 160061222674 (mod 309237645312), clock 35, endpoint 601585850 + 1162261467 z. -/
def route33 : Chain :=
  ⟨⟨160061222674, 309237645312⟩, 35, [], 35⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160061222674 309237645312 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8628 (mod 16384): B = 162854629138 (mod 309237645312), clock 35, endpoint 204028265 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨162854629138, 309237645312⟩, 35, [], 35⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162854629138 309237645312 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 8701 (mod 16384): B = 164232458002 (mod 309237645312), clock 35, endpoint 1851789980 + 3486784401 z. -/
def route35 : Chain :=
  ⟨⟨164232458002, 309237645312⟩, 35, [], 35⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164232458002 309237645312 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8728 (mod 16384): B = 164742065938 (mod 309237645312), clock 35, endpoint 68797631 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨164742065938, 309237645312⟩, 35, [], 35⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164742065938 309237645312 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8924 (mod 16384): B = 168441442066 (mod 309237645312), clock 35, endpoint 633082682 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨168441442066, 309237645312⟩, 35, [], 35⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168441442066 309237645312 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8969 (mod 16384): B = 169290788626 (mod 309237645312), clock 35, endpoint 636274928 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨169290788626, 309237645312⟩, 35, [], 35⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169290788626 309237645312 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 9416 (mod 16384): B = 177727631122 (mod 309237645312), clock 35, endpoint 74220509 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨177727631122, 309237645312⟩, 35, [], 35⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177727631122 309237645312 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 9861 (mod 16384): B = 186126724882 (mod 309237645312), clock 35, endpoint 233184116 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨186126724882, 309237645312⟩, 35, [], 35⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186126724882 309237645312 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9872 (mod 16384): B = 186334342930 (mod 309237645312), clock 35, endpoint 233444225 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨186334342930, 309237645312⟩, 35, [], 35⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186334342930 309237645312 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 10216 (mod 16384): B = 192827125522 (mod 309237645312), clock 35, endpoint 241578542 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨192827125522, 309237645312⟩, 35, [], 35⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192827125522 309237645312 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 10648 (mod 16384): B = 200980852498 (mod 309237645312), clock 35, endpoint 251793731 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨200980852498, 309237645312⟩, 35, [], 35⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200980852498 309237645312 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 10757 (mod 16384): B = 203038158610 (mod 309237645312), clock 35, endpoint 763113521 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨203038158610, 309237645312⟩, 35, [], 35⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203038158610 309237645312 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 10872 (mod 16384): B = 205208710930 (mod 309237645312), clock 35, endpoint 85696832 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨205208710930, 309237645312⟩, 35, [], 35⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205208710930 309237645312 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 10941 (mod 16384): B = 206511042322 (mod 309237645312), clock 35, endpoint 2328498785 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨206511042322, 309237645312⟩, 35, [], 35⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206511042322 309237645312 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 11072 (mod 16384): B = 208983584530 (mod 309237645312), clock 35, endpoint 261819749 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨208983584530, 309237645312⟩, 35, [], 35⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208983584530 309237645312 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 11324 (mod 16384): B = 213739925266 (mod 309237645312), clock 35, endpoint 7230022436 + 10460353203 z. -/
def route48 : Chain :=
  ⟨⟨213739925266, 309237645312⟩, 35, [], 35⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213739925266 309237645312 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 11557 (mod 16384): B = 218137653010 (mod 309237645312), clock 35, endpoint 819864569 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨218137653010, 309237645312⟩, 35, [], 35⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218137653010 309237645312 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 11701 (mod 16384): B = 220855562002 (mod 309237645312), clock 35, endpoint 830079758 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨220855562002, 309237645312⟩, 35, [], 35⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220855562002 309237645312 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 11868 (mod 16384): B = 224007581458 (mod 309237645312), clock 35, endpoint 841926539 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨224007581458, 309237645312⟩, 35, [], 35⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224007581458 309237645312 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 12012 (mod 16384): B = 226725490450 (mod 309237645312), clock 35, endpoint 852141728 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨226725490450, 309237645312⟩, 35, [], 35⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 226725490450 309237645312 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 13029 (mod 16384): B = 245920722706 (mod 309237645312), clock 35, endpoint 2772859493 + 3486784401 z. -/
def route53 : Chain :=
  ⟨⟨245920722706, 309237645312⟩, 35, [], 35⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245920722706 309237645312 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 13133 (mod 16384): B = 247883656978 (mod 309237645312), clock 35, endpoint 2794992401 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨247883656978, 309237645312⟩, 35, [], 35⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 247883656978 309237645312 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 13157 (mod 16384): B = 248336641810 (mod 309237645312), clock 35, endpoint 8400299987 + 10460353203 z. -/
def route55 : Chain :=
  ⟨⟨248336641810, 309237645312⟩, 35, [], 35⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248336641810 309237645312 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 13227 (mod 16384): B = 249657847570 (mod 309237645312), clock 35, endpoint 312777461 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨249657847570, 309237645312⟩, 35, [], 35⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249657847570 309237645312 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 13340 (mod 16384): B = 251790651154 (mod 309237645312), clock 35, endpoint 2839045403 + 3486784401 z. -/
def route57 : Chain :=
  ⟨⟨251790651154, 309237645312⟩, 35, [], 35⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251790651154 309237645312 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 13556 (mod 16384): B = 255867514642 (mod 309237645312), clock 35, endpoint 961671251 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨255867514642, 309237645312⟩, 35, [], 35⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255867514642 309237645312 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 13984 (mod 16384): B = 263945744146 (mod 309237645312), clock 35, endpoint 2976099185 + 3486784401 z. -/
def route59 : Chain :=
  ⟨⟨263945744146, 309237645312⟩, 35, [], 35⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263945744146 309237645312 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 14645 (mod 16384): B = 276421701394 (mod 309237645312), clock 35, endpoint 1038923615 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨276421701394, 309237645312⟩, 35, [], 35⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276421701394 309237645312 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 14800 (mod 16384): B = 279347228434 (mod 309237645312), clock 35, endpoint 1049919131 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨279347228434, 309237645312⟩, 35, [], 35⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 279347228434 309237645312 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 14936 (mod 16384): B = 281914142482 (mod 309237645312), clock 35, endpoint 353188937 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨281914142482, 309237645312⟩, 35, [], 35⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281914142482 309237645312 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 14956 (mod 16384): B = 282291629842 (mod 309237645312), clock 35, endpoint 1060985585 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨282291629842, 309237645312⟩, 35, [], 35⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282291629842 309237645312 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 15093 (mod 16384): B = 284877418258 (mod 309237645312), clock 35, endpoint 356901401 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨284877418258, 309237645312⟩, 35, [], 35⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284877418258 309237645312 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 15101 (mod 16384): B = 285028413202 (mod 309237645312), clock 35, endpoint 9641445410 + 10460353203 z. -/
def route65 : Chain :=
  ⟨⟨285028413202, 309237645312⟩, 35, [], 35⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285028413202 309237645312 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 15228 (mod 16384): B = 287425457938 (mod 309237645312), clock 35, endpoint 3240842825 + 3486784401 z. -/
def route66 : Chain :=
  ⟨⟨287425457938, 309237645312⟩, 35, [], 35⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287425457938 309237645312 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 15393 (mod 16384): B = 290539728658 (mod 309237645312), clock 35, endpoint 363995282 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨290539728658, 309237645312⟩, 35, [], 35⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290539728658 309237645312 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 15589 (mod 16384): B = 294239104786 (mod 309237645312), clock 35, endpoint 1105889852 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨294239104786, 309237645312⟩, 35, [], 35⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294239104786 309237645312 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 15733 (mod 16384): B = 296957013778 (mod 309237645312), clock 35, endpoint 1116105041 + 1162261467 z. -/
def route69 : Chain :=
  ⟨⟨296957013778, 309237645312⟩, 35, [], 35⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296957013778 309237645312 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 15900 (mod 16384): B = 300109033234 (mod 309237645312), clock 35, endpoint 1127951822 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨300109033234, 309237645312⟩, 35, [], 35⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300109033234 309237645312 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 16189 (mod 16384): B = 305563725586 (mod 309237645312), clock 35, endpoint 1148453138 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨305563725586, 309237645312⟩, 35, [], 35⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305563725586 309237645312 :=
  path (face J) hinv route71 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow15Depth14
