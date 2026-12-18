import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,13) depth 15: 32 merged classes

Row (2,13) is `B = 4222738 + 4718592 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately
(UnifiedMergedRow13, UnifiedMergedRow13Deep); these are the minimal
equal-clock merged classes at depth 15 that are not subclasses of
mali's largest paid row-13 class `n = 23 (mod 32)` (one further
depth-15 minimal class, n = 23895, excluded as a largest subclass):
n = 331, 523, 1590, 2819, 3079, 5122, 5430, 5878, 9099, 9410, 9595, 9963, 10178, 10379, 11298, 11779, 15771, 17630, 17931, 18699, 21451, 22094, 22731, 25650, 26958, 27627, 28958, 29506, 30715, 31290, 31315, 31995 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 34, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 32/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow13Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 331 (mod 32768): B = 1566076690 (mod 154618822656), clock 34, endpoint 11772116 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨1566076690, 154618822656⟩, 34, [], 34⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1566076690 154618822656 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 523 (mod 32768): B = 2472046354 (mod 154618822656), clock 34, endpoint 6194081 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨2472046354, 154618822656⟩, 34, [], 34⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2472046354 154618822656 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1590 (mod 32768): B = 7506784018 (mod 154618822656), clock 34, endpoint 6269789 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨7506784018, 154618822656⟩, 34, [], 34⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7506784018 154618822656 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2819 (mod 32768): B = 13305933586 (mod 154618822656), clock 34, endpoint 100019996 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨13305933586, 154618822656⟩, 34, [], 34⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13305933586 154618822656 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 3079 (mod 32768): B = 14532767506 (mod 154618822656), clock 34, endpoint 12138005 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨14532767506, 154618822656⟩, 34, [], 34⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14532767506 154618822656 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 5122 (mod 32768): B = 24172850962 (mod 154618822656), clock 34, endpoint 60568679 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨24172850962, 154618822656⟩, 34, [], 34⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24172850962 154618822656 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 5430 (mod 32768): B = 25626177298 (mod 154618822656), clock 34, endpoint 64210205 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨25626177298, 154618822656⟩, 34, [], 34⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25626177298 154618822656 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 5878 (mod 32768): B = 27740106514 (mod 154618822656), clock 34, endpoint 23168990 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨27740106514, 154618822656⟩, 34, [], 34⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27740106514 154618822656 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 9099 (mod 32768): B = 42938691346 (mod 154618822656), clock 34, endpoint 107589287 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨42938691346, 154618822656⟩, 34, [], 34⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42938691346 154618822656 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 9410 (mod 32768): B = 44406173458 (mod 154618822656), clock 34, endpoint 111266282 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨44406173458, 154618822656⟩, 34, [], 34⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44406173458 154618822656 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 9595 (mod 32768): B = 45279112978 (mod 154618822656), clock 34, endpoint 340360685 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨45279112978, 154618822656⟩, 34, [], 34⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45279112978 154618822656 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 9963 (mod 32768): B = 47015554834 (mod 154618822656), clock 34, endpoint 117804476 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨47015554834, 154618822656⟩, 34, [], 34⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47015554834 154618822656 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 10178 (mod 32768): B = 48030052114 (mod 154618822656), clock 34, endpoint 361039349 + 1162261467 z. -/
def route12 : Chain :=
  ⟨⟨48030052114, 154618822656⟩, 34, [], 34⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48030052114 154618822656 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 10379 (mod 32768): B = 48978489106 (mod 154618822656), clock 34, endpoint 368168699 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨48978489106, 154618822656⟩, 34, [], 34⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48978489106 154618822656 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 11298 (mod 32768): B = 53314875154 (mod 154618822656), clock 34, endpoint 133588361 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨53314875154, 154618822656⟩, 34, [], 34⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53314875154 154618822656 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 11779 (mod 32768): B = 55584517906 (mod 154618822656), clock 34, endpoint 417825866 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨55584517906, 154618822656⟩, 34, [], 34⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55584517906 154618822656 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 15771 (mod 32768): B = 74421137170 (mod 154618822656), clock 34, endpoint 559419731 + 1162261467 z. -/
def route16 : Chain :=
  ⟨⟨74421137170, 154618822656⟩, 34, [], 34⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74421137170 154618822656 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 17630 (mod 32768): B = 83192999698 (mod 154618822656), clock 34, endpoint 69484151 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨83192999698, 154618822656⟩, 34, [], 34⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83192999698 154618822656 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 17931 (mod 32768): B = 84613295890 (mod 154618822656), clock 34, endpoint 636033647 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨84613295890, 154618822656⟩, 34, [], 34⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84613295890 154618822656 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 18699 (mod 32768): B = 88237174546 (mod 154618822656), clock 34, endpoint 1989822449 + 3486784401 z. -/
def route19 : Chain :=
  ⟨⟨88237174546, 154618822656⟩, 34, [], 34⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88237174546 154618822656 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 21451 (mod 32768): B = 101222739730 (mod 154618822656), clock 34, endpoint 253628651 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨101222739730, 154618822656⟩, 34, [], 34⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101222739730 154618822656 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 22094 (mod 32768): B = 104256794386 (mod 154618822656), clock 34, endpoint 29025659 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨104256794386, 154618822656⟩, 34, [], 34⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104256794386 154618822656 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 22731 (mod 32768): B = 107262537490 (mod 154618822656), clock 34, endpoint 806286791 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨107262537490, 154618822656⟩, 34, [], 34⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107262537490 154618822656 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 25650 (mod 32768): B = 121036107538 (mod 154618822656), clock 34, endpoint 101091332 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨121036107538, 154618822656⟩, 34, [], 34⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121036107538 154618822656 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 26958 (mod 32768): B = 127208025874 (mod 154618822656), clock 34, endpoint 35415407 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨127208025874, 154618822656⟩, 34, [], 34⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127208025874 154618822656 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 27627 (mod 32768): B = 130364763922 (mod 154618822656), clock 34, endpoint 326648333 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨130364763922, 154618822656⟩, 34, [], 34⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130364763922 154618822656 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 28958 (mod 32768): B = 136645209874 (mod 154618822656), clock 34, endpoint 114128309 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨136645209874, 154618822656⟩, 34, [], 34⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136645209874 154618822656 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 29506 (mod 32768): B = 139230998290 (mod 154618822656), clock 34, endpoint 1046592011 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨139230998290, 154618822656⟩, 34, [], 34⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139230998290 154618822656 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 30715 (mod 32768): B = 144935776018 (mod 154618822656), clock 34, endpoint 363158174 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨144935776018, 154618822656⟩, 34, [], 34⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144935776018 154618822656 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 31290 (mod 32768): B = 147648966418 (mod 154618822656), clock 34, endpoint 369956477 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨147648966418, 154618822656⟩, 34, [], 34⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147648966418 154618822656 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 31315 (mod 32768): B = 147766931218 (mod 154618822656), clock 34, endpoint 370252055 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨147766931218, 154618822656⟩, 34, [], 34⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147766931218 154618822656 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 31995 (mod 32768): B = 150975573778 (mod 154618822656), clock 34, endpoint 1134875360 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨150975573778, 154618822656⟩, 34, [], 34⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150975573778 154618822656 :=
  path (face J) hinv route31 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow13Depth15
