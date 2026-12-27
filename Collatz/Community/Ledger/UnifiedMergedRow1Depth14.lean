import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 14: forty-five merged classes

Row (2,1) is `B = 82 + 1152 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately
(UnifiedMergedRow1, UnifiedMergedRow1Depth13); these are the
minimal equal-clock merged classes at depth 14: n = 376, 1170, 1574, 1606, 1912, 2639, 2733, 3301, 3475, 3630, 4343, 5011, 5783, 5887, 5935, 6015, 6174, 6366, 6526, 7207, 7383, 7399, 7471, 7559, 7749, 7921, 8030, 8062, 9063, 9095, 10258, 10419, 10949, 11223, 12165, 12357, 12718, 13267, 13395, 13470, 13929, 14103, 14503, 15727, 15855 mod 16384.
Arms `B` and `9B-1` meet at equal clock 21, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 45/16384 of row parameter,
pairwise disjoint, disjoint from depth <= 13 classes and from mali's
largest paid row-1 class `n = 121 (mod 512)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 376 (mod 16384): B = 433234 (mod 18874368), clock 21, endpoint 36596 + 1594323 z. -/
def route0 : Chain :=
  ⟨⟨433234, 18874368⟩, 21, [], 21⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433234 18874368 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1170 (mod 16384): B = 1347922 (mod 18874368), clock 21, endpoint 341579 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨1347922, 18874368⟩, 21, [], 21⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1347922 18874368 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1574 (mod 16384): B = 1813330 (mod 18874368), clock 21, endpoint 153173 + 1594323 z. -/
def route2 : Chain :=
  ⟨⟨1813330, 18874368⟩, 21, [], 21⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1813330 18874368 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1606 (mod 16384): B = 1850194 (mod 18874368), clock 21, endpoint 156287 + 1594323 z. -/
def route3 : Chain :=
  ⟨⟨1850194, 18874368⟩, 21, [], 21⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1850194 18874368 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1912 (mod 16384): B = 2202706 (mod 18874368), clock 21, endpoint 558191 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨2202706, 18874368⟩, 21, [], 21⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2202706 18874368 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2639 (mod 16384): B = 3040210 (mod 18874368), clock 21, endpoint 256808 + 1594323 z. -/
def route5 : Chain :=
  ⟨⟨3040210, 18874368⟩, 21, [], 21⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3040210 18874368 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2733 (mod 16384): B = 3148498 (mod 18874368), clock 21, endpoint 88652 + 531441 z. -/
def route6 : Chain :=
  ⟨⟨3148498, 18874368⟩, 21, [], 21⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3148498 18874368 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3301 (mod 16384): B = 3802834 (mod 18874368), clock 21, endpoint 321227 + 1594323 z. -/
def route7 : Chain :=
  ⟨⟨3802834, 18874368⟩, 21, [], 21⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3802834 18874368 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3475 (mod 16384): B = 4003282 (mod 18874368), clock 21, endpoint 338159 + 1594323 z. -/
def route8 : Chain :=
  ⟨⟨4003282, 18874368⟩, 21, [], 21⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4003282 18874368 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3630 (mod 16384): B = 4181842 (mod 18874368), clock 21, endpoint 1059725 + 4782969 z. -/
def route9 : Chain :=
  ⟨⟨4181842, 18874368⟩, 21, [], 21⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4181842 18874368 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4343 (mod 16384): B = 5003218 (mod 18874368), clock 21, endpoint 422624 + 1594323 z. -/
def route10 : Chain :=
  ⟨⟨5003218, 18874368⟩, 21, [], 21⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5003218 18874368 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5011 (mod 16384): B = 5772754 (mod 18874368), clock 21, endpoint 1462880 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨5772754, 18874368⟩, 21, [], 21⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5772754 18874368 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 5783 (mod 16384): B = 6662098 (mod 18874368), clock 21, endpoint 1688249 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨6662098, 18874368⟩, 21, [], 21⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6662098 18874368 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5887 (mod 16384): B = 6781906 (mod 18874368), clock 21, endpoint 572870 + 1594323 z. -/
def route13 : Chain :=
  ⟨⟨6781906, 18874368⟩, 21, [], 21⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6781906 18874368 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5935 (mod 16384): B = 6837202 (mod 18874368), clock 21, endpoint 577541 + 1594323 z. -/
def route14 : Chain :=
  ⟨⟨6837202, 18874368⟩, 21, [], 21⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6837202 18874368 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6015 (mod 16384): B = 6929362 (mod 18874368), clock 21, endpoint 585326 + 1594323 z. -/
def route15 : Chain :=
  ⟨⟨6929362, 18874368⟩, 21, [], 21⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6929362 18874368 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6174 (mod 16384): B = 7112530 (mod 18874368), clock 21, endpoint 1802393 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨7112530, 18874368⟩, 21, [], 21⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7112530 18874368 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6366 (mod 16384): B = 7333714 (mod 18874368), clock 21, endpoint 5575331 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨7333714, 18874368⟩, 21, [], 21⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7333714 18874368 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6526 (mod 16384): B = 7518034 (mod 18874368), clock 21, endpoint 635051 + 1594323 z. -/
def route18 : Chain :=
  ⟨⟨7518034, 18874368⟩, 21, [], 21⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7518034 18874368 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7207 (mod 16384): B = 8302546 (mod 18874368), clock 21, endpoint 2103956 + 4782969 z. -/
def route19 : Chain :=
  ⟨⟨8302546, 18874368⟩, 21, [], 21⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8302546 18874368 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7383 (mod 16384): B = 8505298 (mod 18874368), clock 21, endpoint 6466007 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨8505298, 18874368⟩, 21, [], 21⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8505298 18874368 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7399 (mod 16384): B = 8523730 (mod 18874368), clock 21, endpoint 6480020 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨8523730, 18874368⟩, 21, [], 21⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8523730 18874368 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 7471 (mod 16384): B = 8606674 (mod 18874368), clock 21, endpoint 2181026 + 4782969 z. -/
def route22 : Chain :=
  ⟨⟨8606674, 18874368⟩, 21, [], 21⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8606674 18874368 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 7559 (mod 16384): B = 8708050 (mod 18874368), clock 21, endpoint 735572 + 1594323 z. -/
def route23 : Chain :=
  ⟨⟨8708050, 18874368⟩, 21, [], 21⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8708050 18874368 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 7749 (mod 16384): B = 8926930 (mod 18874368), clock 21, endpoint 251354 + 531441 z. -/
def route24 : Chain :=
  ⟨⟨8926930, 18874368⟩, 21, [], 21⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8926930 18874368 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 7921 (mod 16384): B = 9125074 (mod 18874368), clock 21, endpoint 770798 + 1594323 z. -/
def route25 : Chain :=
  ⟨⟨9125074, 18874368⟩, 21, [], 21⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9125074 18874368 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 8030 (mod 16384): B = 9250642 (mod 18874368), clock 21, endpoint 2344214 + 4782969 z. -/
def route26 : Chain :=
  ⟨⟨9250642, 18874368⟩, 21, [], 21⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9250642 18874368 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 8062 (mod 16384): B = 9287506 (mod 18874368), clock 21, endpoint 2353556 + 4782969 z. -/
def route27 : Chain :=
  ⟨⟨9287506, 18874368⟩, 21, [], 21⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9287506 18874368 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 9063 (mod 16384): B = 10440658 (mod 18874368), clock 21, endpoint 2645777 + 4782969 z. -/
def route28 : Chain :=
  ⟨⟨10440658, 18874368⟩, 21, [], 21⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10440658 18874368 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 9095 (mod 16384): B = 10477522 (mod 18874368), clock 21, endpoint 2655119 + 4782969 z. -/
def route29 : Chain :=
  ⟨⟨10477522, 18874368⟩, 21, [], 21⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10477522 18874368 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 10258 (mod 16384): B = 11817298 (mod 18874368), clock 21, endpoint 2994632 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨11817298, 18874368⟩, 21, [], 21⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11817298 18874368 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 10419 (mod 16384): B = 12002770 (mod 18874368), clock 21, endpoint 3041633 + 4782969 z. -/
def route31 : Chain :=
  ⟨⟨12002770, 18874368⟩, 21, [], 21⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12002770 18874368 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 10949 (mod 16384): B = 12613330 (mod 18874368), clock 21, endpoint 355151 + 531441 z. -/
def route32 : Chain :=
  ⟨⟨12613330, 18874368⟩, 21, [], 21⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12613330 18874368 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 11223 (mod 16384): B = 12928978 (mod 18874368), clock 21, endpoint 3276344 + 4782969 z. -/
def route33 : Chain :=
  ⟨⟨12928978, 18874368⟩, 21, [], 21⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12928978 18874368 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 12165 (mod 16384): B = 14014162 (mod 18874368), clock 21, endpoint 1183781 + 1594323 z. -/
def route34 : Chain :=
  ⟨⟨14014162, 18874368⟩, 21, [], 21⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14014162 18874368 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 12357 (mod 16384): B = 14235346 (mod 18874368), clock 21, endpoint 1202465 + 1594323 z. -/
def route35 : Chain :=
  ⟨⟨14235346, 18874368⟩, 21, [], 21⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14235346 18874368 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 12718 (mod 16384): B = 14651218 (mod 18874368), clock 21, endpoint 3712778 + 4782969 z. -/
def route36 : Chain :=
  ⟨⟨14651218, 18874368⟩, 21, [], 21⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14651218 18874368 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 13267 (mod 16384): B = 15283666 (mod 18874368), clock 21, endpoint 1291016 + 1594323 z. -/
def route37 : Chain :=
  ⟨⟨15283666, 18874368⟩, 21, [], 21⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15283666 18874368 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 13395 (mod 16384): B = 15431122 (mod 18874368), clock 21, endpoint 1303472 + 1594323 z. -/
def route38 : Chain :=
  ⟨⟨15431122, 18874368⟩, 21, [], 21⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15431122 18874368 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 13470 (mod 16384): B = 15517522 (mod 18874368), clock 21, endpoint 3932309 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨15517522, 18874368⟩, 21, [], 21⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15517522 18874368 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 13929 (mod 16384): B = 16046290 (mod 18874368), clock 21, endpoint 1355435 + 1594323 z. -/
def route40 : Chain :=
  ⟨⟨16046290, 18874368⟩, 21, [], 21⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16046290 18874368 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 14103 (mod 16384): B = 16246738 (mod 18874368), clock 21, endpoint 1372367 + 1594323 z. -/
def route41 : Chain :=
  ⟨⟨16246738, 18874368⟩, 21, [], 21⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16246738 18874368 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 14503 (mod 16384): B = 16707538 (mod 18874368), clock 21, endpoint 4233872 + 4782969 z. -/
def route42 : Chain :=
  ⟨⟨16707538, 18874368⟩, 21, [], 21⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16707538 18874368 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 15727 (mod 16384): B = 18117586 (mod 18874368), clock 21, endpoint 1530398 + 1594323 z. -/
def route43 : Chain :=
  ⟨⟨18117586, 18874368⟩, 21, [], 21⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18117586 18874368 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 15855 (mod 16384): B = 18265042 (mod 18874368), clock 21, endpoint 1542854 + 1594323 z. -/
def route44 : Chain :=
  ⟨⟨18265042, 18874368⟩, 21, [], 21⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18265042 18874368 :=
  path (face J) hinv route44 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth14
