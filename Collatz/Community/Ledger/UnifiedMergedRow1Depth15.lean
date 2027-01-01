import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 15: ninety-eight merged classes

Row (2,1) is `B = 82 + 1152 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately
(UnifiedMergedRow1, UnifiedMergedRow1Depth13, UnifiedMergedRow1Depth14);
these are the minimal equal-clock merged classes at depth 15:
n = 142, 247, 310, 430, 997, 1791, 1919, 2215, 3303, 3463, 3825, 4755, 4920, 5266, 5543, 6008, 6227, 6711, 6983, 7215, 7726, 7806, 8687, 8855, 9171, 9299, 9879, 9982, 10270, 11222, 11477, 11541, 11631, 11759, 11903, 12135, 12586, 12613, 12639, 13159, 13191, 13656, 13795, 13862, 13894, 14515, 14789, 15045, 15183, 15383, 15464, 15589, 15763, 17566, 17727, 17843, 18040, 18223, 18434, 18547, 18654, 18814, 19283, 19671, 20019, 20216, 20894, 21381, 21743, 22007, 22334, 23213, 24453, 24645, 25223, 25491, 26066, 26217, 26376, 26391, 27399, 27486, 27687, 27951, 28229, 28468, 28510, 28526, 28542, 28639, 28810, 29048, 30450, 30534, 30738, 31311, 31615, 31703 mod 32768.
Arms `B` and `9B-1` meet at equal clock 22, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 98/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from mali's
largest paid row-1 class `n = 121 (mod 512)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 142 (mod 32768): B = 163666 (mod 37748736), clock 22, endpoint 20738 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨163666, 37748736⟩, 22, [], 22⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163666 37748736 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 247 (mod 32768): B = 284626 (mod 37748736), clock 22, endpoint 36065 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨284626, 37748736⟩, 22, [], 22⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 284626 37748736 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 310 (mod 32768): B = 357202 (mod 37748736), clock 22, endpoint 45260 + 4782969 z. -/
def route2 : Chain :=
  ⟨⟨357202, 37748736⟩, 22, [], 22⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357202 37748736 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 430 (mod 32768): B = 495442 (mod 37748736), clock 22, endpoint 188327 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨495442, 37748736⟩, 22, [], 22⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 495442 37748736 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 997 (mod 32768): B = 1148626 (mod 37748736), clock 22, endpoint 145538 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨1148626, 37748736⟩, 22, [], 22⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1148626 37748736 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1791 (mod 32768): B = 2063314 (mod 37748736), clock 22, endpoint 261434 + 4782969 z. -/
def route5 : Chain :=
  ⟨⟨2063314, 37748736⟩, 22, [], 22⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2063314 37748736 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1919 (mod 32768): B = 2210770 (mod 37748736), clock 22, endpoint 280118 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨2210770, 37748736⟩, 22, [], 22⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210770 37748736 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2215 (mod 32768): B = 2551762 (mod 37748736), clock 22, endpoint 969968 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨2551762, 37748736⟩, 22, [], 22⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551762 37748736 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3303 (mod 32768): B = 3805138 (mod 37748736), clock 22, endpoint 4339190 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨3805138, 37748736⟩, 22, [], 22⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3805138 37748736 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3463 (mod 32768): B = 3989458 (mod 37748736), clock 22, endpoint 505487 + 4782969 z. -/
def route9 : Chain :=
  ⟨⟨3989458, 37748736⟩, 22, [], 22⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3989458 37748736 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3825 (mod 32768): B = 4406482 (mod 37748736), clock 22, endpoint 558326 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨4406482, 37748736⟩, 22, [], 22⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4406482 37748736 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4755 (mod 32768): B = 5477842 (mod 37748736), clock 22, endpoint 694073 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨5477842, 37748736⟩, 22, [], 22⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5477842 37748736 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4920 (mod 32768): B = 5667922 (mod 37748736), clock 22, endpoint 718157 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨5667922, 37748736⟩, 22, [], 22⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5667922 37748736 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5266 (mod 32768): B = 6066514 (mod 37748736), clock 22, endpoint 2305982 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨6066514, 37748736⟩, 22, [], 22⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6066514 37748736 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5543 (mod 32768): B = 6385618 (mod 37748736), clock 22, endpoint 809093 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨6385618, 37748736⟩, 22, [], 22⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6385618 37748736 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6008 (mod 32768): B = 6921298 (mod 37748736), clock 22, endpoint 2630900 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨6921298, 37748736⟩, 22, [], 22⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6921298 37748736 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 6227 (mod 32768): B = 7173586 (mod 37748736), clock 22, endpoint 302978 + 1594323 z. -/
def route16 : Chain :=
  ⟨⟨7173586, 37748736⟩, 22, [], 22⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7173586 37748736 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 6711 (mod 32768): B = 7731154 (mod 37748736), clock 22, endpoint 979580 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨7731154, 37748736⟩, 22, [], 22⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7731154 37748736 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6983 (mod 32768): B = 8044498 (mod 37748736), clock 22, endpoint 339761 + 1594323 z. -/
def route18 : Chain :=
  ⟨⟨8044498, 37748736⟩, 22, [], 22⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8044498 37748736 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7215 (mod 32768): B = 8311762 (mod 37748736), clock 22, endpoint 1053146 + 4782969 z. -/
def route19 : Chain :=
  ⟨⟨8311762, 37748736⟩, 22, [], 22⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8311762 37748736 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7726 (mod 32768): B = 8900434 (mod 37748736), clock 22, endpoint 3383201 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨8900434, 37748736⟩, 22, [], 22⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8900434 37748736 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 7806 (mod 32768): B = 8992594 (mod 37748736), clock 22, endpoint 1139411 + 4782969 z. -/
def route21 : Chain :=
  ⟨⟨8992594, 37748736⟩, 22, [], 22⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8992594 37748736 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 8687 (mod 32768): B = 10007506 (mod 37748736), clock 22, endpoint 422669 + 1594323 z. -/
def route22 : Chain :=
  ⟨⟨10007506, 37748736⟩, 22, [], 22⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10007506 37748736 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 8855 (mod 32768): B = 10201042 (mod 37748736), clock 22, endpoint 1292528 + 4782969 z. -/
def route23 : Chain :=
  ⟨⟨10201042, 37748736⟩, 22, [], 22⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10201042 37748736 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 9171 (mod 32768): B = 10565074 (mod 37748736), clock 22, endpoint 1338653 + 4782969 z. -/
def route24 : Chain :=
  ⟨⟨10565074, 37748736⟩, 22, [], 22⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10565074 37748736 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 9299 (mod 32768): B = 10712530 (mod 37748736), clock 22, endpoint 1357337 + 4782969 z. -/
def route25 : Chain :=
  ⟨⟨10712530, 37748736⟩, 22, [], 22⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10712530 37748736 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 9879 (mod 32768): B = 11380690 (mod 37748736), clock 22, endpoint 4325987 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨11380690, 37748736⟩, 22, [], 22⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11380690 37748736 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 9982 (mod 32768): B = 11499346 (mod 37748736), clock 22, endpoint 1457030 + 4782969 z. -/
def route27 : Chain :=
  ⟨⟨11499346, 37748736⟩, 22, [], 22⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11499346 37748736 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 10270 (mod 32768): B = 11831122 (mod 37748736), clock 22, endpoint 4497203 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨11831122, 37748736⟩, 22, [], 22⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11831122 37748736 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 11222 (mod 32768): B = 12927826 (mod 37748736), clock 22, endpoint 1638026 + 4782969 z. -/
def route29 : Chain :=
  ⟨⟨12927826, 37748736⟩, 22, [], 22⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12927826 37748736 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 11477 (mod 32768): B = 13221586 (mod 37748736), clock 22, endpoint 558416 + 1594323 z. -/
def route30 : Chain :=
  ⟨⟨13221586, 37748736⟩, 22, [], 22⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13221586 37748736 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 11541 (mod 32768): B = 13295314 (mod 37748736), clock 22, endpoint 561530 + 1594323 z. -/
def route31 : Chain :=
  ⟨⟨13295314, 37748736⟩, 22, [], 22⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13295314 37748736 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 11631 (mod 32768): B = 13398994 (mod 37748736), clock 22, endpoint 1697726 + 4782969 z. -/
def route32 : Chain :=
  ⟨⟨13398994, 37748736⟩, 22, [], 22⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13398994 37748736 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 11759 (mod 32768): B = 13546450 (mod 37748736), clock 22, endpoint 1716410 + 4782969 z. -/
def route33 : Chain :=
  ⟨⟨13546450, 37748736⟩, 22, [], 22⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13546450 37748736 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 11903 (mod 32768): B = 13712338 (mod 37748736), clock 22, endpoint 579143 + 1594323 z. -/
def route34 : Chain :=
  ⟨⟨13712338, 37748736⟩, 22, [], 22⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13712338 37748736 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 12135 (mod 32768): B = 13979602 (mod 37748736), clock 22, endpoint 1771292 + 4782969 z. -/
def route35 : Chain :=
  ⟨⟨13979602, 37748736⟩, 22, [], 22⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13979602 37748736 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 12586 (mod 32768): B = 14499154 (mod 37748736), clock 22, endpoint 5511365 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨14499154, 37748736⟩, 22, [], 22⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14499154 37748736 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 12613 (mod 32768): B = 14530258 (mod 37748736), clock 22, endpoint 204563 + 531441 z. -/
def route37 : Chain :=
  ⟨⟨14530258, 37748736⟩, 22, [], 22⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14530258 37748736 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 12639 (mod 32768): B = 14560210 (mod 37748736), clock 22, endpoint 1844858 + 4782969 z. -/
def route38 : Chain :=
  ⟨⟨14560210, 37748736⟩, 22, [], 22⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14560210 37748736 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 13159 (mod 32768): B = 15159250 (mod 37748736), clock 22, endpoint 5762279 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨15159250, 37748736⟩, 22, [], 22⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15159250 37748736 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 13191 (mod 32768): B = 15196114 (mod 37748736), clock 22, endpoint 5776292 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨15196114, 37748736⟩, 22, [], 22⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15196114 37748736 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 13656 (mod 32768): B = 15731794 (mod 37748736), clock 22, endpoint 1993304 + 4782969 z. -/
def route41 : Chain :=
  ⟨⟨15731794, 37748736⟩, 22, [], 22⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15731794 37748736 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 13795 (mod 32768): B = 15891922 (mod 37748736), clock 22, endpoint 223733 + 531441 z. -/
def route42 : Chain :=
  ⟨⟨15891922, 37748736⟩, 22, [], 22⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15891922 37748736 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 13862 (mod 32768): B = 15969106 (mod 37748736), clock 22, endpoint 2023373 + 4782969 z. -/
def route43 : Chain :=
  ⟨⟨15969106, 37748736⟩, 22, [], 22⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15969106 37748736 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 13894 (mod 32768): B = 16005970 (mod 37748736), clock 22, endpoint 2028044 + 4782969 z. -/
def route44 : Chain :=
  ⟨⟨16005970, 37748736⟩, 22, [], 22⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16005970 37748736 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 14515 (mod 32768): B = 16721362 (mod 37748736), clock 22, endpoint 6356063 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨16721362, 37748736⟩, 22, [], 22⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16721362 37748736 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 14789 (mod 32768): B = 17037010 (mod 37748736), clock 22, endpoint 719561 + 1594323 z. -/
def route46 : Chain :=
  ⟨⟨17037010, 37748736⟩, 22, [], 22⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17037010 37748736 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 15045 (mod 32768): B = 17331922 (mod 37748736), clock 22, endpoint 732017 + 1594323 z. -/
def route47 : Chain :=
  ⟨⟨17331922, 37748736⟩, 22, [], 22⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17331922 37748736 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 15183 (mod 32768): B = 17490898 (mod 37748736), clock 22, endpoint 738731 + 1594323 z. -/
def route48 : Chain :=
  ⟨⟨17490898, 37748736⟩, 22, [], 22⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17490898 37748736 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 15383 (mod 32768): B = 17721298 (mod 37748736), clock 22, endpoint 2245385 + 4782969 z. -/
def route49 : Chain :=
  ⟨⟨17721298, 37748736⟩, 22, [], 22⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17721298 37748736 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 15464 (mod 32768): B = 17814610 (mod 37748736), clock 22, endpoint 2257208 + 4782969 z. -/
def route50 : Chain :=
  ⟨⟨17814610, 37748736⟩, 22, [], 22⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17814610 37748736 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 15589 (mod 32768): B = 17958610 (mod 37748736), clock 22, endpoint 2275454 + 4782969 z. -/
def route51 : Chain :=
  ⟨⟨17958610, 37748736⟩, 22, [], 22⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17958610 37748736 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 15763 (mod 32768): B = 18159058 (mod 37748736), clock 22, endpoint 2300852 + 4782969 z. -/
def route52 : Chain :=
  ⟨⟨18159058, 37748736⟩, 22, [], 22⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18159058 37748736 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 17566 (mod 32768): B = 20236114 (mod 37748736), clock 22, endpoint 7692077 + 14348907 z. -/
def route53 : Chain :=
  ⟨⟨20236114, 37748736⟩, 22, [], 22⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20236114 37748736 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 17727 (mod 32768): B = 20421586 (mod 37748736), clock 22, endpoint 2587526 + 4782969 z. -/
def route54 : Chain :=
  ⟨⟨20421586, 37748736⟩, 22, [], 22⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20421586 37748736 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 17843 (mod 32768): B = 20555218 (mod 37748736), clock 22, endpoint 2604458 + 4782969 z. -/
def route55 : Chain :=
  ⟨⟨20555218, 37748736⟩, 22, [], 22⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20555218 37748736 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 18040 (mod 32768): B = 20782162 (mod 37748736), clock 22, endpoint 2633213 + 4782969 z. -/
def route56 : Chain :=
  ⟨⟨20782162, 37748736⟩, 22, [], 22⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20782162 37748736 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 18223 (mod 32768): B = 20992978 (mod 37748736), clock 22, endpoint 2659925 + 4782969 z. -/
def route57 : Chain :=
  ⟨⟨20992978, 37748736⟩, 22, [], 22⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20992978 37748736 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 18434 (mod 32768): B = 21236050 (mod 37748736), clock 22, endpoint 2690723 + 4782969 z. -/
def route58 : Chain :=
  ⟨⟨21236050, 37748736⟩, 22, [], 22⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21236050 37748736 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 18547 (mod 32768): B = 21366226 (mod 37748736), clock 22, endpoint 2707217 + 4782969 z. -/
def route59 : Chain :=
  ⟨⟨21366226, 37748736⟩, 22, [], 22⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21366226 37748736 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 18654 (mod 32768): B = 21489490 (mod 37748736), clock 22, endpoint 24505517 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨21489490, 37748736⟩, 22, [], 22⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21489490 37748736 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 18814 (mod 32768): B = 21673810 (mod 37748736), clock 22, endpoint 2746190 + 4782969 z. -/
def route61 : Chain :=
  ⟨⟨21673810, 37748736⟩, 22, [], 22⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21673810 37748736 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 19283 (mod 32768): B = 22214098 (mod 37748736), clock 22, endpoint 938216 + 1594323 z. -/
def route62 : Chain :=
  ⟨⟨22214098, 37748736⟩, 22, [], 22⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22214098 37748736 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 19671 (mod 32768): B = 22661074 (mod 37748736), clock 22, endpoint 25841531 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨22661074, 37748736⟩, 22, [], 22⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22661074 37748736 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 20019 (mod 32768): B = 23061970 (mod 37748736), clock 22, endpoint 2922077 + 4782969 z. -/
def route64 : Chain :=
  ⟨⟨23061970, 37748736⟩, 22, [], 22⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23061970 37748736 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 20216 (mod 32768): B = 23288914 (mod 37748736), clock 22, endpoint 2950832 + 4782969 z. -/
def route65 : Chain :=
  ⟨⟨23288914, 37748736⟩, 22, [], 22⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23288914 37748736 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 20894 (mod 32768): B = 24069970 (mod 37748736), clock 22, endpoint 3049796 + 4782969 z. -/
def route66 : Chain :=
  ⟨⟨24069970, 37748736⟩, 22, [], 22⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24069970 37748736 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 21381 (mod 32768): B = 24630994 (mod 37748736), clock 22, endpoint 1040294 + 1594323 z. -/
def route67 : Chain :=
  ⟨⟨24630994, 37748736⟩, 22, [], 22⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24630994 37748736 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 21743 (mod 32768): B = 25048018 (mod 37748736), clock 22, endpoint 1057907 + 1594323 z. -/
def route68 : Chain :=
  ⟨⟨25048018, 37748736⟩, 22, [], 22⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25048018 37748736 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 22007 (mod 32768): B = 25352146 (mod 37748736), clock 22, endpoint 3212255 + 4782969 z. -/
def route69 : Chain :=
  ⟨⟨25352146, 37748736⟩, 22, [], 22⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25352146 37748736 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 22334 (mod 32768): B = 25728850 (mod 37748736), clock 22, endpoint 1086662 + 1594323 z. -/
def route70 : Chain :=
  ⟨⟨25728850, 37748736⟩, 22, [], 22⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25728850 37748736 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 23213 (mod 32768): B = 26741458 (mod 37748736), clock 22, endpoint 1129430 + 1594323 z. -/
def route71 : Chain :=
  ⟨⟨26741458, 37748736⟩, 22, [], 22⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26741458 37748736 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 24453 (mod 32768): B = 28169938 (mod 37748736), clock 22, endpoint 3569285 + 4782969 z. -/
def route72 : Chain :=
  ⟨⟨28169938, 37748736⟩, 22, [], 22⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28169938 37748736 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 24645 (mod 32768): B = 28391122 (mod 37748736), clock 22, endpoint 3597311 + 4782969 z. -/
def route73 : Chain :=
  ⟨⟨28391122, 37748736⟩, 22, [], 22⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28391122 37748736 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 25223 (mod 32768): B = 29056978 (mod 37748736), clock 22, endpoint 3681677 + 4782969 z. -/
def route74 : Chain :=
  ⟨⟨29056978, 37748736⟩, 22, [], 22⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29056978 37748736 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 25491 (mod 32768): B = 29365714 (mod 37748736), clock 22, endpoint 11162387 + 14348907 z. -/
def route75 : Chain :=
  ⟨⟨29365714, 37748736⟩, 22, [], 22⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29365714 37748736 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 26066 (mod 32768): B = 30028114 (mod 37748736), clock 22, endpoint 3804725 + 4782969 z. -/
def route76 : Chain :=
  ⟨⟨30028114, 37748736⟩, 22, [], 22⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30028114 37748736 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 26217 (mod 32768): B = 30202066 (mod 37748736), clock 22, endpoint 3826766 + 4782969 z. -/
def route77 : Chain :=
  ⟨⟨30202066, 37748736⟩, 22, [], 22⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30202066 37748736 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 26376 (mod 32768): B = 30385234 (mod 37748736), clock 22, endpoint 3849974 + 4782969 z. -/
def route78 : Chain :=
  ⟨⟨30385234, 37748736⟩, 22, [], 22⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30385234 37748736 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 26391 (mod 32768): B = 30402514 (mod 37748736), clock 22, endpoint 3852164 + 4782969 z. -/
def route79 : Chain :=
  ⟨⟨30402514, 37748736⟩, 22, [], 22⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30402514 37748736 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 27399 (mod 32768): B = 31563730 (mod 37748736), clock 22, endpoint 3999296 + 4782969 z. -/
def route80 : Chain :=
  ⟨⟨31563730, 37748736⟩, 22, [], 22⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31563730 37748736 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 27486 (mod 32768): B = 31663954 (mod 37748736), clock 22, endpoint 4011995 + 4782969 z. -/
def route81 : Chain :=
  ⟨⟨31663954, 37748736⟩, 22, [], 22⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31663954 37748736 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 27687 (mod 32768): B = 31895506 (mod 37748736), clock 22, endpoint 12124001 + 14348907 z. -/
def route82 : Chain :=
  ⟨⟨31895506, 37748736⟩, 22, [], 22⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31895506 37748736 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 27951 (mod 32768): B = 32199634 (mod 37748736), clock 22, endpoint 12239606 + 14348907 z. -/
def route83 : Chain :=
  ⟨⟨32199634, 37748736⟩, 22, [], 22⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32199634 37748736 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 28229 (mod 32768): B = 32519890 (mod 37748736), clock 22, endpoint 1373483 + 1594323 z. -/
def route84 : Chain :=
  ⟨⟨32519890, 37748736⟩, 22, [], 22⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32519890 37748736 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 28468 (mod 32768): B = 32795218 (mod 37748736), clock 22, endpoint 1385111 + 1594323 z. -/
def route85 : Chain :=
  ⟨⟨32795218, 37748736⟩, 22, [], 22⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32795218 37748736 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 28510 (mod 32768): B = 32843602 (mod 37748736), clock 22, endpoint 12484388 + 14348907 z. -/
def route86 : Chain :=
  ⟨⟨32843602, 37748736⟩, 22, [], 22⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32843602 37748736 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 28526 (mod 32768): B = 32862034 (mod 37748736), clock 22, endpoint 4163798 + 4782969 z. -/
def route87 : Chain :=
  ⟨⟨32862034, 37748736⟩, 22, [], 22⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32862034 37748736 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 28542 (mod 32768): B = 32880466 (mod 37748736), clock 22, endpoint 12498401 + 14348907 z. -/
def route88 : Chain :=
  ⟨⟨32880466, 37748736⟩, 22, [], 22⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32880466 37748736 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 28639 (mod 32768): B = 32992210 (mod 37748736), clock 22, endpoint 4180292 + 4782969 z. -/
def route89 : Chain :=
  ⟨⟨32992210, 37748736⟩, 22, [], 22⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32992210 37748736 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 28810 (mod 32768): B = 33189202 (mod 37748736), clock 22, endpoint 4205252 + 4782969 z. -/
def route90 : Chain :=
  ⟨⟨33189202, 37748736⟩, 22, [], 22⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33189202 37748736 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 29048 (mod 32768): B = 33463378 (mod 37748736), clock 22, endpoint 4239992 + 4782969 z. -/
def route91 : Chain :=
  ⟨⟨33463378, 37748736⟩, 22, [], 22⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33463378 37748736 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 30450 (mod 32768): B = 35078482 (mod 37748736), clock 22, endpoint 4444634 + 4782969 z. -/
def route92 : Chain :=
  ⟨⟨35078482, 37748736⟩, 22, [], 22⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35078482 37748736 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 30534 (mod 32768): B = 35175250 (mod 37748736), clock 22, endpoint 1485632 + 1594323 z. -/
def route93 : Chain :=
  ⟨⟨35175250, 37748736⟩, 22, [], 22⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35175250 37748736 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 30738 (mod 32768): B = 35410258 (mod 37748736), clock 22, endpoint 13460015 + 14348907 z. -/
def route94 : Chain :=
  ⟨⟨35410258, 37748736⟩, 22, [], 22⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35410258 37748736 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 31311 (mod 32768): B = 36070354 (mod 37748736), clock 22, endpoint 4570310 + 4782969 z. -/
def route95 : Chain :=
  ⟨⟨36070354, 37748736⟩, 22, [], 22⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36070354 37748736 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 31615 (mod 32768): B = 36420562 (mod 37748736), clock 22, endpoint 1538228 + 1594323 z. -/
def route96 : Chain :=
  ⟨⟨36420562, 37748736⟩, 22, [], 22⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36420562 37748736 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 31703 (mod 32768): B = 36521938 (mod 37748736), clock 22, endpoint 13882583 + 14348907 z. -/
def route97 : Chain :=
  ⟨⟨36521938, 37748736⟩, 22, [], 22⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36521938 37748736 :=
  path (face J) hinv route97 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth15
