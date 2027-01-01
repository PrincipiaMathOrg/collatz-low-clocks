import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8) depth 12: twenty-three merged classes

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Each class is `n = r (mod 4096)` with r in {42, 46, 174, 227, 509, 714, 775, 869, 986, 1227, 2226, 2238, 2277, 3227, 3258, 3463, 3645, 3715, 3781, 3850, 3854, 3933, 3959}, arms `B` and
`9B-1` meet at equal clock 26, no helpers, empty-hop chain pays at
Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 23/4096 of row parameter,
pairwise disjoint, disjoint from depth<=11 classes formalized
separately (UnifiedMergedRow8 / UnifiedMergedRow8Deep, including
vadymshvydun's landed depth-2 class). No completeness claim vs mali
splitting; ternary/largest-class overlap not computed. Rest of row,
both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 42 (mod 4096): B = 6213394 (mod 603979776), clock 26, endpoint 49205 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨6213394, 603979776⟩, 26, [], 26⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6213394 603979776 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 46 (mod 4096): B = 6803218 (mod 603979776), clock 26, endpoint 53876 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨6803218, 603979776⟩, 26, [], 26⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6803218 603979776 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 174 (mod 4096): B = 25677586 (mod 603979776), clock 26, endpoint 610031 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨25677586, 603979776⟩, 26, [], 26⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25677586 603979776 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 227 (mod 4096): B = 33492754 (mod 603979776), clock 26, endpoint 2387090 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨33492754, 603979776⟩, 26, [], 26⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33492754 603979776 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 509 (mod 4096): B = 75075346 (mod 603979776), clock 26, endpoint 1783586 + 14348907 z. -/
def route4 : Chain :=
  ⟨⟨75075346, 603979776⟩, 26, [], 26⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75075346 603979776 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 714 (mod 4096): B = 105303826 (mod 603979776), clock 26, endpoint 2501732 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨105303826, 603979776⟩, 26, [], 26⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105303826 603979776 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 775 (mod 4096): B = 114298642 (mod 603979776), clock 26, endpoint 8146271 + 43046721 z. -/
def route6 : Chain :=
  ⟨⟨114298642, 603979776⟩, 26, [], 26⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114298642 603979776 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 869 (mod 4096): B = 128159506 (mod 603979776), clock 26, endpoint 3044720 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨128159506, 603979776⟩, 26, [], 26⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128159506 603979776 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 986 (mod 4096): B = 145411858 (mod 603979776), clock 26, endpoint 3454589 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨145411858, 603979776⟩, 26, [], 26⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145411858 603979776 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1227 (mod 4096): B = 180948754 (mod 603979776), clock 26, endpoint 12896543 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨180948754, 603979776⟩, 26, [], 26⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180948754 603979776 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2226 (mod 4096): B = 328257298 (mod 603979776), clock 26, endpoint 2599499 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨328257298, 603979776⟩, 26, [], 26⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328257298 603979776 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2238 (mod 4096): B = 330026770 (mod 603979776), clock 26, endpoint 2613512 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨330026770, 603979776⟩, 26, [], 26⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 330026770 603979776 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2277 (mod 4096): B = 335777554 (mod 603979776), clock 26, endpoint 23931470 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨335777554, 603979776⟩, 26, [], 26⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 335777554 603979776 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3227 (mod 4096): B = 475860754 (mod 603979776), clock 26, endpoint 2747151389 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨475860754, 603979776⟩, 26, [], 26⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475860754 603979776 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3258 (mod 4096): B = 480431890 (mod 603979776), clock 26, endpoint 11413748 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨480431890, 603979776⟩, 26, [], 26⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 480431890 603979776 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3463 (mod 4096): B = 510660370 (mod 603979776), clock 26, endpoint 12131894 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨510660370, 603979776⟩, 26, [], 26⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510660370 603979776 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3645 (mod 4096): B = 537497362 (mod 603979776), clock 26, endpoint 38308403 + 43046721 z. -/
def route16 : Chain :=
  ⟨⟨537497362, 603979776⟩, 26, [], 26⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537497362 603979776 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3715 (mod 4096): B = 547819282 (mod 603979776), clock 26, endpoint 39044063 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨547819282, 603979776⟩, 26, [], 26⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547819282 603979776 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3781 (mod 4096): B = 557551378 (mod 603979776), clock 26, endpoint 13245896 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨557551378, 603979776⟩, 26, [], 26⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 557551378 603979776 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3850 (mod 4096): B = 567725842 (mod 603979776), clock 26, endpoint 40462841 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨567725842, 603979776⟩, 26, [], 26⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567725842 603979776 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3854 (mod 4096): B = 568315666 (mod 603979776), clock 26, endpoint 40504880 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨568315666, 603979776⟩, 26, [], 26⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568315666 603979776 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3933 (mod 4096): B = 579964690 (mod 603979776), clock 26, endpoint 4592792 + 4782969 z. -/
def route21 : Chain :=
  ⟨⟨579964690, 603979776⟩, 26, [], 26⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579964690 603979776 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 3959 (mod 4096): B = 583798546 (mod 603979776), clock 26, endpoint 41608370 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨583798546, 603979776⟩, 26, [], 26⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 583798546 603979776 :=
  path (face J) hinv route22 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8Depth12
