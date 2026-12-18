import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 E: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23E
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 1843155 (mod 8388608): B = 2123314642 (mod 9663676416), clock 30, endpoint 28374833 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨2123314642, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2123314642 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1843433 (mod 8388608): B = 2123634898 (mod 9663676416), clock 30, endpoint 85137338 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨2123634898, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2123634898 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1843443 (mod 8388608): B = 2123646418 (mod 9663676416), clock 30, endpoint 255413396 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨2123646418, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2123646418 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1843661 (mod 8388608): B = 2123897554 (mod 9663676416), clock 30, endpoint 85147868 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨2123897554, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2123897554 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1843763 (mod 8388608): B = 2124015058 (mod 9663676416), clock 30, endpoint 28384193 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨2124015058, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2124015058 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1843991 (mod 8388608): B = 2124277714 (mod 9663676416), clock 30, endpoint 28387703 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨2124277714, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2124277714 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1844095 (mod 8388608): B = 2124397522 (mod 9663676416), clock 30, endpoint 28389305 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨2124397522, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2124397522 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1844105 (mod 8388608): B = 2124409042 (mod 9663676416), clock 30, endpoint 28389458 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨2124409042, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2124409042 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1844153 (mod 8388608): B = 2124464338 (mod 9663676416), clock 30, endpoint 85170590 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨2124464338, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2124464338 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1844675 (mod 8388608): B = 2125065682 (mod 9663676416), clock 30, endpoint 28398233 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨2125065682, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125065682 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1845083 (mod 8388608): B = 2125535698 (mod 9663676416), clock 30, endpoint 85213541 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨2125535698, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125535698 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1845122 (mod 8388608): B = 2125580626 (mod 9663676416), clock 30, endpoint 255646025 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨2125580626, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125580626 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1845136 (mod 8388608): B = 2125596754 (mod 9663676416), clock 30, endpoint 85215989 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨2125596754, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125596754 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1845138 (mod 8388608): B = 2125599058 (mod 9663676416), clock 30, endpoint 255648242 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨2125599058, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125599058 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1845143 (mod 8388608): B = 2125604818 (mod 9663676416), clock 30, endpoint 85216313 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨2125604818, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125604818 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1845290 (mod 8388608): B = 2125774162 (mod 9663676416), clock 30, endpoint 255669302 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨2125774162, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2125774162 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1845608 (mod 8388608): B = 2126140498 (mod 9663676416), clock 30, endpoint 767140085 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨2126140498, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126140498 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1845701 (mod 8388608): B = 2126247634 (mod 9663676416), clock 30, endpoint 28414028 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨2126247634, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126247634 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1846056 (mod 8388608): B = 2126656594 (mod 9663676416), clock 30, endpoint 85258478 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨2126656594, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126656594 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1846105 (mod 8388608): B = 2126713042 (mod 9663676416), clock 30, endpoint 255782225 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨2126713042, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2126713042 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1846478 (mod 8388608): B = 2127142738 (mod 9663676416), clock 30, endpoint 255833903 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨2127142738, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127142738 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1846499 (mod 8388608): B = 2127166930 (mod 9663676416), clock 30, endpoint 28426313 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨2127166930, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127166930 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1846592 (mod 8388608): B = 2127274066 (mod 9663676416), clock 30, endpoint 255849698 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨2127274066, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127274066 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 1846727 (mod 8388608): B = 2127429586 (mod 9663676416), clock 30, endpoint 28429823 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨2127429586, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127429586 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 1846776 (mod 8388608): B = 2127486034 (mod 9663676416), clock 30, endpoint 767625572 + 3486784401 z. -/
def route24 : Chain :=
  ⟨⟨2127486034, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127486034 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 1846914 (mod 8388608): B = 2127645010 (mod 9663676416), clock 30, endpoint 255894311 + 1162261467 z. -/
def route25 : Chain :=
  ⟨⟨2127645010, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127645010 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 1846917 (mod 8388608): B = 2127648466 (mod 9663676416), clock 30, endpoint 28432748 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨2127648466, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127648466 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 1847150 (mod 8388608): B = 2127916882 (mod 9663676416), clock 30, endpoint 85309004 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨2127916882, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2127916882 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 1847614 (mod 8388608): B = 2128451410 (mod 9663676416), clock 30, endpoint 85330433 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨2128451410, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128451410 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 1847690 (mod 8388608): B = 2128538962 (mod 9663676416), clock 30, endpoint 85333943 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨2128538962, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128538962 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 1847694 (mod 8388608): B = 2128543570 (mod 9663676416), clock 30, endpoint 256002383 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨2128543570, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128543570 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 1847715 (mod 8388608): B = 2128567762 (mod 9663676416), clock 30, endpoint 256005299 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨2128567762, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128567762 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 1847793 (mod 8388608): B = 2128657618 (mod 9663676416), clock 30, endpoint 256016099 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨2128657618, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128657618 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 1847819 (mod 8388608): B = 2128687570 (mod 9663676416), clock 30, endpoint 85339901 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨2128687570, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128687570 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 1848062 (mod 8388608): B = 2128967506 (mod 9663676416), clock 30, endpoint 85351124 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨2128967506, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2128967506 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 1849000 (mod 8388608): B = 2130048082 (mod 9663676416), clock 30, endpoint 28464815 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨2130048082, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2130048082 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 1849211 (mod 8388608): B = 2130291154 (mod 9663676416), clock 30, endpoint 28468064 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨2130291154, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2130291154 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 1849716 (mod 8388608): B = 2130872914 (mod 9663676416), clock 30, endpoint 256282535 + 1162261467 z. -/
def route37 : Chain :=
  ⟨⟨2130872914, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2130872914 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 1850504 (mod 8388608): B = 2131780690 (mod 9663676416), clock 30, endpoint 256391714 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨2131780690, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2131780690 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 1851202 (mod 8388608): B = 2132584786 (mod 9663676416), clock 30, endpoint 769465271 + 3486784401 z. -/
def route39 : Chain :=
  ⟨⟨2132584786, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2132584786 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 1851736 (mod 8388608): B = 2133199954 (mod 9663676416), clock 30, endpoint 28506935 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨2133199954, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2133199954 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 1852267 (mod 8388608): B = 2133811666 (mod 9663676416), clock 30, endpoint 9505037 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨2133811666, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2133811666 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 1852718 (mod 8388608): B = 2134331218 (mod 9663676416), clock 30, endpoint 770095406 + 3486784401 z. -/
def route42 : Chain :=
  ⟨⟨2134331218, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134331218 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 1853185 (mod 8388608): B = 2134869202 (mod 9663676416), clock 30, endpoint 85587725 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨2134869202, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2134869202 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 1853446 (mod 8388608): B = 2135169874 (mod 9663676416), clock 30, endpoint 28533260 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨2135169874, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2135169874 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 1854211 (mod 8388608): B = 2136051154 (mod 9663676416), clock 30, endpoint 85635110 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨2136051154, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2136051154 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 1854895 (mod 8388608): B = 2136839122 (mod 9663676416), clock 30, endpoint 85666700 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨2136839122, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2136839122 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 1854968 (mod 8388608): B = 2136923218 (mod 9663676416), clock 30, endpoint 257010212 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨2136923218, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2136923218 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 1855006 (mod 8388608): B = 2136966994 (mod 9663676416), clock 30, endpoint 257015477 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨2136966994, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2136966994 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 1855123 (mod 8388608): B = 2137101778 (mod 9663676416), clock 30, endpoint 85677230 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨2137101778, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2137101778 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 1855135 (mod 8388608): B = 2137115602 (mod 9663676416), clock 30, endpoint 257033351 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨2137115602, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2137115602 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 1855234 (mod 8388608): B = 2137229650 (mod 9663676416), clock 30, endpoint 257047067 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨2137229650, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2137229650 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 1855249 (mod 8388608): B = 2137246930 (mod 9663676416), clock 30, endpoint 257049146 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨2137246930, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2137246930 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 1855614 (mod 8388608): B = 2137667410 (mod 9663676416), clock 30, endpoint 257099717 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨2137667410, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2137667410 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 1856015 (mod 8388608): B = 2138129362 (mod 9663676416), clock 30, endpoint 9524270 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨2138129362, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2138129362 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 1856503 (mod 8388608): B = 2138691538 (mod 9663676416), clock 30, endpoint 257222891 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨2138691538, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2138691538 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 1856712 (mod 8388608): B = 2138932306 (mod 9663676416), clock 30, endpoint 85750616 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨2138932306, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2138932306 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 1857281 (mod 8388608): B = 2139587794 (mod 9663676416), clock 30, endpoint 257330684 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨2139587794, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2139587794 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 1857400 (mod 8388608): B = 2139724882 (mod 9663676416), clock 30, endpoint 257347172 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨2139724882, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2139724882 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 1857497 (mod 8388608): B = 2139836626 (mod 9663676416), clock 30, endpoint 9531875 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨2139836626, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2139836626 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 1857519 (mod 8388608): B = 2139861970 (mod 9663676416), clock 30, endpoint 28595963 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨2139861970, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2139861970 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 1857639 (mod 8388608): B = 2140000210 (mod 9663676416), clock 30, endpoint 85793429 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨2140000210, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2140000210 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 1857966 (mod 8388608): B = 2140376914 (mod 9663676416), clock 30, endpoint 85808531 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨2140376914, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2140376914 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 1858358 (mod 8388608): B = 2140828498 (mod 9663676416), clock 30, endpoint 2317319138 + 10460353203 z. -/
def route63 : Chain :=
  ⟨⟨2140828498, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2140828498 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 1858803 (mod 8388608): B = 2141341138 (mod 9663676416), clock 30, endpoint 257541560 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨2141341138, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141341138 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 1858873 (mod 8388608): B = 2141421778 (mod 9663676416), clock 30, endpoint 28616807 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨2141421778, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141421778 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 1859229 (mod 8388608): B = 2141831890 (mod 9663676416), clock 30, endpoint 28622288 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨2141831890, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2141831890 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 1859429 (mod 8388608): B = 2142062290 (mod 9663676416), clock 30, endpoint 257628296 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨2142062290, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142062290 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 1859441 (mod 8388608): B = 2142076114 (mod 9663676416), clock 30, endpoint 772889870 + 3486784401 z. -/
def route68 : Chain :=
  ⟨⟨2142076114, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142076114 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 1859449 (mod 8388608): B = 2142085330 (mod 9663676416), clock 30, endpoint 9541892 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨2142085330, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142085330 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 1859757 (mod 8388608): B = 2142440146 (mod 9663676416), clock 30, endpoint 85891247 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨2142440146, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142440146 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 1859823 (mod 8388608): B = 2142516178 (mod 9663676416), clock 30, endpoint 28631432 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨2142516178, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142516178 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 1860201 (mod 8388608): B = 2142951634 (mod 9663676416), clock 30, endpoint 773205770 + 3486784401 z. -/
def route72 : Chain :=
  ⟨⟨2142951634, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142951634 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 1860968 (mod 8388608): B = 2143835218 (mod 9663676416), clock 30, endpoint 85947176 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨2143835218, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143835218 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 1860975 (mod 8388608): B = 2143843282 (mod 9663676416), clock 30, endpoint 85947500 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨2143843282, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143843282 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 1861030 (mod 8388608): B = 2143906642 (mod 9663676416), clock 30, endpoint 257850116 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨2143906642, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143906642 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 1861075 (mod 8388608): B = 2143958482 (mod 9663676416), clock 30, endpoint 773569055 + 3486784401 z. -/
def route76 : Chain :=
  ⟨⟨2143958482, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143958482 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 1861079 (mod 8388608): B = 2143963090 (mod 9663676416), clock 30, endpoint 2320712147 + 10460353203 z. -/
def route77 : Chain :=
  ⟨⟨2143963090, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2143963090 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 1861253 (mod 8388608): B = 2144163538 (mod 9663676416), clock 30, endpoint 257881016 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨2144163538, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2144163538 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 1861386 (mod 8388608): B = 2144316754 (mod 9663676416), clock 30, endpoint 85966481 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨2144316754, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2144316754 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 1861440 (mod 8388608): B = 2144378962 (mod 9663676416), clock 30, endpoint 773720768 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨2144378962, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2144378962 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 1861522 (mod 8388608): B = 2144473426 (mod 9663676416), clock 30, endpoint 773754851 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨2144473426, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2144473426 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 1861698 (mod 8388608): B = 2144676178 (mod 9663676416), clock 30, endpoint 85980890 + 387420489 z. -/
def route82 : Chain :=
  ⟨⟨2144676178, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2144676178 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 1861759 (mod 8388608): B = 2144746450 (mod 9663676416), clock 30, endpoint 773853365 + 3486784401 z. -/
def route83 : Chain :=
  ⟨⟨2144746450, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2144746450 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 1862969 (mod 8388608): B = 2146140370 (mod 9663676416), clock 30, endpoint 9559955 + 43046721 z. -/
def route84 : Chain :=
  ⟨⟨2146140370, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2146140370 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 1863294 (mod 8388608): B = 2146514770 (mod 9663676416), clock 30, endpoint 86054600 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨2146514770, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2146514770 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 1863978 (mod 8388608): B = 2147302738 (mod 9663676416), clock 30, endpoint 86086190 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨2147302738, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2147302738 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 1864365 (mod 8388608): B = 2147748562 (mod 9663676416), clock 30, endpoint 9567119 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨2147748562, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2147748562 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 1864613 (mod 8388608): B = 2148034258 (mod 9663676416), clock 30, endpoint 258346550 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨2148034258, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148034258 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 1864723 (mod 8388608): B = 2148160978 (mod 9663676416), clock 30, endpoint 775085375 + 3486784401 z. -/
def route89 : Chain :=
  ⟨⟨2148160978, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148160978 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 1864725 (mod 8388608): B = 2148163282 (mod 9663676416), clock 30, endpoint 28706897 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨2148163282, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148163282 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 1865111 (mod 8388608): B = 2148607954 (mod 9663676416), clock 30, endpoint 775246646 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨2148607954, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148607954 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 1865135 (mod 8388608): B = 2148635602 (mod 9663676416), clock 30, endpoint 258418874 + 1162261467 z. -/
def route92 : Chain :=
  ⟨⟨2148635602, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148635602 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 1865363 (mod 8388608): B = 2148898258 (mod 9663676416), clock 30, endpoint 258450464 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨2148898258, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2148898258 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 1867167 (mod 8388608): B = 2150976466 (mod 9663676416), clock 30, endpoint 2328303710 + 10460353203 z. -/
def route94 : Chain :=
  ⟨⟨2150976466, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2150976466 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 1867302 (mod 8388608): B = 2151131986 (mod 9663676416), clock 30, endpoint 28746569 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨2151131986, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2151131986 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 1867604 (mod 8388608): B = 2151479890 (mod 9663676416), clock 30, endpoint 776282879 + 3486784401 z. -/
def route96 : Chain :=
  ⟨⟨2151479890, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2151479890 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 1868043 (mod 8388608): B = 2151985618 (mod 9663676416), clock 30, endpoint 86273930 + 387420489 z. -/
def route97 : Chain :=
  ⟨⟨2151985618, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2151985618 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 1868207 (mod 8388608): B = 2152174546 (mod 9663676416), clock 30, endpoint 776533520 + 3486784401 z. -/
def route98 : Chain :=
  ⟨⟨2152174546, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152174546 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 1868430 (mod 8388608): B = 2152431442 (mod 9663676416), clock 30, endpoint 776626211 + 3486784401 z. -/
def route99 : Chain :=
  ⟨⟨2152431442, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152431442 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 1868561 (mod 8388608): B = 2152582354 (mod 9663676416), clock 30, endpoint 86297852 + 387420489 z. -/
def route100 : Chain :=
  ⟨⟨2152582354, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152582354 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 1868783 (mod 8388608): B = 2152838098 (mod 9663676416), clock 30, endpoint 9589790 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨2152838098, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152838098 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 1869171 (mod 8388608): B = 2153285074 (mod 9663676416), clock 30, endpoint 258978071 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨2153285074, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153285074 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 1869278 (mod 8388608): B = 2153408338 (mod 9663676416), clock 30, endpoint 28776989 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨2153408338, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153408338 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 1869522 (mod 8388608): B = 2153689426 (mod 9663676416), clock 30, endpoint 777080108 + 3486784401 z. -/
def route104 : Chain :=
  ⟨⟨2153689426, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2153689426 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 1870479 (mod 8388608): B = 2154791890 (mod 9663676416), clock 30, endpoint 9598493 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨2154791890, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2154791890 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 1870760 (mod 8388608): B = 2155115602 (mod 9663676416), clock 30, endpoint 28799804 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨2155115602, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155115602 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 1870963 (mod 8388608): B = 2155349458 (mod 9663676416), clock 30, endpoint 86408786 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨2155349458, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155349458 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 1871102 (mod 8388608): B = 2155509586 (mod 9663676416), clock 30, endpoint 28805069 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨2155509586, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155509586 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 1871277 (mod 8388608): B = 2155711186 (mod 9663676416), clock 30, endpoint 9602588 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨2155711186, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155711186 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 1871294 (mod 8388608): B = 2155730770 (mod 9663676416), clock 30, endpoint 259272218 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨2155730770, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155730770 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 1871299 (mod 8388608): B = 2155736530 (mod 9663676416), clock 30, endpoint 28808102 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨2155736530, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155736530 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 1871411 (mod 8388608): B = 2155865554 (mod 9663676416), clock 30, endpoint 86429477 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨2155865554, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155865554 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 1871605 (mod 8388608): B = 2156089042 (mod 9663676416), clock 30, endpoint 86438441 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨2156089042, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156089042 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 1871713 (mod 8388608): B = 2156213458 (mod 9663676416), clock 30, endpoint 86443424 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨2156213458, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156213458 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 1871754 (mod 8388608): B = 2156260690 (mod 9663676416), clock 30, endpoint 778007855 + 3486784401 z. -/
def route115 : Chain :=
  ⟨⟨2156260690, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156260690 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 1871973 (mod 8388608): B = 2156512978 (mod 9663676416), clock 30, endpoint 259366295 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨2156512978, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156512978 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 1871982 (mod 8388608): B = 2156523346 (mod 9663676416), clock 30, endpoint 778102625 + 3486784401 z. -/
def route117 : Chain :=
  ⟨⟨2156523346, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156523346 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 1872107 (mod 8388608): B = 2156667346 (mod 9663676416), clock 30, endpoint 259384862 + 1162261467 z. -/
def route118 : Chain :=
  ⟨⟨2156667346, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156667346 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 1872202 (mod 8388608): B = 2156776786 (mod 9663676416), clock 30, endpoint 86466008 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨2156776786, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156776786 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 1872217 (mod 8388608): B = 2156794066 (mod 9663676416), clock 30, endpoint 86466701 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨2156794066, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156794066 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 1872325 (mod 8388608): B = 2156918482 (mod 9663676416), clock 30, endpoint 28823897 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨2156918482, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156918482 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 1872392 (mod 8388608): B = 2156995666 (mod 9663676416), clock 30, endpoint 86474783 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨2156995666, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156995666 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 1872597 (mod 8388608): B = 2157231826 (mod 9663676416), clock 30, endpoint 86484251 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨2157231826, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157231826 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 1872760 (mod 8388608): B = 2157419602 (mod 9663676416), clock 30, endpoint 259475339 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨2157419602, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157419602 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 1872901 (mod 8388608): B = 2157582034 (mod 9663676416), clock 30, endpoint 86498291 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨2157582034, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157582034 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 1873912 (mod 8388608): B = 2158746706 (mod 9663676416), clock 30, endpoint 86544983 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨2158746706, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2158746706 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 1874527 (mod 8388608): B = 2159455186 (mod 9663676416), clock 30, endpoint 2337481415 + 10460353203 z. -/
def route127 : Chain :=
  ⟨⟨2159455186, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159455186 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 1875254 (mod 8388608): B = 2160292690 (mod 9663676416), clock 30, endpoint 2338387967 + 10460353203 z. -/
def route128 : Chain :=
  ⟨⟨2160292690, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160292690 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 1875307 (mod 8388608): B = 2160353746 (mod 9663676416), clock 30, endpoint 259828229 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨2160353746, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160353746 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 1875463 (mod 8388608): B = 2160533458 (mod 9663676416), clock 30, endpoint 779549528 + 3486784401 z. -/
def route130 : Chain :=
  ⟨⟨2160533458, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160533458 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 1875603 (mod 8388608): B = 2160694738 (mod 9663676416), clock 30, endpoint 259869242 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨2160694738, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160694738 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 1876346 (mod 8388608): B = 2161550674 (mod 9663676416), clock 30, endpoint 259972184 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨2161550674, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2161550674 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 1876489 (mod 8388608): B = 2161715410 (mod 9663676416), clock 30, endpoint 779975993 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨2161715410, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2161715410 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 1876800 (mod 8388608): B = 2162073682 (mod 9663676416), clock 30, endpoint 86678363 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨2162073682, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162073682 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 1876807 (mod 8388608): B = 2162081746 (mod 9663676416), clock 30, endpoint 86678687 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨2162081746, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162081746 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 1876909 (mod 8388608): B = 2162199250 (mod 9663676416), clock 30, endpoint 28894466 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨2162199250, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162199250 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 1877433 (mod 8388608): B = 2162802898 (mod 9663676416), clock 30, endpoint 9634178 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨2162802898, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162802898 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 1877568 (mod 8388608): B = 2162958418 (mod 9663676416), clock 30, endpoint 86713832 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨2162958418, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2162958418 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 1877752 (mod 8388608): B = 2163170386 (mod 9663676416), clock 30, endpoint 260166989 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨2163170386, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163170386 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 1877769 (mod 8388608): B = 2163189970 (mod 9663676416), clock 30, endpoint 260169347 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨2163189970, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163189970 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 1878104 (mod 8388608): B = 2163575890 (mod 9663676416), clock 30, endpoint 260215760 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨2163575890, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163575890 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 1878163 (mod 8388608): B = 2163643858 (mod 9663676416), clock 30, endpoint 28913771 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨2163643858, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163643858 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 1878350 (mod 8388608): B = 2163859282 (mod 9663676416), clock 30, endpoint 260249843 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨2163859282, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163859282 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 1878360 (mod 8388608): B = 2163870802 (mod 9663676416), clock 30, endpoint 260251229 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨2163870802, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2163870802 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 1878578 (mod 8388608): B = 2164121938 (mod 9663676416), clock 30, endpoint 260281433 + 1162261467 z. -/
def route145 : Chain :=
  ⟨⟨2164121938, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164121938 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 1878959 (mod 8388608): B = 2164560850 (mod 9663676416), clock 30, endpoint 781002668 + 3486784401 z. -/
def route146 : Chain :=
  ⟨⟨2164560850, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164560850 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 1879230 (mod 8388608): B = 2164873042 (mod 9663676416), clock 30, endpoint 86790590 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨2164873042, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2164873042 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 1879490 (mod 8388608): B = 2165172562 (mod 9663676416), clock 30, endpoint 260407793 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨2165172562, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2165172562 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 1879506 (mod 8388608): B = 2165190994 (mod 9663676416), clock 30, endpoint 86803337 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨2165190994, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2165190994 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 1879931 (mod 8388608): B = 2165680594 (mod 9663676416), clock 30, endpoint 3215666 + 14348907 z. -/
def route150 : Chain :=
  ⟨⟨2165680594, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2165680594 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 1880190 (mod 8388608): B = 2165978962 (mod 9663676416), clock 30, endpoint 86834927 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨2165978962, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2165978962 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 1880293 (mod 8388608): B = 2166097618 (mod 9663676416), clock 30, endpoint 260519051 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨2166097618, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2166097618 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 1880479 (mod 8388608): B = 2166311890 (mod 9663676416), clock 30, endpoint 86848274 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨2166311890, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2166311890 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 1881094 (mod 8388608): B = 2167020370 (mod 9663676416), clock 30, endpoint 86876678 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨2167020370, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2167020370 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 1881410 (mod 8388608): B = 2167384402 (mod 9663676416), clock 30, endpoint 260673815 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨2167384402, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2167384402 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 1881688 (mod 8388608): B = 2167704658 (mod 9663676416), clock 30, endpoint 7039232930 + 31381059609 z. -/
def route156 : Chain :=
  ⟨⟨2167704658, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2167704658 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 1881766 (mod 8388608): B = 2167794514 (mod 9663676416), clock 30, endpoint 28969238 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨2167794514, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2167794514 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 1881988 (mod 8388608): B = 2168050258 (mod 9663676416), clock 30, endpoint 260753897 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨2168050258, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2168050258 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 1882227 (mod 8388608): B = 2168325586 (mod 9663676416), clock 30, endpoint 86929004 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨2168325586, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2168325586 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 1882472 (mod 8388608): B = 2168607826 (mod 9663676416), clock 30, endpoint 260820956 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨2168607826, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2168607826 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 1882510 (mod 8388608): B = 2168651602 (mod 9663676416), clock 30, endpoint 260826221 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨2168651602, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2168651602 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 1882716 (mod 8388608): B = 2168888914 (mod 9663676416), clock 30, endpoint 28983863 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨2168888914, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2168888914 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 1883184 (mod 8388608): B = 2169428050 (mod 9663676416), clock 30, endpoint 86973203 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨2169428050, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2169428050 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 1883730 (mod 8388608): B = 2170057042 (mod 9663676416), clock 30, endpoint 782985764 + 3486784401 z. -/
def route164 : Chain :=
  ⟨⟨2170057042, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2170057042 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 1884084 (mod 8388608): B = 2170464850 (mod 9663676416), clock 30, endpoint 29004923 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨2170464850, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2170464850 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 1884217 (mod 8388608): B = 2170618066 (mod 9663676416), clock 30, endpoint 87020912 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨2170618066, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2170618066 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 1884259 (mod 8388608): B = 2170666450 (mod 9663676416), clock 30, endpoint 9669206 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨2170666450, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2170666450 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 1885191 (mod 8388608): B = 2171740114 (mod 9663676416), clock 30, endpoint 87065894 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨2171740114, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2171740114 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 1885566 (mod 8388608): B = 2172172114 (mod 9663676416), clock 30, endpoint 29027738 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨2172172114, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172172114 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 1885586 (mod 8388608): B = 2172195154 (mod 9663676416), clock 30, endpoint 783757223 + 3486784401 z. -/
def route170 : Chain :=
  ⟨⟨2172195154, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172195154 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 1885590 (mod 8388608): B = 2172199762 (mod 9663676416), clock 30, endpoint 261252962 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨2172199762, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172199762 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 1885647 (mod 8388608): B = 2172265426 (mod 9663676416), clock 30, endpoint 87086954 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨2172265426, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2172265426 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 1886719 (mod 8388608): B = 2173500370 (mod 9663676416), clock 30, endpoint 87136463 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨2173500370, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2173500370 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 1886974 (mod 8388608): B = 2173794130 (mod 9663676416), clock 30, endpoint 261444719 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨2173794130, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2173794130 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 1887365 (mod 8388608): B = 2174244562 (mod 9663676416), clock 30, endpoint 87166298 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨2174244562, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2174244562 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 1887445 (mod 8388608): B = 2174336722 (mod 9663676416), clock 30, endpoint 2353589804 + 10460353203 z. -/
def route176 : Chain :=
  ⟨⟨2174336722, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2174336722 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 1887582 (mod 8388608): B = 2174494546 (mod 9663676416), clock 30, endpoint 261528959 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨2174494546, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2174494546 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 1887659 (mod 8388608): B = 2174583250 (mod 9663676416), clock 30, endpoint 87179876 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨2174583250, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2174583250 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 1887890 (mod 8388608): B = 2174849362 (mod 9663676416), clock 30, endpoint 784714898 + 3486784401 z. -/
def route179 : Chain :=
  ⟨⟨2174849362, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2174849362 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 1888072 (mod 8388608): B = 2175059026 (mod 9663676416), clock 30, endpoint 87198950 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨2175059026, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2175059026 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 1888271 (mod 8388608): B = 2175288274 (mod 9663676416), clock 30, endpoint 29069381 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨2175288274, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2175288274 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 1888792 (mod 8388608): B = 2175888466 (mod 9663676416), clock 30, endpoint 785089820 + 3486784401 z. -/
def route182 : Chain :=
  ⟨⟨2175888466, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2175888466 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 1888917 (mod 8388608): B = 2176032466 (mod 9663676416), clock 30, endpoint 29079326 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨2176032466, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176032466 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 1889016 (mod 8388608): B = 2176146514 (mod 9663676416), clock 30, endpoint 261727643 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨2176146514, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176146514 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 1889283 (mod 8388608): B = 2176454098 (mod 9663676416), clock 30, endpoint 29084960 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨2176454098, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176454098 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 1889637 (mod 8388608): B = 2176861906 (mod 9663676416), clock 30, endpoint 87271229 + 387420489 z. -/
def route186 : Chain :=
  ⟨⟨2176861906, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176861906 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 1889839 (mod 8388608): B = 2177094610 (mod 9663676416), clock 30, endpoint 261841673 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨2177094610, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177094610 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 1889891 (mod 8388608): B = 2177154514 (mod 9663676416), clock 30, endpoint 29094320 + 129140163 z. -/
def route188 : Chain :=
  ⟨⟨2177154514, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177154514 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 1889896 (mod 8388608): B = 2177160274 (mod 9663676416), clock 30, endpoint 87283190 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨2177160274, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177160274 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 1890537 (mod 8388608): B = 2177898706 (mod 9663676416), clock 30, endpoint 29104265 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨2177898706, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177898706 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 1891157 (mod 8388608): B = 2178612946 (mod 9663676416), clock 30, endpoint 87341429 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨2178612946, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178612946 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 1891235 (mod 8388608): B = 2178702802 (mod 9663676416), clock 30, endpoint 29115011 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨2178702802, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178702802 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 1891295 (mod 8388608): B = 2178771922 (mod 9663676416), clock 30, endpoint 786130211 + 3486784401 z. -/
def route193 : Chain :=
  ⟨⟨2178771922, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178771922 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 1892019 (mod 8388608): B = 2179605970 (mod 9663676416), clock 30, endpoint 29127080 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨2179605970, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179605970 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 1892057 (mod 8388608): B = 2179649746 (mod 9663676416), clock 30, endpoint 29127665 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨2179649746, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179649746 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 1892062 (mod 8388608): B = 2179655506 (mod 9663676416), clock 30, endpoint 786449027 + 3486784401 z. -/
def route196 : Chain :=
  ⟨⟨2179655506, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179655506 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 1892119 (mod 8388608): B = 2179721170 (mod 9663676416), clock 30, endpoint 262157573 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨2179721170, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2179721170 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 1892373 (mod 8388608): B = 2180013778 (mod 9663676416), clock 30, endpoint 87397589 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨2180013778, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180013778 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 1892518 (mod 8388608): B = 2180180818 (mod 9663676416), clock 30, endpoint 87404285 + 387420489 z. -/
def route199 : Chain :=
  ⟨⟨2180180818, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180180818 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 1892703 (mod 8388608): B = 2180393938 (mod 9663676416), clock 30, endpoint 29137610 + 129140163 z. -/
def route200 : Chain :=
  ⟨⟨2180393938, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180393938 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 1892762 (mod 8388608): B = 2180461906 (mod 9663676416), clock 30, endpoint 786739979 + 3486784401 z. -/
def route201 : Chain :=
  ⟨⟨2180461906, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2180461906 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 1893408 (mod 8388608): B = 2181206098 (mod 9663676416), clock 30, endpoint 787008494 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨2181206098, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181206098 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 1893416 (mod 8388608): B = 2181215314 (mod 9663676416), clock 30, endpoint 262337273 + 1162261467 z. -/
def route203 : Chain :=
  ⟨⟨2181215314, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181215314 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 1893423 (mod 8388608): B = 2181223378 (mod 9663676416), clock 30, endpoint 787014731 + 3486784401 z. -/
def route204 : Chain :=
  ⟨⟨2181223378, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181223378 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 1893476 (mod 8388608): B = 2181284434 (mod 9663676416), clock 30, endpoint 87448529 + 387420489 z. -/
def route205 : Chain :=
  ⟨⟨2181284434, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181284434 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 1893518 (mod 8388608): B = 2181332818 (mod 9663676416), clock 30, endpoint 262351406 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨2181332818, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181332818 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 1893551 (mod 8388608): B = 2181370834 (mod 9663676416), clock 30, endpoint 87451994 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨2181370834, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2181370834 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 1894274 (mod 8388608): B = 2182203730 (mod 9663676416), clock 30, endpoint 87485384 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨2182203730, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2182203730 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 1894388 (mod 8388608): B = 2182335058 (mod 9663676416), clock 30, endpoint 87490649 + 387420489 z. -/
def route209 : Chain :=
  ⟨⟨2182335058, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2182335058 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 1894392 (mod 8388608): B = 2182339666 (mod 9663676416), clock 30, endpoint 262472501 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨2182339666, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2182339666 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 1894638 (mod 8388608): B = 2182623058 (mod 9663676416), clock 30, endpoint 262506584 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨2182623058, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2182623058 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 1895528 (mod 8388608): B = 2183648338 (mod 9663676416), clock 30, endpoint 87543299 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨2183648338, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2183648338 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 1895695 (mod 8388608): B = 2183840722 (mod 9663676416), clock 30, endpoint 29183672 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨2183840722, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2183840722 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 1895859 (mod 8388608): B = 2184029650 (mod 9663676416), clock 30, endpoint 262675757 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨2184029650, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2184029650 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 1896243 (mod 8388608): B = 2184472018 (mod 9663676416), clock 30, endpoint 788186882 + 3486784401 z. -/
def route215 : Chain :=
  ⟨⟨2184472018, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2184472018 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 1896245 (mod 8388608): B = 2184474322 (mod 9663676416), clock 30, endpoint 29192138 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨2184474322, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2184474322 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 1896767 (mod 8388608): B = 2185075666 (mod 9663676416), clock 30, endpoint 87600521 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨2185075666, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2185075666 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 1896846 (mod 8388608): B = 2185166674 (mod 9663676416), clock 30, endpoint 788437523 + 3486784401 z. -/
def route218 : Chain :=
  ⟨⟨2185166674, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2185166674 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 1896952 (mod 8388608): B = 2185288786 (mod 9663676416), clock 30, endpoint 29203022 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨2185288786, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2185288786 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 1897223 (mod 8388608): B = 2185600978 (mod 9663676416), clock 30, endpoint 87621581 + 387420489 z. -/
def route220 : Chain :=
  ⟨⟨2185600978, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2185600978 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 1897276 (mod 8388608): B = 2185662034 (mod 9663676416), clock 30, endpoint 9736004 + 43046721 z. -/
def route221 : Chain :=
  ⟨⟨2185662034, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2185662034 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 1897782 (mod 8388608): B = 2186244946 (mod 9663676416), clock 30, endpoint 262942193 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨2186244946, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2186244946 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 1898304 (mod 8388608): B = 2186846290 (mod 9663676416), clock 30, endpoint 263014517 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨2186846290, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2186846290 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 1898418 (mod 8388608): B = 2186977618 (mod 9663676416), clock 30, endpoint 263030312 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨2186977618, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2186977618 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 1899483 (mod 8388608): B = 2188204498 (mod 9663676416), clock 30, endpoint 3249110 + 14348907 z. -/
def route225 : Chain :=
  ⟨⟨2188204498, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188204498 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 1899562 (mod 8388608): B = 2188295506 (mod 9663676416), clock 30, endpoint 789566447 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨2188295506, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188295506 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 1899878 (mod 8388608): B = 2188659538 (mod 9663676416), clock 30, endpoint 29248067 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨2188659538, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188659538 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 1900142 (mod 8388608): B = 2188963666 (mod 9663676416), clock 30, endpoint 789807530 + 3486784401 z. -/
def route228 : Chain :=
  ⟨⟨2188963666, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188963666 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 1900826 (mod 8388608): B = 2189751634 (mod 9663676416), clock 30, endpoint 790091837 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨2189751634, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2189751634 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 1901528 (mod 8388608): B = 2190560338 (mod 9663676416), clock 30, endpoint 790383629 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨2190560338, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2190560338 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 1901816 (mod 8388608): B = 2190892114 (mod 9663676416), clock 30, endpoint 29277902 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨2190892114, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2190892114 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 1902703 (mod 8388608): B = 2191913938 (mod 9663676416), clock 30, endpoint 87874670 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨2191913938, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2191913938 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 1902735 (mod 8388608): B = 2191950802 (mod 9663676416), clock 30, endpoint 29292050 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨2191950802, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2191950802 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 1902961 (mod 8388608): B = 2192211154 (mod 9663676416), clock 30, endpoint 87886586 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨2192211154, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2192211154 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 1903398 (mod 8388608): B = 2192714578 (mod 9663676416), clock 30, endpoint 263720306 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨2192714578, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2192714578 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 1903448 (mod 8388608): B = 2192772178 (mod 9663676416), clock 30, endpoint 791181695 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨2192772178, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2192772178 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 1903608 (mod 8388608): B = 2192956498 (mod 9663676416), clock 30, endpoint 791248196 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨2192956498, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2192956498 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 1903828 (mod 8388608): B = 2193209938 (mod 9663676416), clock 30, endpoint 87926627 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨2193209938, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193209938 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 1904071 (mod 8388608): B = 2193489874 (mod 9663676416), clock 30, endpoint 87937850 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨2193489874, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193489874 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 1904237 (mod 8388608): B = 2193681106 (mod 9663676416), clock 30, endpoint 9771725 + 43046721 z. -/
def route240 : Chain :=
  ⟨⟨2193681106, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2193681106 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 1904550 (mod 8388608): B = 2194041682 (mod 9663676416), clock 30, endpoint 87959972 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨2194041682, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2194041682 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 1904626 (mod 8388608): B = 2194129234 (mod 9663676416), clock 30, endpoint 87963482 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨2194129234, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2194129234 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 1904679 (mod 8388608): B = 2194190290 (mod 9663676416), clock 30, endpoint 87965930 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨2194190290, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2194190290 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 1904837 (mod 8388608): B = 2194372306 (mod 9663676416), clock 30, endpoint 87973229 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨2194372306, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2194372306 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 1905001 (mod 8388608): B = 2194561234 (mod 9663676416), clock 30, endpoint 29326934 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨2194561234, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2194561234 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 1906009 (mod 8388608): B = 2195722450 (mod 9663676416), clock 30, endpoint 88027355 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨2195722450, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2195722450 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 1906019 (mod 8388608): B = 2195733970 (mod 9663676416), clock 30, endpoint 9780869 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨2195733970, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2195733970 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 1906147 (mod 8388608): B = 2195881426 (mod 9663676416), clock 30, endpoint 9781526 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨2195881426, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2195881426 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 1906462 (mod 8388608): B = 2196244306 (mod 9663676416), clock 30, endpoint 2377303445 + 10460353203 z. -/
def route249 : Chain :=
  ⟨⟨2196244306, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2196244306 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 1907127 (mod 8388608): B = 2197010386 (mod 9663676416), clock 30, endpoint 792710894 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨2197010386, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2197010386 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 1907166 (mod 8388608): B = 2197055314 (mod 9663676416), clock 30, endpoint 9786755 + 43046721 z. -/
def route251 : Chain :=
  ⟨⟨2197055314, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2197055314 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 1907455 (mod 8388608): B = 2197388242 (mod 9663676416), clock 30, endpoint 264282410 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨2197388242, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2197388242 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 1907930 (mod 8388608): B = 2197935442 (mod 9663676416), clock 30, endpoint 793044665 + 3486784401 z. -/
def route253 : Chain :=
  ⟨⟨2197935442, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2197935442 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 1908115 (mod 8388608): B = 2198148562 (mod 9663676416), clock 30, endpoint 7138094078 + 31381059609 z. -/
def route254 : Chain :=
  ⟨⟨2198148562, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2198148562 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 1908120 (mod 8388608): B = 2198154322 (mod 9663676416), clock 30, endpoint 793123640 + 3486784401 z. -/
def route255 : Chain :=
  ⟨⟨2198154322, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2198154322 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 1908687 (mod 8388608): B = 2198807506 (mod 9663676416), clock 30, endpoint 29383679 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨2198807506, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2198807506 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 1908846 (mod 8388608): B = 2198990674 (mod 9663676416), clock 30, endpoint 264475136 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨2198990674, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2198990674 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 1909074 (mod 8388608): B = 2199253330 (mod 9663676416), clock 30, endpoint 264506726 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨2199253330, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2199253330 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 1909383 (mod 8388608): B = 2199609298 (mod 9663676416), clock 30, endpoint 88183181 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨2199609298, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2199609298 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 1909460 (mod 8388608): B = 2199698002 (mod 9663676416), clock 30, endpoint 88186736 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨2199698002, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2199698002 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 1909566 (mod 8388608): B = 2199820114 (mod 9663676416), clock 30, endpoint 88191632 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨2199820114, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2199820114 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 1909839 (mod 8388608): B = 2200134610 (mod 9663676416), clock 30, endpoint 88204241 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨2200134610, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200134610 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 1909878 (mod 8388608): B = 2200179538 (mod 9663676416), clock 30, endpoint 88206041 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨2200179538, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200179538 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 1909952 (mod 8388608): B = 2200264786 (mod 9663676416), clock 30, endpoint 793885124 + 3486784401 z. -/
def route264 : Chain :=
  ⟨⟨2200264786, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200264786 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 1910136 (mod 8388608): B = 2200476754 (mod 9663676416), clock 30, endpoint 88217957 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨2200476754, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200476754 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 1910148 (mod 8388608): B = 2200490578 (mod 9663676416), clock 30, endpoint 264655532 + 1162261467 z. -/
def route266 : Chain :=
  ⟨⟨2200490578, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200490578 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 1910166 (mod 8388608): B = 2200511314 (mod 9663676416), clock 30, endpoint 264658025 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨2200511314, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200511314 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 1910573 (mod 8388608): B = 2200980178 (mod 9663676416), clock 30, endpoint 264714419 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨2200980178, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2200980178 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 1910739 (mod 8388608): B = 2201171410 (mod 9663676416), clock 30, endpoint 29415269 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨2201171410, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201171410 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 1910840 (mod 8388608): B = 2201287762 (mod 9663676416), clock 30, endpoint 2382762683 + 10460353203 z. -/
def route270 : Chain :=
  ⟨⟨2201287762, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201287762 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 1910904 (mod 8388608): B = 2201361490 (mod 9663676416), clock 30, endpoint 88253426 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨2201361490, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201361490 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 1910926 (mod 8388608): B = 2201386834 (mod 9663676416), clock 30, endpoint 264763325 + 1162261467 z. -/
def route272 : Chain :=
  ⟨⟨2201386834, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201386834 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 1912190 (mod 8388608): B = 2202842962 (mod 9663676416), clock 30, endpoint 29437607 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨2202842962, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2202842962 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 1912306 (mod 8388608): B = 2202976594 (mod 9663676416), clock 30, endpoint 264954527 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨2202976594, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2202976594 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 1912517 (mod 8388608): B = 2203219666 (mod 9663676416), clock 30, endpoint 9814214 + 43046721 z. -/
def route275 : Chain :=
  ⟨⟨2203219666, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2203219666 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 1912853 (mod 8388608): B = 2203606738 (mod 9663676416), clock 30, endpoint 265030319 + 1162261467 z. -/
def route276 : Chain :=
  ⟨⟨2203606738, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2203606738 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 1913074 (mod 8388608): B = 2203861330 (mod 9663676416), clock 30, endpoint 265060937 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨2203861330, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2203861330 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 1913201 (mod 8388608): B = 2204007634 (mod 9663676416), clock 30, endpoint 265078532 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨2204007634, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2204007634 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 1913202 (mod 8388608): B = 2204008786 (mod 9663676416), clock 30, endpoint 29453186 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨2204008786, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2204008786 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 1913642 (mod 8388608): B = 2204515666 (mod 9663676416), clock 30, endpoint 265139633 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨2204515666, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2204515666 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 1914802 (mod 8388608): B = 2205851986 (mod 9663676416), clock 30, endpoint 795901061 + 3486784401 z. -/
def route281 : Chain :=
  ⟨⟨2205851986, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2205851986 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 1914982 (mod 8388608): B = 2206059346 (mod 9663676416), clock 30, endpoint 265325294 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨2206059346, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206059346 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 1915138 (mod 8388608): B = 2206239058 (mod 9663676416), clock 30, endpoint 796040723 + 3486784401 z. -/
def route283 : Chain :=
  ⟨⟨2206239058, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206239058 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 1915353 (mod 8388608): B = 2206486738 (mod 9663676416), clock 30, endpoint 9828767 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨2206486738, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2206486738 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 1916122 (mod 8388608): B = 2207372626 (mod 9663676416), clock 30, endpoint 796449728 + 3486784401 z. -/
def route285 : Chain :=
  ⟨⟨2207372626, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2207372626 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 1916202 (mod 8388608): B = 2207464786 (mod 9663676416), clock 30, endpoint 796482983 + 3486784401 z. -/
def route286 : Chain :=
  ⟨⟨2207464786, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2207464786 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 1916658 (mod 8388608): B = 2207990098 (mod 9663676416), clock 30, endpoint 796672523 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨2207990098, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2207990098 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 1917023 (mod 8388608): B = 2208410578 (mod 9663676416), clock 30, endpoint 796824236 + 3486784401 z. -/
def route288 : Chain :=
  ⟨⟨2208410578, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2208410578 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 1917342 (mod 8388608): B = 2208778066 (mod 9663676416), clock 30, endpoint 796956833 + 3486784401 z. -/
def route289 : Chain :=
  ⟨⟨2208778066, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2208778066 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 1917427 (mod 8388608): B = 2208875986 (mod 9663676416), clock 30, endpoint 29518229 + 129140163 z. -/
def route290 : Chain :=
  ⟨⟨2208875986, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2208875986 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 1917539 (mod 8388608): B = 2209005010 (mod 9663676416), clock 30, endpoint 88559858 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨2209005010, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209005010 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 1917737 (mod 8388608): B = 2209233106 (mod 9663676416), clock 30, endpoint 88569002 + 387420489 z. -/
def route292 : Chain :=
  ⟨⟨2209233106, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209233106 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 1918019 (mod 8388608): B = 2209557970 (mod 9663676416), clock 30, endpoint 265746077 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨2209557970, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209557970 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 1918155 (mod 8388608): B = 2209714642 (mod 9663676416), clock 30, endpoint 88588307 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨2209714642, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209714642 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 1918367 (mod 8388608): B = 2209958866 (mod 9663676416), clock 30, endpoint 265794293 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨2209958866, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2209958866 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 1918562 (mod 8388608): B = 2210183506 (mod 9663676416), clock 30, endpoint 265821311 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨2210183506, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210183506 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 1918687 (mod 8388608): B = 2210327506 (mod 9663676416), clock 30, endpoint 88612877 + 387420489 z. -/
def route297 : Chain :=
  ⟨⟨2210327506, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210327506 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 1918703 (mod 8388608): B = 2210345938 (mod 9663676416), clock 30, endpoint 265840847 + 1162261467 z. -/
def route298 : Chain :=
  ⟨⟨2210345938, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210345938 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 1918831 (mod 8388608): B = 2210493394 (mod 9663676416), clock 30, endpoint 88619528 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨2210493394, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210493394 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 1918899 (mod 8388608): B = 2210571730 (mod 9663676416), clock 30, endpoint 265868003 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨2210571730, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210571730 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 1918904 (mod 8388608): B = 2210577490 (mod 9663676416), clock 30, endpoint 265868696 + 1162261467 z. -/
def route301 : Chain :=
  ⟨⟨2210577490, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210577490 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 1918953 (mod 8388608): B = 2210633938 (mod 9663676416), clock 30, endpoint 88625162 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨2210633938, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2210633938 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 1919447 (mod 8388608): B = 2211203026 (mod 9663676416), clock 30, endpoint 88647977 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨2211203026, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2211203026 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 1920110 (mod 8388608): B = 2211966802 (mod 9663676416), clock 30, endpoint 266035790 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨2211966802, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2211966802 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 1920116 (mod 8388608): B = 2211973714 (mod 9663676416), clock 30, endpoint 88678874 + 387420489 z. -/
def route305 : Chain :=
  ⟨⟨2211973714, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2211973714 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 1920458 (mod 8388608): B = 2212367698 (mod 9663676416), clock 30, endpoint 88694669 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨2212367698, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2212367698 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 1920503 (mod 8388608): B = 2212419538 (mod 9663676416), clock 30, endpoint 88696748 + 387420489 z. -/
def route307 : Chain :=
  ⟨⟨2212419538, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2212419538 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 1920542 (mod 8388608): B = 2212464466 (mod 9663676416), clock 30, endpoint 798286934 + 3486784401 z. -/
def route308 : Chain :=
  ⟨⟨2212464466, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2212464466 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 1920833 (mod 8388608): B = 2212799698 (mod 9663676416), clock 30, endpoint 29570663 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨2212799698, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2212799698 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 1920847 (mod 8388608): B = 2212815826 (mod 9663676416), clock 30, endpoint 29570879 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨2212815826, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2212815826 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 1921023 (mod 8388608): B = 2213018578 (mod 9663676416), clock 30, endpoint 29573588 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨2213018578, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2213018578 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 1921157 (mod 8388608): B = 2213172946 (mod 9663676416), clock 30, endpoint 88726952 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨2213172946, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2213172946 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 1921199 (mod 8388608): B = 2213221330 (mod 9663676416), clock 30, endpoint 266186675 + 1162261467 z. -/
def route313 : Chain :=
  ⟨⟨2213221330, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2213221330 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 1922206 (mod 8388608): B = 2214381394 (mod 9663676416), clock 30, endpoint 88775399 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨2214381394, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2214381394 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 1923721 (mod 8388608): B = 2216126674 (mod 9663676416), clock 30, endpoint 29615123 + 129140163 z. -/
def route315 : Chain :=
  ⟨⟨2216126674, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2216126674 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 1924888 (mod 8388608): B = 2217471058 (mod 9663676416), clock 30, endpoint 800093378 + 3486784401 z. -/
def route316 : Chain :=
  ⟨⟨2217471058, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217471058 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 1924975 (mod 8388608): B = 2217571282 (mod 9663676416), clock 30, endpoint 29634428 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨2217571282, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217571282 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 1925203 (mod 8388608): B = 2217833938 (mod 9663676416), clock 30, endpoint 29637938 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨2217833938, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217833938 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 1925230 (mod 8388608): B = 2217865042 (mod 9663676416), clock 30, endpoint 800235533 + 3486784401 z. -/
def route319 : Chain :=
  ⟨⟨2217865042, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2217865042 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 1925742 (mod 8388608): B = 2218454866 (mod 9663676416), clock 30, endpoint 266816117 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨2218454866, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218454866 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 1925752 (mod 8388608): B = 2218466386 (mod 9663676416), clock 30, endpoint 266817503 + 1162261467 z. -/
def route321 : Chain :=
  ⟨⟨2218466386, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218466386 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 1925778 (mod 8388608): B = 2218496338 (mod 9663676416), clock 30, endpoint 88940369 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨2218496338, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218496338 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 1925970 (mod 8388608): B = 2218717522 (mod 9663676416), clock 30, endpoint 29649746 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨2218717522, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218717522 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 1926126 (mod 8388608): B = 2218897234 (mod 9663676416), clock 30, endpoint 800607962 + 3486784401 z. -/
def route324 : Chain :=
  ⟨⟨2218897234, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218897234 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 1926888 (mod 8388608): B = 2219775058 (mod 9663676416), clock 30, endpoint 88991633 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨2219775058, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2219775058 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 1927306 (mod 8388608): B = 2220256594 (mod 9663676416), clock 30, endpoint 89010938 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨2220256594, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220256594 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 1927409 (mod 8388608): B = 2220375250 (mod 9663676416), clock 30, endpoint 267047084 + 1162261467 z. -/
def route327 : Chain :=
  ⟨⟨2220375250, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220375250 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 1927430 (mod 8388608): B = 2220399442 (mod 9663676416), clock 30, endpoint 9890741 + 43046721 z. -/
def route328 : Chain :=
  ⟨⟨2220399442, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220399442 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 1927445 (mod 8388608): B = 2220416722 (mod 9663676416), clock 30, endpoint 29672453 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨2220416722, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220416722 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 1927827 (mod 8388608): B = 2220856786 (mod 9663676416), clock 30, endpoint 267104999 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨2220856786, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220856786 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 1927990 (mod 8388608): B = 2221044562 (mod 9663676416), clock 30, endpoint 89042528 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨2221044562, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2221044562 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 1928138 (mod 8388608): B = 2221215058 (mod 9663676416), clock 30, endpoint 267148088 + 1162261467 z. -/
def route332 : Chain :=
  ⟨⟨2221215058, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2221215058 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 1929286 (mod 8388608): B = 2222537554 (mod 9663676416), clock 30, endpoint 267307148 + 1162261467 z. -/
def route333 : Chain :=
  ⟨⟨2222537554, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2222537554 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 1929604 (mod 8388608): B = 2222903890 (mod 9663676416), clock 30, endpoint 29705690 + 129140163 z. -/
def route334 : Chain :=
  ⟨⟨2222903890, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2222903890 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 1929711 (mod 8388608): B = 2223027154 (mod 9663676416), clock 30, endpoint 267366035 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨2223027154, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223027154 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 1929816 (mod 8388608): B = 2223148114 (mod 9663676416), clock 30, endpoint 267380579 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨2223148114, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223148114 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 1929960 (mod 8388608): B = 2223314002 (mod 9663676416), clock 30, endpoint 29711171 + 129140163 z. -/
def route337 : Chain :=
  ⟨⟨2223314002, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223314002 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 1930302 (mod 8388608): B = 2223707986 (mod 9663676416), clock 30, endpoint 29716436 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨2223707986, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223707986 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 1930506 (mod 8388608): B = 2223942994 (mod 9663676416), clock 30, endpoint 89158727 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨2223942994, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2223942994 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 1930634 (mod 8388608): B = 2224090450 (mod 9663676416), clock 30, endpoint 802481744 + 3486784401 z. -/
def route340 : Chain :=
  ⟨⟨2224090450, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2224090450 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 1930647 (mod 8388608): B = 2224105426 (mod 9663676416), clock 30, endpoint 2407461446 + 10460353203 z. -/
def route341 : Chain :=
  ⟨⟨2224105426, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2224105426 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 1931022 (mod 8388608): B = 2224537426 (mod 9663676416), clock 30, endpoint 89182559 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨2224537426, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2224537426 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 1931288 (mod 8388608): B = 2224843858 (mod 9663676416), clock 30, endpoint 267584528 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨2224843858, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2224843858 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 1931666 (mod 8388608): B = 2225279314 (mod 9663676416), clock 30, endpoint 802910702 + 3486784401 z. -/
def route344 : Chain :=
  ⟨⟨2225279314, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2225279314 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 1931920 (mod 8388608): B = 2225571922 (mod 9663676416), clock 30, endpoint 803016281 + 3486784401 z. -/
def route345 : Chain :=
  ⟨⟨2225571922, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2225571922 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 1932111 (mod 8388608): B = 2225791954 (mod 9663676416), clock 30, endpoint 9914762 + 43046721 z. -/
def route346 : Chain :=
  ⟨⟨2225791954, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2225791954 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 1932264 (mod 8388608): B = 2225968210 (mod 9663676416), clock 30, endpoint 29746640 + 129140163 z. -/
def route347 : Chain :=
  ⟨⟨2225968210, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2225968210 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 1932334 (mod 8388608): B = 2226048850 (mod 9663676416), clock 30, endpoint 803188361 + 3486784401 z. -/
def route348 : Chain :=
  ⟨⟨2226048850, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2226048850 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 1932490 (mod 8388608): B = 2226228562 (mod 9663676416), clock 30, endpoint 803253206 + 3486784401 z. -/
def route349 : Chain :=
  ⟨⟨2226228562, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2226228562 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 1932606 (mod 8388608): B = 2226362194 (mod 9663676416), clock 30, endpoint 29751905 + 129140163 z. -/
def route350 : Chain :=
  ⟨⟨2226362194, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2226362194 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 1933335 (mod 8388608): B = 2227202002 (mod 9663676416), clock 30, endpoint 267868145 + 1162261467 z. -/
def route351 : Chain :=
  ⟨⟨2227202002, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2227202002 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 1933683 (mod 8388608): B = 2227602898 (mod 9663676416), clock 30, endpoint 89305454 + 387420489 z. -/
def route352 : Chain :=
  ⟨⟨2227602898, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2227602898 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 1934064 (mod 8388608): B = 2228041810 (mod 9663676416), clock 30, endpoint 29774351 + 129140163 z. -/
def route353 : Chain :=
  ⟨⟨2228041810, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2228041810 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 1934321 (mod 8388608): B = 2228337874 (mod 9663676416), clock 30, endpoint 89334920 + 387420489 z. -/
def route354 : Chain :=
  ⟨⟨2228337874, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2228337874 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 1934384 (mod 8388608): B = 2228410450 (mod 9663676416), clock 30, endpoint 9926426 + 43046721 z. -/
def route355 : Chain :=
  ⟨⟨2228410450, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2228410450 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 1934707 (mod 8388608): B = 2228782546 (mod 9663676416), clock 30, endpoint 804174716 + 3486784401 z. -/
def route356 : Chain :=
  ⟨⟨2228782546, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2228782546 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 1934739 (mod 8388608): B = 2228819410 (mod 9663676416), clock 30, endpoint 89354225 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨2228819410, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2228819410 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 1934774 (mod 8388608): B = 2228859730 (mod 9663676416), clock 30, endpoint 268067522 + 1162261467 z. -/
def route358 : Chain :=
  ⟨⟨2228859730, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2228859730 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 1934964 (mod 8388608): B = 2229078610 (mod 9663676416), clock 30, endpoint 268093847 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨2229078610, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229078610 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 1935207 (mod 8388608): B = 2229358546 (mod 9663676416), clock 30, endpoint 268127516 + 1162261467 z. -/
def route360 : Chain :=
  ⟨⟨2229358546, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229358546 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 1935311 (mod 8388608): B = 2229478354 (mod 9663676416), clock 30, endpoint 29793548 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨2229478354, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229478354 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 1935511 (mod 8388608): B = 2229708754 (mod 9663676416), clock 30, endpoint 268169636 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨2229708754, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229708754 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 1935686 (mod 8388608): B = 2229910354 (mod 9663676416), clock 30, endpoint 268193882 + 1162261467 z. -/
def route363 : Chain :=
  ⟨⟨2229910354, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2229910354 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 1935891 (mod 8388608): B = 2230146514 (mod 9663676416), clock 30, endpoint 268222286 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨2230146514, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230146514 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 1936335 (mod 8388608): B = 2230658002 (mod 9663676416), clock 30, endpoint 89427935 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨2230658002, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230658002 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 1936343 (mod 8388608): B = 2230667218 (mod 9663676416), clock 30, endpoint 89428304 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨2230667218, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230667218 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 1936517 (mod 8388608): B = 2230867666 (mod 9663676416), clock 30, endpoint 268309019 + 1162261467 z. -/
def route367 : Chain :=
  ⟨⟨2230867666, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230867666 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 1936522 (mod 8388608): B = 2230873426 (mod 9663676416), clock 30, endpoint 268309712 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨2230873426, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230873426 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 1936632 (mod 8388608): B = 2231000146 (mod 9663676416), clock 30, endpoint 89441651 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨2231000146, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2231000146 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 1936833 (mod 8388608): B = 2231231698 (mod 9663676416), clock 30, endpoint 268352801 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨2231231698, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2231231698 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 1937191 (mod 8388608): B = 2231644114 (mod 9663676416), clock 30, endpoint 268402403 + 1162261467 z. -/
def route371 : Chain :=
  ⟨⟨2231644114, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2231644114 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 1937518 (mod 8388608): B = 2232020818 (mod 9663676416), clock 30, endpoint 2416029383 + 10460353203 z. -/
def route372 : Chain :=
  ⟨⟨2232020818, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232020818 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 1937683 (mod 8388608): B = 2232210898 (mod 9663676416), clock 30, endpoint 9943355 + 43046721 z. -/
def route373 : Chain :=
  ⟨⟨2232210898, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232210898 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 1937719 (mod 8388608): B = 2232252370 (mod 9663676416), clock 30, endpoint 29830619 + 129140163 z. -/
def route374 : Chain :=
  ⟨⟨2232252370, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232252370 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 1937746 (mod 8388608): B = 2232283474 (mod 9663676416), clock 30, endpoint 2416313693 + 10460353203 z. -/
def route375 : Chain :=
  ⟨⟨2232283474, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232283474 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 1937875 (mod 8388608): B = 2232432082 (mod 9663676416), clock 30, endpoint 268497173 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨2232432082, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232432082 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 1938133 (mod 8388608): B = 2232729298 (mod 9663676416), clock 30, endpoint 268532921 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨2232729298, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2232729298 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 1938906 (mod 8388608): B = 2233619794 (mod 9663676416), clock 30, endpoint 805920059 + 3486784401 z. -/
def route378 : Chain :=
  ⟨⟨2233619794, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2233619794 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 1939109 (mod 8388608): B = 2233853650 (mod 9663676416), clock 30, endpoint 89556050 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨2233853650, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2233853650 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 1939117 (mod 8388608): B = 2233862866 (mod 9663676416), clock 30, endpoint 89556419 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨2233862866, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2233862866 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 1939173 (mod 8388608): B = 2233927378 (mod 9663676416), clock 30, endpoint 29853002 + 129140163 z. -/
def route381 : Chain :=
  ⟨⟨2233927378, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2233927378 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 1939619 (mod 8388608): B = 2234441170 (mod 9663676416), clock 30, endpoint 89579603 + 387420489 z. -/
def route382 : Chain :=
  ⟨⟨2234441170, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2234441170 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 1939667 (mod 8388608): B = 2234496466 (mod 9663676416), clock 30, endpoint 29860607 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨2234496466, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2234496466 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 1939903 (mod 8388608): B = 2234768338 (mod 9663676416), clock 30, endpoint 806334470 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨2234768338, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2234768338 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 1940128 (mod 8388608): B = 2235027538 (mod 9663676416), clock 30, endpoint 89603111 + 387420489 z. -/
def route385 : Chain :=
  ⟨⟨2235027538, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235027538 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 1940199 (mod 8388608): B = 2235109330 (mod 9663676416), clock 30, endpoint 29868797 + 129140163 z. -/
def route386 : Chain :=
  ⟨⟨2235109330, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235109330 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 1940237 (mod 8388608): B = 2235153106 (mod 9663676416), clock 30, endpoint 29869382 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨2235153106, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235153106 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 1940465 (mod 8388608): B = 2235415762 (mod 9663676416), clock 30, endpoint 29872892 + 129140163 z. -/
def route388 : Chain :=
  ⟨⟨2235415762, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235415762 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 1940693 (mod 8388608): B = 2235678418 (mod 9663676416), clock 30, endpoint 29876402 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨2235678418, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235678418 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 1941080 (mod 8388608): B = 2236124242 (mod 9663676416), clock 30, endpoint 268941233 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨2236124242, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2236124242 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 1941103 (mod 8388608): B = 2236150738 (mod 9663676416), clock 30, endpoint 9960905 + 43046721 z. -/
def route391 : Chain :=
  ⟨⟨2236150738, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2236150738 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 1941149 (mod 8388608): B = 2236203730 (mod 9663676416), clock 30, endpoint 29883422 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨2236203730, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2236203730 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 1941331 (mod 8388608): B = 2236413394 (mod 9663676416), clock 30, endpoint 9962075 + 43046721 z. -/
def route393 : Chain :=
  ⟨⟨2236413394, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2236413394 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 1941467 (mod 8388608): B = 2236570066 (mod 9663676416), clock 30, endpoint 29888318 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨2236570066, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2236570066 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 1941552 (mod 8388608): B = 2236667986 (mod 9663676416), clock 30, endpoint 9963209 + 43046721 z. -/
def route395 : Chain :=
  ⟨⟨2236667986, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2236667986 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 1941618 (mod 8388608): B = 2236744018 (mod 9663676416), clock 30, endpoint 89671925 + 387420489 z. -/
def route396 : Chain :=
  ⟨⟨2236744018, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2236744018 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 1942154 (mod 8388608): B = 2237361490 (mod 9663676416), clock 30, endpoint 269090039 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨2237361490, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237361490 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 1942484 (mod 8388608): B = 2237741650 (mod 9663676416), clock 30, endpoint 89711921 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨2237741650, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237741650 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 1942682 (mod 8388608): B = 2237969746 (mod 9663676416), clock 30, endpoint 89721065 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨2237969746, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2237969746 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 1943089 (mod 8388608): B = 2238438610 (mod 9663676416), clock 30, endpoint 269219585 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨2238438610, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2238438610 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 1943491 (mod 8388608): B = 2238901714 (mod 9663676416), clock 30, endpoint 269275286 + 1162261467 z. -/
def route401 : Chain :=
  ⟨⟨2238901714, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2238901714 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 1943860 (mod 8388608): B = 2239326802 (mod 9663676416), clock 30, endpoint 89775470 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨2239326802, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2239326802 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 1945434 (mod 8388608): B = 2241140050 (mod 9663676416), clock 30, endpoint 808633469 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨2241140050, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241140050 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 1945709 (mod 8388608): B = 2241456850 (mod 9663676416), clock 30, endpoint 29953622 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨2241456850, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241456850 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 1946056 (mod 8388608): B = 2241856594 (mod 9663676416), clock 30, endpoint 89876891 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨2241856594, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241856594 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 1946066 (mod 8388608): B = 2241868114 (mod 9663676416), clock 30, endpoint 269632055 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨2241868114, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241868114 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 1946142 (mod 8388608): B = 2241955666 (mod 9663676416), clock 30, endpoint 269642585 + 1162261467 z. -/
def route407 : Chain :=
  ⟨⟨2241955666, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241955666 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 1946353 (mod 8388608): B = 2242198738 (mod 9663676416), clock 30, endpoint 89890607 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨2242198738, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242198738 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 1946462 (mod 8388608): B = 2242324306 (mod 9663676416), clock 30, endpoint 29965214 + 129140163 z. -/
def route409 : Chain :=
  ⟨⟨2242324306, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242324306 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 1946574 (mod 8388608): B = 2242453330 (mod 9663676416), clock 30, endpoint 809107319 + 3486784401 z. -/
def route410 : Chain :=
  ⟨⟨2242453330, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242453330 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 1946575 (mod 8388608): B = 2242454482 (mod 9663676416), clock 30, endpoint 269702579 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨2242454482, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242454482 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 1946688 (mod 8388608): B = 2242584658 (mod 9663676416), clock 30, endpoint 809154704 + 3486784401 z. -/
def route412 : Chain :=
  ⟨⟨2242584658, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2242584658 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 1948242 (mod 8388608): B = 2244374866 (mod 9663676416), clock 30, endpoint 809800634 + 3486784401 z. -/
def route413 : Chain :=
  ⟨⟨2244374866, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244374866 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 1948542 (mod 8388608): B = 2244720466 (mod 9663676416), clock 30, endpoint 29997236 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨2244720466, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244720466 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 1948613 (mod 8388608): B = 2244802258 (mod 9663676416), clock 30, endpoint 9999443 + 43046721 z. -/
def route415 : Chain :=
  ⟨⟨2244802258, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2244802258 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 1949105 (mod 8388608): B = 2245369042 (mod 9663676416), clock 30, endpoint 810159347 + 3486784401 z. -/
def route416 : Chain :=
  ⟨⟨2245369042, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245369042 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 1949190 (mod 8388608): B = 2245466962 (mod 9663676416), clock 30, endpoint 10002404 + 43046721 z. -/
def route417 : Chain :=
  ⟨⟨2245466962, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245466962 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 1949211 (mod 8388608): B = 2245491154 (mod 9663676416), clock 30, endpoint 90022601 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨2245491154, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245491154 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 1949265 (mod 8388608): B = 2245553362 (mod 9663676416), clock 30, endpoint 270075284 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨2245553362, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245553362 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 1949545 (mod 8388608): B = 2245875922 (mod 9663676416), clock 30, endpoint 90038027 + 387420489 z. -/
def route420 : Chain :=
  ⟨⟨2245875922, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245875922 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 1949547 (mod 8388608): B = 2245878226 (mod 9663676416), clock 30, endpoint 30012707 + 129140163 z. -/
def route421 : Chain :=
  ⟨⟨2245878226, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245878226 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 1949753 (mod 8388608): B = 2246115538 (mod 9663676416), clock 30, endpoint 10005293 + 43046721 z. -/
def route422 : Chain :=
  ⟨⟨2246115538, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246115538 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 1949918 (mod 8388608): B = 2246305618 (mod 9663676416), clock 30, endpoint 810497279 + 3486784401 z. -/
def route423 : Chain :=
  ⟨⟨2246305618, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246305618 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 1950226 (mod 8388608): B = 2246660434 (mod 9663676416), clock 30, endpoint 270208433 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨2246660434, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2246660434 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 1950731 (mod 8388608): B = 2247242194 (mod 9663676416), clock 30, endpoint 90092801 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨2247242194, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2247242194 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 1951141 (mod 8388608): B = 2247714514 (mod 9663676416), clock 30, endpoint 90111737 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨2247714514, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2247714514 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 1951598 (mod 8388608): B = 2248240978 (mod 9663676416), clock 30, endpoint 811195580 + 3486784401 z. -/
def route427 : Chain :=
  ⟨⟨2248240978, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248240978 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 1951632 (mod 8388608): B = 2248280146 (mod 9663676416), clock 30, endpoint 270403238 + 1162261467 z. -/
def route428 : Chain :=
  ⟨⟨2248280146, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248280146 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 1951902 (mod 8388608): B = 2248591186 (mod 9663676416), clock 30, endpoint 811321940 + 3486784401 z. -/
def route429 : Chain :=
  ⟨⟨2248591186, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248591186 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 1952008 (mod 8388608): B = 2248713298 (mod 9663676416), clock 30, endpoint 90151778 + 387420489 z. -/
def route430 : Chain :=
  ⟨⟨2248713298, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2248713298 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 1952525 (mod 8388608): B = 2249308882 (mod 9663676416), clock 30, endpoint 30058553 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨2249308882, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2249308882 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 1952766 (mod 8388608): B = 2249586514 (mod 9663676416), clock 30, endpoint 811681067 + 3486784401 z. -/
def route432 : Chain :=
  ⟨⟨2249586514, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2249586514 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 1952999 (mod 8388608): B = 2249854930 (mod 9663676416), clock 30, endpoint 811777916 + 3486784401 z. -/
def route433 : Chain :=
  ⟨⟨2249854930, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2249854930 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 1953231 (mod 8388608): B = 2250122194 (mod 9663676416), clock 30, endpoint 90208262 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨2250122194, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250122194 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 1953333 (mod 8388608): B = 2250239698 (mod 9663676416), clock 30, endpoint 30070991 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨2250239698, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250239698 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 1953426 (mod 8388608): B = 2250346834 (mod 9663676416), clock 30, endpoint 2435866202 + 10460353203 z. -/
def route436 : Chain :=
  ⟨⟨2250346834, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250346834 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 1953509 (mod 8388608): B = 2250442450 (mod 9663676416), clock 30, endpoint 270663302 + 1162261467 z. -/
def route437 : Chain :=
  ⟨⟨2250442450, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250442450 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 1953523 (mod 8388608): B = 2250458578 (mod 9663676416), clock 30, endpoint 30073916 + 129140163 z. -/
def route438 : Chain :=
  ⟨⟨2250458578, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250458578 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 1953637 (mod 8388608): B = 2250589906 (mod 9663676416), clock 30, endpoint 30075671 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨2250589906, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250589906 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 1953887 (mod 8388608): B = 2250877906 (mod 9663676416), clock 30, endpoint 270715673 + 1162261467 z. -/
def route440 : Chain :=
  ⟨⟨2250877906, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250877906 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 1953903 (mod 8388608): B = 2250896338 (mod 9663676416), clock 30, endpoint 30079766 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨2250896338, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250896338 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 1954815 (mod 8388608): B = 2251946962 (mod 9663676416), clock 30, endpoint 30093806 + 129140163 z. -/
def route442 : Chain :=
  ⟨⟨2251946962, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2251946962 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 1954951 (mod 8388608): B = 2252103634 (mod 9663676416), clock 30, endpoint 270863093 + 1162261467 z. -/
def route443 : Chain :=
  ⟨⟨2252103634, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252103634 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 1955283 (mod 8388608): B = 2252486098 (mod 9663676416), clock 30, endpoint 90303032 + 387420489 z. -/
def route444 : Chain :=
  ⟨⟨2252486098, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252486098 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 1955589 (mod 8388608): B = 2252838610 (mod 9663676416), clock 30, endpoint 30105722 + 129140163 z. -/
def route445 : Chain :=
  ⟨⟨2252838610, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252838610 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 1955967 (mod 8388608): B = 2253274066 (mod 9663676416), clock 30, endpoint 90334622 + 387420489 z. -/
def route446 : Chain :=
  ⟨⟨2253274066, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2253274066 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 1956034 (mod 8388608): B = 2253351250 (mod 9663676416), clock 30, endpoint 813039434 + 3486784401 z. -/
def route447 : Chain :=
  ⟨⟨2253351250, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2253351250 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 1956591 (mod 8388608): B = 2253992914 (mod 9663676416), clock 30, endpoint 90363440 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨2253992914, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2253992914 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 1956935 (mod 8388608): B = 2254389202 (mod 9663676416), clock 30, endpoint 10042148 + 43046721 z. -/
def route449 : Chain :=
  ⟨⟨2254389202, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254389202 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 1956943 (mod 8388608): B = 2254398418 (mod 9663676416), clock 30, endpoint 30126566 + 129140163 z. -/
def route450 : Chain :=
  ⟨⟨2254398418, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254398418 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 1957078 (mod 8388608): B = 2254553938 (mod 9663676416), clock 30, endpoint 813473381 + 3486784401 z. -/
def route451 : Chain :=
  ⟨⟨2254553938, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254553938 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 1957214 (mod 8388608): B = 2254710610 (mod 9663676416), clock 30, endpoint 90392213 + 387420489 z. -/
def route452 : Chain :=
  ⟨⟨2254710610, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2254710610 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 1957530 (mod 8388608): B = 2255074642 (mod 9663676416), clock 30, endpoint 271220420 + 1162261467 z. -/
def route453 : Chain :=
  ⟨⟨2255074642, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2255074642 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 1957551 (mod 8388608): B = 2255098834 (mod 9663676416), clock 30, endpoint 30135926 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨2255098834, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2255098834 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 1957684 (mod 8388608): B = 2255252050 (mod 9663676416), clock 30, endpoint 90413921 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨2255252050, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2255252050 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 1957944 (mod 8388608): B = 2255551570 (mod 9663676416), clock 30, endpoint 90425927 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨2255551570, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2255551570 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 1958119 (mod 8388608): B = 2255753170 (mod 9663676416), clock 30, endpoint 813906083 + 3486784401 z. -/
def route457 : Chain :=
  ⟨⟨2255753170, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2255753170 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 1958509 (mod 8388608): B = 2256202450 (mod 9663676416), clock 30, endpoint 30150674 + 129140163 z. -/
def route458 : Chain :=
  ⟨⟨2256202450, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256202450 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 1958645 (mod 8388608): B = 2256359122 (mod 9663676416), clock 30, endpoint 10050923 + 43046721 z. -/
def route459 : Chain :=
  ⟨⟨2256359122, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256359122 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 1959302 (mod 8388608): B = 2257115986 (mod 9663676416), clock 30, endpoint 90488645 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨2257115986, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257115986 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 1959642 (mod 8388608): B = 2257507666 (mod 9663676416), clock 30, endpoint 814539125 + 3486784401 z. -/
def route461 : Chain :=
  ⟨⟨2257507666, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257507666 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 1960059 (mod 8388608): B = 2257988050 (mod 9663676416), clock 30, endpoint 30174536 + 129140163 z. -/
def route462 : Chain :=
  ⟨⟨2257988050, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257988050 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 1961039 (mod 8388608): B = 2259117010 (mod 9663676416), clock 30, endpoint 10063208 + 43046721 z. -/
def route463 : Chain :=
  ⟨⟨2259117010, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259117010 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 1961774 (mod 8388608): B = 2259963730 (mod 9663676416), clock 30, endpoint 2446275917 + 10460353203 z. -/
def route464 : Chain :=
  ⟨⟨2259963730, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259963730 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 1961779 (mod 8388608): B = 2259969490 (mod 9663676416), clock 30, endpoint 2446282154 + 10460353203 z. -/
def route465 : Chain :=
  ⟨⟨2259969490, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2259969490 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 1962622 (mod 8388608): B = 2260940626 (mod 9663676416), clock 30, endpoint 271925930 + 1162261467 z. -/
def route466 : Chain :=
  ⟨⟨2260940626, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2260940626 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 1962747 (mod 8388608): B = 2261084626 (mod 9663676416), clock 30, endpoint 90647750 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨2261084626, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2261084626 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 1962750 (mod 8388608): B = 2261088082 (mod 9663676416), clock 30, endpoint 30215963 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨2261088082, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2261088082 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 1963028 (mod 8388608): B = 2261408338 (mod 9663676416), clock 30, endpoint 271982180 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨2261408338, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2261408338 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 1963256 (mod 8388608): B = 2261670994 (mod 9663676416), clock 30, endpoint 90671258 + 387420489 z. -/
def route470 : Chain :=
  ⟨⟨2261670994, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2261670994 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 1964074 (mod 8388608): B = 2262613330 (mod 9663676416), clock 30, endpoint 816381317 + 3486784401 z. -/
def route471 : Chain :=
  ⟨⟨2262613330, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262613330 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 1964275 (mod 8388608): B = 2262844882 (mod 9663676416), clock 30, endpoint 90718319 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨2262844882, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2262844882 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 1965638 (mod 8388608): B = 2264415058 (mod 9663676416), clock 30, endpoint 30260423 + 129140163 z. -/
def route473 : Chain :=
  ⟨⟨2264415058, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2264415058 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 1965714 (mod 8388608): B = 2264502610 (mod 9663676416), clock 30, endpoint 817062995 + 3486784401 z. -/
def route474 : Chain :=
  ⟨⟨2264502610, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2264502610 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 1965803 (mod 8388608): B = 2264605138 (mod 9663676416), clock 30, endpoint 90788888 + 387420489 z. -/
def route475 : Chain :=
  ⟨⟨2264605138, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2264605138 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 1966163 (mod 8388608): B = 2265019858 (mod 9663676416), clock 30, endpoint 272416547 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨2265019858, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265019858 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 1966191 (mod 8388608): B = 2265052114 (mod 9663676416), clock 30, endpoint 817261265 + 3486784401 z. -/
def route477 : Chain :=
  ⟨⟨2265052114, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265052114 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 1966286 (mod 8388608): B = 2265161554 (mod 9663676416), clock 30, endpoint 272433584 + 1162261467 z. -/
def route478 : Chain :=
  ⟨⟨2265161554, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265161554 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 1966514 (mod 8388608): B = 2265424210 (mod 9663676416), clock 30, endpoint 272465174 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨2265424210, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265424210 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 1966552 (mod 8388608): B = 2265467986 (mod 9663676416), clock 30, endpoint 272470439 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨2265467986, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265467986 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 1966681 (mod 8388608): B = 2265616594 (mod 9663676416), clock 30, endpoint 272488313 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨2265616594, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265616594 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 1966859 (mod 8388608): B = 2265821650 (mod 9663676416), clock 30, endpoint 90837659 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨2265821650, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265821650 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 1966943 (mod 8388608): B = 2265918418 (mod 9663676416), clock 30, endpoint 90841538 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨2265918418, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2265918418 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 1967110 (mod 8388608): B = 2266110802 (mod 9663676416), clock 30, endpoint 30283085 + 129140163 z. -/
def route484 : Chain :=
  ⟨⟨2266110802, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266110802 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 1967317 (mod 8388608): B = 2266349266 (mod 9663676416), clock 30, endpoint 30286271 + 129140163 z. -/
def route485 : Chain :=
  ⟨⟨2266349266, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266349266 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 1967399 (mod 8388608): B = 2266443730 (mod 9663676416), clock 30, endpoint 90862598 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨2266443730, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266443730 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 1967454 (mod 8388608): B = 2266507090 (mod 9663676416), clock 30, endpoint 272595413 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨2266507090, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266507090 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 1967503 (mod 8388608): B = 2266563538 (mod 9663676416), clock 30, endpoint 90867401 + 387420489 z. -/
def route488 : Chain :=
  ⟨⟨2266563538, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266563538 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 1967834 (mod 8388608): B = 2266944850 (mod 9663676416), clock 30, endpoint 272648063 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨2266944850, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266944850 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 1967865 (mod 8388608): B = 2266980562 (mod 9663676416), clock 30, endpoint 10098236 + 43046721 z. -/
def route490 : Chain :=
  ⟨⟨2266980562, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2266980562 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 1967954 (mod 8388608): B = 2267083090 (mod 9663676416), clock 30, endpoint 90888230 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨2267083090, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267083090 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 1968083 (mod 8388608): B = 2267231698 (mod 9663676416), clock 30, endpoint 90894188 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨2267231698, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267231698 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 1968105 (mod 8388608): B = 2267257042 (mod 9663676416), clock 30, endpoint 272685611 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨2267257042, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267257042 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 1968414 (mod 8388608): B = 2267613010 (mod 9663676416), clock 30, endpoint 272728424 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨2267613010, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267613010 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 1968566 (mod 8388608): B = 2267788114 (mod 9663676416), clock 30, endpoint 272749484 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨2267788114, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267788114 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 1968598 (mod 8388608): B = 2267824978 (mod 9663676416), clock 30, endpoint 818261750 + 3486784401 z. -/
def route496 : Chain :=
  ⟨⟨2267824978, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267824978 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 1968671 (mod 8388608): B = 2267909074 (mod 9663676416), clock 30, endpoint 30307115 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨2267909074, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267909074 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 1968691 (mod 8388608): B = 2267932114 (mod 9663676416), clock 30, endpoint 90922268 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨2267932114, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267932114 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 1968695 (mod 8388608): B = 2267936722 (mod 9663676416), clock 30, endpoint 272767358 + 1162261467 z. -/
def route499 : Chain :=
  ⟨⟨2267936722, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2267936722 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 1969311 (mod 8388608): B = 2268646354 (mod 9663676416), clock 30, endpoint 272852705 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨2268646354, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2268646354 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 1969621 (mod 8388608): B = 2269003474 (mod 9663676416), clock 30, endpoint 30321740 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨2269003474, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269003474 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 1969725 (mod 8388608): B = 2269123282 (mod 9663676416), clock 30, endpoint 30323342 + 129140163 z. -/
def route502 : Chain :=
  ⟨⟨2269123282, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269123282 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 1970373 (mod 8388608): B = 2269869778 (mod 9663676416), clock 30, endpoint 10111106 + 43046721 z. -/
def route503 : Chain :=
  ⟨⟨2269869778, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2269869778 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 1970501 (mod 8388608): B = 2270017234 (mod 9663676416), clock 30, endpoint 10111763 + 43046721 z. -/
def route504 : Chain :=
  ⟨⟨2270017234, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2270017234 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 1971031 (mod 8388608): B = 2270627794 (mod 9663676416), clock 30, endpoint 819273044 + 3486784401 z. -/
def route505 : Chain :=
  ⟨⟨2270627794, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2270627794 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 1971519 (mod 8388608): B = 2271189970 (mod 9663676416), clock 30, endpoint 819475886 + 3486784401 z. -/
def route506 : Chain :=
  ⟨⟨2271189970, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2271189970 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 1971790 (mod 8388608): B = 2271502162 (mod 9663676416), clock 30, endpoint 819588527 + 3486784401 z. -/
def route507 : Chain :=
  ⟨⟨2271502162, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2271502162 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 1972378 (mod 8388608): B = 2272179538 (mod 9663676416), clock 30, endpoint 819832934 + 3486784401 z. -/
def route508 : Chain :=
  ⟨⟨2272179538, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272179538 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 1972416 (mod 8388608): B = 2272223314 (mod 9663676416), clock 30, endpoint 819848729 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨2272223314, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272223314 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 1972424 (mod 8388608): B = 2272232530 (mod 9663676416), clock 30, endpoint 273284018 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨2272232530, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272232530 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 1972425 (mod 8388608): B = 2272233682 (mod 9663676416), clock 30, endpoint 10121636 + 43046721 z. -/
def route511 : Chain :=
  ⟨⟨2272233682, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272233682 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 1972754 (mod 8388608): B = 2272612690 (mod 9663676416), clock 30, endpoint 273329741 + 1162261467 z. -/
def route512 : Chain :=
  ⟨⟨2272612690, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272612690 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 1972825 (mod 8388608): B = 2272694482 (mod 9663676416), clock 30, endpoint 91113194 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨2272694482, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272694482 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 1972948 (mod 8388608): B = 2272836178 (mod 9663676416), clock 30, endpoint 820069859 + 3486784401 z. -/
def route514 : Chain :=
  ⟨⟨2272836178, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2272836178 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 1973155 (mod 8388608): B = 2273074642 (mod 9663676416), clock 30, endpoint 30376145 + 129140163 z. -/
def route515 : Chain :=
  ⟨⟨2273074642, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273074642 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 1973236 (mod 8388608): B = 2273167954 (mod 9663676416), clock 30, endpoint 91132175 + 387420489 z. -/
def route516 : Chain :=
  ⟨⟨2273167954, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273167954 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 1973890 (mod 8388608): B = 2273921362 (mod 9663676416), clock 30, endpoint 91162379 + 387420489 z. -/
def route517 : Chain :=
  ⟨⟨2273921362, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2273921362 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 1974072 (mod 8388608): B = 2274131026 (mod 9663676416), clock 30, endpoint 91170785 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨2274131026, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274131026 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 1974160 (mod 8388608): B = 2274232402 (mod 9663676416), clock 30, endpoint 273524546 + 1162261467 z. -/
def route519 : Chain :=
  ⟨⟨2274232402, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274232402 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 1974388 (mod 8388608): B = 2274495058 (mod 9663676416), clock 30, endpoint 273556136 + 1162261467 z. -/
def route520 : Chain :=
  ⟨⟨2274495058, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274495058 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 1974414 (mod 8388608): B = 2274525010 (mod 9663676416), clock 30, endpoint 91186580 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨2274525010, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274525010 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 1974449 (mod 8388608): B = 2274565330 (mod 9663676416), clock 30, endpoint 273564587 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨2274565330, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274565330 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 1974718 (mod 8388608): B = 2274875218 (mod 9663676416), clock 30, endpoint 91200620 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨2274875218, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2274875218 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 1975110 (mod 8388608): B = 2275326802 (mod 9663676416), clock 30, endpoint 273656171 + 1162261467 z. -/
def route524 : Chain :=
  ⟨⟨2275326802, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2275326802 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 1975859 (mod 8388608): B = 2276189650 (mod 9663676416), clock 30, endpoint 821279837 + 3486784401 z. -/
def route525 : Chain :=
  ⟨⟨2276189650, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276189650 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 1976102 (mod 8388608): B = 2276469586 (mod 9663676416), clock 30, endpoint 30421514 + 129140163 z. -/
def route526 : Chain :=
  ⟨⟨2276469586, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276469586 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 1976383 (mod 8388608): B = 2276793298 (mod 9663676416), clock 30, endpoint 91277516 + 387420489 z. -/
def route527 : Chain :=
  ⟨⟨2276793298, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2276793298 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 1977138 (mod 8388608): B = 2277663058 (mod 9663676416), clock 30, endpoint 30437462 + 129140163 z. -/
def route528 : Chain :=
  ⟨⟨2277663058, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2277663058 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 1977713 (mod 8388608): B = 2278325458 (mod 9663676416), clock 30, endpoint 91338941 + 387420489 z. -/
def route529 : Chain :=
  ⟨⟨2278325458, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278325458 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 1977730 (mod 8388608): B = 2278345042 (mod 9663676416), clock 30, endpoint 274019177 + 1162261467 z. -/
def route530 : Chain :=
  ⟨⟨2278345042, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278345042 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 1977751 (mod 8388608): B = 2278369234 (mod 9663676416), clock 30, endpoint 91340696 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨2278369234, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278369234 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 1977806 (mod 8388608): B = 2278432594 (mod 9663676416), clock 30, endpoint 274029707 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨2278432594, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278432594 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 1977998 (mod 8388608): B = 2278653778 (mod 9663676416), clock 30, endpoint 274056311 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨2278653778, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278653778 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 1978056 (mod 8388608): B = 2278720594 (mod 9663676416), clock 30, endpoint 274064345 + 1162261467 z. -/
def route534 : Chain :=
  ⟨⟨2278720594, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278720594 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 1978808 (mod 8388608): B = 2279586898 (mod 9663676416), clock 30, endpoint 822505610 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨2279586898, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2279586898 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 1979727 (mod 8388608): B = 2280645586 (mod 9663676416), clock 30, endpoint 91431956 + 387420489 z. -/
def route536 : Chain :=
  ⟨⟨2280645586, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2280645586 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 1979803 (mod 8388608): B = 2280733138 (mod 9663676416), clock 30, endpoint 91435466 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨2280733138, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2280733138 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 1979821 (mod 8388608): B = 2280753874 (mod 9663676416), clock 30, endpoint 10159589 + 43046721 z. -/
def route538 : Chain :=
  ⟨⟨2280753874, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2280753874 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 1979949 (mod 8388608): B = 2280901330 (mod 9663676416), clock 30, endpoint 10160246 + 43046721 z. -/
def route539 : Chain :=
  ⟨⟨2280901330, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2280901330 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 1980228 (mod 8388608): B = 2281222738 (mod 9663676416), clock 30, endpoint 91455095 + 387420489 z. -/
def route540 : Chain :=
  ⟨⟨2281222738, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2281222738 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 1980670 (mod 8388608): B = 2281731922 (mod 9663676416), clock 30, endpoint 823279565 + 3486784401 z. -/
def route541 : Chain :=
  ⟨⟨2281731922, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2281731922 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 1981254 (mod 8388608): B = 2282404690 (mod 9663676416), clock 30, endpoint 91502480 + 387420489 z. -/
def route542 : Chain :=
  ⟨⟨2282404690, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2282404690 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 1981532 (mod 8388608): B = 2282724946 (mod 9663676416), clock 30, endpoint 274545956 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨2282724946, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2282724946 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 1981582 (mod 8388608): B = 2282782546 (mod 9663676416), clock 30, endpoint 823658645 + 3486784401 z. -/
def route544 : Chain :=
  ⟨⟨2282782546, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2282782546 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 1981893 (mod 8388608): B = 2283140818 (mod 9663676416), clock 30, endpoint 91531991 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨2283140818, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283140818 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 1982019 (mod 8388608): B = 2283285970 (mod 9663676416), clock 30, endpoint 274613429 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨2283285970, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283285970 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 1982222 (mod 8388608): B = 2283519826 (mod 9663676416), clock 30, endpoint 10171910 + 43046721 z. -/
def route547 : Chain :=
  ⟨⟨2283519826, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283519826 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 1982298 (mod 8388608): B = 2283607378 (mod 9663676416), clock 30, endpoint 274652084 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨2283607378, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283607378 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 1982319 (mod 8388608): B = 2283631570 (mod 9663676416), clock 30, endpoint 91551665 + 387420489 z. -/
def route549 : Chain :=
  ⟨⟨2283631570, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283631570 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 1982373 (mod 8388608): B = 2283693778 (mod 9663676416), clock 30, endpoint 274662476 + 1162261467 z. -/
def route550 : Chain :=
  ⟨⟨2283693778, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2283693778 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 1982830 (mod 8388608): B = 2284220242 (mod 9663676416), clock 30, endpoint 274725794 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨2284220242, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2284220242 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 1983106 (mod 8388608): B = 2284538194 (mod 9663676416), clock 30, endpoint 274764035 + 1162261467 z. -/
def route552 : Chain :=
  ⟨⟨2284538194, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2284538194 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 1983186 (mod 8388608): B = 2284630354 (mod 9663676416), clock 30, endpoint 824325356 + 3486784401 z. -/
def route553 : Chain :=
  ⟨⟨2284630354, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2284630354 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 1983520 (mod 8388608): B = 2285015122 (mod 9663676416), clock 30, endpoint 91607132 + 387420489 z. -/
def route554 : Chain :=
  ⟨⟨2285015122, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2285015122 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 1983839 (mod 8388608): B = 2285382610 (mod 9663676416), clock 30, endpoint 91621865 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨2285382610, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2285382610 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 1984173 (mod 8388608): B = 2285767378 (mod 9663676416), clock 30, endpoint 91637291 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨2285767378, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2285767378 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 1984589 (mod 8388608): B = 2286246610 (mod 9663676416), clock 30, endpoint 91656503 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨2286246610, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2286246610 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 1984663 (mod 8388608): B = 2286331858 (mod 9663676416), clock 30, endpoint 824939282 + 3486784401 z. -/
def route558 : Chain :=
  ⟨⟨2286331858, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2286331858 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 1984831 (mod 8388608): B = 2286525394 (mod 9663676416), clock 30, endpoint 275003039 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨2286525394, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2286525394 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 1984943 (mod 8388608): B = 2286654418 (mod 9663676416), clock 30, endpoint 2475166997 + 10460353203 z. -/
def route560 : Chain :=
  ⟨⟨2286654418, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2286654418 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 1984958 (mod 8388608): B = 2286671698 (mod 9663676416), clock 30, endpoint 275020634 + 1162261467 z. -/
def route561 : Chain :=
  ⟨⟨2286671698, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2286671698 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 1985387 (mod 8388608): B = 2287165906 (mod 9663676416), clock 30, endpoint 91693358 + 387420489 z. -/
def route562 : Chain :=
  ⟨⟨2287165906, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2287165906 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 1985855 (mod 8388608): B = 2287705042 (mod 9663676416), clock 30, endpoint 275144915 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨2287705042, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2287705042 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 1985999 (mod 8388608): B = 2287870930 (mod 9663676416), clock 30, endpoint 30573875 + 129140163 z. -/
def route564 : Chain :=
  ⟨⟨2287870930, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2287870930 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 1986066 (mod 8388608): B = 2287948114 (mod 9663676416), clock 30, endpoint 2476567343 + 10460353203 z. -/
def route565 : Chain :=
  ⟨⟨2287948114, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2287948114 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 1987123 (mod 8388608): B = 2289165778 (mod 9663676416), clock 30, endpoint 825961799 + 3486784401 z. -/
def route566 : Chain :=
  ⟨⟨2289165778, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2289165778 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 1987163 (mod 8388608): B = 2289211858 (mod 9663676416), clock 30, endpoint 30591794 + 129140163 z. -/
def route567 : Chain :=
  ⟨⟨2289211858, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2289211858 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 1987885 (mod 8388608): B = 2290043602 (mod 9663676416), clock 30, endpoint 30602909 + 129140163 z. -/
def route568 : Chain :=
  ⟨⟨2290043602, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2290043602 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 1988248 (mod 8388608): B = 2290461778 (mod 9663676416), clock 30, endpoint 826429412 + 3486784401 z. -/
def route569 : Chain :=
  ⟨⟨2290461778, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2290461778 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 1988293 (mod 8388608): B = 2290513618 (mod 9663676416), clock 30, endpoint 30609191 + 129140163 z. -/
def route570 : Chain :=
  ⟨⟨2290513618, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2290513618 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 1988415 (mod 8388608): B = 2290654162 (mod 9663676416), clock 30, endpoint 826498829 + 3486784401 z. -/
def route571 : Chain :=
  ⟨⟨2290654162, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2290654162 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 1988438 (mod 8388608): B = 2290680658 (mod 9663676416), clock 30, endpoint 826508387 + 3486784401 z. -/
def route572 : Chain :=
  ⟨⟨2290680658, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2290680658 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 1988726 (mod 8388608): B = 2291012434 (mod 9663676416), clock 30, endpoint 91847567 + 387420489 z. -/
def route573 : Chain :=
  ⟨⟨2291012434, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2291012434 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 1988918 (mod 8388608): B = 2291233618 (mod 9663676416), clock 30, endpoint 275569301 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨2291233618, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2291233618 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 1989068 (mod 8388608): B = 2291406418 (mod 9663676416), clock 30, endpoint 91863362 + 387420489 z. -/
def route575 : Chain :=
  ⟨⟨2291406418, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2291406418 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 1989130 (mod 8388608): B = 2291477842 (mod 9663676416), clock 30, endpoint 275598674 + 1162261467 z. -/
def route576 : Chain :=
  ⟨⟨2291477842, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2291477842 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 1989684 (mod 8388608): B = 2292116050 (mod 9663676416), clock 30, endpoint 91891811 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨2292116050, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2292116050 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 1989706 (mod 8388608): B = 2292141394 (mod 9663676416), clock 30, endpoint 275678480 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨2292141394, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2292141394 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 1989896 (mod 8388608): B = 2292360274 (mod 9663676416), clock 30, endpoint 275704805 + 1162261467 z. -/
def route579 : Chain :=
  ⟨⟨2292360274, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2292360274 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 1989934 (mod 8388608): B = 2292404050 (mod 9663676416), clock 30, endpoint 275710070 + 1162261467 z. -/
def route580 : Chain :=
  ⟨⟨2292404050, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2292404050 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 1990309 (mod 8388608): B = 2292836050 (mod 9663676416), clock 30, endpoint 10213409 + 43046721 z. -/
def route581 : Chain :=
  ⟨⟨2292836050, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2292836050 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 1990558 (mod 8388608): B = 2293122898 (mod 9663676416), clock 30, endpoint 91932176 + 387420489 z. -/
def route582 : Chain :=
  ⟨⟨2293122898, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293122898 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 1990623 (mod 8388608): B = 2293197778 (mod 9663676416), clock 30, endpoint 275805533 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨2293197778, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293197778 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 1990904 (mod 8388608): B = 2293521490 (mod 9663676416), clock 30, endpoint 275844467 + 1162261467 z. -/
def route584 : Chain :=
  ⟨⟨2293521490, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293521490 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 1991006 (mod 8388608): B = 2293638994 (mod 9663676416), clock 30, endpoint 91952867 + 387420489 z. -/
def route585 : Chain :=
  ⟨⟨2293638994, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293638994 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 1991079 (mod 8388608): B = 2293723090 (mod 9663676416), clock 30, endpoint 275868713 + 1162261467 z. -/
def route586 : Chain :=
  ⟨⟨2293723090, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293723090 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 1991080 (mod 8388608): B = 2293724242 (mod 9663676416), clock 30, endpoint 91956284 + 387420489 z. -/
def route587 : Chain :=
  ⟨⟨2293724242, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293724242 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 1991335 (mod 8388608): B = 2294018002 (mod 9663676416), clock 30, endpoint 275904182 + 1162261467 z. -/
def route588 : Chain :=
  ⟨⟨2294018002, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294018002 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 1991535 (mod 8388608): B = 2294248402 (mod 9663676416), clock 30, endpoint 275931893 + 1162261467 z. -/
def route589 : Chain :=
  ⟨⟨2294248402, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294248402 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 1991622 (mod 8388608): B = 2294348626 (mod 9663676416), clock 30, endpoint 91981316 + 387420489 z. -/
def route590 : Chain :=
  ⟨⟨2294348626, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294348626 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 1991987 (mod 8388608): B = 2294769106 (mod 9663676416), clock 30, endpoint 91998173 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨2294769106, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2294769106 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 1992389 (mod 8388608): B = 2295232210 (mod 9663676416), clock 30, endpoint 10224083 + 43046721 z. -/
def route592 : Chain :=
  ⟨⟨2295232210, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2295232210 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 1993230 (mod 8388608): B = 2296201042 (mod 9663676416), clock 30, endpoint 276166739 + 1162261467 z. -/
def route593 : Chain :=
  ⟨⟨2296201042, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2296201042 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 1993616 (mod 8388608): B = 2296645714 (mod 9663676416), clock 30, endpoint 30691136 + 129140163 z. -/
def route594 : Chain :=
  ⟨⟨2296645714, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2296645714 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 1993735 (mod 8388608): B = 2296782802 (mod 9663676416), clock 30, endpoint 92078903 + 387420489 z. -/
def route595 : Chain :=
  ⟨⟨2296782802, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2296782802 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 1994114 (mod 8388608): B = 2297219410 (mod 9663676416), clock 30, endpoint 828867656 + 3486784401 z. -/
def route596 : Chain :=
  ⟨⟨2297219410, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297219410 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 1994286 (mod 8388608): B = 2297417554 (mod 9663676416), clock 30, endpoint 276313052 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨2297417554, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297417554 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 1994360 (mod 8388608): B = 2297502802 (mod 9663676416), clock 30, endpoint 276323303 + 1162261467 z. -/
def route598 : Chain :=
  ⟨⟨2297502802, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297502802 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 1994617 (mod 8388608): B = 2297798866 (mod 9663676416), clock 30, endpoint 3411839 + 14348907 z. -/
def route599 : Chain :=
  ⟨⟨2297798866, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297798866 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 1994754 (mod 8388608): B = 2297956690 (mod 9663676416), clock 30, endpoint 829133678 + 3486784401 z. -/
def route600 : Chain :=
  ⟨⟨2297956690, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2297956690 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 1995782 (mod 8388608): B = 2299140946 (mod 9663676416), clock 30, endpoint 30724481 + 129140163 z. -/
def route601 : Chain :=
  ⟨⟨2299140946, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2299140946 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 1996751 (mod 8388608): B = 2300257234 (mod 9663676416), clock 30, endpoint 92218196 + 387420489 z. -/
def route602 : Chain :=
  ⟨⟨2300257234, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300257234 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 1997041 (mod 8388608): B = 2300591314 (mod 9663676416), clock 30, endpoint 92231588 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨2300591314, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300591314 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 1997079 (mod 8388608): B = 2300635090 (mod 9663676416), clock 30, endpoint 92233343 + 387420489 z. -/
def route604 : Chain :=
  ⟨⟨2300635090, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300635090 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 1997171 (mod 8388608): B = 2300741074 (mod 9663676416), clock 30, endpoint 830138321 + 3486784401 z. -/
def route605 : Chain :=
  ⟨⟨2300741074, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300741074 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 1997477 (mod 8388608): B = 2301093586 (mod 9663676416), clock 30, endpoint 10250192 + 43046721 z. -/
def route606 : Chain :=
  ⟨⟨2301093586, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301093586 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 1997657 (mod 8388608): B = 2301300946 (mod 9663676416), clock 30, endpoint 92260037 + 387420489 z. -/
def route607 : Chain :=
  ⟨⟨2301300946, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301300946 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 1997809 (mod 8388608): B = 2301476050 (mod 9663676416), clock 30, endpoint 92267057 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨2301476050, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301476050 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 1997991 (mod 8388608): B = 2301685714 (mod 9663676416), clock 30, endpoint 92275463 + 387420489 z. -/
def route609 : Chain :=
  ⟨⟨2301685714, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301685714 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 1998079 (mod 8388608): B = 2301787090 (mod 9663676416), clock 30, endpoint 276838580 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨2301787090, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301787090 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 1998151 (mod 8388608): B = 2301870034 (mod 9663676416), clock 30, endpoint 92282852 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨2301870034, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2301870034 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 1998383 (mod 8388608): B = 2302137298 (mod 9663676416), clock 30, endpoint 276880700 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨2302137298, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2302137298 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 1998569 (mod 8388608): B = 2302351570 (mod 9663676416), clock 30, endpoint 92302157 + 387420489 z. -/
def route613 : Chain :=
  ⟨⟨2302351570, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2302351570 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 1998763 (mod 8388608): B = 2302575058 (mod 9663676416), clock 30, endpoint 276933350 + 1162261467 z. -/
def route614 : Chain :=
  ⟨⟨2302575058, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2302575058 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 1999014 (mod 8388608): B = 2302864210 (mod 9663676416), clock 30, endpoint 276968126 + 1162261467 z. -/
def route615 : Chain :=
  ⟨⟨2302864210, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2302864210 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 1999053 (mod 8388608): B = 2302909138 (mod 9663676416), clock 30, endpoint 92324510 + 387420489 z. -/
def route616 : Chain :=
  ⟨⟨2302909138, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2302909138 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 1999063 (mod 8388608): B = 2302920658 (mod 9663676416), clock 30, endpoint 92324972 + 387420489 z. -/
def route617 : Chain :=
  ⟨⟨2302920658, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2302920658 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 1999215 (mod 8388608): B = 2303095762 (mod 9663676416), clock 30, endpoint 92331992 + 387420489 z. -/
def route618 : Chain :=
  ⟨⟨2303095762, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2303095762 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 1999978 (mod 8388608): B = 2303974738 (mod 9663676416), clock 30, endpoint 831305069 + 3486784401 z. -/
def route619 : Chain :=
  ⟨⟨2303974738, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2303974738 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 2000397 (mod 8388608): B = 2304457426 (mod 9663676416), clock 30, endpoint 277159745 + 1162261467 z. -/
def route620 : Chain :=
  ⟨⟨2304457426, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2304457426 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 2001089 (mod 8388608): B = 2305254610 (mod 9663676416), clock 30, endpoint 277255622 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨2305254610, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2305254610 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 2001381 (mod 8388608): B = 2305590994 (mod 9663676416), clock 30, endpoint 92432027 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨2305590994, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2305590994 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 2002024 (mod 8388608): B = 2306331730 (mod 9663676416), clock 30, endpoint 2496466514 + 10460353203 z. -/
def route623 : Chain :=
  ⟨⟨2306331730, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2306331730 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 2002727 (mod 8388608): B = 2307141586 (mod 9663676416), clock 30, endpoint 832447712 + 3486784401 z. -/
def route624 : Chain :=
  ⟨⟨2307141586, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2307141586 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 2002779 (mod 8388608): B = 2307201490 (mod 9663676416), clock 30, endpoint 92496593 + 387420489 z. -/
def route625 : Chain :=
  ⟨⟨2307201490, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2307201490 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 2003085 (mod 8388608): B = 2307554002 (mod 9663676416), clock 30, endpoint 30836909 + 129140163 z. -/
def route626 : Chain :=
  ⟨⟨2307554002, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2307554002 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 2003534 (mod 8388608): B = 2308071250 (mod 9663676416), clock 30, endpoint 277594382 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨2308071250, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308071250 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 2003639 (mod 8388608): B = 2308192210 (mod 9663676416), clock 30, endpoint 832826792 + 3486784401 z. -/
def route628 : Chain :=
  ⟨⟨2308192210, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308192210 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 2003646 (mod 8388608): B = 2308200274 (mod 9663676416), clock 30, endpoint 92536634 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨2308200274, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308200274 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 2003874 (mod 8388608): B = 2308462930 (mod 9663676416), clock 30, endpoint 92547164 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨2308462930, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2308462930 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 2004482 (mod 8388608): B = 2309163346 (mod 9663676416), clock 30, endpoint 92575244 + 387420489 z. -/
def route631 : Chain :=
  ⟨⟨2309163346, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309163346 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 2004614 (mod 8388608): B = 2309315410 (mod 9663676416), clock 30, endpoint 3428939 + 14348907 z. -/
def route632 : Chain :=
  ⟨⟨2309315410, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309315410 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 2004653 (mod 8388608): B = 2309360338 (mod 9663676416), clock 30, endpoint 277749425 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨2309360338, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309360338 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 2004978 (mod 8388608): B = 2309734738 (mod 9663676416), clock 30, endpoint 277794452 + 1162261467 z. -/
def route634 : Chain :=
  ⟨⟨2309734738, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309734738 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 2005014 (mod 8388608): B = 2309776210 (mod 9663676416), clock 30, endpoint 92599814 + 387420489 z. -/
def route635 : Chain :=
  ⟨⟨2309776210, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309776210 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 2005330 (mod 8388608): B = 2310140242 (mod 9663676416), clock 30, endpoint 277843223 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨2310140242, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2310140242 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 2005690 (mod 8388608): B = 2310554962 (mod 9663676416), clock 30, endpoint 277893101 + 1162261467 z. -/
def route637 : Chain :=
  ⟨⟨2310554962, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2310554962 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 2006960 (mod 8388608): B = 2312018002 (mod 9663676416), clock 30, endpoint 92689688 + 387420489 z. -/
def route638 : Chain :=
  ⟨⟨2312018002, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312018002 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 2007025 (mod 8388608): B = 2312092882 (mod 9663676416), clock 30, endpoint 278078069 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨2312092882, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312092882 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 2007078 (mod 8388608): B = 2312153938 (mod 9663676416), clock 30, endpoint 278085413 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨2312153938, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312153938 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 2007213 (mod 8388608): B = 2312309458 (mod 9663676416), clock 30, endpoint 30900458 + 129140163 z. -/
def route641 : Chain :=
  ⟨⟨2312309458, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312309458 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 2007447 (mod 8388608): B = 2312579026 (mod 9663676416), clock 30, endpoint 834409613 + 3486784401 z. -/
def route642 : Chain :=
  ⟨⟨2312579026, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312579026 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 2007597 (mod 8388608): B = 2312751826 (mod 9663676416), clock 30, endpoint 3434042 + 14348907 z. -/
def route643 : Chain :=
  ⟨⟨2312751826, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2312751826 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 2008239 (mod 8388608): B = 2313491410 (mod 9663676416), clock 30, endpoint 30916253 + 129140163 z. -/
def route644 : Chain :=
  ⟨⟨2313491410, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2313491410 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 2008279 (mod 8388608): B = 2313537490 (mod 9663676416), clock 30, endpoint 278251814 + 1162261467 z. -/
def route645 : Chain :=
  ⟨⟨2313537490, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2313537490 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 2008422 (mod 8388608): B = 2313702226 (mod 9663676416), clock 30, endpoint 30919070 + 129140163 z. -/
def route646 : Chain :=
  ⟨⟨2313702226, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2313702226 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 2008948 (mod 8388608): B = 2314308178 (mod 9663676416), clock 30, endpoint 278344505 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨2314308178, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2314308178 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 2009698 (mod 8388608): B = 2315172178 (mod 9663676416), clock 30, endpoint 278448419 + 1162261467 z. -/
def route648 : Chain :=
  ⟨⟨2315172178, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315172178 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 2009736 (mod 8388608): B = 2315215954 (mod 9663676416), clock 30, endpoint 278453684 + 1162261467 z. -/
def route649 : Chain :=
  ⟨⟨2315215954, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315215954 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 2009812 (mod 8388608): B = 2315303506 (mod 9663676416), clock 30, endpoint 278464214 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨2315303506, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315303506 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 2009946 (mod 8388608): B = 2315457874 (mod 9663676416), clock 30, endpoint 835448339 + 3486784401 z. -/
def route651 : Chain :=
  ⟨⟨2315457874, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315457874 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 2010282 (mod 8388608): B = 2315844946 (mod 9663676416), clock 30, endpoint 835588001 + 3486784401 z. -/
def route652 : Chain :=
  ⟨⟨2315844946, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315844946 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 2010488 (mod 8388608): B = 2316082258 (mod 9663676416), clock 30, endpoint 30950876 + 129140163 z. -/
def route653 : Chain :=
  ⟨⟨2316082258, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2316082258 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 2010910 (mod 8388608): B = 2316568402 (mod 9663676416), clock 30, endpoint 2507547098 + 10460353203 z. -/
def route654 : Chain :=
  ⟨⟨2316568402, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2316568402 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 2011029 (mod 8388608): B = 2316705490 (mod 9663676416), clock 30, endpoint 10319735 + 43046721 z. -/
def route655 : Chain :=
  ⟨⟨2316705490, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2316705490 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 2011657 (mod 8388608): B = 2317428946 (mod 9663676416), clock 30, endpoint 92906615 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨2317428946, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317428946 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 2011702 (mod 8388608): B = 2317480786 (mod 9663676416), clock 30, endpoint 278726078 + 1162261467 z. -/
def route657 : Chain :=
  ⟨⟨2317480786, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317480786 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 2011992 (mod 8388608): B = 2317814866 (mod 9663676416), clock 30, endpoint 836298776 + 3486784401 z. -/
def route658 : Chain :=
  ⟨⟨2317814866, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317814866 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 2012075 (mod 8388608): B = 2317910482 (mod 9663676416), clock 30, endpoint 92925920 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨2317910482, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2317910482 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 2012222 (mod 8388608): B = 2318079826 (mod 9663676416), clock 30, endpoint 30977570 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨2318079826, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2318079826 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 2012227 (mod 8388608): B = 2318085586 (mod 9663676416), clock 30, endpoint 92932940 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨2318085586, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2318085586 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 2012911 (mod 8388608): B = 2318873554 (mod 9663676416), clock 30, endpoint 92964530 + 387420489 z. -/
def route662 : Chain :=
  ⟨⟨2318873554, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2318873554 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 2013443 (mod 8388608): B = 2319486418 (mod 9663676416), clock 30, endpoint 92989100 + 387420489 z. -/
def route663 : Chain :=
  ⟨⟨2319486418, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2319486418 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 2013566 (mod 8388608): B = 2319628114 (mod 9663676416), clock 30, endpoint 30998261 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨2319628114, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2319628114 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 2013687 (mod 8388608): B = 2319767506 (mod 9663676416), clock 30, endpoint 837003314 + 3486784401 z. -/
def route665 : Chain :=
  ⟨⟨2319767506, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2319767506 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 2013695 (mod 8388608): B = 2319776722 (mod 9663676416), clock 30, endpoint 279002213 + 1162261467 z. -/
def route666 : Chain :=
  ⟨⟨2319776722, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2319776722 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 2013785 (mod 8388608): B = 2319880402 (mod 9663676416), clock 30, endpoint 93004895 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨2319880402, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2319880402 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 2013943 (mod 8388608): B = 2320062418 (mod 9663676416), clock 30, endpoint 31004066 + 129140163 z. -/
def route668 : Chain :=
  ⟨⟨2320062418, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320062418 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 2013944 (mod 8388608): B = 2320063570 (mod 9663676416), clock 30, endpoint 93012239 + 387420489 z. -/
def route669 : Chain :=
  ⟨⟨2320063570, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320063570 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 2014162 (mod 8388608): B = 2320314706 (mod 9663676416), clock 30, endpoint 279066917 + 1162261467 z. -/
def route670 : Chain :=
  ⟨⟨2320314706, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320314706 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 2014200 (mod 8388608): B = 2320358482 (mod 9663676416), clock 30, endpoint 279072182 + 1162261467 z. -/
def route671 : Chain :=
  ⟨⟨2320358482, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320358482 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 2014553 (mod 8388608): B = 2320765138 (mod 9663676416), clock 30, endpoint 93040364 + 387420489 z. -/
def route672 : Chain :=
  ⟨⟨2320765138, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2320765138 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 2015378 (mod 8388608): B = 2321715538 (mod 9663676416), clock 30, endpoint 279235397 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨2321715538, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321715538 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 2015495 (mod 8388608): B = 2321850322 (mod 9663676416), clock 30, endpoint 93083870 + 387420489 z. -/
def route674 : Chain :=
  ⟨⟨2321850322, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321850322 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 2015621 (mod 8388608): B = 2321995474 (mod 9663676416), clock 30, endpoint 279269066 + 1162261467 z. -/
def route675 : Chain :=
  ⟨⟨2321995474, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2321995474 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 2015661 (mod 8388608): B = 2322041554 (mod 9663676416), clock 30, endpoint 93091538 + 387420489 z. -/
def route676 : Chain :=
  ⟨⟨2322041554, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2322041554 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 2015735 (mod 8388608): B = 2322126802 (mod 9663676416), clock 30, endpoint 279284861 + 1162261467 z. -/
def route677 : Chain :=
  ⟨⟨2322126802, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2322126802 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 2016267 (mod 8388608): B = 2322739666 (mod 9663676416), clock 30, endpoint 279358571 + 1162261467 z. -/
def route678 : Chain :=
  ⟨⟨2322739666, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2322739666 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 2016326 (mod 8388608): B = 2322807634 (mod 9663676416), clock 30, endpoint 31040750 + 129140163 z. -/
def route679 : Chain :=
  ⟨⟨2322807634, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2322807634 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 2016699 (mod 8388608): B = 2323237330 (mod 9663676416), clock 30, endpoint 31046492 + 129140163 z. -/
def route680 : Chain :=
  ⟨⟨2323237330, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323237330 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 2016792 (mod 8388608): B = 2323344466 (mod 9663676416), clock 30, endpoint 2514881783 + 10460353203 z. -/
def route681 : Chain :=
  ⟨⟨2323344466, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323344466 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 2017193 (mod 8388608): B = 2323806418 (mod 9663676416), clock 30, endpoint 31054097 + 129140163 z. -/
def route682 : Chain :=
  ⟨⟨2323806418, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2323806418 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 2017407 (mod 8388608): B = 2324052946 (mod 9663676416), clock 30, endpoint 279516521 + 1162261467 z. -/
def route683 : Chain :=
  ⟨⟨2324052946, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324052946 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 2017426 (mod 8388608): B = 2324074834 (mod 9663676416), clock 30, endpoint 93173051 + 387420489 z. -/
def route684 : Chain :=
  ⟨⟨2324074834, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324074834 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 2017438 (mod 8388608): B = 2324088658 (mod 9663676416), clock 30, endpoint 2515687328 + 10460353203 z. -/
def route685 : Chain :=
  ⟨⟨2324088658, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324088658 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 2017549 (mod 8388608): B = 2324216530 (mod 9663676416), clock 30, endpoint 31059578 + 129140163 z. -/
def route686 : Chain :=
  ⟨⟨2324216530, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324216530 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 2017590 (mod 8388608): B = 2324263762 (mod 9663676416), clock 30, endpoint 2515876868 + 10460353203 z. -/
def route687 : Chain :=
  ⟨⟨2324263762, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324263762 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 2017649 (mod 8388608): B = 2324331730 (mod 9663676416), clock 30, endpoint 31061117 + 129140163 z. -/
def route688 : Chain :=
  ⟨⟨2324331730, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324331730 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 2018106 (mod 8388608): B = 2324858194 (mod 9663676416), clock 30, endpoint 279613367 + 1162261467 z. -/
def route689 : Chain :=
  ⟨⟨2324858194, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2324858194 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 2018575 (mod 8388608): B = 2325398482 (mod 9663676416), clock 30, endpoint 31075373 + 129140163 z. -/
def route690 : Chain :=
  ⟨⟨2325398482, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2325398482 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 2018583 (mod 8388608): B = 2325407698 (mod 9663676416), clock 30, endpoint 279679457 + 1162261467 z. -/
def route691 : Chain :=
  ⟨⟨2325407698, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2325407698 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 2018673 (mod 8388608): B = 2325511378 (mod 9663676416), clock 30, endpoint 839075780 + 3486784401 z. -/
def route692 : Chain :=
  ⟨⟨2325511378, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2325511378 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 2019121 (mod 8388608): B = 2326027474 (mod 9663676416), clock 30, endpoint 93251333 + 387420489 z. -/
def route693 : Chain :=
  ⟨⟨2326027474, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326027474 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 2019169 (mod 8388608): B = 2326082770 (mod 9663676416), clock 30, endpoint 31084517 + 129140163 z. -/
def route694 : Chain :=
  ⟨⟨2326082770, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326082770 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 2019813 (mod 8388608): B = 2326824658 (mod 9663676416), clock 30, endpoint 839549630 + 3486784401 z. -/
def route695 : Chain :=
  ⟨⟨2326824658, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326824658 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 2019870 (mod 8388608): B = 2326890322 (mod 9663676416), clock 30, endpoint 279857774 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨2326890322, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2326890322 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 2020200 (mod 8388608): B = 2327270482 (mod 9663676416), clock 30, endpoint 93301166 + 387420489 z. -/
def route697 : Chain :=
  ⟨⟨2327270482, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327270482 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 2020478 (mod 8388608): B = 2327590738 (mod 9663676416), clock 30, endpoint 2519478128 + 10460353203 z. -/
def route698 : Chain :=
  ⟨⟨2327590738, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327590738 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 2020627 (mod 8388608): B = 2327762386 (mod 9663676416), clock 30, endpoint 31106963 + 129140163 z. -/
def route699 : Chain :=
  ⟨⟨2327762386, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327762386 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 2020810 (mod 8388608): B = 2327973202 (mod 9663676416), clock 30, endpoint 279988013 + 1162261467 z. -/
def route700 : Chain :=
  ⟨⟨2327973202, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327973202 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 2020848 (mod 8388608): B = 2328016978 (mod 9663676416), clock 30, endpoint 31110365 + 129140163 z. -/
def route701 : Chain :=
  ⟨⟨2328016978, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328016978 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 2020969 (mod 8388608): B = 2328156370 (mod 9663676416), clock 30, endpoint 31112228 + 129140163 z. -/
def route702 : Chain :=
  ⟨⟨2328156370, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328156370 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 2021120 (mod 8388608): B = 2328330322 (mod 9663676416), clock 30, endpoint 93343655 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨2328330322, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328330322 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 2021136 (mod 8388608): B = 2328348754 (mod 9663676416), clock 30, endpoint 280033181 + 1162261467 z. -/
def route704 : Chain :=
  ⟨⟨2328348754, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328348754 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 2021234 (mod 8388608): B = 2328461650 (mod 9663676416), clock 30, endpoint 93348920 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨2328461650, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328461650 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 2021302 (mod 8388608): B = 2328539986 (mod 9663676416), clock 30, endpoint 93352061 + 387420489 z. -/
def route706 : Chain :=
  ⟨⟨2328539986, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328539986 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 2021428 (mod 8388608): B = 2328685138 (mod 9663676416), clock 30, endpoint 280073639 + 1162261467 z. -/
def route707 : Chain :=
  ⟨⟨2328685138, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328685138 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 2021517 (mod 8388608): B = 2328787666 (mod 9663676416), clock 30, endpoint 10373555 + 43046721 z. -/
def route708 : Chain :=
  ⟨⟨2328787666, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328787666 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 2021542 (mod 8388608): B = 2328816466 (mod 9663676416), clock 30, endpoint 280089434 + 1162261467 z. -/
def route709 : Chain :=
  ⟨⟨2328816466, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328816466 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 2021618 (mod 8388608): B = 2328904018 (mod 9663676416), clock 30, endpoint 280099964 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨2328904018, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2328904018 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 2022214 (mod 8388608): B = 2329590610 (mod 9663676416), clock 30, endpoint 93394181 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨2329590610, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2329590610 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 2022226 (mod 8388608): B = 2329604434 (mod 9663676416), clock 30, endpoint 280184204 + 1162261467 z. -/
def route712 : Chain :=
  ⟨⟨2329604434, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2329604434 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 2022997 (mod 8388608): B = 2330492626 (mod 9663676416), clock 30, endpoint 93430343 + 387420489 z. -/
def route713 : Chain :=
  ⟨⟨2330492626, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2330492626 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 2023220 (mod 8388608): B = 2330749522 (mod 9663676416), clock 30, endpoint 10382294 + 43046721 z. -/
def route714 : Chain :=
  ⟨⟨2330749522, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2330749522 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 2023387 (mod 8388608): B = 2330941906 (mod 9663676416), clock 30, endpoint 31149452 + 129140163 z. -/
def route715 : Chain :=
  ⟨⟨2330941906, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2330941906 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 2023510 (mod 8388608): B = 2331083602 (mod 9663676416), clock 30, endpoint 280362104 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨2331083602, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331083602 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 2023537 (mod 8388608): B = 2331114706 (mod 9663676416), clock 30, endpoint 93455282 + 387420489 z. -/
def route717 : Chain :=
  ⟨⟨2331114706, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331114706 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 2023843 (mod 8388608): B = 2331467218 (mod 9663676416), clock 30, endpoint 31156472 + 129140163 z. -/
def route718 : Chain :=
  ⟨⟨2331467218, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331467218 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 2023879 (mod 8388608): B = 2331508690 (mod 9663676416), clock 30, endpoint 93471077 + 387420489 z. -/
def route719 : Chain :=
  ⟨⟨2331508690, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2331508690 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 2024372 (mod 8388608): B = 2332076626 (mod 9663676416), clock 30, endpoint 280481537 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨2332076626, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2332076626 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 2025454 (mod 8388608): B = 2333323090 (mod 9663676416), clock 30, endpoint 280631450 + 1162261467 z. -/
def route721 : Chain :=
  ⟨⟨2333323090, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2333323090 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 2025621 (mod 8388608): B = 2333515474 (mod 9663676416), clock 30, endpoint 10394615 + 43046721 z. -/
def route722 : Chain :=
  ⟨⟨2333515474, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2333515474 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 2025894 (mod 8388608): B = 2333829970 (mod 9663676416), clock 30, endpoint 280692413 + 1162261467 z. -/
def route723 : Chain :=
  ⟨⟨2333829970, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2333829970 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 2025986 (mod 8388608): B = 2333935954 (mod 9663676416), clock 30, endpoint 280705160 + 1162261467 z. -/
def route724 : Chain :=
  ⟨⟨2333935954, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2333935954 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 2026120 (mod 8388608): B = 2334090322 (mod 9663676416), clock 30, endpoint 842171177 + 3486784401 z. -/
def route725 : Chain :=
  ⟨⟨2334090322, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2334090322 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 2026832 (mod 8388608): B = 2334910546 (mod 9663676416), clock 30, endpoint 280822376 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨2334910546, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2334910546 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 2027534 (mod 8388608): B = 2335719250 (mod 9663676416), clock 30, endpoint 280919639 + 1162261467 z. -/
def route727 : Chain :=
  ⟨⟨2335719250, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335719250 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 2027653 (mod 8388608): B = 2335856338 (mod 9663676416), clock 30, endpoint 2528425145 + 10460353203 z. -/
def route728 : Chain :=
  ⟨⟨2335856338, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2335856338 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 2028059 (mod 8388608): B = 2336324050 (mod 9663676416), clock 30, endpoint 93664127 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨2336324050, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2336324050 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 2028287 (mod 8388608): B = 2336586706 (mod 9663676416), clock 30, endpoint 93674657 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨2336586706, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2336586706 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 2028881 (mod 8388608): B = 2337270994 (mod 9663676416), clock 30, endpoint 281106269 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨2337270994, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337270994 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 2028920 (mod 8388608): B = 2337315922 (mod 9663676416), clock 30, endpoint 10411544 + 43046721 z. -/
def route732 : Chain :=
  ⟨⟨2337315922, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337315922 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 2029321 (mod 8388608): B = 2337777874 (mod 9663676416), clock 30, endpoint 93722411 + 387420489 z. -/
def route733 : Chain :=
  ⟨⟨2337777874, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2337777874 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 2029875 (mod 8388608): B = 2338416082 (mod 9663676416), clock 30, endpoint 281243990 + 1162261467 z. -/
def route734 : Chain :=
  ⟨⟨2338416082, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338416082 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 2030184 (mod 8388608): B = 2338772050 (mod 9663676416), clock 30, endpoint 281286803 + 1162261467 z. -/
def route735 : Chain :=
  ⟨⟨2338772050, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2338772050 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 2030423 (mod 8388608): B = 2339047378 (mod 9663676416), clock 30, endpoint 93773306 + 387420489 z. -/
def route736 : Chain :=
  ⟨⟨2339047378, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339047378 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 2030488 (mod 8388608): B = 2339122258 (mod 9663676416), clock 30, endpoint 281328923 + 1162261467 z. -/
def route737 : Chain :=
  ⟨⟨2339122258, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339122258 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 2030655 (mod 8388608): B = 2339314642 (mod 9663676416), clock 30, endpoint 281352062 + 1162261467 z. -/
def route738 : Chain :=
  ⟨⟨2339314642, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339314642 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 2030690 (mod 8388608): B = 2339354962 (mod 9663676416), clock 30, endpoint 281356910 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨2339354962, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339354962 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 2030738 (mod 8388608): B = 2339410258 (mod 9663676416), clock 30, endpoint 281363564 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨2339410258, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339410258 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 2030986 (mod 8388608): B = 2339695954 (mod 9663676416), clock 30, endpoint 844193765 + 3486784401 z. -/
def route741 : Chain :=
  ⟨⟨2339695954, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339695954 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 2031058 (mod 8388608): B = 2339778898 (mod 9663676416), clock 30, endpoint 281407898 + 1162261467 z. -/
def route742 : Chain :=
  ⟨⟨2339778898, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2339778898 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 2031320 (mod 8388608): B = 2340080722 (mod 9663676416), clock 30, endpoint 93814733 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨2340080722, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340080722 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 2031411 (mod 8388608): B = 2340185554 (mod 9663676416), clock 30, endpoint 93818936 + 387420489 z. -/
def route744 : Chain :=
  ⟨⟨2340185554, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340185554 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 2031443 (mod 8388608): B = 2340222418 (mod 9663676416), clock 30, endpoint 31273472 + 129140163 z. -/
def route745 : Chain :=
  ⟨⟨2340222418, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340222418 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 2031871 (mod 8388608): B = 2340715474 (mod 9663676416), clock 30, endpoint 281520542 + 1162261467 z. -/
def route746 : Chain :=
  ⟨⟨2340715474, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340715474 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 2032672 (mod 8388608): B = 2341638226 (mod 9663676416), clock 30, endpoint 281631521 + 1162261467 z. -/
def route747 : Chain :=
  ⟨⟨2341638226, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2341638226 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 2033802 (mod 8388608): B = 2342939986 (mod 9663676416), clock 30, endpoint 2536092767 + 10460353203 z. -/
def route748 : Chain :=
  ⟨⟨2342939986, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2342939986 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 2033893 (mod 8388608): B = 2343044818 (mod 9663676416), clock 30, endpoint 281800694 + 1162261467 z. -/
def route749 : Chain :=
  ⟨⟨2343044818, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343044818 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 2034111 (mod 8388608): B = 2343295954 (mod 9663676416), clock 30, endpoint 281830898 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨2343295954, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343295954 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 2034265 (mod 8388608): B = 2343473362 (mod 9663676416), clock 30, endpoint 281852237 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨2343473362, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343473362 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 2034329 (mod 8388608): B = 2343547090 (mod 9663676416), clock 30, endpoint 93953702 + 387420489 z. -/
def route752 : Chain :=
  ⟨⟨2343547090, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343547090 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 2034607 (mod 8388608): B = 2343867346 (mod 9663676416), clock 30, endpoint 281899622 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨2343867346, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343867346 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 2035001 (mod 8388608): B = 2344321234 (mod 9663676416), clock 30, endpoint 31328246 + 129140163 z. -/
def route754 : Chain :=
  ⟨⟨2344321234, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344321234 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 2035191 (mod 8388608): B = 2344540114 (mod 9663676416), clock 30, endpoint 31331171 + 129140163 z. -/
def route755 : Chain :=
  ⟨⟨2344540114, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2344540114 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 2036032 (mod 8388608): B = 2345508946 (mod 9663676416), clock 30, endpoint 94032353 + 387420489 z. -/
def route756 : Chain :=
  ⟨⟨2345508946, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2345508946 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 2036595 (mod 8388608): B = 2346157522 (mod 9663676416), clock 30, endpoint 846525188 + 3486784401 z. -/
def route757 : Chain :=
  ⟨⟨2346157522, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2346157522 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 2036690 (mod 8388608): B = 2346266962 (mod 9663676416), clock 30, endpoint 282188225 + 1162261467 z. -/
def route758 : Chain :=
  ⟨⟨2346266962, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2346266962 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 2037374 (mod 8388608): B = 2347054930 (mod 9663676416), clock 30, endpoint 282282995 + 1162261467 z. -/
def route759 : Chain :=
  ⟨⟨2347054930, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2347054930 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 2037408 (mod 8388608): B = 2347094098 (mod 9663676416), clock 30, endpoint 94095902 + 387420489 z. -/
def route760 : Chain :=
  ⟨⟨2347094098, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2347094098 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 2037509 (mod 8388608): B = 2347210450 (mod 9663676416), clock 30, endpoint 31366856 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨2347210450, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2347210450 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 2037636 (mod 8388608): B = 2347356754 (mod 9663676416), clock 30, endpoint 94106432 + 387420489 z. -/
def route762 : Chain :=
  ⟨⟨2347356754, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2347356754 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 2037902 (mod 8388608): B = 2347663186 (mod 9663676416), clock 30, endpoint 94118717 + 387420489 z. -/
def route763 : Chain :=
  ⟨⟨2347663186, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2347663186 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 2038054 (mod 8388608): B = 2347838290 (mod 9663676416), clock 30, endpoint 94125737 + 387420489 z. -/
def route764 : Chain :=
  ⟨⟨2347838290, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2347838290 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 2038282 (mod 8388608): B = 2348100946 (mod 9663676416), clock 30, endpoint 94136267 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨2348100946, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348100946 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 2038320 (mod 8388608): B = 2348144722 (mod 9663676416), clock 30, endpoint 94138022 + 387420489 z. -/
def route766 : Chain :=
  ⟨⟨2348144722, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348144722 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 2038547 (mod 8388608): B = 2348406226 (mod 9663676416), clock 30, endpoint 94148507 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨2348406226, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2348406226 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 2039107 (mod 8388608): B = 2349051346 (mod 9663676416), clock 30, endpoint 282523106 + 1162261467 z. -/
def route768 : Chain :=
  ⟨⟨2349051346, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2349051346 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 2039217 (mod 8388608): B = 2349178066 (mod 9663676416), clock 30, endpoint 94179449 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨2349178066, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2349178066 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 2039622 (mod 8388608): B = 2349644626 (mod 9663676416), clock 30, endpoint 10466462 + 43046721 z. -/
def route770 : Chain :=
  ⟨⟨2349644626, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2349644626 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 2039639 (mod 8388608): B = 2349664210 (mod 9663676416), clock 30, endpoint 282596816 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨2349664210, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2349664210 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 2040010 (mod 8388608): B = 2350091602 (mod 9663676416), clock 30, endpoint 31405358 + 129140163 z. -/
def route772 : Chain :=
  ⟨⟨2350091602, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2350091602 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 2040535 (mod 8388608): B = 2350696402 (mod 9663676416), clock 30, endpoint 282720962 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨2350696402, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2350696402 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 2040726 (mod 8388608): B = 2350916434 (mod 9663676416), clock 30, endpoint 282747422 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨2350916434, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2350916434 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 2040871 (mod 8388608): B = 2351083474 (mod 9663676416), clock 30, endpoint 848302535 + 3486784401 z. -/
def route775 : Chain :=
  ⟨⟨2351083474, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351083474 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 2041096 (mod 8388608): B = 2351342674 (mod 9663676416), clock 30, endpoint 282798686 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨2351342674, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351342674 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 2041400 (mod 8388608): B = 2351692882 (mod 9663676416), clock 30, endpoint 282840806 + 1162261467 z. -/
def route777 : Chain :=
  ⟨⟨2351692882, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2351692882 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 2041742 (mod 8388608): B = 2352086866 (mod 9663676416), clock 30, endpoint 282888191 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨2352086866, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2352086866 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 2042048 (mod 8388608): B = 2352439378 (mod 9663676416), clock 30, endpoint 848791763 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨2352439378, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2352439378 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 2042250 (mod 8388608): B = 2352672082 (mod 9663676416), clock 30, endpoint 848875727 + 3486784401 z. -/
def route780 : Chain :=
  ⟨⟨2352672082, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2352672082 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 2042664 (mod 8388608): B = 2353149010 (mod 9663676416), clock 30, endpoint 283015937 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨2353149010, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353149010 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 2042934 (mod 8388608): B = 2353460050 (mod 9663676416), clock 30, endpoint 849160037 + 3486784401 z. -/
def route782 : Chain :=
  ⟨⟨2353460050, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353460050 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 2043154 (mod 8388608): B = 2353713490 (mod 9663676416), clock 30, endpoint 94361276 + 387420489 z. -/
def route783 : Chain :=
  ⟨⟨2353713490, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353713490 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 2043221 (mod 8388608): B = 2353790674 (mod 9663676416), clock 30, endpoint 94364372 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨2353790674, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2353790674 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 2043430 (mod 8388608): B = 2354031442 (mod 9663676416), clock 30, endpoint 31458008 + 129140163 z. -/
def route785 : Chain :=
  ⟨⟨2354031442, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354031442 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 2043605 (mod 8388608): B = 2354233042 (mod 9663676416), clock 30, endpoint 10486901 + 43046721 z. -/
def route786 : Chain :=
  ⟨⟨2354233042, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354233042 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 2044434 (mod 8388608): B = 2355188050 (mod 9663676416), clock 30, endpoint 849783521 + 3486784401 z. -/
def route787 : Chain :=
  ⟨⟨2355188050, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2355188050 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 2044849 (mod 8388608): B = 2355666130 (mod 9663676416), clock 30, endpoint 94439558 + 387420489 z. -/
def route788 : Chain :=
  ⟨⟨2355666130, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2355666130 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 2045525 (mod 8388608): B = 2356444882 (mod 9663676416), clock 30, endpoint 94470779 + 387420489 z. -/
def route789 : Chain :=
  ⟨⟨2356444882, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2356444882 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 2045615 (mod 8388608): B = 2356548562 (mod 9663676416), clock 30, endpoint 94474937 + 387420489 z. -/
def route790 : Chain :=
  ⟨⟨2356548562, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2356548562 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 2045826 (mod 8388608): B = 2356791634 (mod 9663676416), clock 30, endpoint 283454039 + 1162261467 z. -/
def route791 : Chain :=
  ⟨⟨2356791634, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2356791634 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 2045902 (mod 8388608): B = 2356879186 (mod 9663676416), clock 30, endpoint 283464569 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨2356879186, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2356879186 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 2046031 (mod 8388608): B = 2357027794 (mod 9663676416), clock 30, endpoint 283482443 + 1162261467 z. -/
def route793 : Chain :=
  ⟨⟨2357027794, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357027794 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 2046487 (mod 8388608): B = 2357553106 (mod 9663676416), clock 30, endpoint 283545623 + 1162261467 z. -/
def route794 : Chain :=
  ⟨⟨2357553106, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357553106 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 2046776 (mod 8388608): B = 2357886034 (mod 9663676416), clock 30, endpoint 283585664 + 1162261467 z. -/
def route795 : Chain :=
  ⟨⟨2357886034, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357886034 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 2046791 (mod 8388608): B = 2357903314 (mod 9663676416), clock 30, endpoint 2552289689 + 10460353203 z. -/
def route796 : Chain :=
  ⟨⟨2357903314, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357903314 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 2046855 (mod 8388608): B = 2357977042 (mod 9663676416), clock 30, endpoint 94532204 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨2357977042, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357977042 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 2047190 (mod 8388608): B = 2358362962 (mod 9663676416), clock 30, endpoint 94547675 + 387420489 z. -/
def route798 : Chain :=
  ⟨⟨2358362962, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358362962 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 2047499 (mod 8388608): B = 2358718930 (mod 9663676416), clock 30, endpoint 94561946 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨2358718930, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358718930 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 2047721 (mod 8388608): B = 2358974674 (mod 9663676416), clock 30, endpoint 283716596 + 1162261467 z. -/
def route800 : Chain :=
  ⟨⟨2358974674, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358974674 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 2047722 (mod 8388608): B = 2358975826 (mod 9663676416), clock 30, endpoint 94572245 + 387420489 z. -/
def route801 : Chain :=
  ⟨⟨2358975826, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358975826 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 2047834 (mod 8388608): B = 2359104850 (mod 9663676416), clock 30, endpoint 851196755 + 3486784401 z. -/
def route802 : Chain :=
  ⟨⟨2359104850, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2359104850 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 2048086 (mod 8388608): B = 2359395154 (mod 9663676416), clock 30, endpoint 283767167 + 1162261467 z. -/
def route803 : Chain :=
  ⟨⟨2359395154, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2359395154 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 2048525 (mod 8388608): B = 2359900882 (mod 9663676416), clock 30, endpoint 94609331 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨2359900882, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2359900882 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 2049178 (mod 8388608): B = 2360653138 (mod 9663676416), clock 30, endpoint 2555266196 + 10460353203 z. -/
def route805 : Chain :=
  ⟨⟨2360653138, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2360653138 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 2049413 (mod 8388608): B = 2360923858 (mod 9663676416), clock 30, endpoint 283951028 + 1162261467 z. -/
def route806 : Chain :=
  ⟨⟨2360923858, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2360923858 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 2049470 (mod 8388608): B = 2360989522 (mod 9663676416), clock 30, endpoint 94652975 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨2360989522, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2360989522 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 2049555 (mod 8388608): B = 2361087442 (mod 9663676416), clock 30, endpoint 31552301 + 129140163 z. -/
def route808 : Chain :=
  ⟨⟨2361087442, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2361087442 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 2050581 (mod 8388608): B = 2362269394 (mod 9663676416), clock 30, endpoint 31568096 + 129140163 z. -/
def route809 : Chain :=
  ⟨⟨2362269394, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2362269394 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 2051023 (mod 8388608): B = 2362778578 (mod 9663676416), clock 30, endpoint 31574900 + 129140163 z. -/
def route810 : Chain :=
  ⟨⟨2362778578, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2362778578 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 2051391 (mod 8388608): B = 2363202514 (mod 9663676416), clock 30, endpoint 852675248 + 3486784401 z. -/
def route811 : Chain :=
  ⟨⟨2363202514, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363202514 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 2051743 (mod 8388608): B = 2363608018 (mod 9663676416), clock 30, endpoint 852821561 + 3486784401 z. -/
def route812 : Chain :=
  ⟨⟨2363608018, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363608018 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 2051925 (mod 8388608): B = 2363817682 (mod 9663676416), clock 30, endpoint 94766357 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨2363817682, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363817682 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 2052078 (mod 8388608): B = 2363993938 (mod 9663676416), clock 30, endpoint 284320268 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨2363993938, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363993938 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 2052327 (mod 8388608): B = 2364280786 (mod 9663676416), clock 30, endpoint 94784924 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨2364280786, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2364280786 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 2052885 (mod 8388608): B = 2364923602 (mod 9663676416), clock 30, endpoint 31603565 + 129140163 z. -/
def route816 : Chain :=
  ⟨⟨2364923602, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2364923602 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 2052936 (mod 8388608): B = 2364982354 (mod 9663676416), clock 30, endpoint 94813049 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨2364982354, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2364982354 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 2052966 (mod 8388608): B = 2365016914 (mod 9663676416), clock 30, endpoint 94814435 + 387420489 z. -/
def route818 : Chain :=
  ⟨⟨2365016914, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365016914 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 2053075 (mod 8388608): B = 2365142482 (mod 9663676416), clock 30, endpoint 31606490 + 129140163 z. -/
def route819 : Chain :=
  ⟨⟨2365142482, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365142482 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 2053111 (mod 8388608): B = 2365183954 (mod 9663676416), clock 30, endpoint 853390181 + 3486784401 z. -/
def route820 : Chain :=
  ⟨⟨2365183954, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365183954 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 2053118 (mod 8388608): B = 2365192018 (mod 9663676416), clock 30, endpoint 94821455 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨2365192018, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365192018 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 2053316 (mod 8388608): B = 2365420114 (mod 9663676416), clock 30, endpoint 94830599 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨2365420114, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365420114 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 2053320 (mod 8388608): B = 2365424722 (mod 9663676416), clock 30, endpoint 284492351 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨2365424722, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365424722 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 2053354 (mod 8388608): B = 2365463890 (mod 9663676416), clock 30, endpoint 94832354 + 387420489 z. -/
def route824 : Chain :=
  ⟨⟨2365463890, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365463890 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 2053528 (mod 8388608): B = 2365664338 (mod 9663676416), clock 30, endpoint 284521169 + 1162261467 z. -/
def route825 : Chain :=
  ⟨⟨2365664338, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365664338 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 2053594 (mod 8388608): B = 2365740370 (mod 9663676416), clock 30, endpoint 2560772819 + 10460353203 z. -/
def route826 : Chain :=
  ⟨⟨2365740370, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365740370 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 2053618 (mod 8388608): B = 2365768018 (mod 9663676416), clock 30, endpoint 853600916 + 3486784401 z. -/
def route827 : Chain :=
  ⟨⟨2365768018, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365768018 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 2053734 (mod 8388608): B = 2365901650 (mod 9663676416), clock 30, endpoint 94849904 + 387420489 z. -/
def route828 : Chain :=
  ⟨⟨2365901650, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365901650 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 2053776 (mod 8388608): B = 2365950034 (mod 9663676416), clock 30, endpoint 284555531 + 1162261467 z. -/
def route829 : Chain :=
  ⟨⟨2365950034, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2365950034 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 2053992 (mod 8388608): B = 2366198866 (mod 9663676416), clock 30, endpoint 94861820 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨2366198866, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2366198866 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 2054557 (mod 8388608): B = 2366849746 (mod 9663676416), clock 30, endpoint 284663747 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨2366849746, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2366849746 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 2054904 (mod 8388608): B = 2367249490 (mod 9663676416), clock 30, endpoint 94903940 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨2367249490, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367249490 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 2054950 (mod 8388608): B = 2367302482 (mod 9663676416), clock 30, endpoint 94906064 + 387420489 z. -/
def route833 : Chain :=
  ⟨⟨2367302482, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367302482 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 2055319 (mod 8388608): B = 2367727570 (mod 9663676416), clock 30, endpoint 284769317 + 1162261467 z. -/
def route834 : Chain :=
  ⟨⟨2367727570, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367727570 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 2055347 (mod 8388608): B = 2367759826 (mod 9663676416), clock 30, endpoint 284773196 + 1162261467 z. -/
def route835 : Chain :=
  ⟨⟨2367759826, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2367759826 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 2055946 (mod 8388608): B = 2368449874 (mod 9663676416), clock 30, endpoint 31650689 + 129140163 z. -/
def route836 : Chain :=
  ⟨⟨2368449874, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2368449874 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 2056031 (mod 8388608): B = 2368547794 (mod 9663676416), clock 30, endpoint 284867966 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨2368547794, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2368547794 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 2057158 (mod 8388608): B = 2369846098 (mod 9663676416), clock 30, endpoint 285024116 + 1162261467 z. -/
def route838 : Chain :=
  ⟨⟨2369846098, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2369846098 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 2057346 (mod 8388608): B = 2370062674 (mod 9663676416), clock 30, endpoint 285050162 + 1162261467 z. -/
def route839 : Chain :=
  ⟨⟨2370062674, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370062674 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 2057470 (mod 8388608): B = 2370205522 (mod 9663676416), clock 30, endpoint 285067343 + 1162261467 z. -/
def route840 : Chain :=
  ⟨⟨2370205522, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370205522 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 2057894 (mod 8388608): B = 2370693970 (mod 9663676416), clock 30, endpoint 31680677 + 129140163 z. -/
def route841 : Chain :=
  ⟨⟨2370693970, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2370693970 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 2059110 (mod 8388608): B = 2372094802 (mod 9663676416), clock 30, endpoint 31699397 + 129140163 z. -/
def route842 : Chain :=
  ⟨⟨2372094802, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2372094802 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 2060539 (mod 8388608): B = 2373741010 (mod 9663676416), clock 30, endpoint 3524600 + 14348907 z. -/
def route843 : Chain :=
  ⟨⟨2373741010, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2373741010 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 2061099 (mod 8388608): B = 2374386130 (mod 9663676416), clock 30, endpoint 95190050 + 387420489 z. -/
def route844 : Chain :=
  ⟨⟨2374386130, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2374386130 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 2061319 (mod 8388608): B = 2374639570 (mod 9663676416), clock 30, endpoint 95200211 + 387420489 z. -/
def route845 : Chain :=
  ⟨⟨2374639570, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2374639570 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 2061359 (mod 8388608): B = 2374685650 (mod 9663676416), clock 30, endpoint 285606173 + 1162261467 z. -/
def route846 : Chain :=
  ⟨⟨2374685650, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2374685650 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 2061656 (mod 8388608): B = 2375027794 (mod 9663676416), clock 30, endpoint 31738592 + 129140163 z. -/
def route847 : Chain :=
  ⟨⟨2375027794, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375027794 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 2061810 (mod 8388608): B = 2375205202 (mod 9663676416), clock 30, endpoint 285668660 + 1162261467 z. -/
def route848 : Chain :=
  ⟨⟨2375205202, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375205202 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 2061848 (mod 8388608): B = 2375248978 (mod 9663676416), clock 30, endpoint 285673925 + 1162261467 z. -/
def route849 : Chain :=
  ⟨⟨2375248978, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375248978 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 2061914 (mod 8388608): B = 2375325010 (mod 9663676416), clock 30, endpoint 285683069 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨2375325010, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375325010 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 2062163 (mod 8388608): B = 2375611858 (mod 9663676416), clock 30, endpoint 95239190 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨2375611858, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375611858 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 2062190 (mod 8388608): B = 2375642962 (mod 9663676416), clock 30, endpoint 285721310 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨2375642962, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375642962 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 2062287 (mod 8388608): B = 2375754706 (mod 9663676416), clock 30, endpoint 10582769 + 43046721 z. -/
def route853 : Chain :=
  ⟨⟨2375754706, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375754706 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 2062315 (mod 8388608): B = 2375786962 (mod 9663676416), clock 30, endpoint 95246210 + 387420489 z. -/
def route854 : Chain :=
  ⟨⟨2375786962, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375786962 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 2062391 (mod 8388608): B = 2375874514 (mod 9663676416), clock 30, endpoint 95249720 + 387420489 z. -/
def route855 : Chain :=
  ⟨⟨2375874514, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375874514 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 2062423 (mod 8388608): B = 2375911378 (mod 9663676416), clock 30, endpoint 31750400 + 129140163 z. -/
def route856 : Chain :=
  ⟨⟨2375911378, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375911378 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 2062456 (mod 8388608): B = 2375949394 (mod 9663676416), clock 30, endpoint 285758165 + 1162261467 z. -/
def route857 : Chain :=
  ⟨⟨2375949394, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2375949394 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 2062771 (mod 8388608): B = 2376312274 (mod 9663676416), clock 30, endpoint 95267270 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨2376312274, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2376312274 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 2062999 (mod 8388608): B = 2376574930 (mod 9663676416), clock 30, endpoint 95277800 + 387420489 z. -/
def route859 : Chain :=
  ⟨⟨2376574930, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2376574930 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 2063966 (mod 8388608): B = 2377688914 (mod 9663676416), clock 30, endpoint 285967379 + 1162261467 z. -/
def route860 : Chain :=
  ⟨⟨2377688914, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2377688914 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 2064019 (mod 8388608): B = 2377749970 (mod 9663676416), clock 30, endpoint 31774970 + 129140163 z. -/
def route861 : Chain :=
  ⟨⟨2377749970, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2377749970 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 2065150 (mod 8388608): B = 2379052882 (mod 9663676416), clock 30, endpoint 95377142 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨2379052882, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2379052882 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 2065297 (mod 8388608): B = 2379222226 (mod 9663676416), clock 30, endpoint 31794644 + 129140163 z. -/
def route863 : Chain :=
  ⟨⟨2379222226, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2379222226 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 2066264 (mod 8388608): B = 2380336210 (mod 9663676416), clock 30, endpoint 2576571950 + 10460353203 z. -/
def route864 : Chain :=
  ⟨⟨2380336210, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2380336210 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 2066612 (mod 8388608): B = 2380737106 (mod 9663676416), clock 30, endpoint 10604963 + 43046721 z. -/
def route865 : Chain :=
  ⟨⟨2380737106, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2380737106 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 2066665 (mod 8388608): B = 2380798162 (mod 9663676416), clock 30, endpoint 31815704 + 129140163 z. -/
def route866 : Chain :=
  ⟨⟨2380798162, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2380798162 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 2067349 (mod 8388608): B = 2381586130 (mod 9663676416), clock 30, endpoint 31826234 + 129140163 z. -/
def route867 : Chain :=
  ⟨⟨2381586130, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2381586130 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 2067439 (mod 8388608): B = 2381689810 (mod 9663676416), clock 30, endpoint 31827620 + 129140163 z. -/
def route868 : Chain :=
  ⟨⟨2381689810, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2381689810 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 2067674 (mod 8388608): B = 2381960530 (mod 9663676416), clock 30, endpoint 859443392 + 3486784401 z. -/
def route869 : Chain :=
  ⟨⟨2381960530, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2381960530 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 2067691 (mod 8388608): B = 2381980114 (mod 9663676416), clock 30, endpoint 31831499 + 129140163 z. -/
def route870 : Chain :=
  ⟨⟨2381980114, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2381980114 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 2068244 (mod 8388608): B = 2382617170 (mod 9663676416), clock 30, endpoint 859680317 + 3486784401 z. -/
def route871 : Chain :=
  ⟨⟨2382617170, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2382617170 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 2068375 (mod 8388608): B = 2382768082 (mod 9663676416), clock 30, endpoint 31842029 + 129140163 z. -/
def route872 : Chain :=
  ⟨⟨2382768082, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2382768082 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 2068443 (mod 8388608): B = 2382846418 (mod 9663676416), clock 30, endpoint 10614359 + 43046721 z. -/
def route873 : Chain :=
  ⟨⟨2382846418, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2382846418 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 2068501 (mod 8388608): B = 2382913234 (mod 9663676416), clock 30, endpoint 95531906 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨2382913234, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2382913234 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 2068502 (mod 8388608): B = 2382914386 (mod 9663676416), clock 30, endpoint 95531951 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨2382914386, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2382914386 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 2068578 (mod 8388608): B = 2383001938 (mod 9663676416), clock 30, endpoint 95535461 + 387420489 z. -/
def route876 : Chain :=
  ⟨⟨2383001938, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2383001938 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 2068594 (mod 8388608): B = 2383020370 (mod 9663676416), clock 30, endpoint 286608599 + 1162261467 z. -/
def route877 : Chain :=
  ⟨⟨2383020370, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2383020370 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 2069322 (mod 8388608): B = 2383859026 (mod 9663676416), clock 30, endpoint 286709465 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨2383859026, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2383859026 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 2069337 (mod 8388608): B = 2383876306 (mod 9663676416), clock 30, endpoint 286711544 + 1162261467 z. -/
def route879 : Chain :=
  ⟨⟨2383876306, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2383876306 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 2069450 (mod 8388608): B = 2384006482 (mod 9663676416), clock 30, endpoint 860181599 + 3486784401 z. -/
def route880 : Chain :=
  ⟨⟨2384006482, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384006482 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 2069816 (mod 8388608): B = 2384428114 (mod 9663676416), clock 30, endpoint 286777910 + 1162261467 z. -/
def route881 : Chain :=
  ⟨⟨2384428114, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384428114 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 2069824 (mod 8388608): B = 2384437330 (mod 9663676416), clock 30, endpoint 95593007 + 387420489 z. -/
def route882 : Chain :=
  ⟨⟨2384437330, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384437330 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 2070136 (mod 8388608): B = 2384796754 (mod 9663676416), clock 30, endpoint 95607416 + 387420489 z. -/
def route883 : Chain :=
  ⟨⟨2384796754, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384796754 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 2070174 (mod 8388608): B = 2384840530 (mod 9663676416), clock 30, endpoint 95609171 + 387420489 z. -/
def route884 : Chain :=
  ⟨⟨2384840530, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2384840530 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 2070315 (mod 8388608): B = 2385002962 (mod 9663676416), clock 30, endpoint 286847048 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨2385002962, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385002962 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 2070771 (mod 8388608): B = 2385528274 (mod 9663676416), clock 30, endpoint 286910228 + 1162261467 z. -/
def route886 : Chain :=
  ⟨⟨2385528274, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385528274 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 2071079 (mod 8388608): B = 2385883090 (mod 9663676416), clock 30, endpoint 860858705 + 3486784401 z. -/
def route887 : Chain :=
  ⟨⟨2385883090, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385883090 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 2071086 (mod 8388608): B = 2385891154 (mod 9663676416), clock 30, endpoint 95651291 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨2385891154, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385891154 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 2071173 (mod 8388608): B = 2385991378 (mod 9663676416), clock 30, endpoint 286965929 + 1162261467 z. -/
def route889 : Chain :=
  ⟨⟨2385991378, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385991378 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 2071567 (mod 8388608): B = 2386445266 (mod 9663676416), clock 30, endpoint 31891169 + 129140163 z. -/
def route890 : Chain :=
  ⟨⟨2386445266, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2386445266 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 2071607 (mod 8388608): B = 2386491346 (mod 9663676416), clock 30, endpoint 287026058 + 1162261467 z. -/
def route891 : Chain :=
  ⟨⟨2386491346, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2386491346 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 2071622 (mod 8388608): B = 2386508626 (mod 9663676416), clock 30, endpoint 287028137 + 1162261467 z. -/
def route892 : Chain :=
  ⟨⟨2386508626, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2386508626 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 2071774 (mod 8388608): B = 2386683730 (mod 9663676416), clock 30, endpoint 287049197 + 1162261467 z. -/
def route893 : Chain :=
  ⟨⟨2386683730, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2386683730 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 2071899 (mod 8388608): B = 2386827730 (mod 9663676416), clock 30, endpoint 31896281 + 129140163 z. -/
def route894 : Chain :=
  ⟨⟨2386827730, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2386827730 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 2072623 (mod 8388608): B = 2387661778 (mod 9663676416), clock 30, endpoint 287166827 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨2387661778, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2387661778 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 2072814 (mod 8388608): B = 2387881810 (mod 9663676416), clock 30, endpoint 31910366 + 129140163 z. -/
def route896 : Chain :=
  ⟨⟨2387881810, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2387881810 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 2072990 (mod 8388608): B = 2388084562 (mod 9663676416), clock 30, endpoint 287217677 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨2388084562, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388084562 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 2073178 (mod 8388608): B = 2388301138 (mod 9663676416), clock 30, endpoint 287243723 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨2388301138, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388301138 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 2073351 (mod 8388608): B = 2388500434 (mod 9663676416), clock 30, endpoint 95755898 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨2388500434, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388500434 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 2073439 (mod 8388608): B = 2388601810 (mod 9663676416), clock 30, endpoint 2585518967 + 10460353203 z. -/
def route900 : Chain :=
  ⟨⟨2388601810, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388601810 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 2073482 (mod 8388608): B = 2388651346 (mod 9663676416), clock 30, endpoint 287285843 + 1162261467 z. -/
def route901 : Chain :=
  ⟨⟨2388651346, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388651346 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 2073634 (mod 8388608): B = 2388826450 (mod 9663676416), clock 30, endpoint 287306903 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨2388826450, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388826450 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 2073726 (mod 8388608): B = 2388932434 (mod 9663676416), clock 30, endpoint 31924406 + 129140163 z. -/
def route903 : Chain :=
  ⟨⟨2388932434, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388932434 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 2074035 (mod 8388608): B = 2389288402 (mod 9663676416), clock 30, endpoint 95787488 + 387420489 z. -/
def route904 : Chain :=
  ⟨⟨2389288402, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2389288402 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 2075354 (mod 8388608): B = 2390807890 (mod 9663676416), clock 30, endpoint 862635638 + 3486784401 z. -/
def route905 : Chain :=
  ⟨⟨2390807890, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2390807890 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 2075666 (mod 8388608): B = 2391167314 (mod 9663676416), clock 30, endpoint 2588295971 + 10460353203 z. -/
def route906 : Chain :=
  ⟨⟨2391167314, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2391167314 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 2075714 (mod 8388608): B = 2391222610 (mod 9663676416), clock 30, endpoint 287595092 + 1162261467 z. -/
def route907 : Chain :=
  ⟨⟨2391222610, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2391222610 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 2075961 (mod 8388608): B = 2391507154 (mod 9663676416), clock 30, endpoint 287629319 + 1162261467 z. -/
def route908 : Chain :=
  ⟨⟨2391507154, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2391507154 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 2076885 (mod 8388608): B = 2392571602 (mod 9663676416), clock 30, endpoint 95919113 + 387420489 z. -/
def route909 : Chain :=
  ⟨⟨2392571602, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392571602 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 2077087 (mod 8388608): B = 2392804306 (mod 9663676416), clock 30, endpoint 287785325 + 1162261467 z. -/
def route910 : Chain :=
  ⟨⟨2392804306, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2392804306 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 2077273 (mod 8388608): B = 2393018578 (mod 9663676416), clock 30, endpoint 95937032 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨2393018578, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393018578 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 2077289 (mod 8388608): B = 2393037010 (mod 9663676416), clock 30, endpoint 287813312 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨2393037010, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393037010 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 2077642 (mod 8388608): B = 2393443666 (mod 9663676416), clock 30, endpoint 287862221 + 1162261467 z. -/
def route913 : Chain :=
  ⟨⟨2393443666, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393443666 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 2077653 (mod 8388608): B = 2393456338 (mod 9663676416), clock 30, endpoint 95954582 + 387420489 z. -/
def route914 : Chain :=
  ⟨⟨2393456338, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393456338 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 2077832 (mod 8388608): B = 2393662546 (mod 9663676416), clock 30, endpoint 287888546 + 1162261467 z. -/
def route915 : Chain :=
  ⟨⟨2393662546, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393662546 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 2077908 (mod 8388608): B = 2393750098 (mod 9663676416), clock 30, endpoint 287899076 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨2393750098, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393750098 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 2077944 (mod 8388608): B = 2393791570 (mod 9663676416), clock 30, endpoint 31989341 + 129140163 z. -/
def route917 : Chain :=
  ⟨⟨2393791570, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393791570 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 2078033 (mod 8388608): B = 2393894098 (mod 9663676416), clock 30, endpoint 95972132 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨2393894098, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2393894098 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 2078151 (mod 8388608): B = 2394030034 (mod 9663676416), clock 30, endpoint 287932745 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨2394030034, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394030034 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 2078823 (mod 8388608): B = 2394804178 (mod 9663676416), clock 30, endpoint 96008618 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨2394804178, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394804178 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 2078906 (mod 8388608): B = 2394899794 (mod 9663676416), clock 30, endpoint 864112052 + 3486784401 z. -/
def route921 : Chain :=
  ⟨⟨2394899794, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394899794 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 2079194 (mod 8388608): B = 2395231570 (mod 9663676416), clock 30, endpoint 864231761 + 3486784401 z. -/
def route922 : Chain :=
  ⟨⟨2395231570, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2395231570 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 2079591 (mod 8388608): B = 2395688914 (mod 9663676416), clock 30, endpoint 96044087 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨2395688914, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2395688914 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 2079774 (mod 8388608): B = 2395899730 (mod 9663676416), clock 30, endpoint 864472844 + 3486784401 z. -/
def route924 : Chain :=
  ⟨⟨2395899730, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2395899730 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 2080754 (mod 8388608): B = 2397028690 (mod 9663676416), clock 30, endpoint 96097799 + 387420489 z. -/
def route925 : Chain :=
  ⟨⟨2397028690, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397028690 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 2080879 (mod 8388608): B = 2397172690 (mod 9663676416), clock 30, endpoint 288310715 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨2397172690, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397172690 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 2081070 (mod 8388608): B = 2397392722 (mod 9663676416), clock 30, endpoint 2595034604 + 10460353203 z. -/
def route927 : Chain :=
  ⟨⟨2397392722, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397392722 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 2081075 (mod 8388608): B = 2397398482 (mod 9663676416), clock 30, endpoint 288337871 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨2397398482, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397398482 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 2081197 (mod 8388608): B = 2397539026 (mod 9663676416), clock 30, endpoint 10679807 + 43046721 z. -/
def route929 : Chain :=
  ⟨⟨2397539026, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397539026 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 2081547 (mod 8388608): B = 2397942226 (mod 9663676416), clock 30, endpoint 32044808 + 129140163 z. -/
def route930 : Chain :=
  ⟨⟨2397942226, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2397942226 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 2082041 (mod 8388608): B = 2398511314 (mod 9663676416), clock 30, endpoint 32052413 + 129140163 z. -/
def route931 : Chain :=
  ⟨⟨2398511314, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2398511314 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 2082047 (mod 8388608): B = 2398518226 (mod 9663676416), clock 30, endpoint 288472544 + 1162261467 z. -/
def route932 : Chain :=
  ⟨⟨2398518226, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2398518226 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 2083255 (mod 8388608): B = 2399909842 (mod 9663676416), clock 30, endpoint 865919747 + 3486784401 z. -/
def route933 : Chain :=
  ⟨⟨2399909842, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2399909842 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 2083970 (mod 8388608): B = 2400733522 (mod 9663676416), clock 30, endpoint 288738980 + 1162261467 z. -/
def route934 : Chain :=
  ⟨⟨2400733522, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2400733522 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 2084138 (mod 8388608): B = 2400927058 (mod 9663676416), clock 30, endpoint 288762257 + 1162261467 z. -/
def route935 : Chain :=
  ⟨⟨2400927058, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2400927058 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 2084372 (mod 8388608): B = 2401196626 (mod 9663676416), clock 30, endpoint 96264893 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨2401196626, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401196626 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 2084518 (mod 8388608): B = 2401364818 (mod 9663676416), clock 30, endpoint 32090546 + 129140163 z. -/
def route937 : Chain :=
  ⟨⟨2401364818, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401364818 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 2084594 (mod 8388608): B = 2401452370 (mod 9663676416), clock 30, endpoint 288825437 + 1162261467 z. -/
def route938 : Chain :=
  ⟨⟨2401452370, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401452370 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 2084692 (mod 8388608): B = 2401565266 (mod 9663676416), clock 30, endpoint 288839015 + 1162261467 z. -/
def route939 : Chain :=
  ⟨⟨2401565266, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401565266 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 2085005 (mod 8388608): B = 2401925842 (mod 9663676416), clock 30, endpoint 32098043 + 129140163 z. -/
def route940 : Chain :=
  ⟨⟨2401925842, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2401925842 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 2085233 (mod 8388608): B = 2402188498 (mod 9663676416), clock 30, endpoint 32101553 + 129140163 z. -/
def route941 : Chain :=
  ⟨⟨2402188498, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402188498 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 2085423 (mod 8388608): B = 2402407378 (mod 9663676416), clock 30, endpoint 32104478 + 129140163 z. -/
def route942 : Chain :=
  ⟨⟨2402407378, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402407378 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 2085632 (mod 8388608): B = 2402648146 (mod 9663676416), clock 30, endpoint 288969254 + 1162261467 z. -/
def route943 : Chain :=
  ⟨⟨2402648146, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402648146 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 2085643 (mod 8388608): B = 2402660818 (mod 9663676416), clock 30, endpoint 10702622 + 43046721 z. -/
def route944 : Chain :=
  ⟨⟨2402660818, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402660818 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 2085689 (mod 8388608): B = 2402713810 (mod 9663676416), clock 30, endpoint 32108573 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨2402713810, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402713810 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 2085919 (mod 8388608): B = 2402978770 (mod 9663676416), clock 30, endpoint 289009019 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨2402978770, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2402978770 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 2086018 (mod 8388608): B = 2403092818 (mod 9663676416), clock 30, endpoint 2601204617 + 10460353203 z. -/
def route947 : Chain :=
  ⟨⟨2403092818, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403092818 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 2086120 (mod 8388608): B = 2403210322 (mod 9663676416), clock 30, endpoint 96345623 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨2403210322, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403210322 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 2086147 (mod 8388608): B = 2403241426 (mod 9663676416), clock 30, endpoint 289040609 + 1162261467 z. -/
def route949 : Chain :=
  ⟨⟨2403241426, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403241426 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 2086373 (mod 8388608): B = 2403501778 (mod 9663676416), clock 30, endpoint 32119103 + 129140163 z. -/
def route950 : Chain :=
  ⟨⟨2403501778, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403501778 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 2086451 (mod 8388608): B = 2403591634 (mod 9663676416), clock 30, endpoint 289082729 + 1162261467 z. -/
def route951 : Chain :=
  ⟨⟨2403591634, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403591634 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 2086663 (mod 8388608): B = 2403835858 (mod 9663676416), clock 30, endpoint 289112105 + 1162261467 z. -/
def route952 : Chain :=
  ⟨⟨2403835858, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2403835858 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 2087032 (mod 8388608): B = 2404260946 (mod 9663676416), clock 30, endpoint 96387743 + 387420489 z. -/
def route953 : Chain :=
  ⟨⟨2404260946, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404260946 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 2087283 (mod 8388608): B = 2404550098 (mod 9663676416), clock 30, endpoint 96399335 + 387420489 z. -/
def route954 : Chain :=
  ⟨⟨2404550098, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404550098 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 2087591 (mod 8388608): B = 2404904914 (mod 9663676416), clock 30, endpoint 289240679 + 1162261467 z. -/
def route955 : Chain :=
  ⟨⟨2404904914, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404904914 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 2087924 (mod 8388608): B = 2405288530 (mod 9663676416), clock 30, endpoint 32142980 + 129140163 z. -/
def route956 : Chain :=
  ⟨⟨2405288530, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2405288530 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 2088369 (mod 8388608): B = 2405801170 (mod 9663676416), clock 30, endpoint 289348472 + 1162261467 z. -/
def route957 : Chain :=
  ⟨⟨2405801170, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2405801170 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 2088564 (mod 8388608): B = 2406025810 (mod 9663676416), clock 30, endpoint 289375490 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨2406025810, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2406025810 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 2088792 (mod 8388608): B = 2406288466 (mod 9663676416), clock 30, endpoint 289407080 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨2406288466, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2406288466 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 2089406 (mod 8388608): B = 2406995794 (mod 9663676416), clock 30, endpoint 32165795 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨2406995794, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2406995794 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 2089562 (mod 8388608): B = 2407175506 (mod 9663676416), clock 30, endpoint 868541294 + 3486784401 z. -/
def route961 : Chain :=
  ⟨⟨2407175506, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2407175506 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 2090036 (mod 8388608): B = 2407721554 (mod 9663676416), clock 30, endpoint 289579439 + 1162261467 z. -/
def route962 : Chain :=
  ⟨⟨2407721554, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2407721554 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 2090088 (mod 8388608): B = 2407781458 (mod 9663676416), clock 30, endpoint 868759931 + 3486784401 z. -/
def route963 : Chain :=
  ⟨⟨2407781458, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2407781458 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 2090430 (mod 8388608): B = 2408175442 (mod 9663676416), clock 30, endpoint 868902086 + 3486784401 z. -/
def route964 : Chain :=
  ⟨⟨2408175442, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2408175442 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 2090900 (mod 8388608): B = 2408716882 (mod 9663676416), clock 30, endpoint 289699148 + 1162261467 z. -/
def route965 : Chain :=
  ⟨⟨2408716882, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2408716882 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 2090992 (mod 8388608): B = 2408822866 (mod 9663676416), clock 30, endpoint 96570632 + 387420489 z. -/
def route966 : Chain :=
  ⟨⟨2408822866, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2408822866 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 2092339 (mod 8388608): B = 2410374610 (mod 9663676416), clock 30, endpoint 289898525 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨2410374610, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410374610 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 2092408 (mod 8388608): B = 2410454098 (mod 9663676416), clock 30, endpoint 32212010 + 129140163 z. -/
def route968 : Chain :=
  ⟨⟨2410454098, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2410454098 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 2092991 (mod 8388608): B = 2411125714 (mod 9663676416), clock 30, endpoint 96662954 + 387420489 z. -/
def route969 : Chain :=
  ⟨⟨2411125714, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411125714 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 2093040 (mod 8388608): B = 2411182162 (mod 9663676416), clock 30, endpoint 289995653 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨2411182162, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411182162 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 2093061 (mod 8388608): B = 2411206354 (mod 9663676416), clock 30, endpoint 32222063 + 129140163 z. -/
def route971 : Chain :=
  ⟨⟨2411206354, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411206354 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 2093105 (mod 8388608): B = 2411257042 (mod 9663676416), clock 30, endpoint 96668219 + 387420489 z. -/
def route972 : Chain :=
  ⟨⟨2411257042, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411257042 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 2093299 (mod 8388608): B = 2411480530 (mod 9663676416), clock 30, endpoint 290031536 + 1162261467 z. -/
def route973 : Chain :=
  ⟨⟨2411480530, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411480530 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 2093375 (mod 8388608): B = 2411568082 (mod 9663676416), clock 30, endpoint 290042066 + 1162261467 z. -/
def route974 : Chain :=
  ⟨⟨2411568082, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411568082 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 2093816 (mod 8388608): B = 2412076114 (mod 9663676416), clock 30, endpoint 290103167 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨2412076114, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2412076114 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 2093831 (mod 8388608): B = 2412093394 (mod 9663676416), clock 30, endpoint 290105246 + 1162261467 z. -/
def route976 : Chain :=
  ⟨⟨2412093394, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2412093394 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 2094120 (mod 8388608): B = 2412426322 (mod 9663676416), clock 30, endpoint 290145287 + 1162261467 z. -/
def route977 : Chain :=
  ⟨⟨2412426322, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2412426322 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 2094196 (mod 8388608): B = 2412513874 (mod 9663676416), clock 30, endpoint 290155817 + 1162261467 z. -/
def route978 : Chain :=
  ⟨⟨2412513874, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2412513874 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 2094199 (mod 8388608): B = 2412517330 (mod 9663676416), clock 30, endpoint 96718745 + 387420489 z. -/
def route979 : Chain :=
  ⟨⟨2412517330, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2412517330 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 2094245 (mod 8388608): B = 2412570322 (mod 9663676416), clock 30, endpoint 96720869 + 387420489 z. -/
def route980 : Chain :=
  ⟨⟨2412570322, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2412570322 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 2094914 (mod 8388608): B = 2413341010 (mod 9663676416), clock 30, endpoint 96751766 + 387420489 z. -/
def route981 : Chain :=
  ⟨⟨2413341010, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2413341010 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 2095043 (mod 8388608): B = 2413489618 (mod 9663676416), clock 30, endpoint 96757724 + 387420489 z. -/
def route982 : Chain :=
  ⟨⟨2413489618, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2413489618 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 2095486 (mod 8388608): B = 2413999954 (mod 9663676416), clock 30, endpoint 32259395 + 129140163 z. -/
def route983 : Chain :=
  ⟨⟨2413999954, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2413999954 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 2095720 (mod 8388608): B = 2414269522 (mod 9663676416), clock 30, endpoint 871100912 + 3486784401 z. -/
def route984 : Chain :=
  ⟨⟨2414269522, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2414269522 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 2095858 (mod 8388608): B = 2414428498 (mod 9663676416), clock 30, endpoint 290386091 + 1162261467 z. -/
def route985 : Chain :=
  ⟨⟨2414428498, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2414428498 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 2096586 (mod 8388608): B = 2415267154 (mod 9663676416), clock 30, endpoint 96828986 + 387420489 z. -/
def route986 : Chain :=
  ⟨⟨2415267154, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415267154 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 2096615 (mod 8388608): B = 2415300562 (mod 9663676416), clock 30, endpoint 10758926 + 43046721 z. -/
def route987 : Chain :=
  ⟨⟨2415300562, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415300562 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 2096847 (mod 8388608): B = 2415567826 (mod 9663676416), clock 30, endpoint 32280347 + 129140163 z. -/
def route988 : Chain :=
  ⟨⟨2415567826, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415567826 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 2096959 (mod 8388608): B = 2415696850 (mod 9663676416), clock 30, endpoint 7844543192 + 31381059609 z. -/
def route989 : Chain :=
  ⟨⟨2415696850, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415696850 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 2097075 (mod 8388608): B = 2415830482 (mod 9663676416), clock 30, endpoint 32283857 + 129140163 z. -/
def route990 : Chain :=
  ⟨⟨2415830482, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415830482 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 2097429 (mod 8388608): B = 2416238290 (mod 9663676416), clock 30, endpoint 96867920 + 387420489 z. -/
def route991 : Chain :=
  ⟨⟨2416238290, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2416238290 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 2097928 (mod 8388608): B = 2416813138 (mod 9663676416), clock 30, endpoint 2616056048 + 10460353203 z. -/
def route992 : Chain :=
  ⟨⟨2416813138, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2416813138 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 2098077 (mod 8388608): B = 2416984786 (mod 9663676416), clock 30, endpoint 32299283 + 129140163 z. -/
def route993 : Chain :=
  ⟨⟨2416984786, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2416984786 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 2099215 (mod 8388608): B = 2418295762 (mod 9663676416), clock 30, endpoint 96950405 + 387420489 z. -/
def route994 : Chain :=
  ⟨⟨2418295762, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2418295762 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 2099987 (mod 8388608): B = 2419185106 (mod 9663676416), clock 30, endpoint 290958176 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨2419185106, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2419185106 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 2100039 (mod 8388608): B = 2419245010 (mod 9663676416), clock 30, endpoint 32329487 + 129140163 z. -/
def route996 : Chain :=
  ⟨⟨2419245010, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2419245010 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 2100462 (mod 8388608): B = 2419732306 (mod 9663676416), clock 30, endpoint 97007996 + 387420489 z. -/
def route997 : Chain :=
  ⟨⟨2419732306, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2419732306 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 2100584 (mod 8388608): B = 2419872850 (mod 9663676416), clock 30, endpoint 97013630 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨2419872850, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2419872850 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 2100819 (mod 8388608): B = 2420143570 (mod 9663676416), clock 30, endpoint 10780499 + 43046721 z. -/
def route999 : Chain :=
  ⟨⟨2420143570, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420143570 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 2101001 (mod 8388608): B = 2420353234 (mod 9663676416), clock 30, endpoint 291098666 + 1162261467 z. -/
def route1000 : Chain :=
  ⟨⟨2420353234, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420353234 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 2101038 (mod 8388608): B = 2420395858 (mod 9663676416), clock 30, endpoint 873311375 + 3486784401 z. -/
def route1001 : Chain :=
  ⟨⟨2420395858, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420395858 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 2101158 (mod 8388608): B = 2420534098 (mod 9663676416), clock 30, endpoint 291120419 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨2420534098, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420534098 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 2101234 (mod 8388608): B = 2420621650 (mod 9663676416), clock 30, endpoint 291130949 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨2420621650, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420621650 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 2101268 (mod 8388608): B = 2420660818 (mod 9663676416), clock 30, endpoint 97045220 + 387420489 z. -/
def route1004 : Chain :=
  ⟨⟨2420660818, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420660818 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 2101304 (mod 8388608): B = 2420702290 (mod 9663676416), clock 30, endpoint 873421940 + 3486784401 z. -/
def route1005 : Chain :=
  ⟨⟨2420702290, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420702290 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 2101830 (mod 8388608): B = 2421308242 (mod 9663676416), clock 30, endpoint 97071176 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨2421308242, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2421308242 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 2101861 (mod 8388608): B = 2421343954 (mod 9663676416), clock 30, endpoint 873653465 + 3486784401 z. -/
def route1007 : Chain :=
  ⟨⟨2421343954, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2421343954 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 2101990 (mod 8388608): B = 2421492562 (mod 9663676416), clock 30, endpoint 97078565 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨2421492562, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2421492562 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 2102070 (mod 8388608): B = 2421584722 (mod 9663676416), clock 30, endpoint 291246779 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨2421584722, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2421584722 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 2102184 (mod 8388608): B = 2421716050 (mod 9663676416), clock 30, endpoint 291262574 + 1162261467 z. -/
def route1010 : Chain :=
  ⟨⟨2421716050, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2421716050 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 2102775 (mod 8388608): B = 2422396882 (mod 9663676416), clock 30, endpoint 32371607 + 129140163 z. -/
def route1011 : Chain :=
  ⟨⟨2422396882, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2422396882 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 2102889 (mod 8388608): B = 2422528210 (mod 9663676416), clock 30, endpoint 32373362 + 129140163 z. -/
def route1012 : Chain :=
  ⟨⟨2422528210, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2422528210 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 2103153 (mod 8388608): B = 2422832338 (mod 9663676416), clock 30, endpoint 97132277 + 387420489 z. -/
def route1013 : Chain :=
  ⟨⟨2422832338, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2422832338 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 2103647 (mod 8388608): B = 2423401426 (mod 9663676416), clock 30, endpoint 97155092 + 387420489 z. -/
def route1014 : Chain :=
  ⟨⟨2423401426, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2423401426 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 2103756 (mod 8388608): B = 2423526994 (mod 9663676416), clock 30, endpoint 32386709 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨2423526994, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2423526994 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 2103794 (mod 8388608): B = 2423570770 (mod 9663676416), clock 30, endpoint 32387294 + 129140163 z. -/
def route1016 : Chain :=
  ⟨⟨2423570770, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2423570770 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 2103856 (mod 8388608): B = 2423642194 (mod 9663676416), clock 30, endpoint 291494234 + 1162261467 z. -/
def route1017 : Chain :=
  ⟨⟨2423642194, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2423642194 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 2103891 (mod 8388608): B = 2423682514 (mod 9663676416), clock 30, endpoint 32388788 + 129140163 z. -/
def route1018 : Chain :=
  ⟨⟨2423682514, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2423682514 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 2104005 (mod 8388608): B = 2423813842 (mod 9663676416), clock 30, endpoint 32390543 + 129140163 z. -/
def route1019 : Chain :=
  ⟨⟨2423813842, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2423813842 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 2104143 (mod 8388608): B = 2423972818 (mod 9663676416), clock 30, endpoint 32392667 + 129140163 z. -/
def route1020 : Chain :=
  ⟨⟨2423972818, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2423972818 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 2105070 (mod 8388608): B = 2425040722 (mod 9663676416), clock 30, endpoint 291662435 + 1162261467 z. -/
def route1021 : Chain :=
  ⟨⟨2425040722, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2425040722 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 2105732 (mod 8388608): B = 2425803346 (mod 9663676416), clock 30, endpoint 32417129 + 129140163 z. -/
def route1022 : Chain :=
  ⟨⟨2425803346, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2425803346 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 2106155 (mod 8388608): B = 2426290642 (mod 9663676416), clock 30, endpoint 97270922 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨2426290642, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2426290642 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 2106164 (mod 8388608): B = 2426301010 (mod 9663676416), clock 30, endpoint 32423780 + 129140163 z. -/
def route1024 : Chain :=
  ⟨⟨2426301010, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2426301010 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 2106200 (mod 8388608): B = 2426342482 (mod 9663676416), clock 30, endpoint 97273001 + 387420489 z. -/
def route1025 : Chain :=
  ⟨⟨2426342482, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2426342482 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 2106632 (mod 8388608): B = 2426840146 (mod 9663676416), clock 30, endpoint 875636561 + 3486784401 z. -/
def route1026 : Chain :=
  ⟨⟨2426840146, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2426840146 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 2106718 (mod 8388608): B = 2426939218 (mod 9663676416), clock 30, endpoint 875672309 + 3486784401 z. -/
def route1027 : Chain :=
  ⟨⟨2426939218, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2426939218 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 2106725 (mod 8388608): B = 2426947282 (mod 9663676416), clock 30, endpoint 97297247 + 387420489 z. -/
def route1028 : Chain :=
  ⟨⟨2426947282, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2426947282 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 2106936 (mod 8388608): B = 2427190354 (mod 9663676416), clock 30, endpoint 875762921 + 3486784401 z. -/
def route1029 : Chain :=
  ⟨⟨2427190354, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2427190354 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 2107903 (mod 8388608): B = 2428304338 (mod 9663676416), clock 30, endpoint 97351652 + 387420489 z. -/
def route1030 : Chain :=
  ⟨⟨2428304338, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2428304338 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 2107974 (mod 8388608): B = 2428386130 (mod 9663676416), clock 30, endpoint 32451644 + 129140163 z. -/
def route1031 : Chain :=
  ⟨⟨2428386130, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2428386130 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 2108337 (mod 8388608): B = 2428804306 (mod 9663676416), clock 30, endpoint 876345257 + 3486784401 z. -/
def route1032 : Chain :=
  ⟨⟨2428804306, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2428804306 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 2108658 (mod 8388608): B = 2429174098 (mod 9663676416), clock 30, endpoint 32462174 + 129140163 z. -/
def route1033 : Chain :=
  ⟨⟨2429174098, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429174098 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 2108665 (mod 8388608): B = 2429182162 (mod 9663676416), clock 30, endpoint 32462282 + 129140163 z. -/
def route1034 : Chain :=
  ⟨⟨2429182162, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429182162 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 2108757 (mod 8388608): B = 2429288146 (mod 9663676416), clock 30, endpoint 10821233 + 43046721 z. -/
def route1035 : Chain :=
  ⟨⟨2429288146, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429288146 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 2109038 (mod 8388608): B = 2429611858 (mod 9663676416), clock 30, endpoint 876636632 + 3486784401 z. -/
def route1036 : Chain :=
  ⟨⟨2429611858, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429611858 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 2109295 (mod 8388608): B = 2429907922 (mod 9663676416), clock 30, endpoint 292247819 + 1162261467 z. -/
def route1037 : Chain :=
  ⟨⟨2429907922, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429907922 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 2109358 (mod 8388608): B = 2429980498 (mod 9663676416), clock 30, endpoint 2630308925 + 10460353203 z. -/
def route1038 : Chain :=
  ⟨⟨2429980498, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429980498 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 2109545 (mod 8388608): B = 2430195922 (mod 9663676416), clock 30, endpoint 97427486 + 387420489 z. -/
def route1039 : Chain :=
  ⟨⟨2430195922, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430195922 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 2109575 (mod 8388608): B = 2430230482 (mod 9663676416), clock 30, endpoint 97428872 + 387420489 z. -/
def route1040 : Chain :=
  ⟨⟨2430230482, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430230482 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 2109606 (mod 8388608): B = 2430266194 (mod 9663676416), clock 30, endpoint 876872729 + 3486784401 z. -/
def route1041 : Chain :=
  ⟨⟨2430266194, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430266194 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 2109800 (mod 8388608): B = 2430489682 (mod 9663676416), clock 30, endpoint 292317788 + 1162261467 z. -/
def route1042 : Chain :=
  ⟨⟨2430489682, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430489682 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 2109803 (mod 8388608): B = 2430493138 (mod 9663676416), clock 30, endpoint 97439402 + 387420489 z. -/
def route1043 : Chain :=
  ⟨⟨2430493138, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430493138 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 2109811 (mod 8388608): B = 2430502354 (mod 9663676416), clock 30, endpoint 97439771 + 387420489 z. -/
def route1044 : Chain :=
  ⟨⟨2430502354, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430502354 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 2110104 (mod 8388608): B = 2430839890 (mod 9663676416), clock 30, endpoint 292359908 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨2430839890, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2430839890 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 2110290 (mod 8388608): B = 2431054162 (mod 9663676416), clock 30, endpoint 877157039 + 3486784401 z. -/
def route1046 : Chain :=
  ⟨⟨2431054162, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2431054162 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 2110353 (mod 8388608): B = 2431126738 (mod 9663676416), clock 30, endpoint 10829423 + 43046721 z. -/
def route1047 : Chain :=
  ⟨⟨2431126738, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2431126738 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 2110446 (mod 8388608): B = 2431233874 (mod 9663676416), clock 30, endpoint 292407293 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨2431233874, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2431233874 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 2110450 (mod 8388608): B = 2431238482 (mod 9663676416), clock 30, endpoint 877223540 + 3486784401 z. -/
def route1049 : Chain :=
  ⟨⟨2431238482, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2431238482 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 2110831 (mod 8388608): B = 2431677394 (mod 9663676416), clock 30, endpoint 32495627 + 129140163 z. -/
def route1050 : Chain :=
  ⟨⟨2431677394, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2431677394 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 2111151 (mod 8388608): B = 2432046034 (mod 9663676416), clock 30, endpoint 10833518 + 43046721 z. -/
def route1051 : Chain :=
  ⟨⟨2432046034, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2432046034 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 2111629 (mod 8388608): B = 2432596690 (mod 9663676416), clock 30, endpoint 32507912 + 129140163 z. -/
def route1052 : Chain :=
  ⟨⟨2432596690, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2432596690 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 2111971 (mod 8388608): B = 2432990674 (mod 9663676416), clock 30, endpoint 32513177 + 129140163 z. -/
def route1053 : Chain :=
  ⟨⟨2432990674, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2432990674 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 2112696 (mod 8388608): B = 2433825874 (mod 9663676416), clock 30, endpoint 2634471317 + 10460353203 z. -/
def route1054 : Chain :=
  ⟨⟨2433825874, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2433825874 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 2113131 (mod 8388608): B = 2434326994 (mod 9663676416), clock 30, endpoint 10843679 + 43046721 z. -/
def route1055 : Chain :=
  ⟨⟨2434326994, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2434326994 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 2113135 (mod 8388608): B = 2434331602 (mod 9663676416), clock 30, endpoint 32531096 + 129140163 z. -/
def route1056 : Chain :=
  ⟨⟨2434331602, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2434331602 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 2114959 (mod 8388608): B = 2436432850 (mod 9663676416), clock 30, endpoint 32559176 + 129140163 z. -/
def route1057 : Chain :=
  ⟨⟨2436432850, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2436432850 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 2115141 (mod 8388608): B = 2436642514 (mod 9663676416), clock 30, endpoint 10853993 + 43046721 z. -/
def route1058 : Chain :=
  ⟨⟨2436642514, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2436642514 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 2115306 (mod 8388608): B = 2436832594 (mod 9663676416), clock 30, endpoint 97693553 + 387420489 z. -/
def route1059 : Chain :=
  ⟨⟨2436832594, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2436832594 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 2115313 (mod 8388608): B = 2436840658 (mod 9663676416), clock 30, endpoint 97693877 + 387420489 z. -/
def route1060 : Chain :=
  ⟨⟨2436840658, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2436840658 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 2115496 (mod 8388608): B = 2437051474 (mod 9663676416), clock 30, endpoint 97702328 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨2437051474, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2437051474 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 2115603 (mod 8388608): B = 2437174738 (mod 9663676416), clock 30, endpoint 879365423 + 3486784401 z. -/
def route1062 : Chain :=
  ⟨⟨2437174738, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2437174738 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 2115778 (mod 8388608): B = 2437376338 (mod 9663676416), clock 30, endpoint 879438161 + 3486784401 z. -/
def route1063 : Chain :=
  ⟨⟨2437376338, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2437376338 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 2116416 (mod 8388608): B = 2438111314 (mod 9663676416), clock 30, endpoint 97744817 + 387420489 z. -/
def route1064 : Chain :=
  ⟨⟨2438111314, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2438111314 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 2116970 (mod 8388608): B = 2438749522 (mod 9663676416), clock 30, endpoint 293311208 + 1162261467 z. -/
def route1065 : Chain :=
  ⟨⟨2438749522, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2438749522 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 2116978 (mod 8388608): B = 2438758738 (mod 9663676416), clock 30, endpoint 97770773 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨2438758738, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2438758738 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 2117066 (mod 8388608): B = 2438860114 (mod 9663676416), clock 30, endpoint 293324510 + 1162261467 z. -/
def route1067 : Chain :=
  ⟨⟨2438860114, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2438860114 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 2117198 (mod 8388608): B = 2439012178 (mod 9663676416), clock 30, endpoint 293342798 + 1162261467 z. -/
def route1068 : Chain :=
  ⟨⟨2439012178, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2439012178 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 2117332 (mod 8388608): B = 2439166546 (mod 9663676416), clock 30, endpoint 293361365 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨2439166546, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2439166546 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 2117682 (mod 8388608): B = 2439569746 (mod 9663676416), clock 30, endpoint 2640688715 + 10460353203 z. -/
def route1070 : Chain :=
  ⟨⟨2439569746, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2439569746 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 2117807 (mod 8388608): B = 2439713746 (mod 9663676416), clock 30, endpoint 880281533 + 3486784401 z. -/
def route1071 : Chain :=
  ⟨⟨2439713746, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2439713746 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 2117898 (mod 8388608): B = 2439818578 (mod 9663676416), clock 30, endpoint 97813262 + 387420489 z. -/
def route1072 : Chain :=
  ⟨⟨2439818578, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2439818578 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 2118607 (mod 8388608): B = 2440635346 (mod 9663676416), clock 30, endpoint 32615336 + 129140163 z. -/
def route1073 : Chain :=
  ⟨⟨2440635346, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2440635346 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 2118658 (mod 8388608): B = 2440694098 (mod 9663676416), clock 30, endpoint 97848362 + 387420489 z. -/
def route1074 : Chain :=
  ⟨⟨2440694098, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2440694098 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 2118723 (mod 8388608): B = 2440768978 (mod 9663676416), clock 30, endpoint 293554091 + 1162261467 z. -/
def route1075 : Chain :=
  ⟨⟨2440768978, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2440768978 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 2118814 (mod 8388608): B = 2440873810 (mod 9663676416), clock 30, endpoint 293566700 + 1162261467 z. -/
def route1076 : Chain :=
  ⟨⟨2440873810, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2440873810 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 2119000 (mod 8388608): B = 2441088082 (mod 9663676416), clock 30, endpoint 97864157 + 387420489 z. -/
def route1077 : Chain :=
  ⟨⟨2441088082, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441088082 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 2119032 (mod 8388608): B = 2441124946 (mod 9663676416), clock 30, endpoint 32621879 + 129140163 z. -/
def route1078 : Chain :=
  ⟨⟨2441124946, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441124946 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 2119407 (mod 8388608): B = 2441556946 (mod 9663676416), clock 30, endpoint 293648861 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨2441556946, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441556946 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 2119626 (mod 8388608): B = 2441809234 (mod 9663676416), clock 30, endpoint 32631023 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨2441809234, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441809234 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 2119695 (mod 8388608): B = 2441888722 (mod 9663676416), clock 30, endpoint 293688767 + 1162261467 z. -/
def route1081 : Chain :=
  ⟨⟨2441888722, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2441888722 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 2119886 (mod 8388608): B = 2442108754 (mod 9663676416), clock 30, endpoint 293715227 + 1162261467 z. -/
def route1082 : Chain :=
  ⟨⟨2442108754, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2442108754 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 2120158 (mod 8388608): B = 2442422098 (mod 9663676416), clock 30, endpoint 293752919 + 1162261467 z. -/
def route1083 : Chain :=
  ⟨⟨2442422098, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2442422098 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 2120239 (mod 8388608): B = 2442515410 (mod 9663676416), clock 30, endpoint 97921379 + 387420489 z. -/
def route1084 : Chain :=
  ⟨⟨2442515410, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2442515410 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 2120456 (mod 8388608): B = 2442765394 (mod 9663676416), clock 30, endpoint 293794202 + 1162261467 z. -/
def route1085 : Chain :=
  ⟨⟨2442765394, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2442765394 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 2120486 (mod 8388608): B = 2442799954 (mod 9663676416), clock 30, endpoint 293798360 + 1162261467 z. -/
def route1086 : Chain :=
  ⟨⟨2442799954, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2442799954 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 2120774 (mod 8388608): B = 2443131730 (mod 9663676416), clock 30, endpoint 881514785 + 3486784401 z. -/
def route1087 : Chain :=
  ⟨⟨2443131730, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443131730 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 2120970 (mod 8388608): B = 2443357522 (mod 9663676416), clock 30, endpoint 32651714 + 129140163 z. -/
def route1088 : Chain :=
  ⟨⟨2443357522, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443357522 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 2121011 (mod 8388608): B = 2443404754 (mod 9663676416), clock 30, endpoint 2644839884 + 10460353203 z. -/
def route1089 : Chain :=
  ⟨⟨2443404754, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443404754 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 2121320 (mod 8388608): B = 2443760722 (mod 9663676416), clock 30, endpoint 293913911 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨2443760722, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443760722 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 2121752 (mod 8388608): B = 2444258386 (mod 9663676416), clock 30, endpoint 881921297 + 3486784401 z. -/
def route1091 : Chain :=
  ⟨⟨2444258386, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2444258386 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 2122110 (mod 8388608): B = 2444670802 (mod 9663676416), clock 30, endpoint 32669264 + 129140163 z. -/
def route1092 : Chain :=
  ⟨⟨2444670802, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2444670802 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 2122437 (mod 8388608): B = 2445047506 (mod 9663676416), clock 30, endpoint 10891433 + 43046721 z. -/
def route1093 : Chain :=
  ⟨⟨2445047506, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2445047506 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 2122550 (mod 8388608): B = 2445177682 (mod 9663676416), clock 30, endpoint 882252992 + 3486784401 z. -/
def route1094 : Chain :=
  ⟨⟨2445177682, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2445177682 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 2122590 (mod 8388608): B = 2445223762 (mod 9663676416), clock 30, endpoint 32676653 + 129140163 z. -/
def route1095 : Chain :=
  ⟨⟨2445223762, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2445223762 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 2122879 (mod 8388608): B = 2445556690 (mod 9663676416), clock 30, endpoint 10893701 + 43046721 z. -/
def route1096 : Chain :=
  ⟨⟨2445556690, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2445556690 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 2123154 (mod 8388608): B = 2445873490 (mod 9663676416), clock 30, endpoint 882504047 + 3486784401 z. -/
def route1097 : Chain :=
  ⟨⟨2445873490, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2445873490 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 2124133 (mod 8388608): B = 2447001298 (mod 9663676416), clock 30, endpoint 10900136 + 43046721 z. -/
def route1098 : Chain :=
  ⟨⟨2447001298, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2447001298 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 2124579 (mod 8388608): B = 2447515090 (mod 9663676416), clock 30, endpoint 98121818 + 387420489 z. -/
def route1099 : Chain :=
  ⟨⟨2447515090, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2447515090 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 2124723 (mod 8388608): B = 2447680978 (mod 9663676416), clock 30, endpoint 98128469 + 387420489 z. -/
def route1100 : Chain :=
  ⟨⟨2447680978, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2447680978 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 2124785 (mod 8388608): B = 2447752402 (mod 9663676416), clock 30, endpoint 294393995 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨2447752402, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2447752402 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 2124849 (mod 8388608): B = 2447826130 (mod 9663676416), clock 30, endpoint 294402863 + 1162261467 z. -/
def route1102 : Chain :=
  ⟨⟨2447826130, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2447826130 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 2125127 (mod 8388608): B = 2448146386 (mod 9663676416), clock 30, endpoint 294441380 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨2448146386, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448146386 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 2125366 (mod 8388608): B = 2448421714 (mod 9663676416), clock 30, endpoint 294474494 + 1162261467 z. -/
def route1104 : Chain :=
  ⟨⟨2448421714, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448421714 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 2125632 (mod 8388608): B = 2448728146 (mod 9663676416), clock 30, endpoint 294511349 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨2448728146, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448728146 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 2125746 (mod 8388608): B = 2448859474 (mod 9663676416), clock 30, endpoint 294527144 + 1162261467 z. -/
def route1106 : Chain :=
  ⟨⟨2448859474, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448859474 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 2125751 (mod 8388608): B = 2448865234 (mod 9663676416), clock 30, endpoint 32725316 + 129140163 z. -/
def route1107 : Chain :=
  ⟨⟨2448865234, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448865234 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 2125784 (mod 8388608): B = 2448903250 (mod 9663676416), clock 30, endpoint 294532409 + 1162261467 z. -/
def route1108 : Chain :=
  ⟨⟨2448903250, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448903250 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 2125822 (mod 8388608): B = 2448947026 (mod 9663676416), clock 30, endpoint 294537674 + 1162261467 z. -/
def route1109 : Chain :=
  ⟨⟨2448947026, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2448947026 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 2125894 (mod 8388608): B = 2449029970 (mod 9663676416), clock 30, endpoint 883642952 + 3486784401 z. -/
def route1110 : Chain :=
  ⟨⟨2449029970, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449029970 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 2126282 (mod 8388608): B = 2449476946 (mod 9663676416), clock 30, endpoint 883804223 + 3486784401 z. -/
def route1111 : Chain :=
  ⟨⟨2449476946, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449476946 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 2126441 (mod 8388608): B = 2449660114 (mod 9663676416), clock 30, endpoint 98207813 + 387420489 z. -/
def route1112 : Chain :=
  ⟨⟨2449660114, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449660114 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 2126663 (mod 8388608): B = 2449915858 (mod 9663676416), clock 30, endpoint 32739356 + 129140163 z. -/
def route1113 : Chain :=
  ⟨⟨2449915858, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449915858 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 2126696 (mod 8388608): B = 2449953874 (mod 9663676416), clock 30, endpoint 294658769 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨2449953874, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2449953874 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 2126819 (mod 8388608): B = 2450095570 (mod 9663676416), clock 30, endpoint 32741759 + 129140163 z. -/
def route1115 : Chain :=
  ⟨⟨2450095570, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2450095570 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 2127186 (mod 8388608): B = 2450518354 (mod 9663676416), clock 30, endpoint 98242220 + 387420489 z. -/
def route1116 : Chain :=
  ⟨⟨2450518354, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2450518354 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 2127231 (mod 8388608): B = 2450570194 (mod 9663676416), clock 30, endpoint 98244299 + 387420489 z. -/
def route1117 : Chain :=
  ⟨⟨2450570194, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2450570194 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 2127450 (mod 8388608): B = 2450822482 (mod 9663676416), clock 30, endpoint 884289710 + 3486784401 z. -/
def route1118 : Chain :=
  ⟨⟨2450822482, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2450822482 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 2128174 (mod 8388608): B = 2451656530 (mod 9663676416), clock 30, endpoint 98287850 + 387420489 z. -/
def route1119 : Chain :=
  ⟨⟨2451656530, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2451656530 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 2128473 (mod 8388608): B = 2452000978 (mod 9663676416), clock 30, endpoint 32767220 + 129140163 z. -/
def route1120 : Chain :=
  ⟨⟨2452000978, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2452000978 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 2128478 (mod 8388608): B = 2452006738 (mod 9663676416), clock 30, endpoint 98301890 + 387420489 z. -/
def route1121 : Chain :=
  ⟨⟨2452006738, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2452006738 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 2128967 (mod 8388608): B = 2452570066 (mod 9663676416), clock 30, endpoint 32774825 + 129140163 z. -/
def route1122 : Chain :=
  ⟨⟨2452570066, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2452570066 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 2129309 (mod 8388608): B = 2452964050 (mod 9663676416), clock 30, endpoint 32780090 + 129140163 z. -/
def route1123 : Chain :=
  ⟨⟨2452964050, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2452964050 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 2129651 (mod 8388608): B = 2453358034 (mod 9663676416), clock 30, endpoint 32785355 + 129140163 z. -/
def route1124 : Chain :=
  ⟨⟨2453358034, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2453358034 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 2130183 (mod 8388608): B = 2453970898 (mod 9663676416), clock 30, endpoint 32793545 + 129140163 z. -/
def route1125 : Chain :=
  ⟨⟨2453970898, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2453970898 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 2130767 (mod 8388608): B = 2454643666 (mod 9663676416), clock 30, endpoint 32802536 + 129140163 z. -/
def route1126 : Chain :=
  ⟨⟨2454643666, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2454643666 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 2130791 (mod 8388608): B = 2454671314 (mod 9663676416), clock 30, endpoint 32802905 + 129140163 z. -/
def route1127 : Chain :=
  ⟨⟨2454671314, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2454671314 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 2130905 (mod 8388608): B = 2454802642 (mod 9663676416), clock 30, endpoint 32804660 + 129140163 z. -/
def route1128 : Chain :=
  ⟨⟨2454802642, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2454802642 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 2131136 (mod 8388608): B = 2455068754 (mod 9663676416), clock 30, endpoint 885821822 + 3486784401 z. -/
def route1129 : Chain :=
  ⟨⟨2455068754, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2455068754 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 2132318 (mod 8388608): B = 2456430418 (mod 9663676416), clock 30, endpoint 295437710 + 1162261467 z. -/
def route1130 : Chain :=
  ⟨⟨2456430418, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2456430418 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 2132366 (mod 8388608): B = 2456485714 (mod 9663676416), clock 30, endpoint 295444361 + 1162261467 z. -/
def route1131 : Chain :=
  ⟨⟨2456485714, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2456485714 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 2132819 (mod 8388608): B = 2457007570 (mod 9663676416), clock 30, endpoint 32834126 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨2457007570, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457007570 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 2133122 (mod 8388608): B = 2457356626 (mod 9663676416), clock 30, endpoint 98516369 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨2457356626, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457356626 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 2133144 (mod 8388608): B = 2457381970 (mod 9663676416), clock 30, endpoint 295552154 + 1162261467 z. -/
def route1134 : Chain :=
  ⟨⟨2457381970, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457381970 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 2133502 (mod 8388608): B = 2457794386 (mod 9663676416), clock 30, endpoint 98533919 + 387420489 z. -/
def route1135 : Chain :=
  ⟨⟨2457794386, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2457794386 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 2133844 (mod 8388608): B = 2458188370 (mod 9663676416), clock 30, endpoint 98549714 + 387420489 z. -/
def route1136 : Chain :=
  ⟨⟨2458188370, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2458188370 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 2134165 (mod 8388608): B = 2458558162 (mod 9663676416), clock 30, endpoint 10951616 + 43046721 z. -/
def route1137 : Chain :=
  ⟨⟨2458558162, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2458558162 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 2134426 (mod 8388608): B = 2458858834 (mod 9663676416), clock 30, endpoint 295729778 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨2458858834, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2458858834 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 2134452 (mod 8388608): B = 2458888786 (mod 9663676416), clock 30, endpoint 98577794 + 387420489 z. -/
def route1139 : Chain :=
  ⟨⟨2458888786, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2458888786 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 2134783 (mod 8388608): B = 2459270098 (mod 9663676416), clock 30, endpoint 295779242 + 1162261467 z. -/
def route1140 : Chain :=
  ⟨⟨2459270098, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2459270098 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 2135091 (mod 8388608): B = 2459624914 (mod 9663676416), clock 30, endpoint 887465747 + 3486784401 z. -/
def route1141 : Chain :=
  ⟨⟨2459624914, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2459624914 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 2135774 (mod 8388608): B = 2460411730 (mod 9663676416), clock 30, endpoint 98638850 + 387420489 z. -/
def route1142 : Chain :=
  ⟨⟨2460411730, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2460411730 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 2136630 (mod 8388608): B = 2461397842 (mod 9663676416), clock 30, endpoint 296035148 + 1162261467 z. -/
def route1143 : Chain :=
  ⟨⟨2461397842, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461397842 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 2136658 (mod 8388608): B = 2461430098 (mod 9663676416), clock 30, endpoint 296039027 + 1162261467 z. -/
def route1144 : Chain :=
  ⟨⟨2461430098, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461430098 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 2136902 (mod 8388608): B = 2461711186 (mod 9663676416), clock 30, endpoint 32896982 + 129140163 z. -/
def route1145 : Chain :=
  ⟨⟨2461711186, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461711186 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 2137098 (mod 8388608): B = 2461936978 (mod 9663676416), clock 30, endpoint 296099990 + 1162261467 z. -/
def route1146 : Chain :=
  ⟨⟨2461936978, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461936978 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 2137150 (mod 8388608): B = 2461996882 (mod 9663676416), clock 30, endpoint 10966934 + 43046721 z. -/
def route1147 : Chain :=
  ⟨⟨2461996882, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461996882 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 2137152 (mod 8388608): B = 2461999186 (mod 9663676416), clock 30, endpoint 296107472 + 1162261467 z. -/
def route1148 : Chain :=
  ⟨⟨2461999186, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2461999186 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 2137471 (mod 8388608): B = 2462366674 (mod 9663676416), clock 30, endpoint 10968581 + 43046721 z. -/
def route1149 : Chain :=
  ⟨⟨2462366674, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2462366674 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 2137698 (mod 8388608): B = 2462628178 (mod 9663676416), clock 30, endpoint 888549365 + 3486784401 z. -/
def route1150 : Chain :=
  ⟨⟨2462628178, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2462628178 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 2137705 (mod 8388608): B = 2462636242 (mod 9663676416), clock 30, endpoint 98728031 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨2462636242, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2462636242 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 2137738 (mod 8388608): B = 2462674258 (mod 9663676416), clock 30, endpoint 32909852 + 129140163 z. -/
def route1152 : Chain :=
  ⟨⟨2462674258, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2462674258 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 2138738 (mod 8388608): B = 2463826258 (mod 9663676416), clock 30, endpoint 296327216 + 1162261467 z. -/
def route1153 : Chain :=
  ⟨⟨2463826258, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2463826258 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 2139170 (mod 8388608): B = 2464323922 (mod 9663676416), clock 30, endpoint 889161212 + 3486784401 z. -/
def route1154 : Chain :=
  ⟨⟨2464323922, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2464323922 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 2139334 (mod 8388608): B = 2464512850 (mod 9663676416), clock 30, endpoint 32934422 + 129140163 z. -/
def route1155 : Chain :=
  ⟨⟨2464512850, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2464512850 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 2139790 (mod 8388608): B = 2465038162 (mod 9663676416), clock 30, endpoint 32941442 + 129140163 z. -/
def route1156 : Chain :=
  ⟨⟨2465038162, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2465038162 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 2140519 (mod 8388608): B = 2465877970 (mod 9663676416), clock 30, endpoint 296573978 + 1162261467 z. -/
def route1157 : Chain :=
  ⟨⟨2465877970, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2465877970 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 2140763 (mod 8388608): B = 2466159058 (mod 9663676416), clock 30, endpoint 10985474 + 43046721 z. -/
def route1158 : Chain :=
  ⟨⟨2466159058, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466159058 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 2140912 (mod 8388608): B = 2466330706 (mod 9663676416), clock 30, endpoint 10986239 + 43046721 z. -/
def route1159 : Chain :=
  ⟨⟨2466330706, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466330706 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 2141198 (mod 8388608): B = 2466660178 (mod 9663676416), clock 30, endpoint 296668055 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨2466660178, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466660178 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 2141285 (mod 8388608): B = 2466760402 (mod 9663676416), clock 30, endpoint 98893370 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨2466760402, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2466760402 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 2141578 (mod 8388608): B = 2467097938 (mod 9663676416), clock 30, endpoint 296720705 + 1162261467 z. -/
def route1162 : Chain :=
  ⟨⟨2467097938, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467097938 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 2141791 (mod 8388608): B = 2467343314 (mod 9663676416), clock 30, endpoint 2670751946 + 10460353203 z. -/
def route1163 : Chain :=
  ⟨⟨2467343314, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467343314 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 2141844 (mod 8388608): B = 2467404370 (mod 9663676416), clock 30, endpoint 296757560 + 1162261467 z. -/
def route1164 : Chain :=
  ⟨⟨2467404370, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467404370 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 2141847 (mod 8388608): B = 2467407826 (mod 9663676416), clock 30, endpoint 98919326 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨2467407826, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467407826 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 2141935 (mod 8388608): B = 2467509202 (mod 9663676416), clock 30, endpoint 296770169 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨2467509202, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467509202 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 2141969 (mod 8388608): B = 2467548370 (mod 9663676416), clock 30, endpoint 98924960 + 387420489 z. -/
def route1167 : Chain :=
  ⟨⟨2467548370, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467548370 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 2142163 (mod 8388608): B = 2467771858 (mod 9663676416), clock 30, endpoint 296801759 + 1162261467 z. -/
def route1168 : Chain :=
  ⟨⟨2467771858, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467771858 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 2142273 (mod 8388608): B = 2467898578 (mod 9663676416), clock 30, endpoint 98939000 + 387420489 z. -/
def route1169 : Chain :=
  ⟨⟨2467898578, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467898578 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 2142317 (mod 8388608): B = 2467949266 (mod 9663676416), clock 30, endpoint 98941034 + 387420489 z. -/
def route1170 : Chain :=
  ⟨⟨2467949266, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2467949266 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 2142528 (mod 8388608): B = 2468192338 (mod 9663676416), clock 30, endpoint 296852330 + 1162261467 z. -/
def route1171 : Chain :=
  ⟨⟨2468192338, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2468192338 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 2142562 (mod 8388608): B = 2468231506 (mod 9663676416), clock 30, endpoint 98952347 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨2468231506, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2468231506 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 2142577 (mod 8388608): B = 2468248786 (mod 9663676416), clock 30, endpoint 98953040 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨2468248786, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2468248786 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 2142904 (mod 8388608): B = 2468625490 (mod 9663676416), clock 30, endpoint 98968142 + 387420489 z. -/
def route1174 : Chain :=
  ⟨⟨2468625490, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2468625490 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 2143017 (mod 8388608): B = 2468755666 (mod 9663676416), clock 30, endpoint 296920082 + 1162261467 z. -/
def route1175 : Chain :=
  ⟨⟨2468755666, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2468755666 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 2143398 (mod 8388608): B = 2469194578 (mod 9663676416), clock 30, endpoint 98990957 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨2469194578, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2469194578 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 2143474 (mod 8388608): B = 2469282130 (mod 9663676416), clock 30, endpoint 98994467 + 387420489 z. -/
def route1177 : Chain :=
  ⟨⟨2469282130, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2469282130 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 2143854 (mod 8388608): B = 2469719890 (mod 9663676416), clock 30, endpoint 99012017 + 387420489 z. -/
def route1178 : Chain :=
  ⟨⟨2469719890, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2469719890 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 2144350 (mod 8388608): B = 2470291282 (mod 9663676416), clock 30, endpoint 33011642 + 129140163 z. -/
def route1179 : Chain :=
  ⟨⟨2470291282, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2470291282 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 2144519 (mod 8388608): B = 2470485970 (mod 9663676416), clock 30, endpoint 297128189 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨2470485970, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2470485970 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 2145267 (mod 8388608): B = 2471347666 (mod 9663676416), clock 30, endpoint 99077276 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨2471347666, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2471347666 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 2145310 (mod 8388608): B = 2471397202 (mod 9663676416), clock 30, endpoint 2675140040 + 10460353203 z. -/
def route1182 : Chain :=
  ⟨⟨2471397202, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2471397202 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 2145819 (mod 8388608): B = 2471983570 (mod 9663676416), clock 30, endpoint 297308306 + 1162261467 z. -/
def route1183 : Chain :=
  ⟨⟨2471983570, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2471983570 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 2145951 (mod 8388608): B = 2472135634 (mod 9663676416), clock 30, endpoint 99108866 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨2472135634, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2472135634 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 2146355 (mod 8388608): B = 2472601042 (mod 9663676416), clock 30, endpoint 892147709 + 3486784401 z. -/
def route1185 : Chain :=
  ⟨⟨2472601042, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2472601042 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 2146611 (mod 8388608): B = 2472895954 (mod 9663676416), clock 30, endpoint 892254116 + 3486784401 z. -/
def route1186 : Chain :=
  ⟨⟨2472895954, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2472895954 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 2146801 (mod 8388608): B = 2473114834 (mod 9663676416), clock 30, endpoint 892333091 + 3486784401 z. -/
def route1187 : Chain :=
  ⟨⟨2473114834, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473114834 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 2146851 (mod 8388608): B = 2473172434 (mod 9663676416), clock 30, endpoint 33050144 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨2473172434, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473172434 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 2146863 (mod 8388608): B = 2473186258 (mod 9663676416), clock 30, endpoint 99150986 + 387420489 z. -/
def route1189 : Chain :=
  ⟨⟨2473186258, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473186258 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 2146917 (mod 8388608): B = 2473248466 (mod 9663676416), clock 30, endpoint 99153479 + 387420489 z. -/
def route1190 : Chain :=
  ⟨⟨2473248466, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473248466 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 2147319 (mod 8388608): B = 2473711570 (mod 9663676416), clock 30, endpoint 99172046 + 387420489 z. -/
def route1191 : Chain :=
  ⟨⟨2473711570, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473711570 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 2147654 (mod 8388608): B = 2474097490 (mod 9663676416), clock 30, endpoint 99187517 + 387420489 z. -/
def route1192 : Chain :=
  ⟨⟨2474097490, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2474097490 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 2147694 (mod 8388608): B = 2474143570 (mod 9663676416), clock 30, endpoint 297568091 + 1162261467 z. -/
def route1193 : Chain :=
  ⟨⟨2474143570, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2474143570 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 2147801 (mod 8388608): B = 2474266834 (mod 9663676416), clock 30, endpoint 33064769 + 129140163 z. -/
def route1194 : Chain :=
  ⟨⟨2474266834, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2474266834 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 2148003 (mod 8388608): B = 2474499538 (mod 9663676416), clock 30, endpoint 99203636 + 387420489 z. -/
def route1195 : Chain :=
  ⟨⟨2474499538, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2474499538 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 2148096 (mod 8388608): B = 2474606674 (mod 9663676416), clock 30, endpoint 297623789 + 1162261467 z. -/
def route1196 : Chain :=
  ⟨⟨2474606674, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2474606674 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 2148308 (mod 8388608): B = 2474850898 (mod 9663676416), clock 30, endpoint 99217721 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨2474850898, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2474850898 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 2148616 (mod 8388608): B = 2475205714 (mod 9663676416), clock 30, endpoint 297695837 + 1162261467 z. -/
def route1198 : Chain :=
  ⟨⟨2475205714, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2475205714 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 2148952 (mod 8388608): B = 2475592786 (mod 9663676416), clock 30, endpoint 893227169 + 3486784401 z. -/
def route1199 : Chain :=
  ⟨⟨2475592786, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2475592786 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 2148965 (mod 8388608): B = 2475607762 (mod 9663676416), clock 30, endpoint 297744194 + 1162261467 z. -/
def route1200 : Chain :=
  ⟨⟨2475607762, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2475607762 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 2149030 (mod 8388608): B = 2475682642 (mod 9663676416), clock 30, endpoint 99251066 + 387420489 z. -/
def route1201 : Chain :=
  ⟨⟨2475682642, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2475682642 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 2149199 (mod 8388608): B = 2475877330 (mod 9663676416), clock 30, endpoint 11028764 + 43046721 z. -/
def route1202 : Chain :=
  ⟨⟨2475877330, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2475877330 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 2149359 (mod 8388608): B = 2476061650 (mod 9663676416), clock 30, endpoint 33088754 + 129140163 z. -/
def route1203 : Chain :=
  ⟨⟨2476061650, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476061650 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 2149371 (mod 8388608): B = 2476075474 (mod 9663676416), clock 30, endpoint 99266816 + 387420489 z. -/
def route1204 : Chain :=
  ⟨⟨2476075474, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476075474 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 2149432 (mod 8388608): B = 2476145746 (mod 9663676416), clock 30, endpoint 297808895 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨2476145746, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476145746 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 2149997 (mod 8388608): B = 2476796626 (mod 9663676416), clock 30, endpoint 11032859 + 43046721 z. -/
def route1206 : Chain :=
  ⟨⟨2476796626, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476796626 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 2150018 (mod 8388608): B = 2476820818 (mod 9663676416), clock 30, endpoint 99296696 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨2476820818, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476820818 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 2150116 (mod 8388608): B = 2476933714 (mod 9663676416), clock 30, endpoint 297903665 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨2476933714, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2476933714 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 2150767 (mod 8388608): B = 2477683666 (mod 9663676416), clock 30, endpoint 297993863 + 1162261467 z. -/
def route1209 : Chain :=
  ⟨⟨2477683666, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2477683666 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 2151142 (mod 8388608): B = 2478115666 (mod 9663676416), clock 30, endpoint 298045820 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨2478115666, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2478115666 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 2151603 (mod 8388608): B = 2478646738 (mod 9663676416), clock 30, endpoint 298109693 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨2478646738, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2478646738 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 2151783 (mod 8388608): B = 2478854098 (mod 9663676416), clock 30, endpoint 298134632 + 1162261467 z. -/
def route1212 : Chain :=
  ⟨⟨2478854098, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2478854098 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 2152490 (mod 8388608): B = 2479668562 (mod 9663676416), clock 30, endpoint 298232588 + 1162261467 z. -/
def route1213 : Chain :=
  ⟨⟨2479668562, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2479668562 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 2152746 (mod 8388608): B = 2479963474 (mod 9663676416), clock 30, endpoint 2684412515 + 10460353203 z. -/
def route1214 : Chain :=
  ⟨⟨2479963474, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2479963474 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 2152984 (mod 8388608): B = 2480237650 (mod 9663676416), clock 30, endpoint 298301033 + 1162261467 z. -/
def route1215 : Chain :=
  ⟨⟨2480237650, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2480237650 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 2153304 (mod 8388608): B = 2480606290 (mod 9663676416), clock 30, endpoint 33149486 + 129140163 z. -/
def route1216 : Chain :=
  ⟨⟨2480606290, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2480606290 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 2154254 (mod 8388608): B = 2481700690 (mod 9663676416), clock 30, endpoint 33164111 + 129140163 z. -/
def route1217 : Chain :=
  ⟨⟨2481700690, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2481700690 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 2154596 (mod 8388608): B = 2482094674 (mod 9663676416), clock 30, endpoint 33169376 + 129140163 z. -/
def route1218 : Chain :=
  ⟨⟨2482094674, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2482094674 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 2155384 (mod 8388608): B = 2483002450 (mod 9663676416), clock 30, endpoint 33181508 + 129140163 z. -/
def route1219 : Chain :=
  ⟨⟨2483002450, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2483002450 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 2156275 (mod 8388608): B = 2484028882 (mod 9663676416), clock 30, endpoint 33195224 + 129140163 z. -/
def route1220 : Chain :=
  ⟨⟨2484028882, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484028882 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 2156351 (mod 8388608): B = 2484116434 (mod 9663676416), clock 30, endpoint 298767539 + 1162261467 z. -/
def route1221 : Chain :=
  ⟨⟨2484116434, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484116434 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 2156501 (mod 8388608): B = 2484289234 (mod 9663676416), clock 30, endpoint 99596108 + 387420489 z. -/
def route1222 : Chain :=
  ⟨⟨2484289234, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484289234 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 2156990 (mod 8388608): B = 2484852562 (mod 9663676416), clock 30, endpoint 33206231 + 129140163 z. -/
def route1223 : Chain :=
  ⟨⟨2484852562, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484852562 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 2156992 (mod 8388608): B = 2484854866 (mod 9663676416), clock 30, endpoint 298856351 + 1162261467 z. -/
def route1224 : Chain :=
  ⟨⟨2484854866, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2484854866 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 2157311 (mod 8388608): B = 2485222354 (mod 9663676416), clock 30, endpoint 298900550 + 1162261467 z. -/
def route1225 : Chain :=
  ⟨⟨2485222354, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2485222354 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 2157535 (mod 8388608): B = 2485480402 (mod 9663676416), clock 30, endpoint 99643862 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨2485480402, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2485480402 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 2157573 (mod 8388608): B = 2485524178 (mod 9663676416), clock 30, endpoint 99645617 + 387420489 z. -/
def route1227 : Chain :=
  ⟨⟨2485524178, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2485524178 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 2158029 (mod 8388608): B = 2486049490 (mod 9663676416), clock 30, endpoint 99666677 + 387420489 z. -/
def route1228 : Chain :=
  ⟨⟨2486049490, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2486049490 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 2158394 (mod 8388608): B = 2486469970 (mod 9663676416), clock 30, endpoint 99683534 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨2486469970, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2486469970 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 2158439 (mod 8388608): B = 2486521810 (mod 9663676416), clock 30, endpoint 99685613 + 387420489 z. -/
def route1230 : Chain :=
  ⟨⟨2486521810, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2486521810 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 2158447 (mod 8388608): B = 2486531026 (mod 9663676416), clock 30, endpoint 99685982 + 387420489 z. -/
def route1231 : Chain :=
  ⟨⟨2486531026, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2486531026 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 2159075 (mod 8388608): B = 2487254482 (mod 9663676416), clock 30, endpoint 99714989 + 387420489 z. -/
def route1232 : Chain :=
  ⟨⟨2487254482, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2487254482 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 2159529 (mod 8388608): B = 2487777490 (mod 9663676416), clock 30, endpoint 33245318 + 129140163 z. -/
def route1233 : Chain :=
  ⟨⟨2487777490, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2487777490 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 2159572 (mod 8388608): B = 2487827026 (mod 9663676416), clock 30, endpoint 99737939 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨2487827026, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2487827026 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 2159608 (mod 8388608): B = 2487868498 (mod 9663676416), clock 30, endpoint 897656411 + 3486784401 z. -/
def route1235 : Chain :=
  ⟨⟨2487868498, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2487868498 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 2159781 (mod 8388608): B = 2488067794 (mod 9663676416), clock 30, endpoint 299242775 + 1162261467 z. -/
def route1236 : Chain :=
  ⟨⟨2488067794, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488067794 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 2160119 (mod 8388608): B = 2488457170 (mod 9663676416), clock 30, endpoint 99763202 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨2488457170, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488457170 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 2160579 (mod 8388608): B = 2488987090 (mod 9663676416), clock 30, endpoint 299353340 + 1162261467 z. -/
def route1238 : Chain :=
  ⟨⟨2488987090, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2488987090 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 2160691 (mod 8388608): B = 2489116114 (mod 9663676416), clock 30, endpoint 299368856 + 1162261467 z. -/
def route1239 : Chain :=
  ⟨⟨2489116114, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2489116114 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 2160745 (mod 8388608): B = 2489178322 (mod 9663676416), clock 30, endpoint 33264038 + 129140163 z. -/
def route1240 : Chain :=
  ⟨⟨2489178322, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2489178322 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 2161263 (mod 8388608): B = 2489775058 (mod 9663676416), clock 30, endpoint 299448110 + 1162261467 z. -/
def route1241 : Chain :=
  ⟨⟨2489775058, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2489775058 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 2161391 (mod 8388608): B = 2489922514 (mod 9663676416), clock 30, endpoint 33273983 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨2489922514, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2489922514 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 2162437 (mod 8388608): B = 2491127506 (mod 9663676416), clock 30, endpoint 11096696 + 43046721 z. -/
def route1243 : Chain :=
  ⟨⟨2491127506, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2491127506 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 2162802 (mod 8388608): B = 2491547986 (mod 9663676416), clock 30, endpoint 99887114 + 387420489 z. -/
def route1244 : Chain :=
  ⟨⟨2491547986, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2491547986 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 2163251 (mod 8388608): B = 2492065234 (mod 9663676416), clock 30, endpoint 899170652 + 3486784401 z. -/
def route1245 : Chain :=
  ⟨⟨2492065234, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2492065234 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 2164056 (mod 8388608): B = 2492992594 (mod 9663676416), clock 30, endpoint 99945029 + 387420489 z. -/
def route1246 : Chain :=
  ⟨⟨2492992594, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2492992594 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 2164612 (mod 8388608): B = 2493633106 (mod 9663676416), clock 30, endpoint 299912120 + 1162261467 z. -/
def route1247 : Chain :=
  ⟨⟨2493633106, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2493633106 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 2164786 (mod 8388608): B = 2493833554 (mod 9663676416), clock 30, endpoint 99978743 + 387420489 z. -/
def route1248 : Chain :=
  ⟨⟨2493833554, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2493833554 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 2165044 (mod 8388608): B = 2494130770 (mod 9663676416), clock 30, endpoint 99990659 + 387420489 z. -/
def route1249 : Chain :=
  ⟨⟨2494130770, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2494130770 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 2165303 (mod 8388608): B = 2494429138 (mod 9663676416), clock 30, endpoint 900023582 + 3486784401 z. -/
def route1250 : Chain :=
  ⟨⟨2494429138, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2494429138 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 2166082 (mod 8388608): B = 2495326546 (mod 9663676416), clock 30, endpoint 300115793 + 1162261467 z. -/
def route1251 : Chain :=
  ⟨⟨2495326546, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2495326546 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 2166278 (mod 8388608): B = 2495552338 (mod 9663676416), clock 30, endpoint 11116406 + 43046721 z. -/
def route1252 : Chain :=
  ⟨⟨2495552338, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2495552338 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 2166382 (mod 8388608): B = 2495672146 (mod 9663676416), clock 30, endpoint 100052453 + 387420489 z. -/
def route1253 : Chain :=
  ⟨⟨2495672146, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2495672146 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 2166674 (mod 8388608): B = 2496008530 (mod 9663676416), clock 30, endpoint 900593444 + 3486784401 z. -/
def route1254 : Chain :=
  ⟨⟨2496008530, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2496008530 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 2167496 (mod 8388608): B = 2496955474 (mod 9663676416), clock 30, endpoint 300311705 + 1162261467 z. -/
def route1255 : Chain :=
  ⟨⟨2496955474, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2496955474 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 2167615 (mod 8388608): B = 2497092562 (mod 9663676416), clock 30, endpoint 300328193 + 1162261467 z. -/
def route1256 : Chain :=
  ⟨⟨2497092562, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2497092562 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 2167781 (mod 8388608): B = 2497283794 (mod 9663676416), clock 30, endpoint 901053578 + 3486784401 z. -/
def route1257 : Chain :=
  ⟨⟨2497283794, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2497283794 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 2167902 (mod 8388608): B = 2497423186 (mod 9663676416), clock 30, endpoint 100122653 + 387420489 z. -/
def route1258 : Chain :=
  ⟨⟨2497423186, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2497423186 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 2168034 (mod 8388608): B = 2497575250 (mod 9663676416), clock 30, endpoint 33376250 + 129140163 z. -/
def route1259 : Chain :=
  ⟨⟨2497575250, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2497575250 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 2168474 (mod 8388608): B = 2498082130 (mod 9663676416), clock 30, endpoint 300447209 + 1162261467 z. -/
def route1260 : Chain :=
  ⟨⟨2498082130, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2498082130 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 2168626 (mod 8388608): B = 2498257234 (mod 9663676416), clock 30, endpoint 300468269 + 1162261467 z. -/
def route1261 : Chain :=
  ⟨⟨2498257234, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2498257234 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 2169066 (mod 8388608): B = 2498764114 (mod 9663676416), clock 30, endpoint 300529232 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨2498764114, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2498764114 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 2169368 (mod 8388608): B = 2499112018 (mod 9663676416), clock 30, endpoint 901713224 + 3486784401 z. -/
def route1263 : Chain :=
  ⟨⟨2499112018, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2499112018 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 2169464 (mod 8388608): B = 2499222610 (mod 9663676416), clock 30, endpoint 300584378 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨2499222610, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2499222610 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 2169592 (mod 8388608): B = 2499370066 (mod 9663676416), clock 30, endpoint 33400235 + 129140163 z. -/
def route1265 : Chain :=
  ⟨⟨2499370066, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2499370066 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 2169858 (mod 8388608): B = 2499676498 (mod 9663676416), clock 30, endpoint 33404330 + 129140163 z. -/
def route1266 : Chain :=
  ⟨⟨2499676498, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2499676498 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 2169894 (mod 8388608): B = 2499717970 (mod 9663676416), clock 30, endpoint 901931861 + 3486784401 z. -/
def route1267 : Chain :=
  ⟨⟨2499717970, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2499717970 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 2170098 (mod 8388608): B = 2499952978 (mod 9663676416), clock 30, endpoint 100224074 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨2499952978, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2499952978 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 2170514 (mod 8388608): B = 2500432210 (mod 9663676416), clock 30, endpoint 902189567 + 3486784401 z. -/
def route1269 : Chain :=
  ⟨⟨2500432210, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2500432210 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 2170516 (mod 8388608): B = 2500434514 (mod 9663676416), clock 30, endpoint 300730133 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨2500434514, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2500434514 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 2170606 (mod 8388608): B = 2500538194 (mod 9663676416), clock 30, endpoint 902227808 + 3486784401 z. -/
def route1271 : Chain :=
  ⟨⟨2500538194, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2500538194 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 2170617 (mod 8388608): B = 2500550866 (mod 9663676416), clock 30, endpoint 11138672 + 43046721 z. -/
def route1272 : Chain :=
  ⟨⟨2500550866, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2500550866 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 2170996 (mod 8388608): B = 2500987474 (mod 9663676416), clock 30, endpoint 902389916 + 3486784401 z. -/
def route1273 : Chain :=
  ⟨⟨2500987474, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2500987474 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 2171608 (mod 8388608): B = 2501692498 (mod 9663676416), clock 30, endpoint 300881432 + 1162261467 z. -/
def route1274 : Chain :=
  ⟨⟨2501692498, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2501692498 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 2172313 (mod 8388608): B = 2502504658 (mod 9663676416), clock 30, endpoint 11147375 + 43046721 z. -/
def route1275 : Chain :=
  ⟨⟨2502504658, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2502504658 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 2173033 (mod 8388608): B = 2503334098 (mod 9663676416), clock 30, endpoint 903236609 + 3486784401 z. -/
def route1276 : Chain :=
  ⟨⟨2503334098, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503334098 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 2173128 (mod 8388608): B = 2503443538 (mod 9663676416), clock 30, endpoint 301092032 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨2503443538, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503443538 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 2173169 (mod 8388608): B = 2503490770 (mod 9663676416), clock 30, endpoint 100365905 + 387420489 z. -/
def route1278 : Chain :=
  ⟨⟨2503490770, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503490770 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 2173351 (mod 8388608): B = 2503700434 (mod 9663676416), clock 30, endpoint 301122929 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨2503700434, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503700434 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 2173394 (mod 8388608): B = 2503749970 (mod 9663676416), clock 30, endpoint 301128887 + 1162261467 z. -/
def route1280 : Chain :=
  ⟨⟨2503749970, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503749970 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 2173774 (mod 8388608): B = 2504187730 (mod 9663676416), clock 30, endpoint 301181537 + 1162261467 z. -/
def route1281 : Chain :=
  ⟨⟨2504187730, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2504187730 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 2173937 (mod 8388608): B = 2504375506 (mod 9663676416), clock 30, endpoint 100401374 + 387420489 z. -/
def route1282 : Chain :=
  ⟨⟨2504375506, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2504375506 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 2174031 (mod 8388608): B = 2504483794 (mod 9663676416), clock 30, endpoint 301217150 + 1162261467 z. -/
def route1283 : Chain :=
  ⟨⟨2504483794, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2504483794 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 2174359 (mod 8388608): B = 2504861650 (mod 9663676416), clock 30, endpoint 301262591 + 1162261467 z. -/
def route1284 : Chain :=
  ⟨⟨2504861650, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2504861650 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 2174459 (mod 8388608): B = 2504976850 (mod 9663676416), clock 30, endpoint 100425482 + 387420489 z. -/
def route1285 : Chain :=
  ⟨⟨2504976850, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2504976850 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 2174511 (mod 8388608): B = 2505036754 (mod 9663676416), clock 30, endpoint 301283651 + 1162261467 z. -/
def route1286 : Chain :=
  ⟨⟨2505036754, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2505036754 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 2174739 (mod 8388608): B = 2505299410 (mod 9663676416), clock 30, endpoint 301315241 + 1162261467 z. -/
def route1287 : Chain :=
  ⟨⟨2505299410, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2505299410 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 2175951 (mod 8388608): B = 2506695634 (mod 9663676416), clock 30, endpoint 100494389 + 387420489 z. -/
def route1288 : Chain :=
  ⟨⟨2506695634, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2506695634 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 2176325 (mod 8388608): B = 2507126482 (mod 9663676416), clock 30, endpoint 33503888 + 129140163 z. -/
def route1289 : Chain :=
  ⟨⟨2507126482, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2507126482 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 2176567 (mod 8388608): B = 2507405266 (mod 9663676416), clock 30, endpoint 33507614 + 129140163 z. -/
def route1290 : Chain :=
  ⟨⟨2507405266, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2507405266 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 2176723 (mod 8388608): B = 2507584978 (mod 9663676416), clock 30, endpoint 301590128 + 1162261467 z. -/
def route1291 : Chain :=
  ⟨⟨2507584978, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2507584978 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 2177430 (mod 8388608): B = 2508399442 (mod 9663676416), clock 30, endpoint 2715192758 + 10460353203 z. -/
def route1292 : Chain :=
  ⟨⟨2508399442, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2508399442 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 2179045 (mod 8388608): B = 2510259922 (mod 9663676416), clock 30, endpoint 905735540 + 3486784401 z. -/
def route1293 : Chain :=
  ⟨⟨2510259922, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2510259922 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 2179313 (mod 8388608): B = 2510568658 (mod 9663676416), clock 30, endpoint 33549887 + 129140163 z. -/
def route1294 : Chain :=
  ⟨⟨2510568658, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2510568658 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 2179508 (mod 8388608): B = 2510793298 (mod 9663676416), clock 30, endpoint 100658666 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨2510793298, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2510793298 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 2179541 (mod 8388608): B = 2510831314 (mod 9663676416), clock 30, endpoint 33553397 + 129140163 z. -/
def route1296 : Chain :=
  ⟨⟨2510831314, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2510831314 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 2179667 (mod 8388608): B = 2510976466 (mod 9663676416), clock 30, endpoint 100666010 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨2510976466, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2510976466 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 2179731 (mod 8388608): B = 2511050194 (mod 9663676416), clock 30, endpoint 33556322 + 129140163 z. -/
def route1298 : Chain :=
  ⟨⟨2511050194, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2511050194 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 2179973 (mod 8388608): B = 2511328978 (mod 9663676416), clock 30, endpoint 33560048 + 129140163 z. -/
def route1299 : Chain :=
  ⟨⟨2511328978, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2511328978 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 2180618 (mod 8388608): B = 2512072018 (mod 9663676416), clock 30, endpoint 100709930 + 387420489 z. -/
def route1300 : Chain :=
  ⟨⟨2512072018, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2512072018 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 2180711 (mod 8388608): B = 2512179154 (mod 9663676416), clock 30, endpoint 2719284068 + 10460353203 z. -/
def route1301 : Chain :=
  ⟨⟨2512179154, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2512179154 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 2180742 (mod 8388608): B = 2512214866 (mod 9663676416), clock 30, endpoint 11190629 + 43046721 z. -/
def route1302 : Chain :=
  ⟨⟨2512214866, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2512214866 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 2181035 (mod 8388608): B = 2512552402 (mod 9663676416), clock 30, endpoint 100729190 + 387420489 z. -/
def route1303 : Chain :=
  ⟨⟨2512552402, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2512552402 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 2181040 (mod 8388608): B = 2512558162 (mod 9663676416), clock 30, endpoint 302188259 + 1162261467 z. -/
def route1304 : Chain :=
  ⟨⟨2512558162, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2512558162 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 2181215 (mod 8388608): B = 2512759762 (mod 9663676416), clock 30, endpoint 302212505 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨2512759762, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2512759762 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 2181363 (mod 8388608): B = 2512930258 (mod 9663676416), clock 30, endpoint 906699035 + 3486784401 z. -/
def route1306 : Chain :=
  ⟨⟨2512930258, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2512930258 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 2181666 (mod 8388608): B = 2513279314 (mod 9663676416), clock 30, endpoint 302274992 + 1162261467 z. -/
def route1307 : Chain :=
  ⟨⟨2513279314, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2513279314 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 2181747 (mod 8388608): B = 2513372626 (mod 9663676416), clock 30, endpoint 302286215 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨2513372626, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2513372626 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 2182549 (mod 8388608): B = 2514296530 (mod 9663676416), clock 30, endpoint 3733301 + 14348907 z. -/
def route1309 : Chain :=
  ⟨⟨2514296530, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2514296530 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 2182735 (mod 8388608): B = 2514510802 (mod 9663676416), clock 30, endpoint 302423105 + 1162261467 z. -/
def route1310 : Chain :=
  ⟨⟨2514510802, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2514510802 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 2183087 (mod 8388608): B = 2514916306 (mod 9663676416), clock 30, endpoint 100823960 + 387420489 z. -/
def route1311 : Chain :=
  ⟨⟨2514916306, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2514916306 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 2183599 (mod 8388608): B = 2515506130 (mod 9663676416), clock 30, endpoint 302542814 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨2515506130, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2515506130 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 2184203 (mod 8388608): B = 2516201938 (mod 9663676416), clock 30, endpoint 100875500 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨2516201938, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2516201938 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 2184284 (mod 8388608): B = 2516295250 (mod 9663676416), clock 30, endpoint 33626414 + 129140163 z. -/
def route1314 : Chain :=
  ⟨⟨2516295250, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2516295250 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 2184631 (mod 8388608): B = 2516694994 (mod 9663676416), clock 30, endpoint 100895267 + 387420489 z. -/
def route1315 : Chain :=
  ⟨⟨2516694994, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2516694994 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 2185126 (mod 8388608): B = 2517265234 (mod 9663676416), clock 30, endpoint 302754383 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨2517265234, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2517265234 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 2185524 (mod 8388608): B = 2517723730 (mod 9663676416), clock 30, endpoint 302809529 + 1162261467 z. -/
def route1317 : Chain :=
  ⟨⟨2517723730, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2517723730 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 2185726 (mod 8388608): B = 2517956434 (mod 9663676416), clock 30, endpoint 908512544 + 3486784401 z. -/
def route1318 : Chain :=
  ⟨⟨2517956434, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2517956434 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 2187025 (mod 8388608): B = 2519452882 (mod 9663676416), clock 30, endpoint 101005832 + 387420489 z. -/
def route1319 : Chain :=
  ⟨⟨2519452882, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2519452882 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 2187070 (mod 8388608): B = 2519504722 (mod 9663676416), clock 30, endpoint 101007911 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨2519504722, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2519504722 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 2187512 (mod 8388608): B = 2520013906 (mod 9663676416), clock 30, endpoint 909254909 + 3486784401 z. -/
def route1321 : Chain :=
  ⟨⟨2520013906, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520013906 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 2187986 (mod 8388608): B = 2520559954 (mod 9663676416), clock 30, endpoint 909451928 + 3486784401 z. -/
def route1322 : Chain :=
  ⟨⟨2520559954, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520559954 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 2188103 (mod 8388608): B = 2520694738 (mod 9663676416), clock 30, endpoint 101055620 + 387420489 z. -/
def route1323 : Chain :=
  ⟨⟨2520694738, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2520694738 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 2188487 (mod 8388608): B = 2521137106 (mod 9663676416), clock 30, endpoint 11230373 + 43046721 z. -/
def route1324 : Chain :=
  ⟨⟨2521137106, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2521137106 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 2188519 (mod 8388608): B = 2521173970 (mod 9663676416), clock 30, endpoint 303224492 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨2521173970, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2521173970 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 2188595 (mod 8388608): B = 2521261522 (mod 9663676416), clock 30, endpoint 303235022 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨2521261522, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2521261522 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 2188735 (mod 8388608): B = 2521422802 (mod 9663676416), clock 30, endpoint 101084807 + 387420489 z. -/
def route1327 : Chain :=
  ⟨⟨2521422802, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2521422802 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 2189416 (mod 8388608): B = 2522207314 (mod 9663676416), clock 30, endpoint 303348773 + 1162261467 z. -/
def route1328 : Chain :=
  ⟨⟨2522207314, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2522207314 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 2189959 (mod 8388608): B = 2522832850 (mod 9663676416), clock 30, endpoint 101141336 + 387420489 z. -/
def route1329 : Chain :=
  ⟨⟨2522832850, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2522832850 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 2190478 (mod 8388608): B = 2523430738 (mod 9663676416), clock 30, endpoint 33721769 + 129140163 z. -/
def route1330 : Chain :=
  ⟨⟨2523430738, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2523430738 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 2190742 (mod 8388608): B = 2523734866 (mod 9663676416), clock 30, endpoint 101177498 + 387420489 z. -/
def route1331 : Chain :=
  ⟨⟨2523734866, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2523734866 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 2190799 (mod 8388608): B = 2523800530 (mod 9663676416), clock 30, endpoint 303540392 + 1162261467 z. -/
def route1332 : Chain :=
  ⟨⟨2523800530, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2523800530 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 2191027 (mod 8388608): B = 2524063186 (mod 9663676416), clock 30, endpoint 303571982 + 1162261467 z. -/
def route1333 : Chain :=
  ⟨⟨2524063186, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2524063186 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 2191121 (mod 8388608): B = 2524171474 (mod 9663676416), clock 30, endpoint 303585005 + 1162261467 z. -/
def route1334 : Chain :=
  ⟨⟨2524171474, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2524171474 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 2191173 (mod 8388608): B = 2524231378 (mod 9663676416), clock 30, endpoint 33732470 + 129140163 z. -/
def route1335 : Chain :=
  ⟨⟨2524231378, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2524231378 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 2192021 (mod 8388608): B = 2525208274 (mod 9663676416), clock 30, endpoint 11248508 + 43046721 z. -/
def route1336 : Chain :=
  ⟨⟨2525208274, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2525208274 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 2193069 (mod 8388608): B = 2526415570 (mod 9663676416), clock 30, endpoint 33761657 + 129140163 z. -/
def route1337 : Chain :=
  ⟨⟨2526415570, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2526415570 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 2193275 (mod 8388608): B = 2526652882 (mod 9663676416), clock 30, endpoint 11254943 + 43046721 z. -/
def route1338 : Chain :=
  ⟨⟨2526652882, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2526652882 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 2193321 (mod 8388608): B = 2526705874 (mod 9663676416), clock 30, endpoint 33765536 + 129140163 z. -/
def route1339 : Chain :=
  ⟨⟨2526705874, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2526705874 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 2193457 (mod 8388608): B = 2526862546 (mod 9663676416), clock 30, endpoint 303908663 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨2526862546, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2526862546 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 2193511 (mod 8388608): B = 2526924754 (mod 9663676416), clock 30, endpoint 33768461 + 129140163 z. -/
def route1341 : Chain :=
  ⟨⟨2526924754, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2526924754 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 2193663 (mod 8388608): B = 2527099858 (mod 9663676416), clock 30, endpoint 33770801 + 129140163 z. -/
def route1342 : Chain :=
  ⟨⟨2527099858, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527099858 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 2193875 (mod 8388608): B = 2527344082 (mod 9663676416), clock 30, endpoint 303966578 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨2527344082, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527344082 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 2194095 (mod 8388608): B = 2527597522 (mod 9663676416), clock 30, endpoint 33777452 + 129140163 z. -/
def route1344 : Chain :=
  ⟨⟨2527597522, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527597522 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 2194233 (mod 8388608): B = 2527756498 (mod 9663676416), clock 30, endpoint 33779576 + 129140163 z. -/
def route1345 : Chain :=
  ⟨⟨2527756498, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527756498 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 2194265 (mod 8388608): B = 2527793362 (mod 9663676416), clock 30, endpoint 304020614 + 1162261467 z. -/
def route1346 : Chain :=
  ⟨⟨2527793362, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527793362 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 2194480 (mod 8388608): B = 2528041042 (mod 9663676416), clock 30, endpoint 101350136 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨2528041042, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528041042 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 2194824 (mod 8388608): B = 2528437330 (mod 9663676416), clock 30, endpoint 912294191 + 3486784401 z. -/
def route1348 : Chain :=
  ⟨⟨2528437330, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528437330 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 2194879 (mod 8388608): B = 2528500690 (mod 9663676416), clock 30, endpoint 33789521 + 129140163 z. -/
def route1349 : Chain :=
  ⟨⟨2528500690, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528500690 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 2195097 (mod 8388608): B = 2528751826 (mod 9663676416), clock 30, endpoint 101378630 + 387420489 z. -/
def route1350 : Chain :=
  ⟨⟨2528751826, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528751826 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 2195214 (mod 8388608): B = 2528886610 (mod 9663676416), clock 30, endpoint 304152104 + 1162261467 z. -/
def route1351 : Chain :=
  ⟨⟨2528886610, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528886610 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 2195250 (mod 8388608): B = 2528928082 (mod 9663676416), clock 30, endpoint 304157087 + 1162261467 z. -/
def route1352 : Chain :=
  ⟨⟨2528928082, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528928082 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 2195266 (mod 8388608): B = 2528946514 (mod 9663676416), clock 30, endpoint 304159304 + 1162261467 z. -/
def route1353 : Chain :=
  ⟨⟨2528946514, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528946514 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 2195454 (mod 8388608): B = 2529163090 (mod 9663676416), clock 30, endpoint 101395118 + 387420489 z. -/
def route1354 : Chain :=
  ⟨⟨2529163090, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2529163090 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 2195910 (mod 8388608): B = 2529688402 (mod 9663676416), clock 30, endpoint 101416178 + 387420489 z. -/
def route1355 : Chain :=
  ⟨⟨2529688402, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2529688402 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 2195922 (mod 8388608): B = 2529702226 (mod 9663676416), clock 30, endpoint 304250195 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨2529702226, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2529702226 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 2195941 (mod 8388608): B = 2529724114 (mod 9663676416), clock 30, endpoint 912758483 + 3486784401 z. -/
def route1357 : Chain :=
  ⟨⟨2529724114, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2529724114 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 2196814 (mod 8388608): B = 2530729810 (mod 9663676416), clock 30, endpoint 304373783 + 1162261467 z. -/
def route1358 : Chain :=
  ⟨⟨2530729810, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2530729810 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 2196868 (mod 8388608): B = 2530792018 (mod 9663676416), clock 30, endpoint 101460422 + 387420489 z. -/
def route1359 : Chain :=
  ⟨⟨2530792018, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2530792018 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 2196948 (mod 8388608): B = 2530884178 (mod 9663676416), clock 30, endpoint 304392350 + 1162261467 z. -/
def route1360 : Chain :=
  ⟨⟨2530884178, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2530884178 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 2197506 (mod 8388608): B = 2531526994 (mod 9663676416), clock 30, endpoint 101489888 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨2531526994, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531526994 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 2197551 (mod 8388608): B = 2531578834 (mod 9663676416), clock 30, endpoint 101491967 + 387420489 z. -/
def route1362 : Chain :=
  ⟨⟨2531578834, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531578834 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 2197617 (mod 8388608): B = 2531654866 (mod 9663676416), clock 30, endpoint 304485041 + 1162261467 z. -/
def route1363 : Chain :=
  ⟨⟨2531654866, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531654866 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 2197653 (mod 8388608): B = 2531696338 (mod 9663676416), clock 30, endpoint 33832226 + 129140163 z. -/
def route1364 : Chain :=
  ⟨⟨2531696338, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531696338 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 2197746 (mod 8388608): B = 2531803474 (mod 9663676416), clock 30, endpoint 304502915 + 1162261467 z. -/
def route1365 : Chain :=
  ⟨⟨2531803474, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531803474 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 2197848 (mod 8388608): B = 2531920978 (mod 9663676416), clock 30, endpoint 101505683 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨2531920978, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531920978 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 2197893 (mod 8388608): B = 2531972818 (mod 9663676416), clock 30, endpoint 101507762 + 387420489 z. -/
def route1367 : Chain :=
  ⟨⟨2531972818, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2531972818 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 2197922 (mod 8388608): B = 2532006226 (mod 9663676416), clock 30, endpoint 101509100 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨2532006226, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2532006226 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 2197959 (mod 8388608): B = 2532048850 (mod 9663676416), clock 30, endpoint 304532426 + 1162261467 z. -/
def route1369 : Chain :=
  ⟨⟨2532048850, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2532048850 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 2198381 (mod 8388608): B = 2532534994 (mod 9663676416), clock 30, endpoint 3760382 + 14348907 z. -/
def route1370 : Chain :=
  ⟨⟨2532534994, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2532534994 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 2198449 (mod 8388608): B = 2532613330 (mod 9663676416), clock 30, endpoint 101533439 + 387420489 z. -/
def route1371 : Chain :=
  ⟨⟨2532613330, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2532613330 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 2198534 (mod 8388608): B = 2532711250 (mod 9663676416), clock 30, endpoint 33845789 + 129140163 z. -/
def route1372 : Chain :=
  ⟨⟨2532711250, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2532711250 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 2198871 (mod 8388608): B = 2533099474 (mod 9663676416), clock 30, endpoint 304658786 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨2533099474, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2533099474 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 2198883 (mod 8388608): B = 2533113298 (mod 9663676416), clock 30, endpoint 33851162 + 129140163 z. -/
def route1374 : Chain :=
  ⟨⟨2533113298, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2533113298 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 2198943 (mod 8388608): B = 2533182418 (mod 9663676416), clock 30, endpoint 101556254 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨2533182418, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2533182418 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 2199926 (mod 8388608): B = 2534314834 (mod 9663676416), clock 30, endpoint 33867218 + 129140163 z. -/
def route1376 : Chain :=
  ⟨⟨2534314834, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2534314834 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 2199988 (mod 8388608): B = 2534386258 (mod 9663676416), clock 30, endpoint 304813550 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨2534386258, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2534386258 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 2200072 (mod 8388608): B = 2534483026 (mod 9663676416), clock 30, endpoint 304825187 + 1162261467 z. -/
def route1378 : Chain :=
  ⟨⟨2534483026, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2534483026 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 2200102 (mod 8388608): B = 2534517586 (mod 9663676416), clock 30, endpoint 304829345 + 1162261467 z. -/
def route1379 : Chain :=
  ⟨⟨2534517586, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2534517586 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 2200159 (mod 8388608): B = 2534583250 (mod 9663676416), clock 30, endpoint 101612414 + 387420489 z. -/
def route1380 : Chain :=
  ⟨⟨2534583250, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2534583250 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 2200407 (mod 8388608): B = 2534868946 (mod 9663676416), clock 30, endpoint 914614805 + 3486784401 z. -/
def route1381 : Chain :=
  ⟨⟨2534868946, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2534868946 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 2200627 (mod 8388608): B = 2535122386 (mod 9663676416), clock 30, endpoint 2744118749 + 10460353203 z. -/
def route1382 : Chain :=
  ⟨⟨2535122386, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2535122386 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 2200786 (mod 8388608): B = 2535305554 (mod 9663676416), clock 30, endpoint 304924115 + 1162261467 z. -/
def route1383 : Chain :=
  ⟨⟨2535305554, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2535305554 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 2201482 (mod 8388608): B = 2536107346 (mod 9663676416), clock 30, endpoint 915061637 + 3486784401 z. -/
def route1384 : Chain :=
  ⟨⟨2536107346, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2536107346 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 2201558 (mod 8388608): B = 2536194898 (mod 9663676416), clock 30, endpoint 915093227 + 3486784401 z. -/
def route1385 : Chain :=
  ⟨⟨2536194898, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2536194898 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 2202375 (mod 8388608): B = 2537136082 (mod 9663676416), clock 30, endpoint 2746298459 + 10460353203 z. -/
def route1386 : Chain :=
  ⟨⟨2537136082, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2537136082 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 2202567 (mod 8388608): B = 2537357266 (mod 9663676416), clock 30, endpoint 101723627 + 387420489 z. -/
def route1387 : Chain :=
  ⟨⟨2537357266, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2537357266 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 2203237 (mod 8388608): B = 2538129106 (mod 9663676416), clock 30, endpoint 101754569 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨2538129106, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2538129106 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 2203671 (mod 8388608): B = 2538629074 (mod 9663676416), clock 30, endpoint 915971510 + 3486784401 z. -/
def route1389 : Chain :=
  ⟨⟨2538629074, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2538629074 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 2203686 (mod 8388608): B = 2538646354 (mod 9663676416), clock 30, endpoint 915977747 + 3486784401 z. -/
def route1390 : Chain :=
  ⟨⟨2538646354, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2538646354 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 2203883 (mod 8388608): B = 2538873298 (mod 9663676416), clock 30, endpoint 101784404 + 387420489 z. -/
def route1391 : Chain :=
  ⟨⟨2538873298, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2538873298 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 2204046 (mod 8388608): B = 2539061074 (mod 9663676416), clock 30, endpoint 916127381 + 3486784401 z. -/
def route1392 : Chain :=
  ⟨⟨2539061074, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539061074 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 2204333 (mod 8388608): B = 2539391698 (mod 9663676416), clock 30, endpoint 11311688 + 43046721 z. -/
def route1393 : Chain :=
  ⟨⟨2539391698, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539391698 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 2204537 (mod 8388608): B = 2539626706 (mod 9663676416), clock 30, endpoint 3770912 + 14348907 z. -/
def route1394 : Chain :=
  ⟨⟨2539626706, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2539626706 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 2204993 (mod 8388608): B = 2540152018 (mod 9663676416), clock 30, endpoint 101835668 + 387420489 z. -/
def route1395 : Chain :=
  ⟨⟨2540152018, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540152018 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 2205134 (mod 8388608): B = 2540314450 (mod 9663676416), clock 30, endpoint 305526539 + 1162261467 z. -/
def route1396 : Chain :=
  ⟨⟨2540314450, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540314450 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 2205175 (mod 8388608): B = 2540361682 (mod 9663676416), clock 30, endpoint 101844074 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨2540361682, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540361682 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 2205248 (mod 8388608): B = 2540445778 (mod 9663676416), clock 30, endpoint 305542334 + 1162261467 z. -/
def route1398 : Chain :=
  ⟨⟨2540445778, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540445778 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 2205563 (mod 8388608): B = 2540808658 (mod 9663676416), clock 30, endpoint 3772667 + 14348907 z. -/
def route1399 : Chain :=
  ⟨⟨2540808658, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540808658 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 2205656 (mod 8388608): B = 2540915794 (mod 9663676416), clock 30, endpoint 305598863 + 1162261467 z. -/
def route1400 : Chain :=
  ⟨⟨2540915794, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540915794 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 2205719 (mod 8388608): B = 2540988370 (mod 9663676416), clock 30, endpoint 305607593 + 1162261467 z. -/
def route1401 : Chain :=
  ⟨⟨2540988370, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2540988370 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 2205889 (mod 8388608): B = 2541184210 (mod 9663676416), clock 30, endpoint 305631146 + 1162261467 z. -/
def route1402 : Chain :=
  ⟨⟨2541184210, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2541184210 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 2205958 (mod 8388608): B = 2541263698 (mod 9663676416), clock 30, endpoint 33960080 + 129140163 z. -/
def route1403 : Chain :=
  ⟨⟨2541263698, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2541263698 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 2206057 (mod 8388608): B = 2541377746 (mod 9663676416), clock 30, endpoint 101884808 + 387420489 z. -/
def route1404 : Chain :=
  ⟨⟨2541377746, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2541377746 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 2206126 (mod 8388608): B = 2541457234 (mod 9663676416), clock 30, endpoint 916991948 + 3486784401 z. -/
def route1405 : Chain :=
  ⟨⟨2541457234, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2541457234 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 2206247 (mod 8388608): B = 2541596626 (mod 9663676416), clock 30, endpoint 101893583 + 387420489 z. -/
def route1406 : Chain :=
  ⟨⟨2541596626, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2541596626 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 2207030 (mod 8388608): B = 2542498642 (mod 9663676416), clock 30, endpoint 101929745 + 387420489 z. -/
def route1407 : Chain :=
  ⟨⟨2542498642, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2542498642 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 2207311 (mod 8388608): B = 2542822354 (mod 9663676416), clock 30, endpoint 101942723 + 387420489 z. -/
def route1408 : Chain :=
  ⟨⟨2542822354, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2542822354 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 2207486 (mod 8388608): B = 2543023954 (mod 9663676416), clock 30, endpoint 101950805 + 387420489 z. -/
def route1409 : Chain :=
  ⟨⟨2543023954, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2543023954 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 2208887 (mod 8388608): B = 2544637906 (mod 9663676416), clock 30, endpoint 34005170 + 129140163 z. -/
def route1410 : Chain :=
  ⟨⟨2544637906, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2544637906 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 2209621 (mod 8388608): B = 2545483474 (mod 9663676416), clock 30, endpoint 102049409 + 387420489 z. -/
def route1411 : Chain :=
  ⟨⟨2545483474, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2545483474 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 2209941 (mod 8388608): B = 2545852114 (mod 9663676416), clock 30, endpoint 34021397 + 129140163 z. -/
def route1412 : Chain :=
  ⟨⟨2545852114, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2545852114 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 2210551 (mod 8388608): B = 2546554834 (mod 9663676416), clock 30, endpoint 3781199 + 14348907 z. -/
def route1413 : Chain :=
  ⟨⟨2546554834, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2546554834 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 2210868 (mod 8388608): B = 2546920018 (mod 9663676416), clock 30, endpoint 102107000 + 387420489 z. -/
def route1414 : Chain :=
  ⟨⟨2546920018, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2546920018 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 2210989 (mod 8388608): B = 2547059410 (mod 9663676416), clock 30, endpoint 102112589 + 387420489 z. -/
def route1415 : Chain :=
  ⟨⟨2547059410, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547059410 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 2211205 (mod 8388608): B = 2547308242 (mod 9663676416), clock 30, endpoint 34040855 + 129140163 z. -/
def route1416 : Chain :=
  ⟨⟨2547308242, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547308242 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 2211310 (mod 8388608): B = 2547429202 (mod 9663676416), clock 30, endpoint 306382238 + 1162261467 z. -/
def route1417 : Chain :=
  ⟨⟨2547429202, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547429202 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 2211592 (mod 8388608): B = 2547754066 (mod 9663676416), clock 30, endpoint 306421310 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨2547754066, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547754066 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 2211643 (mod 8388608): B = 2547812818 (mod 9663676416), clock 30, endpoint 11349200 + 43046721 z. -/
def route1419 : Chain :=
  ⟨⟨2547812818, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547812818 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 2211673 (mod 8388608): B = 2547847378 (mod 9663676416), clock 30, endpoint 102144179 + 387420489 z. -/
def route1420 : Chain :=
  ⟨⟨2547847378, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547847378 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 2211712 (mod 8388608): B = 2547892306 (mod 9663676416), clock 30, endpoint 102145979 + 387420489 z. -/
def route1421 : Chain :=
  ⟨⟨2547892306, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547892306 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 2211796 (mod 8388608): B = 2547989074 (mod 9663676416), clock 30, endpoint 919348724 + 3486784401 z. -/
def route1422 : Chain :=
  ⟨⟨2547989074, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2547989074 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 2211864 (mod 8388608): B = 2548067410 (mod 9663676416), clock 30, endpoint 102152999 + 387420489 z. -/
def route1423 : Chain :=
  ⟨⟨2548067410, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548067410 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 2212130 (mod 8388608): B = 2548373842 (mod 9663676416), clock 30, endpoint 102165284 + 387420489 z. -/
def route1424 : Chain :=
  ⟨⟨2548373842, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548373842 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 2212231 (mod 8388608): B = 2548490194 (mod 9663676416), clock 30, endpoint 34056650 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨2548490194, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548490194 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 2212343 (mod 8388608): B = 2548619218 (mod 9663676416), clock 30, endpoint 919576091 + 3486784401 z. -/
def route1426 : Chain :=
  ⟨⟨2548619218, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2548619218 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 2212687 (mod 8388608): B = 2549015506 (mod 9663676416), clock 30, endpoint 34063670 + 129140163 z. -/
def route1427 : Chain :=
  ⟨⟨2549015506, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2549015506 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 2212998 (mod 8388608): B = 2549373778 (mod 9663676416), clock 30, endpoint 34068458 + 129140163 z. -/
def route1428 : Chain :=
  ⟨⟨2549373778, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2549373778 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 2213224 (mod 8388608): B = 2549634130 (mod 9663676416), clock 30, endpoint 102215810 + 387420489 z. -/
def route1429 : Chain :=
  ⟨⟨2549634130, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2549634130 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 2213688 (mod 8388608): B = 2550168658 (mod 9663676416), clock 30, endpoint 102237239 + 387420489 z. -/
def route1430 : Chain :=
  ⟨⟨2550168658, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2550168658 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 2213711 (mod 8388608): B = 2550195154 (mod 9663676416), clock 30, endpoint 920144711 + 3486784401 z. -/
def route1431 : Chain :=
  ⟨⟨2550195154, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2550195154 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 2214030 (mod 8388608): B = 2550562642 (mod 9663676416), clock 30, endpoint 102253034 + 387420489 z. -/
def route1432 : Chain :=
  ⟨⟨2550562642, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2550562642 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 2214042 (mod 8388608): B = 2550576466 (mod 9663676416), clock 30, endpoint 306760763 + 1162261467 z. -/
def route1433 : Chain :=
  ⟨⟨2550576466, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2550576466 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 2214253 (mod 8388608): B = 2550819538 (mod 9663676416), clock 30, endpoint 34087778 + 129140163 z. -/
def route1434 : Chain :=
  ⟨⟨2550819538, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2550819538 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 2214334 (mod 8388608): B = 2550912850 (mod 9663676416), clock 30, endpoint 102267074 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨2550912850, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2550912850 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 2214399 (mod 8388608): B = 2550987730 (mod 9663676416), clock 30, endpoint 306810227 + 1162261467 z. -/
def route1436 : Chain :=
  ⟨⟨2550987730, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2550987730 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 2214623 (mod 8388608): B = 2551245778 (mod 9663676416), clock 30, endpoint 102280421 + 387420489 z. -/
def route1437 : Chain :=
  ⟨⟨2551245778, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551245778 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 2214931 (mod 8388608): B = 2551600594 (mod 9663676416), clock 30, endpoint 306883937 + 1162261467 z. -/
def route1438 : Chain :=
  ⟨⟨2551600594, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551600594 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 2214942 (mod 8388608): B = 2551613266 (mod 9663676416), clock 30, endpoint 102295154 + 387420489 z. -/
def route1439 : Chain :=
  ⟨⟨2551613266, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551613266 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 2215155 (mod 8388608): B = 2551858642 (mod 9663676416), clock 30, endpoint 102304991 + 387420489 z. -/
def route1440 : Chain :=
  ⟨⟨2551858642, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551858642 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 2215263 (mod 8388608): B = 2551983058 (mod 9663676416), clock 30, endpoint 306929936 + 1162261467 z. -/
def route1441 : Chain :=
  ⟨⟨2551983058, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2551983058 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 2215334 (mod 8388608): B = 2552064850 (mod 9663676416), clock 30, endpoint 306939773 + 1162261467 z. -/
def route1442 : Chain :=
  ⟨⟨2552064850, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2552064850 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 2215642 (mod 8388608): B = 2552419666 (mod 9663676416), clock 30, endpoint 8288526062 + 31381059609 z. -/
def route1443 : Chain :=
  ⟨⟨2552419666, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2552419666 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 2215664 (mod 8388608): B = 2552445010 (mod 9663676416), clock 30, endpoint 102328499 + 387420489 z. -/
def route1444 : Chain :=
  ⟨⟨2552445010, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2552445010 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 2215752 (mod 8388608): B = 2552546386 (mod 9663676416), clock 30, endpoint 306997688 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨2552546386, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2552546386 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 2216274 (mod 8388608): B = 2553147730 (mod 9663676416), clock 30, endpoint 307070012 + 1162261467 z. -/
def route1446 : Chain :=
  ⟨⟨2553147730, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2553147730 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 2216578 (mod 8388608): B = 2553497938 (mod 9663676416), clock 30, endpoint 307112132 + 1162261467 z. -/
def route1447 : Chain :=
  ⟨⟨2553497938, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2553497938 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 2216839 (mod 8388608): B = 2553798610 (mod 9663676416), clock 30, endpoint 24879011834 + 94143178827 z. -/
def route1448 : Chain :=
  ⟨⟨2553798610, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2553798610 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 2217330 (mod 8388608): B = 2554364242 (mod 9663676416), clock 30, endpoint 34135148 + 129140163 z. -/
def route1449 : Chain :=
  ⟨⟨2554364242, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2554364242 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 2217757 (mod 8388608): B = 2554856146 (mod 9663676416), clock 30, endpoint 11380574 + 43046721 z. -/
def route1450 : Chain :=
  ⟨⟨2554856146, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2554856146 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 2218157 (mod 8388608): B = 2555316946 (mod 9663676416), clock 30, endpoint 921992726 + 3486784401 z. -/
def route1451 : Chain :=
  ⟨⟨2555316946, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2555316946 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 2218575 (mod 8388608): B = 2555798482 (mod 9663676416), clock 30, endpoint 102462941 + 387420489 z. -/
def route1452 : Chain :=
  ⟨⟨2555798482, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2555798482 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 2218834 (mod 8388608): B = 2556096850 (mod 9663676416), clock 30, endpoint 922274120 + 3486784401 z. -/
def route1453 : Chain :=
  ⟨⟨2556096850, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2556096850 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 2218950 (mod 8388608): B = 2556230482 (mod 9663676416), clock 30, endpoint 34160087 + 129140163 z. -/
def route1454 : Chain :=
  ⟨⟨2556230482, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2556230482 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 2219646 (mod 8388608): B = 2557032274 (mod 9663676416), clock 30, endpoint 102512405 + 387420489 z. -/
def route1455 : Chain :=
  ⟨⟨2557032274, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557032274 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 2220102 (mod 8388608): B = 2557557586 (mod 9663676416), clock 30, endpoint 102533465 + 387420489 z. -/
def route1456 : Chain :=
  ⟨⟨2557557586, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557557586 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 2220369 (mod 8388608): B = 2557865170 (mod 9663676416), clock 30, endpoint 102545795 + 387420489 z. -/
def route1457 : Chain :=
  ⟨⟨2557865170, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557865170 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 2220399 (mod 8388608): B = 2557899730 (mod 9663676416), clock 30, endpoint 102547181 + 387420489 z. -/
def route1458 : Chain :=
  ⟨⟨2557899730, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557899730 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 2220408 (mod 8388608): B = 2557910098 (mod 9663676416), clock 30, endpoint 34182533 + 129140163 z. -/
def route1459 : Chain :=
  ⟨⟨2557910098, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557910098 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 2220451 (mod 8388608): B = 2557959634 (mod 9663676416), clock 30, endpoint 102549584 + 387420489 z. -/
def route1460 : Chain :=
  ⟨⟨2557959634, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2557959634 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 2220711 (mod 8388608): B = 2558259154 (mod 9663676416), clock 30, endpoint 102561590 + 387420489 z. -/
def route1461 : Chain :=
  ⟨⟨2558259154, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558259154 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 2220786 (mod 8388608): B = 2558345554 (mod 9663676416), clock 30, endpoint 102565055 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨2558345554, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558345554 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 2220787 (mod 8388608): B = 2558346706 (mod 9663676416), clock 30, endpoint 102565100 + 387420489 z. -/
def route1463 : Chain :=
  ⟨⟨2558346706, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558346706 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 2221042 (mod 8388608): B = 2558640466 (mod 9663676416), clock 30, endpoint 307730630 + 1162261467 z. -/
def route1464 : Chain :=
  ⟨⟨2558640466, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558640466 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 2221194 (mod 8388608): B = 2558815570 (mod 9663676416), clock 30, endpoint 307751690 + 1162261467 z. -/
def route1465 : Chain :=
  ⟨⟨2558815570, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558815570 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 2221319 (mod 8388608): B = 2558959570 (mod 9663676416), clock 30, endpoint 102589670 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨2558959570, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2558959570 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 2221395 (mod 8388608): B = 2559047122 (mod 9663676416), clock 30, endpoint 102593180 + 387420489 z. -/
def route1467 : Chain :=
  ⟨⟨2559047122, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2559047122 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 2221779 (mod 8388608): B = 2559489490 (mod 9663676416), clock 30, endpoint 307832744 + 1162261467 z. -/
def route1468 : Chain :=
  ⟨⟨2559489490, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2559489490 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 2221841 (mod 8388608): B = 2559560914 (mod 9663676416), clock 30, endpoint 102613778 + 387420489 z. -/
def route1469 : Chain :=
  ⟨⟨2559560914, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2559560914 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 2222330 (mod 8388608): B = 2560124242 (mod 9663676416), clock 30, endpoint 102636362 + 387420489 z. -/
def route1470 : Chain :=
  ⟨⟨2560124242, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2560124242 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 2222338 (mod 8388608): B = 2560133458 (mod 9663676416), clock 30, endpoint 923730581 + 3486784401 z. -/
def route1471 : Chain :=
  ⟨⟨2560133458, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2560133458 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 2222725 (mod 8388608): B = 2560579282 (mod 9663676416), clock 30, endpoint 102654605 + 387420489 z. -/
def route1472 : Chain :=
  ⟨⟨2560579282, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2560579282 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 2222971 (mod 8388608): B = 2560862674 (mod 9663676416), clock 30, endpoint 11407331 + 43046721 z. -/
def route1473 : Chain :=
  ⟨⟨2560862674, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2560862674 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 2223429 (mod 8388608): B = 2561390290 (mod 9663676416), clock 30, endpoint 102687122 + 387420489 z. -/
def route1474 : Chain :=
  ⟨⟨2561390290, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2561390290 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 2223679 (mod 8388608): B = 2561678290 (mod 9663676416), clock 30, endpoint 308095994 + 1162261467 z. -/
def route1475 : Chain :=
  ⟨⟨2561678290, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2561678290 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 2224491 (mod 8388608): B = 2562613714 (mod 9663676416), clock 30, endpoint 34245389 + 129140163 z. -/
def route1476 : Chain :=
  ⟨⟨2562613714, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2562613714 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 2224611 (mod 8388608): B = 2562751954 (mod 9663676416), clock 30, endpoint 11415746 + 43046721 z. -/
def route1477 : Chain :=
  ⟨⟨2562751954, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2562751954 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 2224937 (mod 8388608): B = 2563127506 (mod 9663676416), clock 30, endpoint 102756764 + 387420489 z. -/
def route1478 : Chain :=
  ⟨⟨2563127506, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2563127506 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 2224952 (mod 8388608): B = 2563144786 (mod 9663676416), clock 30, endpoint 102757457 + 387420489 z. -/
def route1479 : Chain :=
  ⟨⟨2563144786, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2563144786 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 2225157 (mod 8388608): B = 2563380946 (mod 9663676416), clock 30, endpoint 102766925 + 387420489 z. -/
def route1480 : Chain :=
  ⟨⟨2563380946, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2563380946 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 2225795 (mod 8388608): B = 2564115922 (mod 9663676416), clock 30, endpoint 308389169 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨2564115922, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564115922 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 2225929 (mod 8388608): B = 2564270290 (mod 9663676416), clock 30, endpoint 308407736 + 1162261467 z. -/
def route1482 : Chain :=
  ⟨⟨2564270290, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564270290 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 2225958 (mod 8388608): B = 2564303698 (mod 9663676416), clock 30, endpoint 11422658 + 43046721 z. -/
def route1483 : Chain :=
  ⟨⟨2564303698, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564303698 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 2226023 (mod 8388608): B = 2564378578 (mod 9663676416), clock 30, endpoint 102806921 + 387420489 z. -/
def route1484 : Chain :=
  ⟨⟨2564378578, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564378578 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 2226041 (mod 8388608): B = 2564399314 (mod 9663676416), clock 30, endpoint 3807695 + 14348907 z. -/
def route1485 : Chain :=
  ⟨⟨2564399314, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564399314 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 2226137 (mod 8388608): B = 2564509906 (mod 9663676416), clock 30, endpoint 102812186 + 387420489 z. -/
def route1486 : Chain :=
  ⟨⟨2564509906, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564509906 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 2226199 (mod 8388608): B = 2564581330 (mod 9663676416), clock 30, endpoint 925335434 + 3486784401 z. -/
def route1487 : Chain :=
  ⟨⟨2564581330, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564581330 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 2226227 (mod 8388608): B = 2564613586 (mod 9663676416), clock 30, endpoint 925347071 + 3486784401 z. -/
def route1488 : Chain :=
  ⟨⟨2564613586, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564613586 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 2226320 (mod 8388608): B = 2564720722 (mod 9663676416), clock 30, endpoint 102820637 + 387420489 z. -/
def route1489 : Chain :=
  ⟨⟨2564720722, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2564720722 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 2226619 (mod 8388608): B = 2565065170 (mod 9663676416), clock 30, endpoint 34278149 + 129140163 z. -/
def route1490 : Chain :=
  ⟨⟨2565065170, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2565065170 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 2227156 (mod 8388608): B = 2565683794 (mod 9663676416), clock 30, endpoint 102859247 + 387420489 z. -/
def route1491 : Chain :=
  ⟨⟨2565683794, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2565683794 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 2227263 (mod 8388608): B = 2565807058 (mod 9663676416), clock 30, endpoint 925777694 + 3486784401 z. -/
def route1492 : Chain :=
  ⟨⟨2565807058, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2565807058 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 2227320 (mod 8388608): B = 2565872722 (mod 9663676416), clock 30, endpoint 2777404160 + 10460353203 z. -/
def route1493 : Chain :=
  ⟨⟨2565872722, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2565872722 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 2228402 (mod 8388608): B = 2567119186 (mod 9663676416), clock 30, endpoint 308750375 + 1162261467 z. -/
def route1494 : Chain :=
  ⟨⟨2567119186, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2567119186 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 2228532 (mod 8388608): B = 2567268946 (mod 9663676416), clock 30, endpoint 102922796 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨2567268946, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2567268946 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 2228630 (mod 8388608): B = 2567381842 (mod 9663676416), clock 30, endpoint 308781965 + 1162261467 z. -/
def route1496 : Chain :=
  ⟨⟨2567381842, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2567381842 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 2228950 (mod 8388608): B = 2567750482 (mod 9663676416), clock 30, endpoint 102942101 + 387420489 z. -/
def route1497 : Chain :=
  ⟨⟨2567750482, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2567750482 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 2229038 (mod 8388608): B = 2567851858 (mod 9663676416), clock 30, endpoint 2779546448 + 10460353203 z. -/
def route1498 : Chain :=
  ⟨⟨2567851858, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2567851858 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 2229056 (mod 8388608): B = 2567872594 (mod 9663676416), clock 30, endpoint 102946997 + 387420489 z. -/
def route1499 : Chain :=
  ⟨⟨2567872594, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2567872594 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 2229710 (mod 8388608): B = 2568626002 (mod 9663676416), clock 30, endpoint 102977201 + 387420489 z. -/
def route1500 : Chain :=
  ⟨⟨2568626002, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2568626002 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 2230519 (mod 8388608): B = 2569557970 (mod 9663676416), clock 30, endpoint 309043694 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨2569557970, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2569557970 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 2230685 (mod 8388608): B = 2569749202 (mod 9663676416), clock 30, endpoint 34340744 + 129140163 z. -/
def route1502 : Chain :=
  ⟨⟨2569749202, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2569749202 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 2230867 (mod 8388608): B = 2569958866 (mod 9663676416), clock 30, endpoint 11447849 + 43046721 z. -/
def route1503 : Chain :=
  ⟨⟨2569958866, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2569958866 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 2231110 (mod 8388608): B = 2570238802 (mod 9663676416), clock 30, endpoint 34347287 + 129140163 z. -/
def route1504 : Chain :=
  ⟨⟨2570238802, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2570238802 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 2231112 (mod 8388608): B = 2570241106 (mod 9663676416), clock 30, endpoint 309125852 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨2570241106, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2570241106 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 2231286 (mod 8388608): B = 2570441554 (mod 9663676416), clock 30, endpoint 34349996 + 129140163 z. -/
def route1506 : Chain :=
  ⟨⟨2570441554, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2570441554 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 2231818 (mod 8388608): B = 2571054418 (mod 9663676416), clock 30, endpoint 34358186 + 129140163 z. -/
def route1507 : Chain :=
  ⟨⟨2571054418, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2571054418 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 2231992 (mod 8388608): B = 2571254866 (mod 9663676416), clock 30, endpoint 309247778 + 1162261467 z. -/
def route1508 : Chain :=
  ⟨⟨2571254866, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2571254866 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 2232714 (mod 8388608): B = 2572086610 (mod 9663676416), clock 30, endpoint 309347813 + 1162261467 z. -/
def route1509 : Chain :=
  ⟨⟨2572086610, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2572086610 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 2232962 (mod 8388608): B = 2572372306 (mod 9663676416), clock 30, endpoint 928146521 + 3486784401 z. -/
def route1510 : Chain :=
  ⟨⟨2572372306, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2572372306 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 2233072 (mod 8388608): B = 2572499026 (mod 9663676416), clock 30, endpoint 34377491 + 129140163 z. -/
def route1511 : Chain :=
  ⟨⟨2572499026, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2572499026 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 2233602 (mod 8388608): B = 2573109586 (mod 9663676416), clock 30, endpoint 928412543 + 3486784401 z. -/
def route1512 : Chain :=
  ⟨⟨2573109586, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2573109586 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 2233974 (mod 8388608): B = 2573538130 (mod 9663676416), clock 30, endpoint 103174130 + 387420489 z. -/
def route1513 : Chain :=
  ⟨⟨2573538130, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2573538130 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 2234162 (mod 8388608): B = 2573754706 (mod 9663676416), clock 30, endpoint 928645310 + 3486784401 z. -/
def route1514 : Chain :=
  ⟨⟨2573754706, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2573754706 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 2234233 (mod 8388608): B = 2573836498 (mod 9663676416), clock 30, endpoint 3821708 + 14348907 z. -/
def route1515 : Chain :=
  ⟨⟨2573836498, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2573836498 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 2234376 (mod 8388608): B = 2574001234 (mod 9663676416), clock 30, endpoint 309578087 + 1162261467 z. -/
def route1516 : Chain :=
  ⟨⟨2574001234, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2574001234 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 2235749 (mod 8388608): B = 2575582930 (mod 9663676416), clock 30, endpoint 2787914882 + 10460353203 z. -/
def route1517 : Chain :=
  ⟨⟨2575582930, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2575582930 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 2236231 (mod 8388608): B = 2576138194 (mod 9663676416), clock 30, endpoint 103278368 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨2576138194, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576138194 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 2236369 (mod 8388608): B = 2576297170 (mod 9663676416), clock 30, endpoint 309854222 + 1162261467 z. -/
def route1519 : Chain :=
  ⟨⟨2576297170, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576297170 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 2236383 (mod 8388608): B = 2576313298 (mod 9663676416), clock 30, endpoint 103285388 + 387420489 z. -/
def route1520 : Chain :=
  ⟨⟨2576313298, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576313298 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 2236657 (mod 8388608): B = 2576628946 (mod 9663676416), clock 30, endpoint 103298042 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨2576628946, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576628946 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 2236667 (mod 8388608): B = 2576640466 (mod 9663676416), clock 30, endpoint 11477612 + 43046721 z. -/
def route1522 : Chain :=
  ⟨⟨2576640466, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576640466 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 2236874 (mod 8388608): B = 2576878930 (mod 9663676416), clock 30, endpoint 309924191 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨2576878930, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2576878930 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 2237140 (mod 8388608): B = 2577185362 (mod 9663676416), clock 30, endpoint 309961046 + 1162261467 z. -/
def route1524 : Chain :=
  ⟨⟨2577185362, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2577185362 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 2237330 (mod 8388608): B = 2577404242 (mod 9663676416), clock 30, endpoint 309987371 + 1162261467 z. -/
def route1525 : Chain :=
  ⟨⟨2577404242, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2577404242 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 2237591 (mod 8388608): B = 2577704914 (mod 9663676416), clock 30, endpoint 310023533 + 1162261467 z. -/
def route1526 : Chain :=
  ⟨⟨2577704914, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2577704914 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 2237607 (mod 8388608): B = 2577723346 (mod 9663676416), clock 30, endpoint 103341917 + 387420489 z. -/
def route1527 : Chain :=
  ⟨⟨2577723346, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2577723346 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 2237672 (mod 8388608): B = 2577798226 (mod 9663676416), clock 30, endpoint 310034756 + 1162261467 z. -/
def route1528 : Chain :=
  ⟨⟨2577798226, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2577798226 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 2237901 (mod 8388608): B = 2578062034 (mod 9663676416), clock 30, endpoint 103355495 + 387420489 z. -/
def route1529 : Chain :=
  ⟨⟨2578062034, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2578062034 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 2238181 (mod 8388608): B = 2578384594 (mod 9663676416), clock 30, endpoint 310105280 + 1162261467 z. -/
def route1530 : Chain :=
  ⟨⟨2578384594, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2578384594 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 2238207 (mod 8388608): B = 2578414546 (mod 9663676416), clock 30, endpoint 103369628 + 387420489 z. -/
def route1531 : Chain :=
  ⟨⟨2578414546, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2578414546 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 2238511 (mod 8388608): B = 2578764754 (mod 9663676416), clock 30, endpoint 103383668 + 387420489 z. -/
def route1532 : Chain :=
  ⟨⟨2578764754, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2578764754 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 2238519 (mod 8388608): B = 2578773970 (mod 9663676416), clock 30, endpoint 103384037 + 387420489 z. -/
def route1533 : Chain :=
  ⟨⟨2578773970, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2578773970 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 2238869 (mod 8388608): B = 2579177170 (mod 9663676416), clock 30, endpoint 34466735 + 129140163 z. -/
def route1534 : Chain :=
  ⟨⟨2579177170, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2579177170 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 2239311 (mod 8388608): B = 2579686354 (mod 9663676416), clock 30, endpoint 34473539 + 129140163 z. -/
def route1535 : Chain :=
  ⟨⟨2579686354, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2579686354 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 2240264 (mod 8388608): B = 2580784210 (mod 9663676416), clock 30, endpoint 2793544949 + 10460353203 z. -/
def route1536 : Chain :=
  ⟨⟨2580784210, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2580784210 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 2240535 (mod 8388608): B = 2581096402 (mod 9663676416), clock 30, endpoint 310431431 + 1162261467 z. -/
def route1537 : Chain :=
  ⟨⟨2581096402, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2581096402 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 2240565 (mod 8388608): B = 2581130962 (mod 9663676416), clock 30, endpoint 34492844 + 129140163 z. -/
def route1538 : Chain :=
  ⟨⟨2581130962, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2581130962 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 2241159 (mod 8388608): B = 2581815250 (mod 9663676416), clock 30, endpoint 34501988 + 129140163 z. -/
def route1539 : Chain :=
  ⟨⟨2581815250, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2581815250 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 2241387 (mod 8388608): B = 2582077906 (mod 9663676416), clock 30, endpoint 34505498 + 129140163 z. -/
def route1540 : Chain :=
  ⟨⟨2582077906, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2582077906 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 2241575 (mod 8388608): B = 2582294482 (mod 9663676416), clock 30, endpoint 931726577 + 3486784401 z. -/
def route1541 : Chain :=
  ⟨⟨2582294482, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2582294482 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 2241651 (mod 8388608): B = 2582382034 (mod 9663676416), clock 30, endpoint 931758167 + 3486784401 z. -/
def route1542 : Chain :=
  ⟨⟨2582382034, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2582382034 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 2241919 (mod 8388608): B = 2582690770 (mod 9663676416), clock 30, endpoint 34513688 + 129140163 z. -/
def route1543 : Chain :=
  ⟨⟨2582690770, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2582690770 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 2242304 (mod 8388608): B = 2583134290 (mod 9663676416), clock 30, endpoint 103558844 + 387420489 z. -/
def route1544 : Chain :=
  ⟨⟨2583134290, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2583134290 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 2242374 (mod 8388608): B = 2583214930 (mod 9663676416), clock 30, endpoint 11506898 + 43046721 z. -/
def route1545 : Chain :=
  ⟨⟨2583214930, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2583214930 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 2242378 (mod 8388608): B = 2583219538 (mod 9663676416), clock 30, endpoint 932060348 + 3486784401 z. -/
def route1546 : Chain :=
  ⟨⟨2583219538, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2583219538 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 2242463 (mod 8388608): B = 2583317458 (mod 9663676416), clock 30, endpoint 310698560 + 1162261467 z. -/
def route1547 : Chain :=
  ⟨⟨2583317458, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2583317458 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 2242691 (mod 8388608): B = 2583580114 (mod 9663676416), clock 30, endpoint 310730150 + 1162261467 z. -/
def route1548 : Chain :=
  ⟨⟨2583580114, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2583580114 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 2242755 (mod 8388608): B = 2583653842 (mod 9663676416), clock 30, endpoint 34526558 + 129140163 z. -/
def route1549 : Chain :=
  ⟨⟨2583653842, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2583653842 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 2243095 (mod 8388608): B = 2584045522 (mod 9663676416), clock 30, endpoint 932358377 + 3486784401 z. -/
def route1550 : Chain :=
  ⟨⟨2584045522, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2584045522 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 2243337 (mod 8388608): B = 2584324306 (mod 9663676416), clock 30, endpoint 103606553 + 387420489 z. -/
def route1551 : Chain :=
  ⟨⟨2584324306, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2584324306 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 2243621 (mod 8388608): B = 2584651474 (mod 9663676416), clock 30, endpoint 11513297 + 43046721 z. -/
def route1552 : Chain :=
  ⟨⟨2584651474, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2584651474 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 2244206 (mod 8388608): B = 2585325394 (mod 9663676416), clock 30, endpoint 310940057 + 1162261467 z. -/
def route1553 : Chain :=
  ⟨⟨2585325394, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2585325394 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 2244216 (mod 8388608): B = 2585336914 (mod 9663676416), clock 30, endpoint 310941443 + 1162261467 z. -/
def route1554 : Chain :=
  ⟨⟨2585336914, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2585336914 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 2244330 (mod 8388608): B = 2585468242 (mod 9663676416), clock 30, endpoint 310957238 + 1162261467 z. -/
def route1555 : Chain :=
  ⟨⟨2585468242, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2585468242 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 2244351 (mod 8388608): B = 2585492434 (mod 9663676416), clock 30, endpoint 34551128 + 129140163 z. -/
def route1556 : Chain :=
  ⟨⟨2585492434, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2585492434 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 2244364 (mod 8388608): B = 2585507410 (mod 9663676416), clock 30, endpoint 103653983 + 387420489 z. -/
def route1557 : Chain :=
  ⟨⟨2585507410, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2585507410 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 2245260 (mod 8388608): B = 2586539602 (mod 9663676416), clock 30, endpoint 311086091 + 1162261467 z. -/
def route1558 : Chain :=
  ⟨⟨2586539602, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2586539602 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 2245375 (mod 8388608): B = 2586672082 (mod 9663676416), clock 30, endpoint 933306077 + 3486784401 z. -/
def route1559 : Chain :=
  ⟨⟨2586672082, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2586672082 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 2245390 (mod 8388608): B = 2586689362 (mod 9663676416), clock 30, endpoint 103701368 + 387420489 z. -/
def route1560 : Chain :=
  ⟨⟨2586689362, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2586689362 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 2245470 (mod 8388608): B = 2586781522 (mod 9663676416), clock 30, endpoint 311115188 + 1162261467 z. -/
def route1561 : Chain :=
  ⟨⟨2586781522, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2586781522 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 2245574 (mod 8388608): B = 2586901330 (mod 9663676416), clock 30, endpoint 34569956 + 129140163 z. -/
def route1562 : Chain :=
  ⟨⟨2586901330, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2586901330 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 2245605 (mod 8388608): B = 2586937042 (mod 9663676416), clock 30, endpoint 34570433 + 129140163 z. -/
def route1563 : Chain :=
  ⟨⟨2586937042, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2586937042 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 2245774 (mod 8388608): B = 2587131730 (mod 9663676416), clock 30, endpoint 311157308 + 1162261467 z. -/
def route1564 : Chain :=
  ⟨⟨2587131730, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2587131730 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 2245873 (mod 8388608): B = 2587245778 (mod 9663676416), clock 30, endpoint 311171024 + 1162261467 z. -/
def route1565 : Chain :=
  ⟨⟨2587245778, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2587245778 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 2246015 (mod 8388608): B = 2587409362 (mod 9663676416), clock 30, endpoint 11525582 + 43046721 z. -/
def route1566 : Chain :=
  ⟨⟨2587409362, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2587409362 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 2246298 (mod 8388608): B = 2587735378 (mod 9663676416), clock 30, endpoint 311229908 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨2587735378, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2587735378 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 2246336 (mod 8388608): B = 2587779154 (mod 9663676416), clock 30, endpoint 311235173 + 1162261467 z. -/
def route1568 : Chain :=
  ⟨⟨2587779154, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2587779154 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 2246598 (mod 8388608): B = 2588080978 (mod 9663676416), clock 30, endpoint 103757159 + 387420489 z. -/
def route1569 : Chain :=
  ⟨⟨2588080978, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2588080978 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 2246823 (mod 8388608): B = 2588340178 (mod 9663676416), clock 30, endpoint 311302649 + 1162261467 z. -/
def route1570 : Chain :=
  ⟨⟨2588340178, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2588340178 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 2247127 (mod 8388608): B = 2588690386 (mod 9663676416), clock 30, endpoint 311344769 + 1162261467 z. -/
def route1571 : Chain :=
  ⟨⟨2588690386, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2588690386 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 2247454 (mod 8388608): B = 2589067090 (mod 9663676416), clock 30, endpoint 311390075 + 1162261467 z. -/
def route1572 : Chain :=
  ⟨⟨2589067090, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589067090 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 2247601 (mod 8388608): B = 2589236434 (mod 9663676416), clock 30, endpoint 311410442 + 1162261467 z. -/
def route1573 : Chain :=
  ⟨⟨2589236434, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589236434 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 2247796 (mod 8388608): B = 2589461074 (mod 9663676416), clock 30, endpoint 311437460 + 1162261467 z. -/
def route1574 : Chain :=
  ⟨⟨2589461074, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589461074 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 2247938 (mod 8388608): B = 2589624658 (mod 9663676416), clock 30, endpoint 311457134 + 1162261467 z. -/
def route1575 : Chain :=
  ⟨⟨2589624658, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589624658 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 2247992 (mod 8388608): B = 2589686866 (mod 9663676416), clock 30, endpoint 34607180 + 129140163 z. -/
def route1576 : Chain :=
  ⟨⟨2589686866, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589686866 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 2248128 (mod 8388608): B = 2589843538 (mod 9663676416), clock 30, endpoint 311483459 + 1162261467 z. -/
def route1577 : Chain :=
  ⟨⟨2589843538, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589843538 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 2248242 (mod 8388608): B = 2589974866 (mod 9663676416), clock 30, endpoint 311499254 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨2589974866, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2589974866 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 2248334 (mod 8388608): B = 2590080850 (mod 9663676416), clock 30, endpoint 34612445 + 129140163 z. -/
def route1579 : Chain :=
  ⟨⟨2590080850, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2590080850 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 2248340 (mod 8388608): B = 2590087762 (mod 9663676416), clock 30, endpoint 311512832 + 1162261467 z. -/
def route1580 : Chain :=
  ⟨⟨2590087762, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2590087762 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 2248660 (mod 8388608): B = 2590456402 (mod 9663676416), clock 30, endpoint 311557169 + 1162261467 z. -/
def route1581 : Chain :=
  ⟨⟨2590456402, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2590456402 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 2248773 (mod 8388608): B = 2590586578 (mod 9663676416), clock 30, endpoint 34619204 + 129140163 z. -/
def route1582 : Chain :=
  ⟨⟨2590586578, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2590586578 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 2248948 (mod 8388608): B = 2590788178 (mod 9663676416), clock 30, endpoint 311597072 + 1162261467 z. -/
def route1583 : Chain :=
  ⟨⟨2590788178, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2590788178 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 2250166 (mod 8388608): B = 2592191314 (mod 9663676416), clock 30, endpoint 935297486 + 3486784401 z. -/
def route1584 : Chain :=
  ⟨⟨2592191314, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2592191314 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 2250405 (mod 8388608): B = 2592466642 (mod 9663676416), clock 30, endpoint 103932983 + 387420489 z. -/
def route1585 : Chain :=
  ⟨⟨2592466642, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2592466642 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 2250447 (mod 8388608): B = 2592515026 (mod 9663676416), clock 30, endpoint 11548325 + 43046721 z. -/
def route1586 : Chain :=
  ⟨⟨2592515026, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2592515026 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 2250462 (mod 8388608): B = 2592532306 (mod 9663676416), clock 30, endpoint 34645205 + 129140163 z. -/
def route1587 : Chain :=
  ⟨⟨2592532306, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2592532306 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 2251181 (mod 8388608): B = 2593360594 (mod 9663676416), clock 30, endpoint 34656275 + 129140163 z. -/
def route1588 : Chain :=
  ⟨⟨2593360594, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2593360594 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 2251379 (mod 8388608): B = 2593588690 (mod 9663676416), clock 30, endpoint 103977965 + 387420489 z. -/
def route1589 : Chain :=
  ⟨⟨2593588690, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2593588690 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 2252075 (mod 8388608): B = 2594390482 (mod 9663676416), clock 30, endpoint 312030326 + 1162261467 z. -/
def route1590 : Chain :=
  ⟨⟨2594390482, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2594390482 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 2252630 (mod 8388608): B = 2595029842 (mod 9663676416), clock 30, endpoint 312107222 + 1162261467 z. -/
def route1591 : Chain :=
  ⟨⟨2595029842, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2595029842 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 2252633 (mod 8388608): B = 2595033298 (mod 9663676416), clock 30, endpoint 104035880 + 387420489 z. -/
def route1592 : Chain :=
  ⟨⟨2595033298, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2595033298 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 2252975 (mod 8388608): B = 2595427282 (mod 9663676416), clock 30, endpoint 104051675 + 387420489 z. -/
def route1593 : Chain :=
  ⟨⟨2595427282, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2595427282 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 2253553 (mod 8388608): B = 2596093138 (mod 9663676416), clock 30, endpoint 104078369 + 387420489 z. -/
def route1594 : Chain :=
  ⟨⟨2596093138, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596093138 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 2253618 (mod 8388608): B = 2596168018 (mod 9663676416), clock 30, endpoint 312244112 + 1162261467 z. -/
def route1595 : Chain :=
  ⟨⟨2596168018, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596168018 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 2253639 (mod 8388608): B = 2596192210 (mod 9663676416), clock 30, endpoint 11564705 + 43046721 z. -/
def route1596 : Chain :=
  ⟨⟨2596192210, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596192210 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 2253774 (mod 8388608): B = 2596347730 (mod 9663676416), clock 30, endpoint 936797177 + 3486784401 z. -/
def route1597 : Chain :=
  ⟨⟨2596347730, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596347730 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 2254104 (mod 8388608): B = 2596727890 (mod 9663676416), clock 30, endpoint 936934343 + 3486784401 z. -/
def route1598 : Chain :=
  ⟨⟨2596727890, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596727890 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 2254459 (mod 8388608): B = 2597136850 (mod 9663676416), clock 30, endpoint 34706738 + 129140163 z. -/
def route1599 : Chain :=
  ⟨⟨2597136850, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2597136850 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 2256219 (mod 8388608): B = 2599164370 (mod 9663676416), clock 30, endpoint 104201498 + 387420489 z. -/
def route1600 : Chain :=
  ⟨⟨2599164370, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2599164370 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 2256838 (mod 8388608): B = 2599877458 (mod 9663676416), clock 30, endpoint 312690251 + 1162261467 z. -/
def route1601 : Chain :=
  ⟨⟨2599877458, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2599877458 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 2257423 (mod 8388608): B = 2600551378 (mod 9663676416), clock 30, endpoint 34752368 + 129140163 z. -/
def route1602 : Chain :=
  ⟨⟨2600551378, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2600551378 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 2257447 (mod 8388608): B = 2600579026 (mod 9663676416), clock 30, endpoint 34752737 + 129140163 z. -/
def route1603 : Chain :=
  ⟨⟨2600579026, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2600579026 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 2257675 (mod 8388608): B = 2600841682 (mod 9663676416), clock 30, endpoint 34756247 + 129140163 z. -/
def route1604 : Chain :=
  ⟨⟨2600841682, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2600841682 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 2257837 (mod 8388608): B = 2601028306 (mod 9663676416), clock 30, endpoint 104276222 + 387420489 z. -/
def route1605 : Chain :=
  ⟨⟨2601028306, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2601028306 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 2258767 (mod 8388608): B = 2602099666 (mod 9663676416), clock 30, endpoint 104319173 + 387420489 z. -/
def route1606 : Chain :=
  ⟨⟨2602099666, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2602099666 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 2259778 (mod 8388608): B = 2603264338 (mod 9663676416), clock 30, endpoint 104365865 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨2603264338, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603264338 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 2259960 (mod 8388608): B = 2603474002 (mod 9663676416), clock 30, endpoint 104374271 + 387420489 z. -/
def route1608 : Chain :=
  ⟨⟨2603474002, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603474002 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 2260016 (mod 8388608): B = 2603538514 (mod 9663676416), clock 30, endpoint 11597429 + 43046721 z. -/
def route1609 : Chain :=
  ⟨⟨2603538514, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603538514 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 2260082 (mod 8388608): B = 2603614546 (mod 9663676416), clock 30, endpoint 104379905 + 387420489 z. -/
def route1610 : Chain :=
  ⟨⟨2603614546, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603614546 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 2260195 (mod 8388608): B = 2603744722 (mod 9663676416), clock 30, endpoint 104385125 + 387420489 z. -/
def route1611 : Chain :=
  ⟨⟨2603744722, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2603744722 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 2260462 (mod 8388608): B = 2604052306 (mod 9663676416), clock 30, endpoint 104397455 + 387420489 z. -/
def route1612 : Chain :=
  ⟨⟨2604052306, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604052306 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 2260618 (mod 8388608): B = 2604232018 (mod 9663676416), clock 30, endpoint 313213979 + 1162261467 z. -/
def route1613 : Chain :=
  ⟨⟨2604232018, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604232018 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 2260802 (mod 8388608): B = 2604443986 (mod 9663676416), clock 30, endpoint 939718415 + 3486784401 z. -/
def route1614 : Chain :=
  ⟨⟨2604443986, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604443986 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 2260815 (mod 8388608): B = 2604458962 (mod 9663676416), clock 30, endpoint 313241276 + 1162261467 z. -/
def route1615 : Chain :=
  ⟨⟨2604458962, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604458962 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 2260880 (mod 8388608): B = 2604533842 (mod 9663676416), clock 30, endpoint 104416760 + 387420489 z. -/
def route1616 : Chain :=
  ⟨⟨2604533842, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604533842 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 2261551 (mod 8388608): B = 2605306834 (mod 9663676416), clock 30, endpoint 34815917 + 129140163 z. -/
def route1617 : Chain :=
  ⟨⟨2605306834, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2605306834 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 2261746 (mod 8388608): B = 2605531474 (mod 9663676416), clock 30, endpoint 104456756 + 387420489 z. -/
def route1618 : Chain :=
  ⟨⟨2605531474, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2605531474 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 2262385 (mod 8388608): B = 2606267602 (mod 9663676416), clock 30, endpoint 104486267 + 387420489 z. -/
def route1619 : Chain :=
  ⟨⟨2606267602, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2606267602 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 2263237 (mod 8388608): B = 2607249106 (mod 9663676416), clock 30, endpoint 34841873 + 129140163 z. -/
def route1620 : Chain :=
  ⟨⟨2607249106, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2607249106 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 2263262 (mod 8388608): B = 2607277906 (mod 9663676416), clock 30, endpoint 940740932 + 3486784401 z. -/
def route1621 : Chain :=
  ⟨⟨2607277906, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2607277906 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 2263494 (mod 8388608): B = 2607545170 (mod 9663676416), clock 30, endpoint 104537486 + 387420489 z. -/
def route1622 : Chain :=
  ⟨⟨2607545170, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2607545170 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 2263770 (mod 8388608): B = 2607863122 (mod 9663676416), clock 30, endpoint 313650695 + 1162261467 z. -/
def route1623 : Chain :=
  ⟨⟨2607863122, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2607863122 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 2264156 (mod 8388608): B = 2608307794 (mod 9663676416), clock 30, endpoint 34856021 + 129140163 z. -/
def route1624 : Chain :=
  ⟨⟨2608307794, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2608307794 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 2264312 (mod 8388608): B = 2608487506 (mod 9663676416), clock 30, endpoint 313725791 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨2608487506, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2608487506 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 2264530 (mod 8388608): B = 2608738642 (mod 9663676416), clock 30, endpoint 313755995 + 1162261467 z. -/
def route1626 : Chain :=
  ⟨⟨2608738642, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2608738642 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 2265204 (mod 8388608): B = 2609515090 (mod 9663676416), clock 30, endpoint 104616461 + 387420489 z. -/
def route1627 : Chain :=
  ⟨⟨2609515090, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2609515090 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 2265214 (mod 8388608): B = 2609526610 (mod 9663676416), clock 30, endpoint 313850765 + 1162261467 z. -/
def route1628 : Chain :=
  ⟨⟨2609526610, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2609526610 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 2265703 (mod 8388608): B = 2610089938 (mod 9663676416), clock 30, endpoint 2825266655 + 10460353203 z. -/
def route1629 : Chain :=
  ⟨⟨2610089938, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2610089938 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 2266821 (mod 8388608): B = 2611377874 (mod 9663676416), clock 30, endpoint 104691143 + 387420489 z. -/
def route1630 : Chain :=
  ⟨⟨2611377874, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2611377874 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 2267013 (mod 8388608): B = 2611599058 (mod 9663676416), clock 30, endpoint 34900004 + 129140163 z. -/
def route1631 : Chain :=
  ⟨⟨2611599058, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2611599058 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 2267198 (mod 8388608): B = 2611812178 (mod 9663676416), clock 30, endpoint 11634284 + 43046721 z. -/
def route1632 : Chain :=
  ⟨⟨2611812178, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2611812178 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 2267206 (mod 8388608): B = 2611821394 (mod 9663676416), clock 30, endpoint 34902974 + 129140163 z. -/
def route1633 : Chain :=
  ⟨⟨2611821394, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2611821394 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 2267381 (mod 8388608): B = 2612022994 (mod 9663676416), clock 30, endpoint 3878408 + 14348907 z. -/
def route1634 : Chain :=
  ⟨⟨2612022994, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2612022994 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 2268103 (mod 8388608): B = 2612854738 (mod 9663676416), clock 30, endpoint 11638928 + 43046721 z. -/
def route1635 : Chain :=
  ⟨⟨2612854738, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2612854738 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 2268382 (mod 8388608): B = 2613176146 (mod 9663676416), clock 30, endpoint 942869099 + 3486784401 z. -/
def route1636 : Chain :=
  ⟨⟨2613176146, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2613176146 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 2268503 (mod 8388608): B = 2613315538 (mod 9663676416), clock 30, endpoint 104768822 + 387420489 z. -/
def route1637 : Chain :=
  ⟨⟨2613315538, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2613315538 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 2268739 (mod 8388608): B = 2613587410 (mod 9663676416), clock 30, endpoint 104779721 + 387420489 z. -/
def route1638 : Chain :=
  ⟨⟨2613587410, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2613587410 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 2268807 (mod 8388608): B = 2613665746 (mod 9663676416), clock 30, endpoint 104782862 + 387420489 z. -/
def route1639 : Chain :=
  ⟨⟨2613665746, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2613665746 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 2268842 (mod 8388608): B = 2613706066 (mod 9663676416), clock 30, endpoint 314353433 + 1162261467 z. -/
def route1640 : Chain :=
  ⟨⟨2613706066, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2613706066 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 2269043 (mod 8388608): B = 2613937618 (mod 9663676416), clock 30, endpoint 104793761 + 387420489 z. -/
def route1641 : Chain :=
  ⟨⟨2613937618, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2613937618 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 2269070 (mod 8388608): B = 2613968722 (mod 9663676416), clock 30, endpoint 314385023 + 1162261467 z. -/
def route1642 : Chain :=
  ⟨⟨2613968722, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2613968722 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 2269184 (mod 8388608): B = 2614100050 (mod 9663676416), clock 30, endpoint 314400818 + 1162261467 z. -/
def route1643 : Chain :=
  ⟨⟨2614100050, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614100050 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 2269298 (mod 8388608): B = 2614231378 (mod 9663676416), clock 30, endpoint 314416613 + 1162261467 z. -/
def route1644 : Chain :=
  ⟨⟨2614231378, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614231378 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 2269336 (mod 8388608): B = 2614275154 (mod 9663676416), clock 30, endpoint 314421878 + 1162261467 z. -/
def route1645 : Chain :=
  ⟨⟨2614275154, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614275154 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 2269423 (mod 8388608): B = 2614375378 (mod 9663676416), clock 30, endpoint 104811311 + 387420489 z. -/
def route1646 : Chain :=
  ⟨⟨2614375378, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614375378 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 2269503 (mod 8388608): B = 2614467538 (mod 9663676416), clock 30, endpoint 314445017 + 1162261467 z. -/
def route1647 : Chain :=
  ⟨⟨2614467538, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614467538 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 2269541 (mod 8388608): B = 2614511314 (mod 9663676416), clock 30, endpoint 314450282 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨2614511314, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2614511314 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 2270137 (mod 8388608): B = 2615197906 (mod 9663676416), clock 30, endpoint 104844287 + 387420489 z. -/
def route1649 : Chain :=
  ⟨⟨2615197906, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2615197906 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 2270170 (mod 8388608): B = 2615235922 (mod 9663676416), clock 30, endpoint 2830836869 + 10460353203 z. -/
def route1650 : Chain :=
  ⟨⟨2615235922, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2615235922 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 2270259 (mod 8388608): B = 2615338450 (mod 9663676416), clock 30, endpoint 104849921 + 387420489 z. -/
def route1651 : Chain :=
  ⟨⟨2615338450, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2615338450 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 2270639 (mod 8388608): B = 2615776210 (mod 9663676416), clock 30, endpoint 104867471 + 387420489 z. -/
def route1652 : Chain :=
  ⟨⟨2615776210, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2615776210 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 2270808 (mod 8388608): B = 2615970898 (mod 9663676416), clock 30, endpoint 314625827 + 1162261467 z. -/
def route1653 : Chain :=
  ⟨⟨2615970898, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2615970898 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 2270867 (mod 8388608): B = 2616038866 (mod 9663676416), clock 30, endpoint 104878001 + 387420489 z. -/
def route1654 : Chain :=
  ⟨⟨2616038866, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2616038866 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 2270912 (mod 8388608): B = 2616090706 (mod 9663676416), clock 30, endpoint 314640236 + 1162261467 z. -/
def route1655 : Chain :=
  ⟨⟨2616090706, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2616090706 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 2271080 (mod 8388608): B = 2616284242 (mod 9663676416), clock 30, endpoint 104887838 + 387420489 z. -/
def route1656 : Chain :=
  ⟨⟨2616284242, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2616284242 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 2271189 (mod 8388608): B = 2616409810 (mod 9663676416), clock 30, endpoint 34964291 + 129140163 z. -/
def route1657 : Chain :=
  ⟨⟨2616409810, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2616409810 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 2271302 (mod 8388608): B = 2616539986 (mod 9663676416), clock 30, endpoint 11655344 + 43046721 z. -/
def route1658 : Chain :=
  ⟨⟨2616539986, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2616539986 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 2271569 (mod 8388608): B = 2616847570 (mod 9663676416), clock 30, endpoint 34970141 + 129140163 z. -/
def route1659 : Chain :=
  ⟨⟨2616847570, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2616847570 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 2271893 (mod 8388608): B = 2617220818 (mod 9663676416), clock 30, endpoint 11658377 + 43046721 z. -/
def route1660 : Chain :=
  ⟨⟨2617220818, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2617220818 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 2271992 (mod 8388608): B = 2617334866 (mod 9663676416), clock 30, endpoint 104929958 + 387420489 z. -/
def route1661 : Chain :=
  ⟨⟨2617334866, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2617334866 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 2272148 (mod 8388608): B = 2617514578 (mod 9663676416), clock 30, endpoint 944434460 + 3486784401 z. -/
def route1662 : Chain :=
  ⟨⟨2617514578, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2617514578 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 2272595 (mod 8388608): B = 2618029522 (mod 9663676416), clock 30, endpoint 34985936 + 129140163 z. -/
def route1663 : Chain :=
  ⟨⟨2618029522, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2618029522 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 2273106 (mod 8388608): B = 2618618194 (mod 9663676416), clock 30, endpoint 2834497982 + 10460353203 z. -/
def route1664 : Chain :=
  ⟨⟨2618618194, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2618618194 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 2273113 (mod 8388608): B = 2618626258 (mod 9663676416), clock 30, endpoint 314945192 + 1162261467 z. -/
def route1665 : Chain :=
  ⟨⟨2618626258, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2618626258 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 2273455 (mod 8388608): B = 2619020242 (mod 9663676416), clock 30, endpoint 314992577 + 1162261467 z. -/
def route1666 : Chain :=
  ⟨⟨2619020242, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2619020242 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 2273519 (mod 8388608): B = 2619093970 (mod 9663676416), clock 30, endpoint 105000482 + 387420489 z. -/
def route1667 : Chain :=
  ⟨⟨2619093970, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2619093970 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 2273588 (mod 8388608): B = 2619173458 (mod 9663676416), clock 30, endpoint 105003668 + 387420489 z. -/
def route1668 : Chain :=
  ⟨⟨2619173458, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2619173458 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 2273881 (mod 8388608): B = 2619510994 (mod 9663676416), clock 30, endpoint 315051599 + 1162261467 z. -/
def route1669 : Chain :=
  ⟨⟨2619510994, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2619510994 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 2274024 (mod 8388608): B = 2619675730 (mod 9663676416), clock 30, endpoint 11669312 + 43046721 z. -/
def route1670 : Chain :=
  ⟨⟨2619675730, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2619675730 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 2274153 (mod 8388608): B = 2619824338 (mod 9663676416), clock 30, endpoint 35009921 + 129140163 z. -/
def route1671 : Chain :=
  ⟨⟨2619824338, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2619824338 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 2274167 (mod 8388608): B = 2619840466 (mod 9663676416), clock 30, endpoint 35010137 + 129140163 z. -/
def route1672 : Chain :=
  ⟨⟨2619840466, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2619840466 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 2274287 (mod 8388608): B = 2619978706 (mod 9663676416), clock 30, endpoint 11670662 + 43046721 z. -/
def route1673 : Chain :=
  ⟨⟨2619978706, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2619978706 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 2274659 (mod 8388608): B = 2620407250 (mod 9663676416), clock 30, endpoint 105053132 + 387420489 z. -/
def route1674 : Chain :=
  ⟨⟨2620407250, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2620407250 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 2274759 (mod 8388608): B = 2620522450 (mod 9663676416), clock 30, endpoint 945519743 + 3486784401 z. -/
def route1675 : Chain :=
  ⟨⟨2620522450, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2620522450 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 2274971 (mod 8388608): B = 2620766674 (mod 9663676416), clock 30, endpoint 11674172 + 43046721 z. -/
def route1676 : Chain :=
  ⟨⟨2620766674, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2620766674 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 2275343 (mod 8388608): B = 2621195218 (mod 9663676416), clock 30, endpoint 105084722 + 387420489 z. -/
def route1677 : Chain :=
  ⟨⟨2621195218, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621195218 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 2275640 (mod 8388608): B = 2621537362 (mod 9663676416), clock 30, endpoint 105098438 + 387420489 z. -/
def route1678 : Chain :=
  ⟨⟨2621537362, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621537362 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 2275685 (mod 8388608): B = 2621589202 (mod 9663676416), clock 30, endpoint 105100517 + 387420489 z. -/
def route1679 : Chain :=
  ⟨⟨2621589202, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621589202 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 2275749 (mod 8388608): B = 2621662930 (mod 9663676416), clock 30, endpoint 35034491 + 129140163 z. -/
def route1680 : Chain :=
  ⟨⟨2621662930, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621662930 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 2275879 (mod 8388608): B = 2621812690 (mod 9663676416), clock 30, endpoint 945985277 + 3486784401 z. -/
def route1681 : Chain :=
  ⟨⟨2621812690, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621812690 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 2275982 (mod 8388608): B = 2621931346 (mod 9663676416), clock 30, endpoint 105114233 + 387420489 z. -/
def route1682 : Chain :=
  ⟨⟨2621931346, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2621931346 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 2276202 (mod 8388608): B = 2622184786 (mod 9663676416), clock 30, endpoint 315373178 + 1162261467 z. -/
def route1683 : Chain :=
  ⟨⟨2622184786, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2622184786 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 2276213 (mod 8388608): B = 2622197458 (mod 9663676416), clock 30, endpoint 35041634 + 129140163 z. -/
def route1684 : Chain :=
  ⟨⟨2622197458, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2622197458 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 2276408 (mod 8388608): B = 2622422098 (mod 9663676416), clock 30, endpoint 105133907 + 387420489 z. -/
def route1685 : Chain :=
  ⟨⟨2622422098, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2622422098 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 2276940 (mod 8388608): B = 2623034962 (mod 9663676416), clock 30, endpoint 105158477 + 387420489 z. -/
def route1686 : Chain :=
  ⟨⟨2623034962, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623034962 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 2277233 (mod 8388608): B = 2623372498 (mod 9663676416), clock 30, endpoint 315516026 + 1162261467 z. -/
def route1687 : Chain :=
  ⟨⟨2623372498, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623372498 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 2277423 (mod 8388608): B = 2623591378 (mod 9663676416), clock 30, endpoint 315542351 + 1162261467 z. -/
def route1688 : Chain :=
  ⟨⟨2623591378, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623591378 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 2277623 (mod 8388608): B = 2623821778 (mod 9663676416), clock 30, endpoint 105190022 + 387420489 z. -/
def route1689 : Chain :=
  ⟨⟨2623821778, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623821778 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 2277662 (mod 8388608): B = 2623866706 (mod 9663676416), clock 30, endpoint 105191822 + 387420489 z. -/
def route1690 : Chain :=
  ⟨⟨2623866706, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623866706 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 2277766 (mod 8388608): B = 2623986514 (mod 9663676416), clock 30, endpoint 105196625 + 387420489 z. -/
def route1691 : Chain :=
  ⟨⟨2623986514, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2623986514 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 2278015 (mod 8388608): B = 2624273362 (mod 9663676416), clock 30, endpoint 315624377 + 1162261467 z. -/
def route1692 : Chain :=
  ⟨⟨2624273362, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2624273362 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 2278128 (mod 8388608): B = 2624403538 (mod 9663676416), clock 30, endpoint 11690372 + 43046721 z. -/
def route1693 : Chain :=
  ⟨⟨2624403538, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2624403538 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 2278559 (mod 8388608): B = 2624900050 (mod 9663676416), clock 30, endpoint 105233249 + 387420489 z. -/
def route1694 : Chain :=
  ⟨⟨2624900050, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2624900050 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 2278607 (mod 8388608): B = 2624955346 (mod 9663676416), clock 30, endpoint 35078489 + 129140163 z. -/
def route1695 : Chain :=
  ⟨⟨2624955346, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2624955346 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 2278871 (mod 8388608): B = 2625259474 (mod 9663676416), clock 30, endpoint 947228924 + 3486784401 z. -/
def route1696 : Chain :=
  ⟨⟨2625259474, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2625259474 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 2279047 (mod 8388608): B = 2625462226 (mod 9663676416), clock 30, endpoint 315767360 + 1162261467 z. -/
def route1697 : Chain :=
  ⟨⟨2625462226, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2625462226 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 2279927 (mod 8388608): B = 2626475986 (mod 9663676416), clock 30, endpoint 105296429 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨2626475986, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2626475986 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 2280152 (mod 8388608): B = 2626735186 (mod 9663676416), clock 30, endpoint 947761379 + 3486784401 z. -/
def route1699 : Chain :=
  ⟨⟨2626735186, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2626735186 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 2280552 (mod 8388608): B = 2627195986 (mod 9663676416), clock 30, endpoint 315975881 + 1162261467 z. -/
def route1700 : Chain :=
  ⟨⟨2627195986, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2627195986 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 2280568 (mod 8388608): B = 2627214418 (mod 9663676416), clock 30, endpoint 35108678 + 129140163 z. -/
def route1701 : Chain :=
  ⟨⟨2627214418, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2627214418 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 2281200 (mod 8388608): B = 2627942482 (mod 9663676416), clock 30, endpoint 316065665 + 1162261467 z. -/
def route1702 : Chain :=
  ⟨⟨2627942482, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2627942482 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 2281535 (mod 8388608): B = 2628328402 (mod 9663676416), clock 30, endpoint 2845008704 + 10460353203 z. -/
def route1703 : Chain :=
  ⟨⟨2628328402, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2628328402 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 2281782 (mod 8388608): B = 2628612946 (mod 9663676416), clock 30, endpoint 948438902 + 3486784401 z. -/
def route1704 : Chain :=
  ⟨⟨2628612946, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2628612946 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 2281810 (mod 8388608): B = 2628645202 (mod 9663676416), clock 30, endpoint 948450539 + 3486784401 z. -/
def route1705 : Chain :=
  ⟨⟨2628645202, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2628645202 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 2282126 (mod 8388608): B = 2629009234 (mod 9663676416), clock 30, endpoint 35132663 + 129140163 z. -/
def route1706 : Chain :=
  ⟨⟨2629009234, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629009234 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 2282278 (mod 8388608): B = 2629184338 (mod 9663676416), clock 30, endpoint 35135003 + 129140163 z. -/
def route1707 : Chain :=
  ⟨⟨2629184338, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629184338 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 2282473 (mod 8388608): B = 2629408978 (mod 9663676416), clock 30, endpoint 105414014 + 387420489 z. -/
def route1708 : Chain :=
  ⟨⟨2629408978, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629408978 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 2282734 (mod 8388608): B = 2629709650 (mod 9663676416), clock 30, endpoint 35142023 + 129140163 z. -/
def route1709 : Chain :=
  ⟨⟨2629709650, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2629709650 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 2284297 (mod 8388608): B = 2631510226 (mod 9663676416), clock 30, endpoint 105498254 + 387420489 z. -/
def route1710 : Chain :=
  ⟨⟨2631510226, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2631510226 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 2284456 (mod 8388608): B = 2631693394 (mod 9663676416), clock 30, endpoint 105505598 + 387420489 z. -/
def route1711 : Chain :=
  ⟨⟨2631693394, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2631693394 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 2284674 (mod 8388608): B = 2631944530 (mod 9663676416), clock 30, endpoint 316546994 + 1162261467 z. -/
def route1712 : Chain :=
  ⟨⟨2631944530, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2631944530 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 2284723 (mod 8388608): B = 2632000978 (mod 9663676416), clock 30, endpoint 105517928 + 387420489 z. -/
def route1713 : Chain :=
  ⟨⟨2632000978, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632000978 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 2284750 (mod 8388608): B = 2632032082 (mod 9663676416), clock 30, endpoint 316557524 + 1162261467 z. -/
def route1714 : Chain :=
  ⟨⟨2632032082, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632032082 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 2284786 (mod 8388608): B = 2632073554 (mod 9663676416), clock 30, endpoint 35173613 + 129140163 z. -/
def route1715 : Chain :=
  ⟨⟨2632073554, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632073554 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 2284879 (mod 8388608): B = 2632180690 (mod 9663676416), clock 30, endpoint 316575398 + 1162261467 z. -/
def route1716 : Chain :=
  ⟨⟨2632180690, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632180690 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 2284883 (mod 8388608): B = 2632185298 (mod 9663676416), clock 30, endpoint 949727855 + 3486784401 z. -/
def route1717 : Chain :=
  ⟨⟨2632185298, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632185298 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 2284983 (mod 8388608): B = 2632300498 (mod 9663676416), clock 30, endpoint 35176646 + 129140163 z. -/
def route1718 : Chain :=
  ⟨⟨2632300498, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632300498 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 2285209 (mod 8388608): B = 2632560850 (mod 9663676416), clock 30, endpoint 105540374 + 387420489 z. -/
def route1719 : Chain :=
  ⟨⟨2632560850, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632560850 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 2285407 (mod 8388608): B = 2632788946 (mod 9663676416), clock 30, endpoint 105549518 + 387420489 z. -/
def route1720 : Chain :=
  ⟨⟨2632788946, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632788946 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 2285483 (mod 8388608): B = 2632876498 (mod 9663676416), clock 30, endpoint 105553028 + 387420489 z. -/
def route1721 : Chain :=
  ⟨⟨2632876498, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2632876498 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 2285624 (mod 8388608): B = 2633038930 (mod 9663676416), clock 30, endpoint 316678619 + 1162261467 z. -/
def route1722 : Chain :=
  ⟨⟨2633038930, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2633038930 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 2285741 (mod 8388608): B = 2633173714 (mod 9663676416), clock 30, endpoint 105564944 + 387420489 z. -/
def route1723 : Chain :=
  ⟨⟨2633173714, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2633173714 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 2285882 (mod 8388608): B = 2633336146 (mod 9663676416), clock 30, endpoint 950143094 + 3486784401 z. -/
def route1724 : Chain :=
  ⟨⟨2633336146, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2633336146 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 2285976 (mod 8388608): B = 2633444434 (mod 9663676416), clock 30, endpoint 950182166 + 3486784401 z. -/
def route1725 : Chain :=
  ⟨⟨2633444434, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2633444434 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 2286008 (mod 8388608): B = 2633481298 (mod 9663676416), clock 30, endpoint 950195468 + 3486784401 z. -/
def route1726 : Chain :=
  ⟨⟨2633481298, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2633481298 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 2286378 (mod 8388608): B = 2633907538 (mod 9663676416), clock 30, endpoint 950349260 + 3486784401 z. -/
def route1727 : Chain :=
  ⟨⟨2633907538, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2633907538 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 2286646 (mod 8388608): B = 2634216274 (mod 9663676416), clock 30, endpoint 105606740 + 387420489 z. -/
def route1728 : Chain :=
  ⟨⟨2634216274, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2634216274 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 2286730 (mod 8388608): B = 2634313042 (mod 9663676416), clock 30, endpoint 950495573 + 3486784401 z. -/
def route1729 : Chain :=
  ⟨⟨2634313042, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2634313042 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 2286912 (mod 8388608): B = 2634522706 (mod 9663676416), clock 30, endpoint 105619025 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨2634522706, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2634522706 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 2287139 (mod 8388608): B = 2634784210 (mod 9663676416), clock 30, endpoint 316888526 + 1162261467 z. -/
def route1731 : Chain :=
  ⟨⟨2634784210, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2634784210 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 2287406 (mod 8388608): B = 2635091794 (mod 9663676416), clock 30, endpoint 105641840 + 387420489 z. -/
def route1732 : Chain :=
  ⟨⟨2635091794, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2635091794 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 2287515 (mod 8388608): B = 2635217362 (mod 9663676416), clock 30, endpoint 35215625 + 129140163 z. -/
def route1733 : Chain :=
  ⟨⟨2635217362, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2635217362 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 2287721 (mod 8388608): B = 2635454674 (mod 9663676416), clock 30, endpoint 316969163 + 1162261467 z. -/
def route1734 : Chain :=
  ⟨⟨2635454674, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2635454674 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 2287874 (mod 8388608): B = 2635630930 (mod 9663676416), clock 30, endpoint 2852913251 + 10460353203 z. -/
def route1735 : Chain :=
  ⟨⟨2635630930, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2635630930 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 2288031 (mod 8388608): B = 2635811794 (mod 9663676416), clock 30, endpoint 317012114 + 1162261467 z. -/
def route1736 : Chain :=
  ⟨⟨2635811794, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2635811794 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 2288261 (mod 8388608): B = 2636076754 (mod 9663676416), clock 30, endpoint 317043983 + 1162261467 z. -/
def route1737 : Chain :=
  ⟨⟨2636076754, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2636076754 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 2288389 (mod 8388608): B = 2636224210 (mod 9663676416), clock 30, endpoint 35229080 + 129140163 z. -/
def route1738 : Chain :=
  ⟨⟨2636224210, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2636224210 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 2288965 (mod 8388608): B = 2636887762 (mod 9663676416), clock 30, endpoint 11745983 + 43046721 z. -/
def route1739 : Chain :=
  ⟨⟨2636887762, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2636887762 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 2288997 (mod 8388608): B = 2636924626 (mod 9663676416), clock 30, endpoint 35238440 + 129140163 z. -/
def route1740 : Chain :=
  ⟨⟨2636924626, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2636924626 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 2289287 (mod 8388608): B = 2637258706 (mod 9663676416), clock 30, endpoint 317186138 + 1162261467 z. -/
def route1741 : Chain :=
  ⟨⟨2637258706, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2637258706 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 2289481 (mod 8388608): B = 2637482194 (mod 9663676416), clock 30, endpoint 105737672 + 387420489 z. -/
def route1742 : Chain :=
  ⟨⟨2637482194, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2637482194 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 2289743 (mod 8388608): B = 2637784018 (mod 9663676416), clock 30, endpoint 317249318 + 1162261467 z. -/
def route1743 : Chain :=
  ⟨⟨2637784018, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2637784018 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 2289893 (mod 8388608): B = 2637956818 (mod 9663676416), clock 30, endpoint 317270099 + 1162261467 z. -/
def route1744 : Chain :=
  ⟨⟨2637956818, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2637956818 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 2289990 (mod 8388608): B = 2638068562 (mod 9663676416), clock 30, endpoint 105761180 + 387420489 z. -/
def route1745 : Chain :=
  ⟨⟨2638068562, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2638068562 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 2290543 (mod 8388608): B = 2638705618 (mod 9663676416), clock 30, endpoint 952080473 + 3486784401 z. -/
def route1746 : Chain :=
  ⟨⟨2638705618, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2638705618 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 2290707 (mod 8388608): B = 2638894546 (mod 9663676416), clock 30, endpoint 35264765 + 129140163 z. -/
def route1747 : Chain :=
  ⟨⟨2638894546, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2638894546 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 2291594 (mod 8388608): B = 2639916370 (mod 9663676416), clock 30, endpoint 105835259 + 387420489 z. -/
def route1748 : Chain :=
  ⟨⟨2639916370, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2639916370 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 2291746 (mod 8388608): B = 2640091474 (mod 9663676416), clock 30, endpoint 105842279 + 387420489 z. -/
def route1749 : Chain :=
  ⟨⟨2640091474, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2640091474 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 2291847 (mod 8388608): B = 2640207826 (mod 9663676416), clock 30, endpoint 35282315 + 129140163 z. -/
def route1750 : Chain :=
  ⟨⟨2640207826, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2640207826 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 2291859 (mod 8388608): B = 2640221650 (mod 9663676416), clock 30, endpoint 105847499 + 387420489 z. -/
def route1751 : Chain :=
  ⟨⟨2640221650, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2640221650 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 2292010 (mod 8388608): B = 2640395602 (mod 9663676416), clock 30, endpoint 952690241 + 3486784401 z. -/
def route1752 : Chain :=
  ⟨⟨2640395602, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2640395602 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 2292165 (mod 8388608): B = 2640574162 (mod 9663676416), clock 30, endpoint 35287211 + 129140163 z. -/
def route1753 : Chain :=
  ⟨⟨2640574162, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2640574162 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 2292582 (mod 8388608): B = 2641054546 (mod 9663676416), clock 30, endpoint 105880889 + 387420489 z. -/
def route1754 : Chain :=
  ⟨⟨2641054546, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641054546 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 2292696 (mod 8388608): B = 2641185874 (mod 9663676416), clock 30, endpoint 105886154 + 387420489 z. -/
def route1755 : Chain :=
  ⟨⟨2641185874, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641185874 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 2292759 (mod 8388608): B = 2641258450 (mod 9663676416), clock 30, endpoint 35296355 + 129140163 z. -/
def route1756 : Chain :=
  ⟨⟨2641258450, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641258450 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 2292840 (mod 8388608): B = 2641351762 (mod 9663676416), clock 30, endpoint 105892805 + 387420489 z. -/
def route1757 : Chain :=
  ⟨⟨2641351762, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641351762 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 2292951 (mod 8388608): B = 2641479634 (mod 9663676416), clock 30, endpoint 317693792 + 1162261467 z. -/
def route1758 : Chain :=
  ⟨⟨2641479634, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641479634 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 2293080 (mod 8388608): B = 2641628242 (mod 9663676416), clock 30, endpoint 317711666 + 1162261467 z. -/
def route1759 : Chain :=
  ⟨⟨2641628242, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2641628242 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 2294167 (mod 8388608): B = 2642880466 (mod 9663676416), clock 30, endpoint 317862272 + 1162261467 z. -/
def route1760 : Chain :=
  ⟨⟨2642880466, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2642880466 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 2294542 (mod 8388608): B = 2643312466 (mod 9663676416), clock 30, endpoint 317914229 + 1162261467 z. -/
def route1761 : Chain :=
  ⟨⟨2643312466, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2643312466 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 2294690 (mod 8388608): B = 2643482962 (mod 9663676416), clock 30, endpoint 35326082 + 129140163 z. -/
def route1762 : Chain :=
  ⟨⟨2643482962, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2643482962 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 2294786 (mod 8388608): B = 2643593554 (mod 9663676416), clock 30, endpoint 105982679 + 387420489 z. -/
def route1763 : Chain :=
  ⟨⟨2643593554, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2643593554 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 2294926 (mod 8388608): B = 2643754834 (mod 9663676416), clock 30, endpoint 953902298 + 3486784401 z. -/
def route1764 : Chain :=
  ⟨⟨2643754834, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2643754834 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 2295094 (mod 8388608): B = 2643948370 (mod 9663676416), clock 30, endpoint 317990711 + 1162261467 z. -/
def route1765 : Chain :=
  ⟨⟨2643948370, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2643948370 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 2295634 (mod 8388608): B = 2644570450 (mod 9663676416), clock 30, endpoint 318065528 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨2644570450, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2644570450 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 2296118 (mod 8388608): B = 2645128018 (mod 9663676416), clock 30, endpoint 318132587 + 1162261467 z. -/
def route1767 : Chain :=
  ⟨⟨2645128018, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2645128018 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 2296262 (mod 8388608): B = 2645293906 (mod 9663676416), clock 30, endpoint 35350283 + 129140163 z. -/
def route1768 : Chain :=
  ⟨⟨2645293906, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2645293906 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 2296517 (mod 8388608): B = 2645587666 (mod 9663676416), clock 30, endpoint 11784737 + 43046721 z. -/
def route1769 : Chain :=
  ⟨⟨2645587666, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2645587666 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 2297272 (mod 8388608): B = 2646457426 (mod 9663676416), clock 30, endpoint 954877430 + 3486784401 z. -/
def route1770 : Chain :=
  ⟨⟨2646457426, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2646457426 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 2297373 (mod 8388608): B = 2646573778 (mod 9663676416), clock 30, endpoint 11789129 + 43046721 z. -/
def route1771 : Chain :=
  ⟨⟨2646573778, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2646573778 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 2297856 (mod 8388608): B = 2647130194 (mod 9663676416), clock 30, endpoint 318373391 + 1162261467 z. -/
def route1772 : Chain :=
  ⟨⟨2647130194, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2647130194 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 2298297 (mod 8388608): B = 2647638226 (mod 9663676416), clock 30, endpoint 106144832 + 387420489 z. -/
def route1773 : Chain :=
  ⟨⟨2647638226, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2647638226 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 2298343 (mod 8388608): B = 2647691218 (mod 9663676416), clock 30, endpoint 955322606 + 3486784401 z. -/
def route1774 : Chain :=
  ⟨⟨2647691218, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2647691218 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 2298635 (mod 8388608): B = 2648027602 (mod 9663676416), clock 30, endpoint 318481328 + 1162261467 z. -/
def route1775 : Chain :=
  ⟨⟨2648027602, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2648027602 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 2298678 (mod 8388608): B = 2648077138 (mod 9663676416), clock 30, endpoint 955461845 + 3486784401 z. -/
def route1776 : Chain :=
  ⟨⟨2648077138, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2648077138 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 2299250 (mod 8388608): B = 2648736082 (mod 9663676416), clock 30, endpoint 35396282 + 129140163 z. -/
def route1777 : Chain :=
  ⟨⟨2648736082, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2648736082 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 2299331 (mod 8388608): B = 2648829394 (mod 9663676416), clock 30, endpoint 106192586 + 387420489 z. -/
def route1778 : Chain :=
  ⟨⟨2648829394, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2648829394 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 2299561 (mod 8388608): B = 2649094354 (mod 9663676416), clock 30, endpoint 35401070 + 129140163 z. -/
def route1779 : Chain :=
  ⟨⟨2649094354, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2649094354 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 2299571 (mod 8388608): B = 2649105874 (mod 9663676416), clock 30, endpoint 318611009 + 1162261467 z. -/
def route1780 : Chain :=
  ⟨⟨2649105874, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2649105874 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 2299903 (mod 8388608): B = 2649488338 (mod 9663676416), clock 30, endpoint 35406335 + 129140163 z. -/
def route1781 : Chain :=
  ⟨⟨2649488338, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2649488338 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 2300506 (mod 8388608): B = 2650182994 (mod 9663676416), clock 30, endpoint 318740555 + 1162261467 z. -/
def route1782 : Chain :=
  ⟨⟨2650182994, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650182994 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 2300658 (mod 8388608): B = 2650358098 (mod 9663676416), clock 30, endpoint 318761615 + 1162261467 z. -/
def route1783 : Chain :=
  ⟨⟨2650358098, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650358098 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 2300707 (mod 8388608): B = 2650414546 (mod 9663676416), clock 30, endpoint 106256135 + 387420489 z. -/
def route1784 : Chain :=
  ⟨⟨2650414546, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650414546 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 2300886 (mod 8388608): B = 2650620754 (mod 9663676416), clock 30, endpoint 318793205 + 1162261467 z. -/
def route1785 : Chain :=
  ⟨⟨2650620754, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2650620754 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 2301342 (mod 8388608): B = 2651146066 (mod 9663676416), clock 30, endpoint 318856385 + 1162261467 z. -/
def route1786 : Chain :=
  ⟨⟨2651146066, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2651146066 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 2301563 (mod 8388608): B = 2651400658 (mod 9663676416), clock 30, endpoint 106295672 + 387420489 z. -/
def route1787 : Chain :=
  ⟨⟨2651400658, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2651400658 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 2301570 (mod 8388608): B = 2651408722 (mod 9663676416), clock 30, endpoint 318887975 + 1162261467 z. -/
def route1788 : Chain :=
  ⟨⟨2651408722, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2651408722 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 2301598 (mod 8388608): B = 2651440978 (mod 9663676416), clock 30, endpoint 318891854 + 1162261467 z. -/
def route1789 : Chain :=
  ⟨⟨2651440978, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2651440978 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 2301613 (mod 8388608): B = 2651458258 (mod 9663676416), clock 30, endpoint 35432660 + 129140163 z. -/
def route1790 : Chain :=
  ⟨⟨2651458258, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2651458258 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 2301798 (mod 8388608): B = 2651671378 (mod 9663676416), clock 30, endpoint 318919565 + 1162261467 z. -/
def route1791 : Chain :=
  ⟨⟨2651671378, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2651671378 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 2301954 (mod 8388608): B = 2651851090 (mod 9663676416), clock 30, endpoint 956823536 + 3486784401 z. -/
def route1792 : Chain :=
  ⟨⟨2651851090, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2651851090 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 2302282 (mod 8388608): B = 2652228946 (mod 9663676416), clock 30, endpoint 318986624 + 1162261467 z. -/
def route1793 : Chain :=
  ⟨⟨2652228946, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652228946 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 2302303 (mod 8388608): B = 2652253138 (mod 9663676416), clock 30, endpoint 106329845 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨2652253138, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652253138 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 2302328 (mod 8388608): B = 2652281938 (mod 9663676416), clock 30, endpoint 35443667 + 129140163 z. -/
def route1795 : Chain :=
  ⟨⟨2652281938, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2652281938 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23E
