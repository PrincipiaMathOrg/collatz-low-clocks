import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,9): forty-seven depth-13 merged classes

Row (2,9) is `B = 241426 + 294912 n` (mali's V J map
n-70e7a5cbda). Merged classes of depth at most 12 were
formalized separately (UnifiedMergedRow9, UnifiedMergedRow9Deep,
UnifiedMergedRow9Depth12). Each class below is a whole residue
class `n = r (mod 8192)` with
r in {124, 225, 677, 741, 949, 1095, 1099, 2045, 2237, 2455, 2647, 2660, 2685, 2852, 2940, 3095, 3300, 3467, 3693, 3727, 4103, 4225, 4308, 4316, 4381, 4459, 4639, 4697, 4831, 4869, 4996, 5201, 5279, 5333, 5519, 5597, 5689, 6212, 6283, 6417, 6471, 6975, 7095, 7141, 7513, 8124, 8191},
disjoint from those and from mali's largest paid row-9 class
`n = 2 (mod 4)` (thirteen further minimal depth-13 classes,
r in {2, 610, 2402, 2570, 2614, 3642, 4342, 5254, 5446, 5706, 5894, 6134, 7706}, are subclasses of it and are
excluded), whose two arms `B` and `9B - 1` meet at equal clock 28
with no helpers, so the empty-hop chain pays it at every Unified
rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 47/8192 of
the row parameter. Identification is by exact recomputation
here; overlap with ternary row-9 classes is not computed, so no
net coverage is claimed. Forty-seven residue classes only: the
rest of row (2,9), both callbacks, and Collatz itself remain
open; Unified Height-1 alone would not prove Collatz. -/

namespace CollatzConjecture.UnifiedMergedRow9Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 124 (mod 8192): B = 36810514 (mod 2415919104), arms meet at
clock 28, endpoint 218630 + 14348907 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨36810514, 2415919104⟩, 28, [], 28⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36810514 2415919104 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 225 (mod 8192): B = 66596626 (mod 2415919104), arms meet at
clock 28, endpoint 1186616 + 43046721 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨66596626, 2415919104⟩, 28, [], 28⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66596626 2415919104 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 677 (mod 8192): B = 199896850 (mod 2415919104), arms meet at
clock 28, endpoint 32055770 + 387420489 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨199896850, 2415919104⟩, 28, [], 28⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199896850 2415919104 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 741 (mod 8192): B = 218771218 (mod 2415919104), arms meet at
clock 28, endpoint 3898055 + 43046721 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨218771218, 2415919104⟩, 28, [], 28⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218771218 2415919104 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 949 (mod 8192): B = 280112914 (mod 2415919104), arms meet at
clock 28, endpoint 134758019 + 1162261467 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨280112914, 2415919104⟩, 28, [], 28⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280112914 2415919104 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1095 (mod 8192): B = 323170066 (mod 2415919104), arms meet at
clock 28, endpoint 5758229 + 43046721 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨323170066, 2415919104⟩, 28, [], 28⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323170066 2415919104 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1099 (mod 8192): B = 324349714 (mod 2415919104), arms meet at
clock 28, endpoint 1926416 + 14348907 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨324349714, 2415919104⟩, 28, [], 28⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324349714 2415919104 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2045 (mod 8192): B = 603336466 (mod 2415919104), arms meet at
clock 28, endpoint 32250656 + 129140163 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨603336466, 2415919104⟩, 28, [], 28⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 603336466 2415919104 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2237 (mod 8192): B = 659959570 (mod 2415919104), arms meet at
clock 28, endpoint 3919709 + 14348907 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨659959570, 2415919104⟩, 28, [], 28⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 659959570 2415919104 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2455 (mod 8192): B = 724250386 (mod 2415919104), arms meet at
clock 28, endpoint 38713970 + 129140163 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨724250386, 2415919104⟩, 28, [], 28⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 724250386 2415919104 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2647 (mod 8192): B = 780873490 (mod 2415919104), arms meet at
clock 28, endpoint 4637855 + 14348907 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨780873490, 2415919104⟩, 28, [], 28⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 780873490 2415919104 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2660 (mod 8192): B = 784707346 (mod 2415919104), arms meet at
clock 28, endpoint 41945627 + 129140163 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨784707346, 2415919104⟩, 28, [], 28⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 784707346 2415919104 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2685 (mod 8192): B = 792080146 (mod 2415919104), arms meet at
clock 28, endpoint 14113244 + 43046721 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨792080146, 2415919104⟩, 28, [], 28⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792080146 2415919104 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2852 (mod 8192): B = 841330450 (mod 2415919104), arms meet at
clock 28, endpoint 4996928 + 14348907 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨841330450, 2415919104⟩, 28, [], 28⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 841330450 2415919104 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 2940 (mod 8192): B = 867282706 (mod 2415919104), arms meet at
clock 28, endpoint 15453200 + 43046721 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨867282706, 2415919104⟩, 28, [], 28⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867282706 2415919104 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3095 (mod 8192): B = 912994066 (mod 2415919104), arms meet at
clock 28, endpoint 16267682 + 43046721 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨912994066, 2415919104⟩, 28, [], 28⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912994066 2415919104 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3300 (mod 8192): B = 973451026 (mod 2415919104), arms meet at
clock 28, endpoint 17344901 + 43046721 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨973451026, 2415919104⟩, 28, [], 28⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973451026 2415919104 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3467 (mod 8192): B = 1022701330 (mod 2415919104), arms meet at
clock 28, endpoint 6074147 + 14348907 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨1022701330, 2415919104⟩, 28, [], 28⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1022701330 2415919104 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3693 (mod 8192): B = 1089351442 (mod 2415919104), arms meet at
clock 28, endpoint 6470003 + 14348907 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨1089351442, 2415919104⟩, 28, [], 28⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1089351442 2415919104 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3727 (mod 8192): B = 1099378450 (mod 2415919104), arms meet at
clock 28, endpoint 58766006 + 129140163 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨1099378450, 2415919104⟩, 28, [], 28⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099378450 2415919104 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4103 (mod 8192): B = 1210265362 (mod 2415919104), arms meet at
clock 28, endpoint 7188149 + 14348907 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨1210265362, 2415919104⟩, 28, [], 28⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1210265362 2415919104 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4225 (mod 8192): B = 1246244626 (mod 2415919104), arms meet at
clock 28, endpoint 1798647302 + 3486784401 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨1246244626, 2415919104⟩, 28, [], 28⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1246244626 2415919104 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4308 (mod 8192): B = 1270722322 (mod 2415919104), arms meet at
clock 28, endpoint 7547222 + 14348907 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨1270722322, 2415919104⟩, 28, [], 28⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1270722322 2415919104 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4316 (mod 8192): B = 1273081618 (mod 2415919104), arms meet at
clock 28, endpoint 7561235 + 14348907 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨1273081618, 2415919104⟩, 28, [], 28⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1273081618 2415919104 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4381 (mod 8192): B = 1292250898 (mod 2415919104), arms meet at
clock 28, endpoint 23025260 + 43046721 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨1292250898, 2415919104⟩, 28, [], 28⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1292250898 2415919104 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4459 (mod 8192): B = 1315254034 (mod 2415919104), arms meet at
clock 28, endpoint 23435129 + 43046721 z, no helpers. -/
def route25 : Chain :=
  ⟨⟨1315254034, 2415919104⟩, 28, [], 28⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1315254034 2415919104 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4639 (mod 8192): B = 1368338194 (mod 2415919104), arms meet at
clock 28, endpoint 73142939 + 129140163 z, no helpers. -/
def route26 : Chain :=
  ⟨⟨1368338194, 2415919104⟩, 28, [], 28⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1368338194 2415919104 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4697 (mod 8192): B = 1385443090 (mod 2415919104), arms meet at
clock 28, endpoint 8228585 + 14348907 z, no helpers. -/
def route27 : Chain :=
  ⟨⟨1385443090, 2415919104⟩, 28, [], 28⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385443090 2415919104 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4831 (mod 8192): B = 1424961298 (mod 2415919104), arms meet at
clock 28, endpoint 8463296 + 14348907 z, no helpers. -/
def route28 : Chain :=
  ⟨⟨1424961298, 2415919104⟩, 28, [], 28⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1424961298 2415919104 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4869 (mod 8192): B = 1436167954 (mod 2415919104), arms meet at
clock 28, endpoint 25589567 + 43046721 z, no helpers. -/
def route29 : Chain :=
  ⟨⟨1436167954, 2415919104⟩, 28, [], 28⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1436167954 2415919104 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4996 (mod 8192): B = 1473621778 (mod 2415919104), arms meet at
clock 28, endpoint 26256917 + 43046721 z, no helpers. -/
def route30 : Chain :=
  ⟨⟨1473621778, 2415919104⟩, 28, [], 28⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1473621778 2415919104 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5201 (mod 8192): B = 1534078738 (mod 2415919104), arms meet at
clock 28, endpoint 27334136 + 43046721 z, no helpers. -/
def route31 : Chain :=
  ⟨⟨1534078738, 2415919104⟩, 28, [], 28⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1534078738 2415919104 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5279 (mod 8192): B = 1557081874 (mod 2415919104), arms meet at
clock 28, endpoint 27744005 + 43046721 z, no helpers. -/
def route32 : Chain :=
  ⟨⟨1557081874, 2415919104⟩, 28, [], 28⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1557081874 2415919104 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5333 (mod 8192): B = 1573007122 (mod 2415919104), arms meet at
clock 28, endpoint 9342587 + 14348907 z, no helpers. -/
def route33 : Chain :=
  ⟨⟨1573007122, 2415919104⟩, 28, [], 28⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1573007122 2415919104 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5519 (mod 8192): B = 1627860754 (mod 2415919104), arms meet at
clock 28, endpoint 29005139 + 43046721 z, no helpers. -/
def route34 : Chain :=
  ⟨⟨1627860754, 2415919104⟩, 28, [], 28⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1627860754 2415919104 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5597 (mod 8192): B = 1650863890 (mod 2415919104), arms meet at
clock 28, endpoint 29415008 + 43046721 z, no helpers. -/
def route35 : Chain :=
  ⟨⟨1650863890, 2415919104⟩, 28, [], 28⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650863890 2415919104 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5689 (mod 8192): B = 1677995794 (mod 2415919104), arms meet at
clock 28, endpoint 29898443 + 43046721 z, no helpers. -/
def route36 : Chain :=
  ⟨⟨1677995794, 2415919104⟩, 28, [], 28⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1677995794 2415919104 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6212 (mod 8192): B = 1832234770 (mod 2415919104), arms meet at
clock 28, endpoint 32646665 + 43046721 z, no helpers. -/
def route37 : Chain :=
  ⟨⟨1832234770, 2415919104⟩, 28, [], 28⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1832234770 2415919104 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6283 (mod 8192): B = 1853173522 (mod 2415919104), arms meet at
clock 28, endpoint 33019751 + 43046721 z, no helpers. -/
def route38 : Chain :=
  ⟨⟨1853173522, 2415919104⟩, 28, [], 28⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1853173522 2415919104 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6417 (mod 8192): B = 1892691730 (mod 2415919104), arms meet at
clock 28, endpoint 33723884 + 43046721 z, no helpers. -/
def route39 : Chain :=
  ⟨⟨1892691730, 2415919104⟩, 28, [], 28⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1892691730 2415919104 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6471 (mod 8192): B = 1908616978 (mod 2415919104), arms meet at
clock 28, endpoint 11335880 + 14348907 z, no helpers. -/
def route40 : Chain :=
  ⟨⟨1908616978, 2415919104⟩, 28, [], 28⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1908616978 2415919104 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6975 (mod 8192): B = 2057252626 (mod 2415919104), arms meet at
clock 28, endpoint 36656021 + 43046721 z, no helpers. -/
def route41 : Chain :=
  ⟨⟨2057252626, 2415919104⟩, 28, [], 28⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2057252626 2415919104 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7095 (mod 8192): B = 2092642066 (mod 2415919104), arms meet at
clock 28, endpoint 335579294 + 387420489 z, no helpers. -/
def route42 : Chain :=
  ⟨⟨2092642066, 2415919104⟩, 28, [], 28⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2092642066 2415919104 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7141 (mod 8192): B = 2106208018 (mod 2415919104), arms meet at
clock 28, endpoint 112584917 + 129140163 z, no helpers. -/
def route43 : Chain :=
  ⟨⟨2106208018, 2415919104⟩, 28, [], 28⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2106208018 2415919104 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7513 (mod 8192): B = 2215915282 (mod 2415919104), arms meet at
clock 28, endpoint 39483065 + 43046721 z, no helpers. -/
def route44 : Chain :=
  ⟨⟨2215915282, 2415919104⟩, 28, [], 28⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2215915282 2415919104 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 8124 (mod 8192): B = 2396106514 (mod 2415919104), arms meet at
clock 28, endpoint 128081108 + 129140163 z, no helpers. -/
def route45 : Chain :=
  ⟨⟨2396106514, 2415919104⟩, 28, [], 28⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2396106514 2415919104 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 8191 (mod 8192): B = 2415865618 (mod 2415919104), arms meet at
clock 28, endpoint 43045769 + 43046721 z, no helpers. -/
def route46 : Chain :=
  ⟨⟨2415865618, 2415919104⟩, 28, [], 28⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2415865618 2415919104 :=
  path (face J) hinv route46 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow9Depth13
