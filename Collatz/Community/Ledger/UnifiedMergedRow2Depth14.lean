import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,2) depth 14: eighty-two merged classes

Row (2,2) is `B = 658 + 2304 n` (mali's V J map n-70e7a5cbda).
Depth <= 13 merged classes were formalized separately
(UnifiedMergedRow2, UnifiedMergedRow2Depth12, UnifiedMergedRow2Depth13,
plus vadymshvydun's landed depth-8 class); these are the minimal
equal-clock merged classes at depth 14, excluding the two further
depth-14 minimal classes `n = 756, 9332 (mod 16384)`, subclasses of
mali's largest paid row-2 class `n = 20 (mod 32)`:
n = 131, 186, 328, 770, 870, 934, 1054, 1198, 1347, 1390, 1416, 1464, 1496, 1539, 1544, 1690, 2558, 2936, 3000, 3088, 3322, 3672, 4018, 4166, 4366, 4593, 4624, 4712, 5106, 5234, 5790, 5838, 5902, 5926, 6070, 6233, 6248, 6344, 6675, 6730, 6778, 6786, 6858, 7382, 7614, 7742, 8136, 8250, 8314, 8402, 8578, 9030, 9078, 9443, 9938, 10010, 10034, 10658, 11107, 11235, 11256, 11586, 11826, 12534, 12880, 13008, 13166, 13315, 13438, 13858, 14070, 14392, 14483, 14742, 14939, 15046, 15266, 15679, 15782, 16063, 16176, 16218 (mod 16384).
Arms `B` and `9B-1` meet at equal clock 22, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 82/16384 of row parameter,
pairwise disjoint, disjoint from depth <= 13 classes and from mali's
largest paid row-2 class `n = 20 (mod 32)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow2Depth14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 131 (mod 16384): B = 302482 (mod 37748736), clock 22, endpoint 4259 + 531441 z. -/
def route0 : Chain :=
  ⟨⟨302482, 37748736⟩, 22, [], 22⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302482 37748736 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 186 (mod 16384): B = 429202 (mod 37748736), clock 22, endpoint 18128 + 1594323 z. -/
def route1 : Chain :=
  ⟨⟨429202, 37748736⟩, 22, [], 22⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429202 37748736 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 328 (mod 16384): B = 756370 (mod 37748736), clock 22, endpoint 10649 + 531441 z. -/
def route2 : Chain :=
  ⟨⟨756370, 37748736⟩, 22, [], 22⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 756370 37748736 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 770 (mod 16384): B = 1774738 (mod 37748736), clock 22, endpoint 24986 + 531441 z. -/
def route3 : Chain :=
  ⟨⟨1774738, 37748736⟩, 22, [], 22⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1774738 37748736 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 870 (mod 16384): B = 2005138 (mod 37748736), clock 22, endpoint 254063 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨2005138, 37748736⟩, 22, [], 22⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005138 37748736 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 934 (mod 16384): B = 2152594 (mod 37748736), clock 22, endpoint 272747 + 4782969 z. -/
def route5 : Chain :=
  ⟨⟨2152594, 37748736⟩, 22, [], 22⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152594 37748736 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1054 (mod 16384): B = 2429074 (mod 37748736), clock 22, endpoint 102593 + 1594323 z. -/
def route6 : Chain :=
  ⟨⟨2429074, 37748736⟩, 22, [], 22⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2429074 37748736 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1198 (mod 16384): B = 2760850 (mod 37748736), clock 22, endpoint 116606 + 1594323 z. -/
def route7 : Chain :=
  ⟨⟨2760850, 37748736⟩, 22, [], 22⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2760850 37748736 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1347 (mod 16384): B = 3104146 (mod 37748736), clock 22, endpoint 131105 + 1594323 z. -/
def route8 : Chain :=
  ⟨⟨3104146, 37748736⟩, 22, [], 22⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3104146 37748736 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1390 (mod 16384): B = 3203218 (mod 37748736), clock 22, endpoint 135290 + 1594323 z. -/
def route9 : Chain :=
  ⟨⟨3203218, 37748736⟩, 22, [], 22⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3203218 37748736 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1416 (mod 16384): B = 3263122 (mod 37748736), clock 22, endpoint 137819 + 1594323 z. -/
def route10 : Chain :=
  ⟨⟨3263122, 37748736⟩, 22, [], 22⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3263122 37748736 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1464 (mod 16384): B = 3373714 (mod 37748736), clock 22, endpoint 142490 + 1594323 z. -/
def route11 : Chain :=
  ⟨⟨3373714, 37748736⟩, 22, [], 22⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3373714 37748736 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1496 (mod 16384): B = 3447442 (mod 37748736), clock 22, endpoint 145604 + 1594323 z. -/
def route12 : Chain :=
  ⟨⟨3447442, 37748736⟩, 22, [], 22⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3447442 37748736 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1539 (mod 16384): B = 3546514 (mod 37748736), clock 22, endpoint 149789 + 1594323 z. -/
def route13 : Chain :=
  ⟨⟨3546514, 37748736⟩, 22, [], 22⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3546514 37748736 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1544 (mod 16384): B = 3558034 (mod 37748736), clock 22, endpoint 150275 + 1594323 z. -/
def route14 : Chain :=
  ⟨⟨3558034, 37748736⟩, 22, [], 22⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3558034 37748736 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1690 (mod 16384): B = 3894418 (mod 37748736), clock 22, endpoint 493445 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨3894418, 37748736⟩, 22, [], 22⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3894418 37748736 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2558 (mod 16384): B = 5894290 (mod 37748736), clock 22, endpoint 746840 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨5894290, 37748736⟩, 22, [], 22⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5894290 37748736 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2936 (mod 16384): B = 6765202 (mod 37748736), clock 22, endpoint 857189 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨6765202, 37748736⟩, 22, [], 22⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6765202 37748736 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3000 (mod 16384): B = 6912658 (mod 37748736), clock 22, endpoint 875873 + 4782969 z. -/
def route18 : Chain :=
  ⟨⟨6912658, 37748736⟩, 22, [], 22⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6912658 37748736 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3088 (mod 16384): B = 7115410 (mod 37748736), clock 22, endpoint 300521 + 1594323 z. -/
def route19 : Chain :=
  ⟨⟨7115410, 37748736⟩, 22, [], 22⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7115410 37748736 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 3322 (mod 16384): B = 7654546 (mod 37748736), clock 22, endpoint 2909621 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨7654546, 37748736⟩, 22, [], 22⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7654546 37748736 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 3672 (mod 16384): B = 8460946 (mod 37748736), clock 22, endpoint 119117 + 531441 z. -/
def route21 : Chain :=
  ⟨⟨8460946, 37748736⟩, 22, [], 22⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8460946 37748736 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4018 (mod 16384): B = 9258130 (mod 37748736), clock 22, endpoint 130340 + 531441 z. -/
def route22 : Chain :=
  ⟨⟨9258130, 37748736⟩, 22, [], 22⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9258130 37748736 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4166 (mod 16384): B = 9599122 (mod 37748736), clock 22, endpoint 1216262 + 4782969 z. -/
def route23 : Chain :=
  ⟨⟨9599122, 37748736⟩, 22, [], 22⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9599122 37748736 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4366 (mod 16384): B = 10059922 (mod 37748736), clock 22, endpoint 424883 + 1594323 z. -/
def route24 : Chain :=
  ⟨⟨10059922, 37748736⟩, 22, [], 22⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10059922 37748736 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4593 (mod 16384): B = 10582930 (mod 37748736), clock 22, endpoint 49664 + 177147 z. -/
def route25 : Chain :=
  ⟨⟨10582930, 37748736⟩, 22, [], 22⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10582930 37748736 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4624 (mod 16384): B = 10654354 (mod 37748736), clock 22, endpoint 1349966 + 4782969 z. -/
def route26 : Chain :=
  ⟨⟨10654354, 37748736⟩, 22, [], 22⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10654354 37748736 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4712 (mod 16384): B = 10857106 (mod 37748736), clock 22, endpoint 458552 + 1594323 z. -/
def route27 : Chain :=
  ⟨⟨10857106, 37748736⟩, 22, [], 22⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10857106 37748736 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5106 (mod 16384): B = 11764882 (mod 37748736), clock 22, endpoint 496892 + 1594323 z. -/
def route28 : Chain :=
  ⟨⟨11764882, 37748736⟩, 22, [], 22⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11764882 37748736 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5234 (mod 16384): B = 12059794 (mod 37748736), clock 22, endpoint 509348 + 1594323 z. -/
def route29 : Chain :=
  ⟨⟨12059794, 37748736⟩, 22, [], 22⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12059794 37748736 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5790 (mod 16384): B = 13340818 (mod 37748736), clock 22, endpoint 1690355 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨13340818, 37748736⟩, 22, [], 22⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13340818 37748736 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5838 (mod 16384): B = 13451410 (mod 37748736), clock 22, endpoint 1704368 + 4782969 z. -/
def route31 : Chain :=
  ⟨⟨13451410, 37748736⟩, 22, [], 22⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13451410 37748736 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5902 (mod 16384): B = 13598866 (mod 37748736), clock 22, endpoint 1723052 + 4782969 z. -/
def route32 : Chain :=
  ⟨⟨13598866, 37748736⟩, 22, [], 22⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13598866 37748736 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5926 (mod 16384): B = 13654162 (mod 37748736), clock 22, endpoint 576686 + 1594323 z. -/
def route33 : Chain :=
  ⟨⟨13654162, 37748736⟩, 22, [], 22⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13654162 37748736 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 6070 (mod 16384): B = 13985938 (mod 37748736), clock 22, endpoint 590699 + 1594323 z. -/
def route34 : Chain :=
  ⟨⟨13985938, 37748736⟩, 22, [], 22⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13985938 37748736 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 6233 (mod 16384): B = 14361490 (mod 37748736), clock 22, endpoint 202187 + 531441 z. -/
def route35 : Chain :=
  ⟨⟨14361490, 37748736⟩, 22, [], 22⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14361490 37748736 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6248 (mod 16384): B = 14396050 (mod 37748736), clock 22, endpoint 1824059 + 4782969 z. -/
def route36 : Chain :=
  ⟨⟨14396050, 37748736⟩, 22, [], 22⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14396050 37748736 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6344 (mod 16384): B = 14617234 (mod 37748736), clock 22, endpoint 1852085 + 4782969 z. -/
def route37 : Chain :=
  ⟨⟨14617234, 37748736⟩, 22, [], 22⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14617234 37748736 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6675 (mod 16384): B = 15379858 (mod 37748736), clock 22, endpoint 216524 + 531441 z. -/
def route38 : Chain :=
  ⟨⟨15379858, 37748736⟩, 22, [], 22⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15379858 37748736 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6730 (mod 16384): B = 15506578 (mod 37748736), clock 22, endpoint 654923 + 1594323 z. -/
def route39 : Chain :=
  ⟨⟨15506578, 37748736⟩, 22, [], 22⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15506578 37748736 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 6778 (mod 16384): B = 15617170 (mod 37748736), clock 22, endpoint 659594 + 1594323 z. -/
def route40 : Chain :=
  ⟨⟨15617170, 37748736⟩, 22, [], 22⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15617170 37748736 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 6786 (mod 16384): B = 15635602 (mod 37748736), clock 22, endpoint 1981118 + 4782969 z. -/
def route41 : Chain :=
  ⟨⟨15635602, 37748736⟩, 22, [], 22⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15635602 37748736 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 6858 (mod 16384): B = 15801490 (mod 37748736), clock 22, endpoint 667379 + 1594323 z. -/
def route42 : Chain :=
  ⟨⟨15801490, 37748736⟩, 22, [], 22⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15801490 37748736 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7382 (mod 16384): B = 17008786 (mod 37748736), clock 22, endpoint 19395956 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨17008786, 37748736⟩, 22, [], 22⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17008786 37748736 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 7614 (mod 16384): B = 17543314 (mod 37748736), clock 22, endpoint 740945 + 1594323 z. -/
def route44 : Chain :=
  ⟨⟨17543314, 37748736⟩, 22, [], 22⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17543314 37748736 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 7742 (mod 16384): B = 17838226 (mod 37748736), clock 22, endpoint 753401 + 1594323 z. -/
def route45 : Chain :=
  ⟨⟨17838226, 37748736⟩, 22, [], 22⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17838226 37748736 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 8136 (mod 16384): B = 18746002 (mod 37748736), clock 22, endpoint 791741 + 1594323 z. -/
def route46 : Chain :=
  ⟨⟨18746002, 37748736⟩, 22, [], 22⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18746002 37748736 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 8250 (mod 16384): B = 19008658 (mod 37748736), clock 22, endpoint 2408501 + 4782969 z. -/
def route47 : Chain :=
  ⟨⟨19008658, 37748736⟩, 22, [], 22⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19008658 37748736 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 8314 (mod 16384): B = 19156114 (mod 37748736), clock 22, endpoint 2427185 + 4782969 z. -/
def route48 : Chain :=
  ⟨⟨19156114, 37748736⟩, 22, [], 22⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19156114 37748736 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 8402 (mod 16384): B = 19358866 (mod 37748736), clock 22, endpoint 817625 + 1594323 z. -/
def route49 : Chain :=
  ⟨⟨19358866, 37748736⟩, 22, [], 22⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19358866 37748736 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 8578 (mod 16384): B = 19764370 (mod 37748736), clock 22, endpoint 834752 + 1594323 z. -/
def route50 : Chain :=
  ⟨⟨19764370, 37748736⟩, 22, [], 22⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19764370 37748736 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 9030 (mod 16384): B = 20805778 (mod 37748736), clock 22, endpoint 7908617 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨20805778, 37748736⟩, 22, [], 22⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20805778 37748736 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 9078 (mod 16384): B = 20916370 (mod 37748736), clock 22, endpoint 7950656 + 14348907 z. -/
def route52 : Chain :=
  ⟨⟨20916370, 37748736⟩, 22, [], 22⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20916370 37748736 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 9443 (mod 16384): B = 21757330 (mod 37748736), clock 22, endpoint 2756774 + 4782969 z. -/
def route53 : Chain :=
  ⟨⟨21757330, 37748736⟩, 22, [], 22⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21757330 37748736 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 9938 (mod 16384): B = 22897810 (mod 37748736), clock 22, endpoint 2901278 + 4782969 z. -/
def route54 : Chain :=
  ⟨⟨22897810, 37748736⟩, 22, [], 22⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22897810 37748736 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 10010 (mod 16384): B = 23063698 (mod 37748736), clock 22, endpoint 974099 + 1594323 z. -/
def route55 : Chain :=
  ⟨⟨23063698, 37748736⟩, 22, [], 22⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23063698 37748736 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 10034 (mod 16384): B = 23118994 (mod 37748736), clock 22, endpoint 2929304 + 4782969 z. -/
def route56 : Chain :=
  ⟨⟨23118994, 37748736⟩, 22, [], 22⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23118994 37748736 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 10658 (mod 16384): B = 24556690 (mod 37748736), clock 22, endpoint 345719 + 531441 z. -/
def route57 : Chain :=
  ⟨⟨24556690, 37748736⟩, 22, [], 22⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24556690 37748736 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 11107 (mod 16384): B = 25591186 (mod 37748736), clock 22, endpoint 1080848 + 1594323 z. -/
def route58 : Chain :=
  ⟨⟨25591186, 37748736⟩, 22, [], 22⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25591186 37748736 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 11235 (mod 16384): B = 25886098 (mod 37748736), clock 22, endpoint 1093304 + 1594323 z. -/
def route59 : Chain :=
  ⟨⟨25886098, 37748736⟩, 22, [], 22⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25886098 37748736 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 11256 (mod 16384): B = 25934482 (mod 37748736), clock 22, endpoint 1095347 + 1594323 z. -/
def route60 : Chain :=
  ⟨⟨25934482, 37748736⟩, 22, [], 22⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25934482 37748736 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 11586 (mod 16384): B = 26694802 (mod 37748736), clock 22, endpoint 10147133 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨26694802, 37748736⟩, 22, [], 22⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26694802 37748736 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 11826 (mod 16384): B = 27247762 (mod 37748736), clock 22, endpoint 1150814 + 1594323 z. -/
def route62 : Chain :=
  ⟨⟨27247762, 37748736⟩, 22, [], 22⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27247762 37748736 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 12534 (mod 16384): B = 28878994 (mod 37748736), clock 22, endpoint 1219709 + 1594323 z. -/
def route63 : Chain :=
  ⟨⟨28878994, 37748736⟩, 22, [], 22⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28878994 37748736 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 12880 (mod 16384): B = 29676178 (mod 37748736), clock 22, endpoint 1253378 + 1594323 z. -/
def route64 : Chain :=
  ⟨⟨29676178, 37748736⟩, 22, [], 22⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29676178 37748736 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 13008 (mod 16384): B = 29971090 (mod 37748736), clock 22, endpoint 1265834 + 1594323 z. -/
def route65 : Chain :=
  ⟨⟨29971090, 37748736⟩, 22, [], 22⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29971090 37748736 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 13166 (mod 16384): B = 30335122 (mod 37748736), clock 22, endpoint 427070 + 531441 z. -/
def route66 : Chain :=
  ⟨⟨30335122, 37748736⟩, 22, [], 22⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30335122 37748736 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 13315 (mod 16384): B = 30678418 (mod 37748736), clock 22, endpoint 431903 + 531441 z. -/
def route67 : Chain :=
  ⟨⟨30678418, 37748736⟩, 22, [], 22⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30678418 37748736 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 13438 (mod 16384): B = 30961810 (mod 37748736), clock 22, endpoint 3923030 + 4782969 z. -/
def route68 : Chain :=
  ⟨⟨30961810, 37748736⟩, 22, [], 22⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30961810 37748736 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 13858 (mod 16384): B = 31929490 (mod 37748736), clock 22, endpoint 449516 + 531441 z. -/
def route69 : Chain :=
  ⟨⟨31929490, 37748736⟩, 22, [], 22⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31929490 37748736 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 14070 (mod 16384): B = 32417938 (mod 37748736), clock 22, endpoint 4107530 + 4782969 z. -/
def route70 : Chain :=
  ⟨⟨32417938, 37748736⟩, 22, [], 22⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32417938 37748736 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 14392 (mod 16384): B = 33159826 (mod 37748736), clock 22, endpoint 12604592 + 14348907 z. -/
def route71 : Chain :=
  ⟨⟨33159826, 37748736⟩, 22, [], 22⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33159826 37748736 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 14483 (mod 16384): B = 33369490 (mod 37748736), clock 22, endpoint 1409366 + 1594323 z. -/
def route72 : Chain :=
  ⟨⟨33369490, 37748736⟩, 22, [], 22⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33369490 37748736 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 14742 (mod 16384): B = 33966226 (mod 37748736), clock 22, endpoint 478190 + 531441 z. -/
def route73 : Chain :=
  ⟨⟨33966226, 37748736⟩, 22, [], 22⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33966226 37748736 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 14939 (mod 16384): B = 34420114 (mod 37748736), clock 22, endpoint 484580 + 531441 z. -/
def route74 : Chain :=
  ⟨⟨34420114, 37748736⟩, 22, [], 22⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34420114 37748736 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 15046 (mod 16384): B = 34666642 (mod 37748736), clock 22, endpoint 4392452 + 4782969 z. -/
def route75 : Chain :=
  ⟨⟨34666642, 37748736⟩, 22, [], 22⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34666642 37748736 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 15266 (mod 16384): B = 35173522 (mod 37748736), clock 22, endpoint 1485560 + 1594323 z. -/
def route76 : Chain :=
  ⟨⟨35173522, 37748736⟩, 22, [], 22⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35173522 37748736 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 15679 (mod 16384): B = 36125074 (mod 37748736), clock 22, endpoint 508583 + 531441 z. -/
def route77 : Chain :=
  ⟨⟨36125074, 37748736⟩, 22, [], 22⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36125074 37748736 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 15782 (mod 16384): B = 36362386 (mod 37748736), clock 22, endpoint 1535771 + 1594323 z. -/
def route78 : Chain :=
  ⟨⟨36362386, 37748736⟩, 22, [], 22⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36362386 37748736 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 16063 (mod 16384): B = 37009810 (mod 37748736), clock 22, endpoint 521039 + 531441 z. -/
def route79 : Chain :=
  ⟨⟨37009810, 37748736⟩, 22, [], 22⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37009810 37748736 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 16176 (mod 16384): B = 37270162 (mod 37748736), clock 22, endpoint 1574111 + 1594323 z. -/
def route80 : Chain :=
  ⟨⟨37270162, 37748736⟩, 22, [], 22⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37270162 37748736 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 16218 (mod 16384): B = 37366930 (mod 37748736), clock 22, endpoint 4734593 + 4782969 z. -/
def route81 : Chain :=
  ⟨⟨37366930, 37748736⟩, 22, [], 22⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37366930 37748736 :=
  path (face J) hinv route81 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow2Depth14
