import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,3) depth 16: 168 merged classes

Row (2,3) is `B = 4114 + 4608 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow3, UnifiedMergedRow3Depth12, UnifiedMergedRow3Depth13,
UnifiedMergedRow3Depth14, UnifiedMergedRow3Depth15); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 87, 1232, 1809, 1855, 1960, 2895, 3263, 3339, 3979, 4619, 5207, 5291, 6023, 6175, 6827, 6919, 7503, 7505, 8203, 8455, 8465, 8644, 8859, 10556, 10783, 11177, 11179, 12428, 13213, 13271, 13440, 14123, 14404, 14763, 14932, 16235, 17572, 18255, 18417, 18754, 18756, 19551, 19620, 19735, 19851, 20207, 20967, 21191, 21329, 21393, 21535, 22607, 22657, 22679, 23569, 24015, 24241, 24433, 24635, 24693, 25127, 25887, 26001, 26276, 26767, 27295, 27971, 28049, 28596, 28651, 29207, 29297, 29328, 29355, 30801, 31876, 31931, 32007, 32212, 32215, 32948, 33409, 33647, 33855, 33959, 34287, 34423, 35456, 35495, 35548, 36228, 36689, 36871, 36932, 37963, 38123, 38207, 38455, 38879, 38964, 39108, 39847, 40151, 40263, 40415, 41148, 41380, 42244, 42359, 42731, 43431, 43543, 44767, 44871, 45323, 46543, 46972, 47047, 47164, 47221, 47711, 47940, 48183, 48351, 48612, 49823, 49991, 50159, 51124, 51495, 51499, 51855, 52028, 53361, 53483, 54404, 54434, 54685, 54743, 55079, 55233, 55435, 56301, 56383, 56951, 56983, 57097, 57319, 57735, 57835, 58023, 58820, 58959, 59145, 59243, 60881, 61015, 61073, 61467, 62132, 62239, 62943, 63051, 63428, 63651, 64183, 65297, 65412 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 25, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 168/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from mali's
largest paid row-3 class `n = 499 (mod 512)` (none of the 168 is a
largest subclass, none excluded). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow3Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 87 (mod 65536): B = 405010 (mod 301989888), clock 25, endpoint 173198 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨405010, 301989888⟩, 25, [], 25⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 405010 301989888 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1232 (mod 65536): B = 5681170 (mod 301989888), clock 25, endpoint 269939 + 14348907 z. -/
def route1 : Chain :=
  ⟨⟨5681170, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5681170 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1809 (mod 65536): B = 8339986 (mod 301989888), clock 25, endpoint 396272 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨8339986, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8339986 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1855 (mod 65536): B = 8551954 (mod 301989888), clock 25, endpoint 406343 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨8551954, 301989888⟩, 25, [], 25⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8551954 301989888 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1960 (mod 65536): B = 9035794 (mod 301989888), clock 25, endpoint 143111 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨9035794, 301989888⟩, 25, [], 25⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9035794 301989888 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2895 (mod 65536): B = 13344274 (mod 301989888), clock 25, endpoint 1902143 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨13344274, 301989888⟩, 25, [], 25⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13344274 301989888 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3263 (mod 65536): B = 15040018 (mod 301989888), clock 25, endpoint 714620 + 14348907 z. -/
def route6 : Chain :=
  ⟨⟨15040018, 301989888⟩, 25, [], 25⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15040018 301989888 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3339 (mod 65536): B = 15390226 (mod 301989888), clock 25, endpoint 2193779 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨15390226, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15390226 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3979 (mod 65536): B = 18339346 (mod 301989888), clock 25, endpoint 2614157 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨18339346, 301989888⟩, 25, [], 25⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18339346 301989888 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4619 (mod 65536): B = 21288466 (mod 301989888), clock 25, endpoint 1011512 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨21288466, 301989888⟩, 25, [], 25⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21288466 301989888 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5207 (mod 65536): B = 23997970 (mod 301989888), clock 25, endpoint 3420758 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨23997970, 301989888⟩, 25, [], 25⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23997970 301989888 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5291 (mod 65536): B = 24385042 (mod 301989888), clock 25, endpoint 10427798 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨24385042, 301989888⟩, 25, [], 25⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24385042 301989888 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 6023 (mod 65536): B = 27758098 (mod 301989888), clock 25, endpoint 11870219 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨27758098, 301989888⟩, 25, [], 25⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27758098 301989888 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 6175 (mod 65536): B = 28458514 (mod 301989888), clock 25, endpoint 4056581 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨28458514, 301989888⟩, 25, [], 25⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28458514 301989888 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 6827 (mod 65536): B = 31462930 (mod 301989888), clock 25, endpoint 1494947 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨31462930, 301989888⟩, 25, [], 25⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31462930 301989888 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 6919 (mod 65536): B = 31886866 (mod 301989888), clock 25, endpoint 4545269 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨31886866, 301989888⟩, 25, [], 25⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31886866 301989888 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 7503 (mod 65536): B = 34577938 (mod 301989888), clock 25, endpoint 547652 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨34577938, 301989888⟩, 25, [], 25⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34577938 301989888 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 7505 (mod 65536): B = 34587154 (mod 301989888), clock 25, endpoint 1643393 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨34587154, 301989888⟩, 25, [], 25⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34587154 301989888 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 8203 (mod 65536): B = 37803538 (mod 301989888), clock 25, endpoint 5388653 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨37803538, 301989888⟩, 25, [], 25⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37803538 301989888 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 8455 (mod 65536): B = 38964754 (mod 301989888), clock 25, endpoint 16662530 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨38964754, 301989888⟩, 25, [], 25⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38964754 301989888 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 8465 (mod 65536): B = 39010834 (mod 301989888), clock 25, endpoint 617861 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨39010834, 301989888⟩, 25, [], 25⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39010834 301989888 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 8644 (mod 65536): B = 39835666 (mod 301989888), clock 25, endpoint 1892774 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨39835666, 301989888⟩, 25, [], 25⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39835666 301989888 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 8859 (mod 65536): B = 40826386 (mod 301989888), clock 25, endpoint 646616 + 4782969 z. -/
def route22 : Chain :=
  ⟨⟨40826386, 301989888⟩, 25, [], 25⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40826386 301989888 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 10556 (mod 65536): B = 48646162 (mod 301989888), clock 25, endpoint 2311400 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨48646162, 301989888⟩, 25, [], 25⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48646162 301989888 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 10783 (mod 65536): B = 49692178 (mod 301989888), clock 25, endpoint 787034 + 4782969 z. -/
def route24 : Chain :=
  ⟨⟨49692178, 301989888⟩, 25, [], 25⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49692178 301989888 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 11177 (mod 65536): B = 51507730 (mod 301989888), clock 25, endpoint 815789 + 4782969 z. -/
def route25 : Chain :=
  ⟨⟨51507730, 301989888⟩, 25, [], 25⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51507730 301989888 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 11179 (mod 65536): B = 51516946 (mod 301989888), clock 25, endpoint 2447804 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨51516946, 301989888⟩, 25, [], 25⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51516946 301989888 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 12428 (mod 65536): B = 57272338 (mod 301989888), clock 25, endpoint 2721269 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨57272338, 301989888⟩, 25, [], 25⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57272338 301989888 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 13213 (mod 65536): B = 60889618 (mod 301989888), clock 25, endpoint 2893142 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨60889618, 301989888⟩, 25, [], 25⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60889618 301989888 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 13271 (mod 65536): B = 61156882 (mod 301989888), clock 25, endpoint 2905841 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨61156882, 301989888⟩, 25, [], 25⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61156882 301989888 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 13440 (mod 65536): B = 61935634 (mod 301989888), clock 25, endpoint 980948 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨61935634, 301989888⟩, 25, [], 25⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61935634 301989888 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 14123 (mod 65536): B = 65082898 (mod 301989888), clock 25, endpoint 3092384 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨65082898, 301989888⟩, 25, [], 25⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65082898 301989888 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 14404 (mod 65536): B = 66377746 (mod 301989888), clock 25, endpoint 3153908 + 14348907 z. -/
def route32 : Chain :=
  ⟨⟨66377746, 301989888⟩, 25, [], 25⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66377746 301989888 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 14763 (mod 65536): B = 68032018 (mod 301989888), clock 25, endpoint 9697529 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨68032018, 301989888⟩, 25, [], 25⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68032018 301989888 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 14932 (mod 65536): B = 68810770 (mod 301989888), clock 25, endpoint 9808535 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨68810770, 301989888⟩, 25, [], 25⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68810770 301989888 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 16235 (mod 65536): B = 74814994 (mod 301989888), clock 25, endpoint 10664399 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨74814994, 301989888⟩, 25, [], 25⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74814994 301989888 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 17572 (mod 65536): B = 80975890 (mod 301989888), clock 25, endpoint 1282511 + 4782969 z. -/
def route36 : Chain :=
  ⟨⟨80975890, 301989888⟩, 25, [], 25⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80975890 301989888 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 18255 (mod 65536): B = 84123154 (mod 301989888), clock 25, endpoint 3997073 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨84123154, 301989888⟩, 25, [], 25⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84123154 301989888 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 18417 (mod 65536): B = 84869650 (mod 301989888), clock 25, endpoint 4032542 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨84869650, 301989888⟩, 25, [], 25⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84869650 301989888 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 18754 (mod 65536): B = 86422546 (mod 301989888), clock 25, endpoint 1368776 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨86422546, 301989888⟩, 25, [], 25⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86422546 301989888 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 18756 (mod 65536): B = 86431762 (mod 301989888), clock 25, endpoint 4106765 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨86431762, 301989888⟩, 25, [], 25⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86431762 301989888 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 19551 (mod 65536): B = 90095122 (mod 301989888), clock 25, endpoint 1426943 + 4782969 z. -/
def route41 : Chain :=
  ⟨⟨90095122, 301989888⟩, 25, [], 25⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90095122 301989888 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 19620 (mod 65536): B = 90413074 (mod 301989888), clock 25, endpoint 4295936 + 14348907 z. -/
def route42 : Chain :=
  ⟨⟨90413074, 301989888⟩, 25, [], 25⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90413074 301989888 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 19735 (mod 65536): B = 90942994 (mod 301989888), clock 25, endpoint 116670071 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨90942994, 301989888⟩, 25, [], 25⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90942994 301989888 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 19851 (mod 65536): B = 91477522 (mod 301989888), clock 25, endpoint 13039535 + 43046721 z. -/
def route44 : Chain :=
  ⟨⟨91477522, 301989888⟩, 25, [], 25⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91477522 301989888 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 20207 (mod 65536): B = 93117970 (mod 301989888), clock 25, endpoint 13273370 + 43046721 z. -/
def route45 : Chain :=
  ⟨⟨93117970, 301989888⟩, 25, [], 25⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93117970 301989888 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 20967 (mod 65536): B = 96620050 (mod 301989888), clock 25, endpoint 4590857 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨96620050, 301989888⟩, 25, [], 25⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96620050 301989888 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 21191 (mod 65536): B = 97652242 (mod 301989888), clock 25, endpoint 1546634 + 4782969 z. -/
def route47 : Chain :=
  ⟨⟨97652242, 301989888⟩, 25, [], 25⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97652242 301989888 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 21329 (mod 65536): B = 98288146 (mod 301989888), clock 25, endpoint 14010347 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨98288146, 301989888⟩, 25, [], 25⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98288146 301989888 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 21393 (mod 65536): B = 98583058 (mod 301989888), clock 25, endpoint 14052386 + 43046721 z. -/
def route49 : Chain :=
  ⟨⟨98583058, 301989888⟩, 25, [], 25⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98583058 301989888 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 21535 (mod 65536): B = 99237394 (mod 301989888), clock 25, endpoint 4715219 + 14348907 z. -/
def route50 : Chain :=
  ⟨⟨99237394, 301989888⟩, 25, [], 25⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99237394 301989888 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 22607 (mod 65536): B = 104177170 (mod 301989888), clock 25, endpoint 4949930 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨104177170, 301989888⟩, 25, [], 25⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104177170 301989888 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 22657 (mod 65536): B = 104407570 (mod 301989888), clock 25, endpoint 1653626 + 4782969 z. -/
def route52 : Chain :=
  ⟨⟨104407570, 301989888⟩, 25, [], 25⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104407570 301989888 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 22679 (mod 65536): B = 104508946 (mod 301989888), clock 25, endpoint 14897081 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨104508946, 301989888⟩, 25, [], 25⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104508946 301989888 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 23569 (mod 65536): B = 108610066 (mod 301989888), clock 25, endpoint 5160557 + 14348907 z. -/
def route54 : Chain :=
  ⟨⟨108610066, 301989888⟩, 25, [], 25⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108610066 301989888 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 24015 (mod 65536): B = 110665234 (mod 301989888), clock 25, endpoint 5258207 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨110665234, 301989888⟩, 25, [], 25⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110665234 301989888 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 24241 (mod 65536): B = 111706642 (mod 301989888), clock 25, endpoint 5307689 + 14348907 z. -/
def route56 : Chain :=
  ⟨⟨111706642, 301989888⟩, 25, [], 25⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111706642 301989888 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 24433 (mod 65536): B = 112591378 (mod 301989888), clock 25, endpoint 16049180 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨112591378, 301989888⟩, 25, [], 25⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112591378 301989888 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 24635 (mod 65536): B = 113522194 (mod 301989888), clock 25, endpoint 5393954 + 14348907 z. -/
def route58 : Chain :=
  ⟨⟨113522194, 301989888⟩, 25, [], 25⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113522194 301989888 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 24693 (mod 65536): B = 113789458 (mod 301989888), clock 25, endpoint 5406653 + 14348907 z. -/
def route59 : Chain :=
  ⟨⟨113789458, 301989888⟩, 25, [], 25⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113789458 301989888 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 25127 (mod 65536): B = 115789330 (mod 301989888), clock 25, endpoint 16505027 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨115789330, 301989888⟩, 25, [], 25⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115789330 301989888 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 25887 (mod 65536): B = 119291410 (mod 301989888), clock 25, endpoint 5668076 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨119291410, 301989888⟩, 25, [], 25⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119291410 301989888 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 26001 (mod 65536): B = 119816722 (mod 301989888), clock 25, endpoint 1897679 + 4782969 z. -/
def route62 : Chain :=
  ⟨⟨119816722, 301989888⟩, 25, [], 25⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119816722 301989888 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 26276 (mod 65536): B = 121083922 (mod 301989888), clock 25, endpoint 1917749 + 4782969 z. -/
def route63 : Chain :=
  ⟨⟨121083922, 301989888⟩, 25, [], 25⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121083922 301989888 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 26767 (mod 65536): B = 123346450 (mod 301989888), clock 25, endpoint 17582246 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨123346450, 301989888⟩, 25, [], 25⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123346450 301989888 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 27295 (mod 65536): B = 125779474 (mod 301989888), clock 25, endpoint 5976353 + 14348907 z. -/
def route65 : Chain :=
  ⟨⟨125779474, 301989888⟩, 25, [], 25⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125779474 301989888 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 27971 (mod 65536): B = 128894482 (mod 301989888), clock 25, endpoint 2041454 + 4782969 z. -/
def route66 : Chain :=
  ⟨⟨128894482, 301989888⟩, 25, [], 25⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128894482 301989888 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 28049 (mod 65536): B = 129253906 (mod 301989888), clock 25, endpoint 6141440 + 14348907 z. -/
def route67 : Chain :=
  ⟨⟨129253906, 301989888⟩, 25, [], 25⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129253906 301989888 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 28596 (mod 65536): B = 131774482 (mod 301989888), clock 25, endpoint 6261203 + 14348907 z. -/
def route68 : Chain :=
  ⟨⟨131774482, 301989888⟩, 25, [], 25⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131774482 301989888 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 28651 (mod 65536): B = 132027922 (mod 301989888), clock 25, endpoint 6273245 + 14348907 z. -/
def route69 : Chain :=
  ⟨⟨132027922, 301989888⟩, 25, [], 25⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132027922 301989888 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 29207 (mod 65536): B = 134589970 (mod 301989888), clock 25, endpoint 57554813 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨134589970, 301989888⟩, 25, [], 25⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134589970 301989888 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 29297 (mod 65536): B = 135004690 (mod 301989888), clock 25, endpoint 19244054 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨135004690, 301989888⟩, 25, [], 25⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135004690 301989888 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 29328 (mod 65536): B = 135147538 (mod 301989888), clock 25, endpoint 6421472 + 14348907 z. -/
def route72 : Chain :=
  ⟨⟨135147538, 301989888⟩, 25, [], 25⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135147538 301989888 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 29355 (mod 65536): B = 135271954 (mod 301989888), clock 25, endpoint 19282151 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨135271954, 301989888⟩, 25, [], 25⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135271954 301989888 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 30801 (mod 65536): B = 141935122 (mod 301989888), clock 25, endpoint 6743981 + 14348907 z. -/
def route74 : Chain :=
  ⟨⟨141935122, 301989888⟩, 25, [], 25⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141935122 301989888 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 31876 (mod 65536): B = 146888722 (mod 301989888), clock 25, endpoint 6979349 + 14348907 z. -/
def route75 : Chain :=
  ⟨⟨146888722, 301989888⟩, 25, [], 25⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146888722 301989888 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 31931 (mod 65536): B = 147142162 (mod 301989888), clock 25, endpoint 6991391 + 14348907 z. -/
def route76 : Chain :=
  ⟨⟨147142162, 301989888⟩, 25, [], 25⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147142162 301989888 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 32007 (mod 65536): B = 147492370 (mod 301989888), clock 25, endpoint 21024092 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨147492370, 301989888⟩, 25, [], 25⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147492370 301989888 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 32212 (mod 65536): B = 148437010 (mod 301989888), clock 25, endpoint 7052915 + 14348907 z. -/
def route78 : Chain :=
  ⟨⟨148437010, 301989888⟩, 25, [], 25⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148437010 301989888 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 32215 (mod 65536): B = 148450834 (mod 301989888), clock 25, endpoint 7053572 + 14348907 z. -/
def route79 : Chain :=
  ⟨⟨148450834, 301989888⟩, 25, [], 25⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148450834 301989888 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 32948 (mod 65536): B = 151828498 (mod 301989888), clock 25, endpoint 7214060 + 14348907 z. -/
def route80 : Chain :=
  ⟨⟨151828498, 301989888⟩, 25, [], 25⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 151828498 301989888 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 33409 (mod 65536): B = 153952786 (mod 301989888), clock 25, endpoint 7314995 + 14348907 z. -/
def route81 : Chain :=
  ⟨⟨153952786, 301989888⟩, 25, [], 25⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153952786 301989888 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 33647 (mod 65536): B = 155049490 (mod 301989888), clock 25, endpoint 22101311 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨155049490, 301989888⟩, 25, [], 25⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155049490 301989888 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 33855 (mod 65536): B = 156007954 (mod 301989888), clock 25, endpoint 7412645 + 14348907 z. -/
def route83 : Chain :=
  ⟨⟨156007954, 301989888⟩, 25, [], 25⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156007954 301989888 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 33959 (mod 65536): B = 156487186 (mod 301989888), clock 25, endpoint 66918737 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨156487186, 301989888⟩, 25, [], 25⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156487186 301989888 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 34287 (mod 65536): B = 157998610 (mod 301989888), clock 25, endpoint 22521689 + 43046721 z. -/
def route85 : Chain :=
  ⟨⟨157998610, 301989888⟩, 25, [], 25⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 157998610 301989888 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 34423 (mod 65536): B = 158625298 (mod 301989888), clock 25, endpoint 7537007 + 14348907 z. -/
def route86 : Chain :=
  ⟨⟨158625298, 301989888⟩, 25, [], 25⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158625298 301989888 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 35456 (mod 65536): B = 163385362 (mod 301989888), clock 25, endpoint 2587727 + 4782969 z. -/
def route87 : Chain :=
  ⟨⟨163385362, 301989888⟩, 25, [], 25⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163385362 301989888 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 35495 (mod 65536): B = 163565074 (mod 301989888), clock 25, endpoint 7771718 + 14348907 z. -/
def route88 : Chain :=
  ⟨⟨163565074, 301989888⟩, 25, [], 25⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163565074 301989888 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 35548 (mod 65536): B = 163809298 (mod 301989888), clock 25, endpoint 2594441 + 4782969 z. -/
def route89 : Chain :=
  ⟨⟨163809298, 301989888⟩, 25, [], 25⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163809298 301989888 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 36228 (mod 65536): B = 166942738 (mod 301989888), clock 25, endpoint 7932206 + 14348907 z. -/
def route90 : Chain :=
  ⟨⟨166942738, 301989888⟩, 25, [], 25⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 166942738 301989888 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 36689 (mod 65536): B = 169067026 (mod 301989888), clock 25, endpoint 8033141 + 14348907 z. -/
def route91 : Chain :=
  ⟨⟨169067026, 301989888⟩, 25, [], 25⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169067026 301989888 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 36871 (mod 65536): B = 169905682 (mod 301989888), clock 25, endpoint 24218966 + 43046721 z. -/
def route92 : Chain :=
  ⟨⟨169905682, 301989888⟩, 25, [], 25⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169905682 301989888 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 36932 (mod 65536): B = 170186770 (mod 301989888), clock 25, endpoint 24259034 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨170186770, 301989888⟩, 25, [], 25⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 170186770 301989888 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 37963 (mod 65536): B = 174937618 (mod 301989888), clock 25, endpoint 24936236 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨174937618, 301989888⟩, 25, [], 25⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 174937618 301989888 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 38123 (mod 65536): B = 175674898 (mod 301989888), clock 25, endpoint 25041332 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨175674898, 301989888⟩, 25, [], 25⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 175674898 301989888 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 38207 (mod 65536): B = 176061970 (mod 301989888), clock 25, endpoint 8365502 + 14348907 z. -/
def route96 : Chain :=
  ⟨⟨176061970, 301989888⟩, 25, [], 25⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176061970 301989888 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 38455 (mod 65536): B = 177204754 (mod 301989888), clock 25, endpoint 25259402 + 43046721 z. -/
def route97 : Chain :=
  ⟨⟨177204754, 301989888⟩, 25, [], 25⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177204754 301989888 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 38879 (mod 65536): B = 179158546 (mod 301989888), clock 25, endpoint 76613708 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨179158546, 301989888⟩, 25, [], 25⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179158546 301989888 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 38964 (mod 65536): B = 179550226 (mod 301989888), clock 25, endpoint 25593734 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨179550226, 301989888⟩, 25, [], 25⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 179550226 301989888 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 39108 (mod 65536): B = 180213778 (mod 301989888), clock 25, endpoint 77064959 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨180213778, 301989888⟩, 25, [], 25⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180213778 301989888 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 39847 (mod 65536): B = 183619090 (mod 301989888), clock 25, endpoint 8724575 + 14348907 z. -/
def route101 : Chain :=
  ⟨⟨183619090, 301989888⟩, 25, [], 25⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183619090 301989888 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 40151 (mod 65536): B = 185019922 (mod 301989888), clock 25, endpoint 26373404 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨185019922, 301989888⟩, 25, [], 25⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185019922 301989888 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 40263 (mod 65536): B = 185536018 (mod 301989888), clock 25, endpoint 26446970 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨185536018, 301989888⟩, 25, [], 25⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185536018 301989888 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 40415 (mod 65536): B = 186236434 (mod 301989888), clock 25, endpoint 8848937 + 14348907 z. -/
def route104 : Chain :=
  ⟨⟨186236434, 301989888⟩, 25, [], 25⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186236434 301989888 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 41148 (mod 65536): B = 189614098 (mod 301989888), clock 25, endpoint 9009425 + 14348907 z. -/
def route105 : Chain :=
  ⟨⟨189614098, 301989888⟩, 25, [], 25⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189614098 301989888 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 41380 (mod 65536): B = 190683154 (mod 301989888), clock 25, endpoint 9060221 + 14348907 z. -/
def route106 : Chain :=
  ⟨⟨190683154, 301989888⟩, 25, [], 25⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190683154 301989888 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 42244 (mod 65536): B = 194664466 (mod 301989888), clock 25, endpoint 27748172 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨194664466, 301989888⟩, 25, [], 25⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 194664466 301989888 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 42359 (mod 65536): B = 195194386 (mod 301989888), clock 25, endpoint 27823709 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨195194386, 301989888⟩, 25, [], 25⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195194386 301989888 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 42731 (mod 65536): B = 196908562 (mod 301989888), clock 25, endpoint 3118673 + 4782969 z. -/
def route109 : Chain :=
  ⟨⟨196908562, 301989888⟩, 25, [], 25⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196908562 301989888 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 43431 (mod 65536): B = 200134162 (mod 301989888), clock 25, endpoint 28527842 + 43046721 z. -/
def route110 : Chain :=
  ⟨⟨200134162, 301989888⟩, 25, [], 25⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200134162 301989888 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 43543 (mod 65536): B = 200650258 (mod 301989888), clock 25, endpoint 28601408 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨200650258, 301989888⟩, 25, [], 25⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200650258 301989888 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 44767 (mod 65536): B = 206290450 (mod 301989888), clock 25, endpoint 9801794 + 14348907 z. -/
def route112 : Chain :=
  ⟨⟨206290450, 301989888⟩, 25, [], 25⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206290450 301989888 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 44871 (mod 65536): B = 206769682 (mod 301989888), clock 25, endpoint 88421078 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨206769682, 301989888⟩, 25, [], 25⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206769682 301989888 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 45323 (mod 65536): B = 208852498 (mod 301989888), clock 25, endpoint 89311754 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨208852498, 301989888⟩, 25, [], 25⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208852498 301989888 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 46543 (mod 65536): B = 214474258 (mod 301989888), clock 25, endpoint 30571931 + 43046721 z. -/
def route115 : Chain :=
  ⟨⟨214474258, 301989888⟩, 25, [], 25⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214474258 301989888 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 46972 (mod 65536): B = 216451090 (mod 301989888), clock 25, endpoint 10284572 + 14348907 z. -/
def route116 : Chain :=
  ⟨⟨216451090, 301989888⟩, 25, [], 25⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216451090 301989888 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 47047 (mod 65536): B = 216796690 (mod 301989888), clock 25, endpoint 278126804 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨216796690, 301989888⟩, 25, [], 25⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216796690 301989888 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 47164 (mod 65536): B = 217335826 (mod 301989888), clock 25, endpoint 30979829 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨217335826, 301989888⟩, 25, [], 25⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217335826 301989888 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 47221 (mod 65536): B = 217598482 (mod 301989888), clock 25, endpoint 31017269 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨217598482, 301989888⟩, 25, [], 25⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217598482 301989888 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 47711 (mod 65536): B = 219856402 (mod 301989888), clock 25, endpoint 10446374 + 14348907 z. -/
def route120 : Chain :=
  ⟨⟨219856402, 301989888⟩, 25, [], 25⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219856402 301989888 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 47940 (mod 65536): B = 220911634 (mod 301989888), clock 25, endpoint 10496513 + 14348907 z. -/
def route121 : Chain :=
  ⟨⟨220911634, 301989888⟩, 25, [], 25⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220911634 301989888 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 48183 (mod 65536): B = 222031378 (mod 301989888), clock 25, endpoint 31649150 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨222031378, 301989888⟩, 25, [], 25⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222031378 301989888 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 48351 (mod 65536): B = 222805522 (mod 301989888), clock 25, endpoint 31759499 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨222805522, 301989888⟩, 25, [], 25⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 222805522 301989888 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 48612 (mod 65536): B = 224008210 (mod 301989888), clock 25, endpoint 10643645 + 14348907 z. -/
def route124 : Chain :=
  ⟨⟨224008210, 301989888⟩, 25, [], 25⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 224008210 301989888 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 49823 (mod 65536): B = 229588498 (mod 301989888), clock 25, endpoint 32726369 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨229588498, 301989888⟩, 25, [], 25⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229588498 301989888 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 49991 (mod 65536): B = 230362642 (mod 301989888), clock 25, endpoint 32836718 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨230362642, 301989888⟩, 25, [], 25⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230362642 301989888 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 50159 (mod 65536): B = 231136786 (mod 301989888), clock 25, endpoint 32947067 + 43046721 z. -/
def route127 : Chain :=
  ⟨⟨231136786, 301989888⟩, 25, [], 25⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231136786 301989888 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 51124 (mod 65536): B = 235583506 (mod 301989888), clock 25, endpoint 33580919 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨235583506, 301989888⟩, 25, [], 25⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235583506 301989888 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 51495 (mod 65536): B = 237293074 (mod 301989888), clock 25, endpoint 11274869 + 14348907 z. -/
def route129 : Chain :=
  ⟨⟨237293074, 301989888⟩, 25, [], 25⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237293074 301989888 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 51499 (mod 65536): B = 237311506 (mod 301989888), clock 25, endpoint 3758582 + 4782969 z. -/
def route130 : Chain :=
  ⟨⟨237311506, 301989888⟩, 25, [], 25⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237311506 301989888 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 51855 (mod 65536): B = 238951954 (mod 301989888), clock 25, endpoint 34061069 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨238951954, 301989888⟩, 25, [], 25⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 238951954 301989888 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 52028 (mod 65536): B = 239749138 (mod 301989888), clock 25, endpoint 34174703 + 43046721 z. -/
def route132 : Chain :=
  ⟨⟨239749138, 301989888⟩, 25, [], 25⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 239749138 301989888 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 53361 (mod 65536): B = 245891602 (mod 301989888), clock 25, endpoint 11683424 + 14348907 z. -/
def route133 : Chain :=
  ⟨⟨245891602, 301989888⟩, 25, [], 25⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245891602 301989888 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 53483 (mod 65536): B = 246453778 (mod 301989888), clock 25, endpoint 11710136 + 14348907 z. -/
def route134 : Chain :=
  ⟨⟨246453778, 301989888⟩, 25, [], 25⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 246453778 301989888 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 54404 (mod 65536): B = 250697746 (mod 301989888), clock 25, endpoint 35735357 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨250697746, 301989888⟩, 25, [], 25⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250697746 301989888 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 54434 (mod 65536): B = 250835986 (mod 301989888), clock 25, endpoint 1324262 + 1594323 z. -/
def route136 : Chain :=
  ⟨⟨250835986, 301989888⟩, 25, [], 25⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250835986 301989888 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 54685 (mod 65536): B = 251992594 (mod 301989888), clock 25, endpoint 35919929 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨251992594, 301989888⟩, 25, [], 25⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251992594 301989888 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 54743 (mod 65536): B = 252259858 (mod 301989888), clock 25, endpoint 35958026 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨252259858, 301989888⟩, 25, [], 25⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252259858 301989888 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 55079 (mod 65536): B = 253808146 (mod 301989888), clock 25, endpoint 36178724 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨253808146, 301989888⟩, 25, [], 25⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253808146 301989888 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 55233 (mod 65536): B = 254517778 (mod 301989888), clock 25, endpoint 12093293 + 14348907 z. -/
def route140 : Chain :=
  ⟨⟨254517778, 301989888⟩, 25, [], 25⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254517778 301989888 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 55435 (mod 65536): B = 255448594 (mod 301989888), clock 25, endpoint 36412559 + 43046721 z. -/
def route141 : Chain :=
  ⟨⟨255448594, 301989888⟩, 25, [], 25⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255448594 301989888 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 56301 (mod 65536): B = 259439122 (mod 301989888), clock 25, endpoint 12327128 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨259439122, 301989888⟩, 25, [], 25⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259439122 301989888 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 56383 (mod 65536): B = 259816978 (mod 301989888), clock 25, endpoint 37035245 + 43046721 z. -/
def route143 : Chain :=
  ⟨⟨259816978, 301989888⟩, 25, [], 25⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259816978 301989888 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 56951 (mod 65536): B = 262434322 (mod 301989888), clock 25, endpoint 37408331 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨262434322, 301989888⟩, 25, [], 25⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262434322 301989888 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 56983 (mod 65536): B = 262581778 (mod 301989888), clock 25, endpoint 12476450 + 14348907 z. -/
def route145 : Chain :=
  ⟨⟨262581778, 301989888⟩, 25, [], 25⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 262581778 301989888 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 57097 (mod 65536): B = 263107090 (mod 301989888), clock 25, endpoint 4167137 + 4782969 z. -/
def route146 : Chain :=
  ⟨⟨263107090, 301989888⟩, 25, [], 25⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 263107090 301989888 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 57319 (mod 65536): B = 264130066 (mod 301989888), clock 25, endpoint 12550016 + 14348907 z. -/
def route147 : Chain :=
  ⟨⟨264130066, 301989888⟩, 25, [], 25⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264130066 301989888 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 57735 (mod 65536): B = 266046994 (mod 301989888), clock 25, endpoint 37923293 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨266046994, 301989888⟩, 25, [], 25⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266046994 301989888 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 57835 (mod 65536): B = 266507794 (mod 301989888), clock 25, endpoint 12662993 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨266507794, 301989888⟩, 25, [], 25⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266507794 301989888 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 58023 (mod 65536): B = 267374098 (mod 301989888), clock 25, endpoint 38112464 + 43046721 z. -/
def route150 : Chain :=
  ⟨⟨267374098, 301989888⟩, 25, [], 25⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267374098 301989888 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 58820 (mod 65536): B = 271046674 (mod 301989888), clock 25, endpoint 38635967 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨271046674, 301989888⟩, 25, [], 25⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271046674 301989888 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 58959 (mod 65536): B = 271687186 (mod 301989888), clock 25, endpoint 12909089 + 14348907 z. -/
def route152 : Chain :=
  ⟨⟨271687186, 301989888⟩, 25, [], 25⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271687186 301989888 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 59145 (mod 65536): B = 272544274 (mod 301989888), clock 25, endpoint 12949814 + 14348907 z. -/
def route153 : Chain :=
  ⟨⟨272544274, 301989888⟩, 25, [], 25⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272544274 301989888 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 59243 (mod 65536): B = 272995858 (mod 301989888), clock 25, endpoint 12971270 + 14348907 z. -/
def route154 : Chain :=
  ⟨⟨272995858, 301989888⟩, 25, [], 25⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272995858 301989888 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 60881 (mod 65536): B = 280543762 (mod 301989888), clock 25, endpoint 4443302 + 4782969 z. -/
def route155 : Chain :=
  ⟨⟨280543762, 301989888⟩, 25, [], 25⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280543762 301989888 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 61015 (mod 65536): B = 281161234 (mod 301989888), clock 25, endpoint 40077731 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨281161234, 301989888⟩, 25, [], 25⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281161234 301989888 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 61073 (mod 65536): B = 281428498 (mod 301989888), clock 25, endpoint 4457315 + 4782969 z. -/
def route157 : Chain :=
  ⟨⟨281428498, 301989888⟩, 25, [], 25⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281428498 301989888 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 61467 (mod 65536): B = 283244050 (mod 301989888), clock 25, endpoint 4486070 + 4782969 z. -/
def route158 : Chain :=
  ⟨⟨283244050, 301989888⟩, 25, [], 25⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283244050 301989888 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 62132 (mod 65536): B = 286308370 (mod 301989888), clock 25, endpoint 13603808 + 14348907 z. -/
def route159 : Chain :=
  ⟨⟨286308370, 301989888⟩, 25, [], 25⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286308370 301989888 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 62239 (mod 65536): B = 286801426 (mod 301989888), clock 25, endpoint 13627235 + 14348907 z. -/
def route160 : Chain :=
  ⟨⟨286801426, 301989888⟩, 25, [], 25⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286801426 301989888 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 62943 (mod 65536): B = 290045458 (mod 301989888), clock 25, endpoint 41344121 + 43046721 z. -/
def route161 : Chain :=
  ⟨⟨290045458, 301989888⟩, 25, [], 25⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290045458 301989888 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 63051 (mod 65536): B = 290543122 (mod 301989888), clock 25, endpoint 41415059 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨290543122, 301989888⟩, 25, [], 25⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290543122 301989888 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 63428 (mod 65536): B = 292280338 (mod 301989888), clock 25, endpoint 4629188 + 4782969 z. -/
def route163 : Chain :=
  ⟨⟨292280338, 301989888⟩, 25, [], 25⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292280338 301989888 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 63651 (mod 65536): B = 293307922 (mod 301989888), clock 25, endpoint 1548488 + 1594323 z. -/
def route164 : Chain :=
  ⟨⟨293307922, 301989888⟩, 25, [], 25⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293307922 301989888 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 64183 (mod 65536): B = 295759378 (mod 301989888), clock 25, endpoint 42158603 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨295759378, 301989888⟩, 25, [], 25⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295759378 301989888 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 65297 (mod 65536): B = 300892690 (mod 301989888), clock 25, endpoint 4765592 + 4782969 z. -/
def route166 : Chain :=
  ⟨⟨300892690, 301989888⟩, 25, [], 25⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 300892690 301989888 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 65412 (mod 65536): B = 301422610 (mod 301989888), clock 25, endpoint 14321954 + 14348907 z. -/
def route167 : Chain :=
  ⟨⟨301422610, 301989888⟩, 25, [], 25⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301422610 301989888 :=
  path (face J) hinv route167 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow3Depth16
