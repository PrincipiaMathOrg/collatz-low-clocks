import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,2) depth 16: 322 merged classes

Row (2,2) is `B = 658 + 2304 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow2, UnifiedMergedRow2Depth12, UnifiedMergedRow2Depth13,
UnifiedMergedRow2Depth14, UnifiedMergedRow2Depth15); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 258, 502, 718, 817, 985, 1329, 1446, 1694, 1840, 2152, 2234, 2371, 2930, 2961, 3080, 3198, 3418, 3494, 3544, 3888, 4282, 4378, 5070, 5290, 5574, 5592, 5624, 5816, 6246, 6696, 6760, 7145, 7154, 7330, 7606, 7899, 8394, 8766, 8808, 8867, 8926, 9160, 9202, 9298, 9330, 9411, 9646, 9875, 9987, 9990, 10162, 10938, 11130, 12134, 12674, 12819, 13155, 13506, 14018, 14896, 15203, 15331, 15640, 16163, 16200, 16306, 16454, 16538, 16675, 16902, 16912, 17784, 18399, 18527, 18606, 18628, 18707, 18963, 19074, 19140, 19362, 19482, 19486, 19670, 19816, 20002, 20050, 20576, 20671, 20728, 21062, 21083, 21456, 21520, 21534, 21731, 21797, 21827, 22019, 22073, 22226, 22659, 23025, 23035, 23098, 23154, 23568, 23713, 24406, 24464, 24910, 25023, 25102, 25535, 25646, 25692, 25726, 25811, 25890, 26042, 26046, 26146, 26211, 26222, 26358, 26376, 26498, 26623, 26714, 26770, 26834, 27227, 27288, 27352, 28094, 28181, 28222, 28547, 28616, 28712, 28761, 28803, 28882, 29155, 29234, 29720, 29830, 30362, 30416, 30568, 30902, 30966, 31582, 31608, 31662, 31672, 31690, 31814, 31891, 32994, 33014, 33186, 33506, 33910, 34576, 34649, 34750, 34905, 35016, 35336, 35825, 35843, 36274, 36280, 36326, 36518, 36912, 36922, 36986, 37001, 37574, 38062, 38207, 38254, 38328, 38931, 39224, 39330, 39459, 39682, 39862, 39890, 40650, 40742, 41136, 41192, 41422, 41457, 41594, 41871, 41926, 41987, 42046, 42373, 42440, 42790, 43230, 43294, 43408, 43472, 43642, 44351, 44538, 44702, 44735, 44824, 44890, 45328, 45722, 45826, 45891, 45942, 46114, 46342, 46422, 46450, 46506, 46902, 46968, 47578, 47614, 47696, 48227, 48392, 48423, 48486, 48690, 48734, 48771, 48786, 49446, 49724, 49744, 49790, 49872, 50197, 50243, 50642, 50894, 50958, 51256, 51347, 51736, 51886, 51903, 52078, 52222, 52282, 52381, 52616, 52638, 52802, 52918, 53361, 53654, 53706, 53856, 54664, 54760, 54792, 54873, 55090, 55410, 55459, 55502, 55566, 55624, 56570, 57614, 57930, 57990, 58067, 58222, 58462, 58675, 58754, 58968, 59318, 59350, 59542, 59798, 59978, 60074, 60102, 60106, 60251, 60422, 60581, 60763, 60766, 61210, 61266, 61411, 61475, 61768, 62278, 62310, 62374, 62456, 62514, 62974, 62975, 63258, 63696, 64261, 64504, 64550, 64664, 64834, 64856, 65112, 65512 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 24, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 322/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from mali's
largest paid row-2 class `n = 20 (mod 32)`; the ten further depth-16
minimal classes n = 12532, 15476, 21364, 21620, 28468, 34548, 41588, 54004, 60724, 61332 (mod 65536) are largest subclasses and were
excluded. Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow2Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 258 (mod 65536): B = 595090 (mod 150994944), clock 24, endpoint 6284 + 1594323 z. -/
def route0 : Chain :=
  ⟨⟨595090, 150994944⟩, 24, [], 24⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 595090 150994944 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 502 (mod 65536): B = 1157266 (mod 150994944), clock 24, endpoint 36659 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨1157266, 150994944⟩, 24, [], 24⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157266 150994944 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 718 (mod 65536): B = 1654930 (mod 150994944), clock 24, endpoint 157268 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨1654930, 150994944⟩, 24, [], 24⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1654930 150994944 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 817 (mod 65536): B = 1883026 (mod 150994944), clock 24, endpoint 19883 + 1594323 z. -/
def route3 : Chain :=
  ⟨⟨1883026, 150994944⟩, 24, [], 24⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1883026 150994944 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 985 (mod 65536): B = 2270098 (mod 150994944), clock 24, endpoint 71909 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨2270098, 150994944⟩, 24, [], 24⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2270098 150994944 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1329 (mod 65536): B = 3062674 (mod 150994944), clock 24, endpoint 32339 + 1594323 z. -/
def route5 : Chain :=
  ⟨⟨3062674, 150994944⟩, 24, [], 24⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3062674 150994944 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1446 (mod 65536): B = 3332242 (mod 150994944), clock 24, endpoint 105554 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨3332242, 150994944⟩, 24, [], 24⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3332242 150994944 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1694 (mod 65536): B = 3903634 (mod 150994944), clock 24, endpoint 1112879 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨3903634, 150994944⟩, 24, [], 24⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3903634 150994944 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1840 (mod 65536): B = 4240018 (mod 150994944), clock 24, endpoint 134309 + 4782969 z. -/
def route8 : Chain :=
  ⟨⟨4240018, 150994944⟩, 24, [], 24⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4240018 150994944 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2152 (mod 65536): B = 4958866 (mod 150994944), clock 24, endpoint 1413713 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨4958866, 150994944⟩, 24, [], 24⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4958866 150994944 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2234 (mod 65536): B = 5147794 (mod 150994944), clock 24, endpoint 163064 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨5147794, 150994944⟩, 24, [], 24⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5147794 150994944 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2371 (mod 65536): B = 5463442 (mod 150994944), clock 24, endpoint 173063 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨5463442, 150994944⟩, 24, [], 24⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5463442 150994944 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2930 (mod 65536): B = 6751378 (mod 150994944), clock 24, endpoint 213860 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨6751378, 150994944⟩, 24, [], 24⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6751378 150994944 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2961 (mod 65536): B = 6822802 (mod 150994944), clock 24, endpoint 24014 + 531441 z. -/
def route13 : Chain :=
  ⟨⟨6822802, 150994944⟩, 24, [], 24⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6822802 150994944 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3080 (mod 65536): B = 7096978 (mod 150994944), clock 24, endpoint 74936 + 1594323 z. -/
def route14 : Chain :=
  ⟨⟨7096978, 150994944⟩, 24, [], 24⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7096978 150994944 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3198 (mod 65536): B = 7368850 (mod 150994944), clock 24, endpoint 700256 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨7368850, 150994944⟩, 24, [], 24⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7368850 150994944 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3418 (mod 65536): B = 7875730 (mod 150994944), clock 24, endpoint 748424 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨7875730, 150994944⟩, 24, [], 24⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7875730 150994944 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3494 (mod 65536): B = 8050834 (mod 150994944), clock 24, endpoint 765065 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨8050834, 150994944⟩, 24, [], 24⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8050834 150994944 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3544 (mod 65536): B = 8166034 (mod 150994944), clock 24, endpoint 258671 + 4782969 z. -/
def route18 : Chain :=
  ⟨⟨8166034, 150994944⟩, 24, [], 24⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8166034 150994944 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3888 (mod 65536): B = 8958610 (mod 150994944), clock 24, endpoint 851330 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨8958610, 150994944⟩, 24, [], 24⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8958610 150994944 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4282 (mod 65536): B = 9866386 (mod 150994944), clock 24, endpoint 937595 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨9866386, 150994944⟩, 24, [], 24⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9866386 150994944 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4378 (mod 65536): B = 10087570 (mod 150994944), clock 24, endpoint 319538 + 4782969 z. -/
def route21 : Chain :=
  ⟨⟨10087570, 150994944⟩, 24, [], 24⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10087570 150994944 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5070 (mod 65536): B = 11681938 (mod 150994944), clock 24, endpoint 1110125 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨11681938, 150994944⟩, 24, [], 24⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11681938 150994944 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5290 (mod 65536): B = 12188818 (mod 150994944), clock 24, endpoint 1158293 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨12188818, 150994944⟩, 24, [], 24⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12188818 150994944 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5574 (mod 65536): B = 12843154 (mod 150994944), clock 24, endpoint 1220474 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨12843154, 150994944⟩, 24, [], 24⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12843154 150994944 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5592 (mod 65536): B = 12884626 (mod 150994944), clock 24, endpoint 1224416 + 14348907 z. -/
def route25 : Chain :=
  ⟨⟨12884626, 150994944⟩, 24, [], 24⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12884626 150994944 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5624 (mod 65536): B = 12958354 (mod 150994944), clock 24, endpoint 410474 + 4782969 z. -/
def route26 : Chain :=
  ⟨⟨12958354, 150994944⟩, 24, [], 24⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12958354 150994944 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5816 (mod 65536): B = 13400722 (mod 150994944), clock 24, endpoint 424487 + 4782969 z. -/
def route27 : Chain :=
  ⟨⟨13400722, 150994944⟩, 24, [], 24⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13400722 150994944 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6246 (mod 65536): B = 14391442 (mod 150994944), clock 24, endpoint 1367606 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨14391442, 150994944⟩, 24, [], 24⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14391442 150994944 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6696 (mod 65536): B = 15428242 (mod 150994944), clock 24, endpoint 488711 + 4782969 z. -/
def route29 : Chain :=
  ⟨⟨15428242, 150994944⟩, 24, [], 24⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15428242 150994944 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6760 (mod 65536): B = 15575698 (mod 150994944), clock 24, endpoint 493382 + 4782969 z. -/
def route30 : Chain :=
  ⟨⟨15575698, 150994944⟩, 24, [], 24⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15575698 150994944 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7145 (mod 65536): B = 16462738 (mod 150994944), clock 24, endpoint 521480 + 4782969 z. -/
def route31 : Chain :=
  ⟨⟨16462738, 150994944⟩, 24, [], 24⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16462738 150994944 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7154 (mod 65536): B = 16483474 (mod 150994944), clock 24, endpoint 522137 + 4782969 z. -/
def route32 : Chain :=
  ⟨⟨16483474, 150994944⟩, 24, [], 24⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16483474 150994944 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7330 (mod 65536): B = 16888978 (mod 150994944), clock 24, endpoint 178328 + 1594323 z. -/
def route33 : Chain :=
  ⟨⟨16888978, 150994944⟩, 24, [], 24⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16888978 150994944 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7606 (mod 65536): B = 17524882 (mod 150994944), clock 24, endpoint 185042 + 1594323 z. -/
def route34 : Chain :=
  ⟨⟨17524882, 150994944⟩, 24, [], 24⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17524882 150994944 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7899 (mod 65536): B = 18199954 (mod 150994944), clock 24, endpoint 192170 + 1594323 z. -/
def route35 : Chain :=
  ⟨⟨18199954, 150994944⟩, 24, [], 24⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18199954 150994944 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8394 (mod 65536): B = 19340434 (mod 150994944), clock 24, endpoint 204212 + 1594323 z. -/
def route36 : Chain :=
  ⟨⟨19340434, 150994944⟩, 24, [], 24⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19340434 150994944 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8766 (mod 65536): B = 20197522 (mod 150994944), clock 24, endpoint 639785 + 4782969 z. -/
def route37 : Chain :=
  ⟨⟨20197522, 150994944⟩, 24, [], 24⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20197522 150994944 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8808 (mod 65536): B = 20294290 (mod 150994944), clock 24, endpoint 1928549 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨20294290, 150994944⟩, 24, [], 24⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20294290 150994944 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8867 (mod 65536): B = 20430226 (mod 150994944), clock 24, endpoint 647156 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨20430226, 150994944⟩, 24, [], 24⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20430226 150994944 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8926 (mod 65536): B = 20566162 (mod 150994944), clock 24, endpoint 5863151 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨20566162, 150994944⟩, 24, [], 24⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20566162 150994944 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9160 (mod 65536): B = 21105298 (mod 150994944), clock 24, endpoint 668540 + 4782969 z. -/
def route41 : Chain :=
  ⟨⟨21105298, 150994944⟩, 24, [], 24⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21105298 150994944 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9202 (mod 65536): B = 21202066 (mod 150994944), clock 24, endpoint 2014814 + 14348907 z. -/
def route42 : Chain :=
  ⟨⟨21202066, 150994944⟩, 24, [], 24⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21202066 150994944 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9298 (mod 65536): B = 21423250 (mod 150994944), clock 24, endpoint 678611 + 4782969 z. -/
def route43 : Chain :=
  ⟨⟨21423250, 150994944⟩, 24, [], 24⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21423250 150994944 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9330 (mod 65536): B = 21496978 (mod 150994944), clock 24, endpoint 2042840 + 14348907 z. -/
def route44 : Chain :=
  ⟨⟨21496978, 150994944⟩, 24, [], 24⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21496978 150994944 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9411 (mod 65536): B = 21683602 (mod 150994944), clock 24, endpoint 228953 + 1594323 z. -/
def route45 : Chain :=
  ⟨⟨21683602, 150994944⟩, 24, [], 24⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21683602 150994944 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 9646 (mod 65536): B = 22225042 (mod 150994944), clock 24, endpoint 704009 + 4782969 z. -/
def route46 : Chain :=
  ⟨⟨22225042, 150994944⟩, 24, [], 24⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22225042 150994944 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 9875 (mod 65536): B = 22752658 (mod 150994944), clock 24, endpoint 720722 + 4782969 z. -/
def route47 : Chain :=
  ⟨⟨22752658, 150994944⟩, 24, [], 24⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22752658 150994944 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 9987 (mod 65536): B = 23010706 (mod 150994944), clock 24, endpoint 242966 + 1594323 z. -/
def route48 : Chain :=
  ⟨⟨23010706, 150994944⟩, 24, [], 24⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23010706 150994944 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 9990 (mod 65536): B = 23017618 (mod 150994944), clock 24, endpoint 2187344 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨23017618, 150994944⟩, 24, [], 24⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23017618 150994944 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 10162 (mod 65536): B = 23413906 (mod 150994944), clock 24, endpoint 247223 + 1594323 z. -/
def route50 : Chain :=
  ⟨⟨23413906, 150994944⟩, 24, [], 24⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23413906 150994944 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 10938 (mod 65536): B = 25201810 (mod 150994944), clock 24, endpoint 798302 + 4782969 z. -/
def route51 : Chain :=
  ⟨⟨25201810, 150994944⟩, 24, [], 24⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25201810 150994944 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 11130 (mod 65536): B = 25644178 (mod 150994944), clock 24, endpoint 812315 + 4782969 z. -/
def route52 : Chain :=
  ⟨⟨25644178, 150994944⟩, 24, [], 24⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25644178 150994944 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 12134 (mod 65536): B = 27957394 (mod 150994944), clock 24, endpoint 2656766 + 14348907 z. -/
def route53 : Chain :=
  ⟨⟨27957394, 150994944⟩, 24, [], 24⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27957394 150994944 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 12674 (mod 65536): B = 29201554 (mod 150994944), clock 24, endpoint 2774999 + 14348907 z. -/
def route54 : Chain :=
  ⟨⟨29201554, 150994944⟩, 24, [], 24⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29201554 150994944 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 12819 (mod 65536): B = 29535634 (mod 150994944), clock 24, endpoint 311861 + 1594323 z. -/
def route55 : Chain :=
  ⟨⟨29535634, 150994944⟩, 24, [], 24⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29535634 150994944 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 13155 (mod 65536): B = 30309778 (mod 150994944), clock 24, endpoint 960104 + 4782969 z. -/
def route56 : Chain :=
  ⟨⟨30309778, 150994944⟩, 24, [], 24⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30309778 150994944 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 13506 (mod 65536): B = 31118482 (mod 150994944), clock 24, endpoint 328574 + 1594323 z. -/
def route57 : Chain :=
  ⟨⟨31118482, 150994944⟩, 24, [], 24⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31118482 150994944 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 14018 (mod 65536): B = 32298130 (mod 150994944), clock 24, endpoint 341030 + 1594323 z. -/
def route58 : Chain :=
  ⟨⟨32298130, 150994944⟩, 24, [], 24⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32298130 150994944 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 14896 (mod 65536): B = 34321042 (mod 150994944), clock 24, endpoint 1087166 + 4782969 z. -/
def route59 : Chain :=
  ⟨⟨34321042, 150994944⟩, 24, [], 24⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34321042 150994944 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 15203 (mod 65536): B = 35028370 (mod 150994944), clock 24, endpoint 3328715 + 14348907 z. -/
def route60 : Chain :=
  ⟨⟨35028370, 150994944⟩, 24, [], 24⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35028370 150994944 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 15331 (mod 65536): B = 35323282 (mod 150994944), clock 24, endpoint 3356741 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨35323282, 150994944⟩, 24, [], 24⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35323282 150994944 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 15640 (mod 65536): B = 36035218 (mod 150994944), clock 24, endpoint 3424394 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨36035218, 150994944⟩, 24, [], 24⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36035218 150994944 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 16163 (mod 65536): B = 37240210 (mod 150994944), clock 24, endpoint 393212 + 1594323 z. -/
def route63 : Chain :=
  ⟨⟨37240210, 150994944⟩, 24, [], 24⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37240210 150994944 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 16200 (mod 65536): B = 37325458 (mod 150994944), clock 24, endpoint 394112 + 1594323 z. -/
def route64 : Chain :=
  ⟨⟨37325458, 150994944⟩, 24, [], 24⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37325458 150994944 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 16306 (mod 65536): B = 37569682 (mod 150994944), clock 24, endpoint 1190072 + 4782969 z. -/
def route65 : Chain :=
  ⟨⟨37569682, 150994944⟩, 24, [], 24⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37569682 150994944 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 16454 (mod 65536): B = 37910674 (mod 150994944), clock 24, endpoint 10807850 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨37910674, 150994944⟩, 24, [], 24⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37910674 150994944 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 16538 (mod 65536): B = 38104210 (mod 150994944), clock 24, endpoint 3621008 + 14348907 z. -/
def route67 : Chain :=
  ⟨⟨38104210, 150994944⟩, 24, [], 24⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38104210 150994944 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 16675 (mod 65536): B = 38419858 (mod 150994944), clock 24, endpoint 405668 + 1594323 z. -/
def route68 : Chain :=
  ⟨⟨38419858, 150994944⟩, 24, [], 24⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38419858 150994944 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 16902 (mod 65536): B = 38942866 (mod 150994944), clock 24, endpoint 1233569 + 4782969 z. -/
def route69 : Chain :=
  ⟨⟨38942866, 150994944⟩, 24, [], 24⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38942866 150994944 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 16912 (mod 65536): B = 38965906 (mod 150994944), clock 24, endpoint 11108684 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨38965906, 150994944⟩, 24, [], 24⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38965906 150994944 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 17784 (mod 65536): B = 40974994 (mod 150994944), clock 24, endpoint 3893816 + 14348907 z. -/
def route71 : Chain :=
  ⟨⟨40974994, 150994944⟩, 24, [], 24⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40974994 150994944 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 18399 (mod 65536): B = 42391954 (mod 150994944), clock 24, endpoint 447608 + 1594323 z. -/
def route72 : Chain :=
  ⟨⟨42391954, 150994944⟩, 24, [], 24⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42391954 150994944 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 18527 (mod 65536): B = 42686866 (mod 150994944), clock 24, endpoint 450722 + 1594323 z. -/
def route73 : Chain :=
  ⟨⟨42686866, 150994944⟩, 24, [], 24⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42686866 150994944 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 18606 (mod 65536): B = 42868882 (mod 150994944), clock 24, endpoint 1357931 + 4782969 z. -/
def route74 : Chain :=
  ⟨⟨42868882, 150994944⟩, 24, [], 24⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42868882 150994944 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 18628 (mod 65536): B = 42919570 (mod 150994944), clock 24, endpoint 453179 + 1594323 z. -/
def route75 : Chain :=
  ⟨⟨42919570, 150994944⟩, 24, [], 24⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42919570 150994944 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 18707 (mod 65536): B = 43101586 (mod 150994944), clock 24, endpoint 1365302 + 4782969 z. -/
def route76 : Chain :=
  ⟨⟨43101586, 150994944⟩, 24, [], 24⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43101586 150994944 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 18963 (mod 65536): B = 43691410 (mod 150994944), clock 24, endpoint 1383986 + 4782969 z. -/
def route77 : Chain :=
  ⟨⟨43691410, 150994944⟩, 24, [], 24⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43691410 150994944 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 19074 (mod 65536): B = 43947154 (mod 150994944), clock 24, endpoint 12528776 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨43947154, 150994944⟩, 24, [], 24⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43947154 150994944 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 19140 (mod 65536): B = 44099218 (mod 150994944), clock 24, endpoint 465635 + 1594323 z. -/
def route79 : Chain :=
  ⟨⟨44099218, 150994944⟩, 24, [], 24⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44099218 150994944 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 19362 (mod 65536): B = 44610706 (mod 150994944), clock 24, endpoint 4239317 + 14348907 z. -/
def route80 : Chain :=
  ⟨⟨44610706, 150994944⟩, 24, [], 24⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44610706 150994944 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 19482 (mod 65536): B = 44887186 (mod 150994944), clock 24, endpoint 4265588 + 14348907 z. -/
def route81 : Chain :=
  ⟨⟨44887186, 150994944⟩, 24, [], 24⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44887186 150994944 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 19486 (mod 65536): B = 44896402 (mod 150994944), clock 24, endpoint 1422155 + 4782969 z. -/
def route82 : Chain :=
  ⟨⟨44896402, 150994944⟩, 24, [], 24⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44896402 150994944 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 19670 (mod 65536): B = 45320338 (mod 150994944), clock 24, endpoint 116282243 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨45320338, 150994944⟩, 24, [], 24⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45320338 150994944 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 19816 (mod 65536): B = 45656722 (mod 150994944), clock 24, endpoint 1446239 + 4782969 z. -/
def route84 : Chain :=
  ⟨⟨45656722, 150994944⟩, 24, [], 24⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45656722 150994944 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 20002 (mod 65536): B = 46085266 (mod 150994944), clock 24, endpoint 486605 + 1594323 z. -/
def route85 : Chain :=
  ⟨⟨46085266, 150994944⟩, 24, [], 24⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46085266 150994944 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 20050 (mod 65536): B = 46195858 (mod 150994944), clock 24, endpoint 4389950 + 14348907 z. -/
def route86 : Chain :=
  ⟨⟨46195858, 150994944⟩, 24, [], 24⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46195858 150994944 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 20576 (mod 65536): B = 47407762 (mod 150994944), clock 24, endpoint 1501706 + 4782969 z. -/
def route87 : Chain :=
  ⟨⟨47407762, 150994944⟩, 24, [], 24⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47407762 150994944 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 20671 (mod 65536): B = 47626642 (mod 150994944), clock 24, endpoint 167627 + 531441 z. -/
def route88 : Chain :=
  ⟨⟨47626642, 150994944⟩, 24, [], 24⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47626642 150994944 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 20728 (mod 65536): B = 47757970 (mod 150994944), clock 24, endpoint 4538396 + 14348907 z. -/
def route89 : Chain :=
  ⟨⟨47757970, 150994944⟩, 24, [], 24⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47757970 150994944 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 21062 (mod 65536): B = 48527506 (mod 150994944), clock 24, endpoint 1537175 + 4782969 z. -/
def route90 : Chain :=
  ⟨⟨48527506, 150994944⟩, 24, [], 24⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48527506 150994944 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 21083 (mod 65536): B = 48575890 (mod 150994944), clock 24, endpoint 512903 + 1594323 z. -/
def route91 : Chain :=
  ⟨⟨48575890, 150994944⟩, 24, [], 24⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48575890 150994944 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 21456 (mod 65536): B = 49435282 (mod 150994944), clock 24, endpoint 1565930 + 4782969 z. -/
def route92 : Chain :=
  ⟨⟨49435282, 150994944⟩, 24, [], 24⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49435282 150994944 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 21520 (mod 65536): B = 49582738 (mod 150994944), clock 24, endpoint 1570601 + 4782969 z. -/
def route93 : Chain :=
  ⟨⟨49582738, 150994944⟩, 24, [], 24⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49582738 150994944 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 21534 (mod 65536): B = 49614994 (mod 150994944), clock 24, endpoint 4714868 + 14348907 z. -/
def route94 : Chain :=
  ⟨⟨49614994, 150994944⟩, 24, [], 24⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49614994 150994944 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 21731 (mod 65536): B = 50068882 (mod 150994944), clock 24, endpoint 14274002 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨50068882, 150994944⟩, 24, [], 24⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50068882 150994944 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 21797 (mod 65536): B = 50220946 (mod 150994944), clock 24, endpoint 530273 + 1594323 z. -/
def route96 : Chain :=
  ⟨⟨50220946, 150994944⟩, 24, [], 24⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50220946 150994944 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 21827 (mod 65536): B = 50290066 (mod 150994944), clock 24, endpoint 4779020 + 14348907 z. -/
def route97 : Chain :=
  ⟨⟨50290066, 150994944⟩, 24, [], 24⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50290066 150994944 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 22019 (mod 65536): B = 50732434 (mod 150994944), clock 24, endpoint 4821059 + 14348907 z. -/
def route98 : Chain :=
  ⟨⟨50732434, 150994944⟩, 24, [], 24⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50732434 150994944 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 22073 (mod 65536): B = 50856850 (mod 150994944), clock 24, endpoint 536987 + 1594323 z. -/
def route99 : Chain :=
  ⟨⟨50856850, 150994944⟩, 24, [], 24⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50856850 150994944 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 22226 (mod 65536): B = 51209362 (mod 150994944), clock 24, endpoint 14599136 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨51209362, 150994944⟩, 24, [], 24⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51209362 150994944 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 22659 (mod 65536): B = 52206994 (mod 150994944), clock 24, endpoint 551243 + 1594323 z. -/
def route101 : Chain :=
  ⟨⟨52206994, 150994944⟩, 24, [], 24⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52206994 150994944 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 23025 (mod 65536): B = 53050258 (mod 150994944), clock 24, endpoint 186716 + 531441 z. -/
def route102 : Chain :=
  ⟨⟨53050258, 150994944⟩, 24, [], 24⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53050258 150994944 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 23035 (mod 65536): B = 53073298 (mod 150994944), clock 24, endpoint 186797 + 531441 z. -/
def route103 : Chain :=
  ⟨⟨53073298, 150994944⟩, 24, [], 24⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53073298 150994944 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 23098 (mod 65536): B = 53218450 (mod 150994944), clock 24, endpoint 5057300 + 14348907 z. -/
def route104 : Chain :=
  ⟨⟨53218450, 150994944⟩, 24, [], 24⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53218450 150994944 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 23154 (mod 65536): B = 53347474 (mod 150994944), clock 24, endpoint 563285 + 1594323 z. -/
def route105 : Chain :=
  ⟨⟨53347474, 150994944⟩, 24, [], 24⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53347474 150994944 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 23568 (mod 65536): B = 54301330 (mod 150994944), clock 24, endpoint 5160206 + 14348907 z. -/
def route106 : Chain :=
  ⟨⟨54301330, 150994944⟩, 24, [], 24⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54301330 150994944 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 23713 (mod 65536): B = 54635410 (mod 150994944), clock 24, endpoint 576884 + 1594323 z. -/
def route107 : Chain :=
  ⟨⟨54635410, 150994944⟩, 24, [], 24⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54635410 150994944 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 24406 (mod 65536): B = 56232082 (mod 150994944), clock 24, endpoint 1781228 + 4782969 z. -/
def route108 : Chain :=
  ⟨⟨56232082, 150994944⟩, 24, [], 24⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56232082 150994944 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 24464 (mod 65536): B = 56365714 (mod 150994944), clock 24, endpoint 595154 + 1594323 z. -/
def route109 : Chain :=
  ⟨⟨56365714, 150994944⟩, 24, [], 24⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56365714 150994944 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 24910 (mod 65536): B = 57393298 (mod 150994944), clock 24, endpoint 1818011 + 4782969 z. -/
def route110 : Chain :=
  ⟨⟨57393298, 150994944⟩, 24, [], 24⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57393298 150994944 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 25023 (mod 65536): B = 57653650 (mod 150994944), clock 24, endpoint 608753 + 1594323 z. -/
def route111 : Chain :=
  ⟨⟨57653650, 150994944⟩, 24, [], 24⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57653650 150994944 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 25102 (mod 65536): B = 57835666 (mod 150994944), clock 24, endpoint 1832024 + 4782969 z. -/
def route112 : Chain :=
  ⟨⟨57835666, 150994944⟩, 24, [], 24⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57835666 150994944 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 25535 (mod 65536): B = 58833298 (mod 150994944), clock 24, endpoint 621209 + 1594323 z. -/
def route113 : Chain :=
  ⟨⟨58833298, 150994944⟩, 24, [], 24⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58833298 150994944 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 25646 (mod 65536): B = 59089042 (mod 150994944), clock 24, endpoint 623909 + 1594323 z. -/
def route114 : Chain :=
  ⟨⟨59089042, 150994944⟩, 24, [], 24⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59089042 150994944 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 25692 (mod 65536): B = 59195026 (mod 150994944), clock 24, endpoint 208343 + 531441 z. -/
def route115 : Chain :=
  ⟨⟨59195026, 150994944⟩, 24, [], 24⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59195026 150994944 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 25726 (mod 65536): B = 59273362 (mod 150994944), clock 24, endpoint 16898078 + 43046721 z. -/
def route116 : Chain :=
  ⟨⟨59273362, 150994944⟩, 24, [], 24⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59273362 150994944 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 25811 (mod 65536): B = 59469202 (mod 150994944), clock 24, endpoint 627923 + 1594323 z. -/
def route117 : Chain :=
  ⟨⟨59469202, 150994944⟩, 24, [], 24⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59469202 150994944 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 25890 (mod 65536): B = 59651218 (mod 150994944), clock 24, endpoint 1889534 + 4782969 z. -/
def route118 : Chain :=
  ⟨⟨59651218, 150994944⟩, 24, [], 24⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59651218 150994944 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 26042 (mod 65536): B = 60001426 (mod 150994944), clock 24, endpoint 5701880 + 14348907 z. -/
def route119 : Chain :=
  ⟨⟨60001426, 150994944⟩, 24, [], 24⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60001426 150994944 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 26046 (mod 65536): B = 60010642 (mod 150994944), clock 24, endpoint 1900919 + 4782969 z. -/
def route120 : Chain :=
  ⟨⟨60010642, 150994944⟩, 24, [], 24⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60010642 150994944 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 26146 (mod 65536): B = 60241042 (mod 150994944), clock 24, endpoint 1908218 + 4782969 z. -/
def route121 : Chain :=
  ⟨⟨60241042, 150994944⟩, 24, [], 24⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60241042 150994944 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 26211 (mod 65536): B = 60390802 (mod 150994944), clock 24, endpoint 1912961 + 4782969 z. -/
def route122 : Chain :=
  ⟨⟨60390802, 150994944⟩, 24, [], 24⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60390802 150994944 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 26222 (mod 65536): B = 60416146 (mod 150994944), clock 24, endpoint 637922 + 1594323 z. -/
def route123 : Chain :=
  ⟨⟨60416146, 150994944⟩, 24, [], 24⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60416146 150994944 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 26358 (mod 65536): B = 60729490 (mod 150994944), clock 24, endpoint 17313203 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨60729490, 150994944⟩, 24, [], 24⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60729490 150994944 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 26376 (mod 65536): B = 60770962 (mod 150994944), clock 24, endpoint 1925003 + 4782969 z. -/
def route125 : Chain :=
  ⟨⟨60770962, 150994944⟩, 24, [], 24⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60770962 150994944 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 26498 (mod 65536): B = 61052050 (mod 150994944), clock 24, endpoint 644636 + 1594323 z. -/
def route126 : Chain :=
  ⟨⟨61052050, 150994944⟩, 24, [], 24⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61052050 150994944 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 26623 (mod 65536): B = 61340050 (mod 150994944), clock 24, endpoint 1943030 + 4782969 z. -/
def route127 : Chain :=
  ⟨⟨61340050, 150994944⟩, 24, [], 24⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61340050 150994944 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 26714 (mod 65536): B = 61549714 (mod 150994944), clock 24, endpoint 5849012 + 14348907 z. -/
def route128 : Chain :=
  ⟨⟨61549714, 150994944⟩, 24, [], 24⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61549714 150994944 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 26770 (mod 65536): B = 61678738 (mod 150994944), clock 24, endpoint 1953758 + 4782969 z. -/
def route129 : Chain :=
  ⟨⟨61678738, 150994944⟩, 24, [], 24⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61678738 150994944 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 26834 (mod 65536): B = 61826194 (mod 150994944), clock 24, endpoint 1958429 + 4782969 z. -/
def route130 : Chain :=
  ⟨⟨61826194, 150994944⟩, 24, [], 24⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61826194 150994944 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 27227 (mod 65536): B = 62731666 (mod 150994944), clock 24, endpoint 1987112 + 4782969 z. -/
def route131 : Chain :=
  ⟨⟨62731666, 150994944⟩, 24, [], 24⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62731666 150994944 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 27288 (mod 65536): B = 62872210 (mod 150994944), clock 24, endpoint 5974688 + 14348907 z. -/
def route132 : Chain :=
  ⟨⟨62872210, 150994944⟩, 24, [], 24⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62872210 150994944 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 27352 (mod 65536): B = 63019666 (mod 150994944), clock 24, endpoint 5988701 + 14348907 z. -/
def route133 : Chain :=
  ⟨⟨63019666, 150994944⟩, 24, [], 24⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63019666 150994944 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 28094 (mod 65536): B = 64729234 (mod 150994944), clock 24, endpoint 6151160 + 14348907 z. -/
def route134 : Chain :=
  ⟨⟨64729234, 150994944⟩, 24, [], 24⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64729234 150994944 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 28181 (mod 65536): B = 64929682 (mod 150994944), clock 24, endpoint 2056736 + 4782969 z. -/
def route135 : Chain :=
  ⟨⟨64929682, 150994944⟩, 24, [], 24⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64929682 150994944 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 28222 (mod 65536): B = 65024146 (mod 150994944), clock 24, endpoint 6179186 + 14348907 z. -/
def route136 : Chain :=
  ⟨⟨65024146, 150994944⟩, 24, [], 24⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65024146 150994944 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 28547 (mod 65536): B = 65772946 (mod 150994944), clock 24, endpoint 2083448 + 4782969 z. -/
def route137 : Chain :=
  ⟨⟨65772946, 150994944⟩, 24, [], 24⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65772946 150994944 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 28616 (mod 65536): B = 65931922 (mod 150994944), clock 24, endpoint 6265451 + 14348907 z. -/
def route138 : Chain :=
  ⟨⟨65931922, 150994944⟩, 24, [], 24⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65931922 150994944 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 28712 (mod 65536): B = 66153106 (mod 150994944), clock 24, endpoint 2095490 + 4782969 z. -/
def route139 : Chain :=
  ⟨⟨66153106, 150994944⟩, 24, [], 24⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66153106 150994944 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 28761 (mod 65536): B = 66266002 (mod 150994944), clock 24, endpoint 699689 + 1594323 z. -/
def route140 : Chain :=
  ⟨⟨66266002, 150994944⟩, 24, [], 24⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66266002 150994944 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 28803 (mod 65536): B = 66362770 (mod 150994944), clock 24, endpoint 2102132 + 4782969 z. -/
def route141 : Chain :=
  ⟨⟨66362770, 150994944⟩, 24, [], 24⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66362770 150994944 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 28882 (mod 65536): B = 66544786 (mod 150994944), clock 24, endpoint 6323690 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨66544786, 150994944⟩, 24, [], 24⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66544786 150994944 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 29155 (mod 65536): B = 67173778 (mod 150994944), clock 24, endpoint 709274 + 1594323 z. -/
def route143 : Chain :=
  ⟨⟨67173778, 150994944⟩, 24, [], 24⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67173778 150994944 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 29234 (mod 65536): B = 67355794 (mod 150994944), clock 24, endpoint 2133587 + 4782969 z. -/
def route144 : Chain :=
  ⟨⟨67355794, 150994944⟩, 24, [], 24⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67355794 150994944 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 29720 (mod 65536): B = 68475538 (mod 150994944), clock 24, endpoint 2169056 + 4782969 z. -/
def route145 : Chain :=
  ⟨⟨68475538, 150994944⟩, 24, [], 24⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68475538 150994944 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 29830 (mod 65536): B = 68728978 (mod 150994944), clock 24, endpoint 2177084 + 4782969 z. -/
def route146 : Chain :=
  ⟨⟨68728978, 150994944⟩, 24, [], 24⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68728978 150994944 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 30362 (mod 65536): B = 69954706 (mod 150994944), clock 24, endpoint 19943192 + 43046721 z. -/
def route147 : Chain :=
  ⟨⟨69954706, 150994944⟩, 24, [], 24⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69954706 150994944 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 30416 (mod 65536): B = 70079122 (mod 150994944), clock 24, endpoint 2219852 + 4782969 z. -/
def route148 : Chain :=
  ⟨⟨70079122, 150994944⟩, 24, [], 24⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70079122 150994944 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 30568 (mod 65536): B = 70429330 (mod 150994944), clock 24, endpoint 6692834 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨70429330, 150994944⟩, 24, [], 24⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70429330 150994944 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 30902 (mod 65536): B = 71198866 (mod 150994944), clock 24, endpoint 2255321 + 4782969 z. -/
def route150 : Chain :=
  ⟨⟨71198866, 150994944⟩, 24, [], 24⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71198866 150994944 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 30966 (mod 65536): B = 71346322 (mod 150994944), clock 24, endpoint 2259992 + 4782969 z. -/
def route151 : Chain :=
  ⟨⟨71346322, 150994944⟩, 24, [], 24⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71346322 150994944 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 31582 (mod 65536): B = 72765586 (mod 150994944), clock 24, endpoint 6914846 + 14348907 z. -/
def route152 : Chain :=
  ⟨⟨72765586, 150994944⟩, 24, [], 24⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72765586 150994944 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 31608 (mod 65536): B = 72825490 (mod 150994944), clock 24, endpoint 20761616 + 43046721 z. -/
def route153 : Chain :=
  ⟨⟨72825490, 150994944⟩, 24, [], 24⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72825490 150994944 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 31662 (mod 65536): B = 72949906 (mod 150994944), clock 24, endpoint 2310788 + 4782969 z. -/
def route154 : Chain :=
  ⟨⟨72949906, 150994944⟩, 24, [], 24⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72949906 150994944 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 31672 (mod 65536): B = 72972946 (mod 150994944), clock 24, endpoint 20803655 + 43046721 z. -/
def route155 : Chain :=
  ⟨⟨72972946, 150994944⟩, 24, [], 24⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72972946 150994944 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 31690 (mod 65536): B = 73014418 (mod 150994944), clock 24, endpoint 2312831 + 4782969 z. -/
def route156 : Chain :=
  ⟨⟨73014418, 150994944⟩, 24, [], 24⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73014418 150994944 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 31814 (mod 65536): B = 73300114 (mod 150994944), clock 24, endpoint 6965642 + 14348907 z. -/
def route157 : Chain :=
  ⟨⟨73300114, 150994944⟩, 24, [], 24⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73300114 150994944 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 31891 (mod 65536): B = 73477522 (mod 150994944), clock 24, endpoint 2327501 + 4782969 z. -/
def route158 : Chain :=
  ⟨⟨73477522, 150994944⟩, 24, [], 24⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73477522 150994944 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 32994 (mod 65536): B = 76018834 (mod 150994944), clock 24, endpoint 802667 + 1594323 z. -/
def route159 : Chain :=
  ⟨⟨76018834, 150994944⟩, 24, [], 24⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76018834 150994944 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 33014 (mod 65536): B = 76064914 (mod 150994944), clock 24, endpoint 7228379 + 14348907 z. -/
def route160 : Chain :=
  ⟨⟨76064914, 150994944⟩, 24, [], 24⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76064914 150994944 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 33186 (mod 65536): B = 76461202 (mod 150994944), clock 24, endpoint 807338 + 1594323 z. -/
def route161 : Chain :=
  ⟨⟨76461202, 150994944⟩, 24, [], 24⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76461202 150994944 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 33506 (mod 65536): B = 77198482 (mod 150994944), clock 24, endpoint 815123 + 1594323 z. -/
def route162 : Chain :=
  ⟨⟨77198482, 150994944⟩, 24, [], 24⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77198482 150994944 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 33910 (mod 65536): B = 78129298 (mod 150994944), clock 24, endpoint 824951 + 1594323 z. -/
def route163 : Chain :=
  ⟨⟨78129298, 150994944⟩, 24, [], 24⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78129298 150994944 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 34576 (mod 65536): B = 79663762 (mod 150994944), clock 24, endpoint 2523458 + 4782969 z. -/
def route164 : Chain :=
  ⟨⟨79663762, 150994944⟩, 24, [], 24⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79663762 150994944 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 34649 (mod 65536): B = 79831954 (mod 150994944), clock 24, endpoint 2528786 + 4782969 z. -/
def route165 : Chain :=
  ⟨⟨79831954, 150994944⟩, 24, [], 24⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79831954 150994944 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 34750 (mod 65536): B = 80064658 (mod 150994944), clock 24, endpoint 2536157 + 4782969 z. -/
def route166 : Chain :=
  ⟨⟨80064658, 150994944⟩, 24, [], 24⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80064658 150994944 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 34905 (mod 65536): B = 80421778 (mod 150994944), clock 24, endpoint 2547470 + 4782969 z. -/
def route167 : Chain :=
  ⟨⟨80421778, 150994944⟩, 24, [], 24⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80421778 150994944 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 35016 (mod 65536): B = 80677522 (mod 150994944), clock 24, endpoint 23000132 + 43046721 z. -/
def route168 : Chain :=
  ⟨⟨80677522, 150994944⟩, 24, [], 24⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80677522 150994944 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 35336 (mod 65536): B = 81414802 (mod 150994944), clock 24, endpoint 2578925 + 4782969 z. -/
def route169 : Chain :=
  ⟨⟨81414802, 150994944⟩, 24, [], 24⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81414802 150994944 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 35825 (mod 65536): B = 82541458 (mod 150994944), clock 24, endpoint 290513 + 531441 z. -/
def route170 : Chain :=
  ⟨⟨82541458, 150994944⟩, 24, [], 24⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82541458 150994944 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 35843 (mod 65536): B = 82582930 (mod 150994944), clock 24, endpoint 871976 + 1594323 z. -/
def route171 : Chain :=
  ⟨⟨82582930, 150994944⟩, 24, [], 24⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82582930 150994944 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 36274 (mod 65536): B = 83575954 (mod 150994944), clock 24, endpoint 882461 + 1594323 z. -/
def route172 : Chain :=
  ⟨⟨83575954, 150994944⟩, 24, [], 24⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83575954 150994944 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 36280 (mod 65536): B = 83589778 (mod 150994944), clock 24, endpoint 2647820 + 4782969 z. -/
def route173 : Chain :=
  ⟨⟨83589778, 150994944⟩, 24, [], 24⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83589778 150994944 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 36326 (mod 65536): B = 83695762 (mod 150994944), clock 24, endpoint 2651177 + 4782969 z. -/
def route174 : Chain :=
  ⟨⟨83695762, 150994944⟩, 24, [], 24⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83695762 150994944 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 36518 (mod 65536): B = 84138130 (mod 150994944), clock 24, endpoint 2665190 + 4782969 z. -/
def route175 : Chain :=
  ⟨⟨84138130, 150994944⟩, 24, [], 24⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84138130 150994944 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 36912 (mod 65536): B = 85045906 (mod 150994944), clock 24, endpoint 2693945 + 4782969 z. -/
def route176 : Chain :=
  ⟨⟨85045906, 150994944⟩, 24, [], 24⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85045906 150994944 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 36922 (mod 65536): B = 85068946 (mod 150994944), clock 24, endpoint 24252068 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨85068946, 150994944⟩, 24, [], 24⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85068946 150994944 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 36986 (mod 65536): B = 85216402 (mod 150994944), clock 24, endpoint 24294107 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨85216402, 150994944⟩, 24, [], 24⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85216402 150994944 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 37001 (mod 65536): B = 85250962 (mod 150994944), clock 24, endpoint 2700440 + 4782969 z. -/
def route179 : Chain :=
  ⟨⟨85250962, 150994944⟩, 24, [], 24⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85250962 150994944 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 37574 (mod 65536): B = 86571154 (mod 150994944), clock 24, endpoint 8226776 + 14348907 z. -/
def route180 : Chain :=
  ⟨⟨86571154, 150994944⟩, 24, [], 24⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86571154 150994944 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 38062 (mod 65536): B = 87695506 (mod 150994944), clock 24, endpoint 8333624 + 14348907 z. -/
def route181 : Chain :=
  ⟨⟨87695506, 150994944⟩, 24, [], 24⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87695506 150994944 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 38207 (mod 65536): B = 88029586 (mod 150994944), clock 24, endpoint 929486 + 1594323 z. -/
def route182 : Chain :=
  ⟨⟨88029586, 150994944⟩, 24, [], 24⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88029586 150994944 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 38254 (mod 65536): B = 88137874 (mod 150994944), clock 24, endpoint 8375663 + 14348907 z. -/
def route183 : Chain :=
  ⟨⟨88137874, 150994944⟩, 24, [], 24⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88137874 150994944 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 38328 (mod 65536): B = 88308370 (mod 150994944), clock 24, endpoint 8391863 + 14348907 z. -/
def route184 : Chain :=
  ⟨⟨88308370, 150994944⟩, 24, [], 24⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88308370 150994944 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 38931 (mod 65536): B = 89697682 (mod 150994944), clock 24, endpoint 947099 + 1594323 z. -/
def route185 : Chain :=
  ⟨⟨89697682, 150994944⟩, 24, [], 24⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89697682 150994944 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 39224 (mod 65536): B = 90372754 (mod 150994944), clock 24, endpoint 954227 + 1594323 z. -/
def route186 : Chain :=
  ⟨⟨90372754, 150994944⟩, 24, [], 24⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90372754 150994944 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 39330 (mod 65536): B = 90616978 (mod 150994944), clock 24, endpoint 2870417 + 4782969 z. -/
def route187 : Chain :=
  ⟨⟨90616978, 150994944⟩, 24, [], 24⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90616978 150994944 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 39459 (mod 65536): B = 90914194 (mod 150994944), clock 24, endpoint 2879831 + 4782969 z. -/
def route188 : Chain :=
  ⟨⟨90914194, 150994944⟩, 24, [], 24⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90914194 150994944 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 39682 (mod 65536): B = 91427986 (mod 150994944), clock 24, endpoint 965369 + 1594323 z. -/
def route189 : Chain :=
  ⟨⟨91427986, 150994944⟩, 24, [], 24⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91427986 150994944 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 39862 (mod 65536): B = 91842706 (mod 150994944), clock 24, endpoint 2909243 + 4782969 z. -/
def route190 : Chain :=
  ⟨⟨91842706, 150994944⟩, 24, [], 24⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91842706 150994944 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 39890 (mod 65536): B = 91907218 (mod 150994944), clock 24, endpoint 2911286 + 4782969 z. -/
def route191 : Chain :=
  ⟨⟨91907218, 150994944⟩, 24, [], 24⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91907218 150994944 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 40650 (mod 65536): B = 93658258 (mod 150994944), clock 24, endpoint 2966753 + 4782969 z. -/
def route192 : Chain :=
  ⟨⟨93658258, 150994944⟩, 24, [], 24⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93658258 150994944 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 40742 (mod 65536): B = 93870226 (mod 150994944), clock 24, endpoint 2973467 + 4782969 z. -/
def route193 : Chain :=
  ⟨⟨93870226, 150994944⟩, 24, [], 24⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93870226 150994944 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 41136 (mod 65536): B = 94778002 (mod 150994944), clock 24, endpoint 3002222 + 4782969 z. -/
def route194 : Chain :=
  ⟨⟨94778002, 150994944⟩, 24, [], 24⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94778002 150994944 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 41192 (mod 65536): B = 94907026 (mod 150994944), clock 24, endpoint 9018926 + 14348907 z. -/
def route195 : Chain :=
  ⟨⟨94907026, 150994944⟩, 24, [], 24⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94907026 150994944 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 41422 (mod 65536): B = 95436946 (mod 150994944), clock 24, endpoint 9069284 + 14348907 z. -/
def route196 : Chain :=
  ⟨⟨95436946, 150994944⟩, 24, [], 24⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95436946 150994944 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 41457 (mod 65536): B = 95517586 (mod 150994944), clock 24, endpoint 1008551 + 1594323 z. -/
def route197 : Chain :=
  ⟨⟨95517586, 150994944⟩, 24, [], 24⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95517586 150994944 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 41594 (mod 65536): B = 95833234 (mod 150994944), clock 24, endpoint 3035648 + 4782969 z. -/
def route198 : Chain :=
  ⟨⟨95833234, 150994944⟩, 24, [], 24⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95833234 150994944 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 41871 (mod 65536): B = 96471442 (mod 150994944), clock 24, endpoint 1018622 + 1594323 z. -/
def route199 : Chain :=
  ⟨⟨96471442, 150994944⟩, 24, [], 24⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96471442 150994944 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 41926 (mod 65536): B = 96598162 (mod 150994944), clock 24, endpoint 9179633 + 14348907 z. -/
def route200 : Chain :=
  ⟨⟨96598162, 150994944⟩, 24, [], 24⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96598162 150994944 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 41987 (mod 65536): B = 96738706 (mod 150994944), clock 24, endpoint 3064331 + 4782969 z. -/
def route201 : Chain :=
  ⟨⟨96738706, 150994944⟩, 24, [], 24⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96738706 150994944 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 42046 (mod 65536): B = 96874642 (mod 150994944), clock 24, endpoint 1022879 + 1594323 z. -/
def route202 : Chain :=
  ⟨⟨96874642, 150994944⟩, 24, [], 24⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96874642 150994944 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 42373 (mod 65536): B = 97628050 (mod 150994944), clock 24, endpoint 3092501 + 4782969 z. -/
def route203 : Chain :=
  ⟨⟨97628050, 150994944⟩, 24, [], 24⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97628050 150994944 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 42440 (mod 65536): B = 97782418 (mod 150994944), clock 24, endpoint 1032464 + 1594323 z. -/
def route204 : Chain :=
  ⟨⟨97782418, 150994944⟩, 24, [], 24⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97782418 150994944 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 42790 (mod 65536): B = 98588818 (mod 150994944), clock 24, endpoint 9368804 + 14348907 z. -/
def route205 : Chain :=
  ⟨⟨98588818, 150994944⟩, 24, [], 24⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98588818 150994944 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 43230 (mod 65536): B = 99602578 (mod 150994944), clock 24, endpoint 9465140 + 14348907 z. -/
def route206 : Chain :=
  ⟨⟨99602578, 150994944⟩, 24, [], 24⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99602578 150994944 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 43294 (mod 65536): B = 99750034 (mod 150994944), clock 24, endpoint 9479153 + 14348907 z. -/
def route207 : Chain :=
  ⟨⟨99750034, 150994944⟩, 24, [], 24⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99750034 150994944 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 43408 (mod 65536): B = 100012690 (mod 150994944), clock 24, endpoint 3168038 + 4782969 z. -/
def route208 : Chain :=
  ⟨⟨100012690, 150994944⟩, 24, [], 24⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100012690 150994944 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 43472 (mod 65536): B = 100160146 (mod 150994944), clock 24, endpoint 3172709 + 4782969 z. -/
def route209 : Chain :=
  ⟨⟨100160146, 150994944⟩, 24, [], 24⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100160146 150994944 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 43642 (mod 65536): B = 100551826 (mod 150994944), clock 24, endpoint 9555347 + 14348907 z. -/
def route210 : Chain :=
  ⟨⟨100551826, 150994944⟩, 24, [], 24⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100551826 150994944 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 44351 (mod 65536): B = 102185362 (mod 150994944), clock 24, endpoint 3236861 + 4782969 z. -/
def route211 : Chain :=
  ⟨⟨102185362, 150994944⟩, 24, [], 24⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102185362 150994944 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 44538 (mod 65536): B = 102616210 (mod 150994944), clock 24, endpoint 1083503 + 1594323 z. -/
def route212 : Chain :=
  ⟨⟨102616210, 150994944⟩, 24, [], 24⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102616210 150994944 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 44702 (mod 65536): B = 102994066 (mod 150994944), clock 24, endpoint 9787430 + 14348907 z. -/
def route213 : Chain :=
  ⟨⟨102994066, 150994944⟩, 24, [], 24⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102994066 150994944 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 44735 (mod 65536): B = 103070098 (mod 150994944), clock 24, endpoint 3264887 + 4782969 z. -/
def route214 : Chain :=
  ⟨⟨103070098, 150994944⟩, 24, [], 24⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103070098 150994944 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 44824 (mod 65536): B = 103275154 (mod 150994944), clock 24, endpoint 9814142 + 14348907 z. -/
def route215 : Chain :=
  ⟨⟨103275154, 150994944⟩, 24, [], 24⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103275154 150994944 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 44890 (mod 65536): B = 103427218 (mod 150994944), clock 24, endpoint 29485775 + 43046721 z. -/
def route216 : Chain :=
  ⟨⟨103427218, 150994944⟩, 24, [], 24⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103427218 150994944 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 45328 (mod 65536): B = 104436370 (mod 150994944), clock 24, endpoint 9924491 + 14348907 z. -/
def route217 : Chain :=
  ⟨⟨104436370, 150994944⟩, 24, [], 24⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104436370 150994944 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 45722 (mod 65536): B = 105344146 (mod 150994944), clock 24, endpoint 10010756 + 14348907 z. -/
def route218 : Chain :=
  ⟨⟨105344146, 150994944⟩, 24, [], 24⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105344146 150994944 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 45826 (mod 65536): B = 105583762 (mod 150994944), clock 24, endpoint 3344510 + 4782969 z. -/
def route219 : Chain :=
  ⟨⟨105583762, 150994944⟩, 24, [], 24⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105583762 150994944 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 45891 (mod 65536): B = 105733522 (mod 150994944), clock 24, endpoint 3349253 + 4782969 z. -/
def route220 : Chain :=
  ⟨⟨105733522, 150994944⟩, 24, [], 24⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105733522 150994944 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 45942 (mod 65536): B = 105851026 (mod 150994944), clock 24, endpoint 90530318 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨105851026, 150994944⟩, 24, [], 24⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105851026 150994944 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 46114 (mod 65536): B = 106247314 (mod 150994944), clock 24, endpoint 1121843 + 1594323 z. -/
def route222 : Chain :=
  ⟨⟨106247314, 150994944⟩, 24, [], 24⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106247314 150994944 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 46342 (mod 65536): B = 106772626 (mod 150994944), clock 24, endpoint 10146503 + 14348907 z. -/
def route223 : Chain :=
  ⟨⟨106772626, 150994944⟩, 24, [], 24⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106772626 150994944 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 46422 (mod 65536): B = 106956946 (mod 150994944), clock 24, endpoint 3388007 + 4782969 z. -/
def route224 : Chain :=
  ⟨⟨106956946, 150994944⟩, 24, [], 24⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106956946 150994944 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 46450 (mod 65536): B = 107021458 (mod 150994944), clock 24, endpoint 3390050 + 4782969 z. -/
def route225 : Chain :=
  ⟨⟨107021458, 150994944⟩, 24, [], 24⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107021458 150994944 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 46506 (mod 65536): B = 107150482 (mod 150994944), clock 24, endpoint 10182410 + 14348907 z. -/
def route226 : Chain :=
  ⟨⟨107150482, 150994944⟩, 24, [], 24⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107150482 150994944 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 46902 (mod 65536): B = 108062866 (mod 150994944), clock 24, endpoint 1141013 + 1594323 z. -/
def route227 : Chain :=
  ⟨⟨108062866, 150994944⟩, 24, [], 24⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108062866 150994944 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 46968 (mod 65536): B = 108214930 (mod 150994944), clock 24, endpoint 10283564 + 14348907 z. -/
def route228 : Chain :=
  ⟨⟨108214930, 150994944⟩, 24, [], 24⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108214930 150994944 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 47578 (mod 65536): B = 109620370 (mod 150994944), clock 24, endpoint 10417121 + 14348907 z. -/
def route229 : Chain :=
  ⟨⟨109620370, 150994944⟩, 24, [], 24⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109620370 150994944 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 47614 (mod 65536): B = 109703314 (mod 150994944), clock 24, endpoint 31275011 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨109703314, 150994944⟩, 24, [], 24⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109703314 150994944 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 47696 (mod 65536): B = 109892242 (mod 150994944), clock 24, endpoint 3480986 + 4782969 z. -/
def route231 : Chain :=
  ⟨⟨109892242, 150994944⟩, 24, [], 24⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109892242 150994944 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 48227 (mod 65536): B = 111115666 (mod 150994944), clock 24, endpoint 3519740 + 4782969 z. -/
def route232 : Chain :=
  ⟨⟨111115666, 150994944⟩, 24, [], 24⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111115666 150994944 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 48392 (mod 65536): B = 111495826 (mod 150994944), clock 24, endpoint 3531782 + 4782969 z. -/
def route233 : Chain :=
  ⟨⟨111495826, 150994944⟩, 24, [], 24⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111495826 150994944 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 48423 (mod 65536): B = 111567250 (mod 150994944), clock 24, endpoint 392672 + 531441 z. -/
def route234 : Chain :=
  ⟨⟨111567250, 150994944⟩, 24, [], 24⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111567250 150994944 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 48486 (mod 65536): B = 111712402 (mod 150994944), clock 24, endpoint 10615925 + 14348907 z. -/
def route235 : Chain :=
  ⟨⟨111712402, 150994944⟩, 24, [], 24⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111712402 150994944 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 48690 (mod 65536): B = 112182418 (mod 150994944), clock 24, endpoint 10660592 + 14348907 z. -/
def route236 : Chain :=
  ⟨⟨112182418, 150994944⟩, 24, [], 24⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112182418 150994944 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 48734 (mod 65536): B = 112283794 (mod 150994944), clock 24, endpoint 32010671 + 43046721 z. -/
def route237 : Chain :=
  ⟨⟨112283794, 150994944⟩, 24, [], 24⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112283794 150994944 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 48771 (mod 65536): B = 112369042 (mod 150994944), clock 24, endpoint 1186481 + 1594323 z. -/
def route238 : Chain :=
  ⟨⟨112369042, 150994944⟩, 24, [], 24⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112369042 150994944 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 48786 (mod 65536): B = 112403602 (mod 150994944), clock 24, endpoint 3560537 + 4782969 z. -/
def route239 : Chain :=
  ⟨⟨112403602, 150994944⟩, 24, [], 24⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112403602 150994944 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 49446 (mod 65536): B = 113924242 (mod 150994944), clock 24, endpoint 3608705 + 4782969 z. -/
def route240 : Chain :=
  ⟨⟨113924242, 150994944⟩, 24, [], 24⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113924242 150994944 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 49724 (mod 65536): B = 114564754 (mod 150994944), clock 24, endpoint 1209665 + 1594323 z. -/
def route241 : Chain :=
  ⟨⟨114564754, 150994944⟩, 24, [], 24⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114564754 150994944 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 49744 (mod 65536): B = 114610834 (mod 150994944), clock 24, endpoint 10891361 + 14348907 z. -/
def route242 : Chain :=
  ⟨⟨114610834, 150994944⟩, 24, [], 24⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114610834 150994944 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 49790 (mod 65536): B = 114716818 (mod 150994944), clock 24, endpoint 10901432 + 14348907 z. -/
def route243 : Chain :=
  ⟨⟨114716818, 150994944⟩, 24, [], 24⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114716818 150994944 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 49872 (mod 65536): B = 114905746 (mod 150994944), clock 24, endpoint 10919387 + 14348907 z. -/
def route244 : Chain :=
  ⟨⟨114905746, 150994944⟩, 24, [], 24⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114905746 150994944 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 50197 (mod 65536): B = 115654546 (mod 150994944), clock 24, endpoint 3663515 + 4782969 z. -/
def route245 : Chain :=
  ⟨⟨115654546, 150994944⟩, 24, [], 24⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115654546 150994944 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 50243 (mod 65536): B = 115760530 (mod 150994944), clock 24, endpoint 3666872 + 4782969 z. -/
def route246 : Chain :=
  ⟨⟨115760530, 150994944⟩, 24, [], 24⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115760530 150994944 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 50642 (mod 65536): B = 116679826 (mod 150994944), clock 24, endpoint 11087975 + 14348907 z. -/
def route247 : Chain :=
  ⟨⟨116679826, 150994944⟩, 24, [], 24⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116679826 150994944 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 50894 (mod 65536): B = 117260434 (mod 150994944), clock 24, endpoint 33429449 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨117260434, 150994944⟩, 24, [], 24⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117260434 150994944 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 50958 (mod 65536): B = 117407890 (mod 150994944), clock 24, endpoint 33471488 + 43046721 z. -/
def route249 : Chain :=
  ⟨⟨117407890, 150994944⟩, 24, [], 24⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117407890 150994944 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 51256 (mod 65536): B = 118094482 (mod 150994944), clock 24, endpoint 101001674 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨118094482, 150994944⟩, 24, [], 24⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118094482 150994944 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 51347 (mod 65536): B = 118304146 (mod 150994944), clock 24, endpoint 11242334 + 14348907 z. -/
def route251 : Chain :=
  ⟨⟨118304146, 150994944⟩, 24, [], 24⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118304146 150994944 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 51736 (mod 65536): B = 119200402 (mod 150994944), clock 24, endpoint 3775835 + 4782969 z. -/
def route252 : Chain :=
  ⟨⟨119200402, 150994944⟩, 24, [], 24⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119200402 150994944 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 51886 (mod 65536): B = 119546002 (mod 150994944), clock 24, endpoint 1262261 + 1594323 z. -/
def route253 : Chain :=
  ⟨⟨119546002, 150994944⟩, 24, [], 24⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119546002 150994944 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 51903 (mod 65536): B = 119585170 (mod 150994944), clock 24, endpoint 1262675 + 1594323 z. -/
def route254 : Chain :=
  ⟨⟨119585170, 150994944⟩, 24, [], 24⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119585170 150994944 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 52078 (mod 65536): B = 119988370 (mod 150994944), clock 24, endpoint 1266932 + 1594323 z. -/
def route255 : Chain :=
  ⟨⟨119988370, 150994944⟩, 24, [], 24⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119988370 150994944 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 52222 (mod 65536): B = 120320146 (mod 150994944), clock 24, endpoint 3811304 + 4782969 z. -/
def route256 : Chain :=
  ⟨⟨120320146, 150994944⟩, 24, [], 24⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120320146 150994944 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 52282 (mod 65536): B = 120458386 (mod 150994944), clock 24, endpoint 11447048 + 14348907 z. -/
def route257 : Chain :=
  ⟨⟨120458386, 150994944⟩, 24, [], 24⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120458386 150994944 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 52381 (mod 65536): B = 120686482 (mod 150994944), clock 24, endpoint 1274303 + 1594323 z. -/
def route258 : Chain :=
  ⟨⟨120686482, 150994944⟩, 24, [], 24⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120686482 150994944 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 52616 (mod 65536): B = 121227922 (mod 150994944), clock 24, endpoint 3840059 + 4782969 z. -/
def route259 : Chain :=
  ⟨⟨121227922, 150994944⟩, 24, [], 24⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121227922 150994944 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 52638 (mod 65536): B = 121278610 (mod 150994944), clock 24, endpoint 34574978 + 43046721 z. -/
def route260 : Chain :=
  ⟨⟨121278610, 150994944⟩, 24, [], 24⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121278610 150994944 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 52802 (mod 65536): B = 121656466 (mod 150994944), clock 24, endpoint 1284545 + 1594323 z. -/
def route261 : Chain :=
  ⟨⟨121656466, 150994944⟩, 24, [], 24⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121656466 150994944 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 52918 (mod 65536): B = 121923730 (mod 150994944), clock 24, endpoint 3862100 + 4782969 z. -/
def route262 : Chain :=
  ⟨⟨121923730, 150994944⟩, 24, [], 24⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121923730 150994944 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 53361 (mod 65536): B = 122944402 (mod 150994944), clock 24, endpoint 1298144 + 1594323 z. -/
def route263 : Chain :=
  ⟨⟨122944402, 150994944⟩, 24, [], 24⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122944402 150994944 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 53654 (mod 65536): B = 123619474 (mod 150994944), clock 24, endpoint 1305272 + 1594323 z. -/
def route264 : Chain :=
  ⟨⟨123619474, 150994944⟩, 24, [], 24⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123619474 150994944 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 53706 (mod 65536): B = 123739282 (mod 150994944), clock 24, endpoint 3919610 + 4782969 z. -/
def route265 : Chain :=
  ⟨⟨123739282, 150994944⟩, 24, [], 24⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123739282 150994944 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 53856 (mod 65536): B = 124084882 (mod 150994944), clock 24, endpoint 1310186 + 1594323 z. -/
def route266 : Chain :=
  ⟨⟨124084882, 150994944⟩, 24, [], 24⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124084882 150994944 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 54664 (mod 65536): B = 125946514 (mod 150994944), clock 24, endpoint 11968580 + 14348907 z. -/
def route267 : Chain :=
  ⟨⟨125946514, 150994944⟩, 24, [], 24⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125946514 150994944 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 54760 (mod 65536): B = 126167698 (mod 150994944), clock 24, endpoint 3996533 + 4782969 z. -/
def route268 : Chain :=
  ⟨⟨126167698, 150994944⟩, 24, [], 24⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126167698 150994944 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 54792 (mod 65536): B = 126241426 (mod 150994944), clock 24, endpoint 11996606 + 14348907 z. -/
def route269 : Chain :=
  ⟨⟨126241426, 150994944⟩, 24, [], 24⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126241426 150994944 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 54873 (mod 65536): B = 126428050 (mod 150994944), clock 24, endpoint 1334927 + 1594323 z. -/
def route270 : Chain :=
  ⟨⟨126428050, 150994944⟩, 24, [], 24⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126428050 150994944 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 55090 (mod 65536): B = 126928018 (mod 150994944), clock 24, endpoint 36185555 + 43046721 z. -/
def route271 : Chain :=
  ⟨⟨126928018, 150994944⟩, 24, [], 24⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126928018 150994944 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 55410 (mod 65536): B = 127665298 (mod 150994944), clock 24, endpoint 4043972 + 4782969 z. -/
def route272 : Chain :=
  ⟨⟨127665298, 150994944⟩, 24, [], 24⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127665298 150994944 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 55459 (mod 65536): B = 127778194 (mod 150994944), clock 24, endpoint 1349183 + 1594323 z. -/
def route273 : Chain :=
  ⟨⟨127778194, 150994944⟩, 24, [], 24⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127778194 150994944 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 55502 (mod 65536): B = 127877266 (mod 150994944), clock 24, endpoint 4050686 + 4782969 z. -/
def route274 : Chain :=
  ⟨⟨127877266, 150994944⟩, 24, [], 24⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127877266 150994944 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 55566 (mod 65536): B = 128024722 (mod 150994944), clock 24, endpoint 4055357 + 4782969 z. -/
def route275 : Chain :=
  ⟨⟨128024722, 150994944⟩, 24, [], 24⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128024722 150994944 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 55624 (mod 65536): B = 128158354 (mod 150994944), clock 24, endpoint 1353197 + 1594323 z. -/
def route276 : Chain :=
  ⟨⟨128158354, 150994944⟩, 24, [], 24⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128158354 150994944 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 56570 (mod 65536): B = 130337938 (mod 150994944), clock 24, endpoint 111473030 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨130337938, 150994944⟩, 24, [], 24⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130337938 150994944 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 57614 (mod 65536): B = 132743314 (mod 150994944), clock 24, endpoint 12614474 + 14348907 z. -/
def route278 : Chain :=
  ⟨⟨132743314, 150994944⟩, 24, [], 24⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132743314 150994944 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 57930 (mod 65536): B = 133471378 (mod 150994944), clock 24, endpoint 4227887 + 4782969 z. -/
def route279 : Chain :=
  ⟨⟨133471378, 150994944⟩, 24, [], 24⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133471378 150994944 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 57990 (mod 65536): B = 133609618 (mod 150994944), clock 24, endpoint 12696797 + 14348907 z. -/
def route280 : Chain :=
  ⟨⟨133609618, 150994944⟩, 24, [], 24⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133609618 150994944 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 58067 (mod 65536): B = 133787026 (mod 150994944), clock 24, endpoint 4237886 + 4782969 z. -/
def route281 : Chain :=
  ⟨⟨133787026, 150994944⟩, 24, [], 24⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133787026 150994944 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 58222 (mod 65536): B = 134144146 (mod 150994944), clock 24, endpoint 4249199 + 4782969 z. -/
def route282 : Chain :=
  ⟨⟨134144146, 150994944⟩, 24, [], 24⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134144146 150994944 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 58462 (mod 65536): B = 134697106 (mod 150994944), clock 24, endpoint 38400419 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨134697106, 150994944⟩, 24, [], 24⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134697106 150994944 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 58675 (mod 65536): B = 135187858 (mod 150994944), clock 24, endpoint 1427420 + 1594323 z. -/
def route284 : Chain :=
  ⟨⟨135187858, 150994944⟩, 24, [], 24⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135187858 150994944 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 58754 (mod 65536): B = 135369874 (mod 150994944), clock 24, endpoint 4288025 + 4782969 z. -/
def route285 : Chain :=
  ⟨⟨135369874, 150994944⟩, 24, [], 24⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135369874 150994944 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 58968 (mod 65536): B = 135862930 (mod 150994944), clock 24, endpoint 1434548 + 1594323 z. -/
def route286 : Chain :=
  ⟨⟨135862930, 150994944⟩, 24, [], 24⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135862930 150994944 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 59318 (mod 65536): B = 136669330 (mod 150994944), clock 24, endpoint 12987560 + 14348907 z. -/
def route287 : Chain :=
  ⟨⟨136669330, 150994944⟩, 24, [], 24⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136669330 150994944 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 59350 (mod 65536): B = 136743058 (mod 150994944), clock 24, endpoint 4331522 + 4782969 z. -/
def route288 : Chain :=
  ⟨⟨136743058, 150994944⟩, 24, [], 24⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136743058 150994944 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 59542 (mod 65536): B = 137185426 (mod 150994944), clock 24, endpoint 4345535 + 4782969 z. -/
def route289 : Chain :=
  ⟨⟨137185426, 150994944⟩, 24, [], 24⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137185426 150994944 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 59798 (mod 65536): B = 137775250 (mod 150994944), clock 24, endpoint 4364219 + 4782969 z. -/
def route290 : Chain :=
  ⟨⟨137775250, 150994944⟩, 24, [], 24⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137775250 150994944 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 59978 (mod 65536): B = 138189970 (mod 150994944), clock 24, endpoint 13132064 + 14348907 z. -/
def route291 : Chain :=
  ⟨⟨138189970, 150994944⟩, 24, [], 24⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138189970 150994944 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 60074 (mod 65536): B = 138411154 (mod 150994944), clock 24, endpoint 4384361 + 4782969 z. -/
def route292 : Chain :=
  ⟨⟨138411154, 150994944⟩, 24, [], 24⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138411154 150994944 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 60102 (mod 65536): B = 138475666 (mod 150994944), clock 24, endpoint 39477638 + 43046721 z. -/
def route293 : Chain :=
  ⟨⟨138475666, 150994944⟩, 24, [], 24⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138475666 150994944 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 60106 (mod 65536): B = 138484882 (mod 150994944), clock 24, endpoint 13160090 + 14348907 z. -/
def route294 : Chain :=
  ⟨⟨138484882, 150994944⟩, 24, [], 24⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138484882 150994944 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 60251 (mod 65536): B = 138818962 (mod 150994944), clock 24, endpoint 1465760 + 1594323 z. -/
def route295 : Chain :=
  ⟨⟨138818962, 150994944⟩, 24, [], 24⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138818962 150994944 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 60422 (mod 65536): B = 139212946 (mod 150994944), clock 24, endpoint 4409759 + 4782969 z. -/
def route296 : Chain :=
  ⟨⟨139212946, 150994944⟩, 24, [], 24⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139212946 150994944 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 60581 (mod 65536): B = 139579282 (mod 150994944), clock 24, endpoint 1473788 + 1594323 z. -/
def route297 : Chain :=
  ⟨⟨139579282, 150994944⟩, 24, [], 24⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139579282 150994944 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 60763 (mod 65536): B = 139998610 (mod 150994944), clock 24, endpoint 1478216 + 1594323 z. -/
def route298 : Chain :=
  ⟨⟨139998610, 150994944⟩, 24, [], 24⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139998610 150994944 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 60766 (mod 65536): B = 140005522 (mod 150994944), clock 24, endpoint 13304594 + 14348907 z. -/
def route299 : Chain :=
  ⟨⟨140005522, 150994944⟩, 24, [], 24⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140005522 150994944 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 61210 (mod 65536): B = 141028498 (mod 150994944), clock 24, endpoint 4467269 + 4782969 z. -/
def route300 : Chain :=
  ⟨⟨141028498, 150994944⟩, 24, [], 24⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141028498 150994944 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 61266 (mod 65536): B = 141157522 (mod 150994944), clock 24, endpoint 13414067 + 14348907 z. -/
def route301 : Chain :=
  ⟨⟨141157522, 150994944⟩, 24, [], 24⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141157522 150994944 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 61411 (mod 65536): B = 141491602 (mod 150994944), clock 24, endpoint 4481939 + 4782969 z. -/
def route302 : Chain :=
  ⟨⟨141491602, 150994944⟩, 24, [], 24⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141491602 150994944 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 61475 (mod 65536): B = 141639058 (mod 150994944), clock 24, endpoint 4486610 + 4782969 z. -/
def route303 : Chain :=
  ⟨⟨141639058, 150994944⟩, 24, [], 24⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141639058 150994944 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 61768 (mod 65536): B = 142314130 (mod 150994944), clock 24, endpoint 4507994 + 4782969 z. -/
def route304 : Chain :=
  ⟨⟨142314130, 150994944⟩, 24, [], 24⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142314130 150994944 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 62278 (mod 65536): B = 143489170 (mod 150994944), clock 24, endpoint 122720771 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨143489170, 150994944⟩, 24, [], 24⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143489170 150994944 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 62310 (mod 65536): B = 143562898 (mod 150994944), clock 24, endpoint 40927943 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨143562898, 150994944⟩, 24, [], 24⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143562898 150994944 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 62374 (mod 65536): B = 143710354 (mod 150994944), clock 24, endpoint 40969982 + 43046721 z. -/
def route307 : Chain :=
  ⟨⟨143710354, 150994944⟩, 24, [], 24⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143710354 150994944 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 62456 (mod 65536): B = 143899282 (mod 150994944), clock 24, endpoint 4558205 + 4782969 z. -/
def route308 : Chain :=
  ⟨⟨143899282, 150994944⟩, 24, [], 24⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143899282 150994944 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 62514 (mod 65536): B = 144032914 (mod 150994944), clock 24, endpoint 1520813 + 1594323 z. -/
def route309 : Chain :=
  ⟨⟨144032914, 150994944⟩, 24, [], 24⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144032914 150994944 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 62974 (mod 65536): B = 145092754 (mod 150994944), clock 24, endpoint 13788029 + 14348907 z. -/
def route310 : Chain :=
  ⟨⟨145092754, 150994944⟩, 24, [], 24⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145092754 150994944 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 62975 (mod 65536): B = 145095058 (mod 150994944), clock 24, endpoint 4596083 + 4782969 z. -/
def route311 : Chain :=
  ⟨⟨145095058, 150994944⟩, 24, [], 24⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145095058 150994944 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 63258 (mod 65536): B = 145747090 (mod 150994944), clock 24, endpoint 13850210 + 14348907 z. -/
def route312 : Chain :=
  ⟨⟨145747090, 150994944⟩, 24, [], 24⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145747090 150994944 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 63696 (mod 65536): B = 146756242 (mod 150994944), clock 24, endpoint 1549568 + 1594323 z. -/
def route313 : Chain :=
  ⟨⟨146756242, 150994944⟩, 24, [], 24⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146756242 150994944 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 64261 (mod 65536): B = 148058002 (mod 150994944), clock 24, endpoint 4689938 + 4782969 z. -/
def route314 : Chain :=
  ⟨⟨148058002, 150994944⟩, 24, [], 24⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148058002 150994944 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 64504 (mod 65536): B = 148617874 (mod 150994944), clock 24, endpoint 14123018 + 14348907 z. -/
def route315 : Chain :=
  ⟨⟨148617874, 150994944⟩, 24, [], 24⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148617874 150994944 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 64550 (mod 65536): B = 148723858 (mod 150994944), clock 24, endpoint 14133089 + 14348907 z. -/
def route316 : Chain :=
  ⟨⟨148723858, 150994944⟩, 24, [], 24⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148723858 150994944 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 64664 (mod 65536): B = 148986514 (mod 150994944), clock 24, endpoint 4719350 + 4782969 z. -/
def route317 : Chain :=
  ⟨⟨148986514, 150994944⟩, 24, [], 24⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148986514 150994944 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 64834 (mod 65536): B = 149378194 (mod 150994944), clock 24, endpoint 127757432 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨149378194, 150994944⟩, 24, [], 24⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149378194 150994944 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 64856 (mod 65536): B = 149428882 (mod 150994944), clock 24, endpoint 4733363 + 4782969 z. -/
def route319 : Chain :=
  ⟨⟨149428882, 150994944⟩, 24, [], 24⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149428882 150994944 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 65112 (mod 65536): B = 150018706 (mod 150994944), clock 24, endpoint 4752047 + 4782969 z. -/
def route320 : Chain :=
  ⟨⟨150018706, 150994944⟩, 24, [], 24⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150018706 150994944 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 65512 (mod 65536): B = 150940306 (mod 150994944), clock 24, endpoint 14343716 + 14348907 z. -/
def route321 : Chain :=
  ⟨⟨150940306, 150994944⟩, 24, [], 24⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150940306 150994944 :=
  path (face J) hinv route321 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow2Depth16
