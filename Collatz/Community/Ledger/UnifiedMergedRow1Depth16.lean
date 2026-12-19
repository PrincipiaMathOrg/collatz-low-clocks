import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 16: 222 merged classes

Row (2,1) is `B = 82 + 1152 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow1, UnifiedMergedRow1Depth13, UnifiedMergedRow1Depth14,
UnifiedMergedRow1Depth15); these are the minimal equal-clock merged
classes at depth 16:
n = 326, 440, 1007, 1641, 1800, 1815, 2189, 2194, 2195, 2306, 2360, 2424, 2823, 3285, 3349, 3891, 3950, 4063, 4234, 4472, 4687, 4999, 5246, 5874, 5983, 6391, 6489, 6494, 6735, 8297, 8439, 8471, 8535, 8877, 9134, 9543, 9607, 9938, 10791, 11027, 11091, 11655, 12947, 13112, 13189, 13735, 13954, 14142, 14463, 14814, 15021, 15315, 15480, 15762, 15874, 15998, 16782, 17011, 17363, 17491, 17743, 18487, 19666, 19759, 20006, 20229, 20318, 20631, 20805, 21987, 22054, 22342, 22663, 23280, 23423, 23575, 23790, 23909, 23911, 24303, 24367, 25006, 26232, 26415, 26566, 26622, 26626, 26739, 26846, 27311, 27694, 27863, 28211, 28539, 29279, 30135, 30199, 30296, 30350, 31028, 31315, 31542, 31559, 32231, 32302, 32645, 32837, 33263, 33415, 33477, 33751, 34254, 34258, 34455, 34522, 34846, 35678, 36479, 36570, 36629, 36695, 36856, 37422, 37423, 37534, 37735, 39091, 39365, 39442, 39621, 39759, 40190, 40703, 41102, 41270, 41381, 41944, 41957, 42142, 42563, 42737, 42751, 42879, 43864, 43983, 44039, 44211, 44263, 44785, 45166, 45450, 46131, 46255, 46319, 46661, 46696, 47090, 47262, 47671, 47768, 48051, 48175, 48959, 49815, 50067, 50424, 50543, 50942, 50990, 52182, 52263, 52571, 52591, 52719, 52805, 52806, 53044, 53095, 53118, 53136, 53599, 54098, 54328, 54611, 54616, 54675, 54854, 54894, 54951, 55314, 56279, 56424, 56549, 56703, 56709, 56723, 57607, 57619, 57662, 57726, 58002, 58687, 58803, 58910, 59018, 59559, 59589, 59774, 60658, 60771, 61061, 61176, 61854, 62610, 62922, 63205, 63352, 63571, 64451, 64562, 64679, 65303 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 23, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 222/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from mali's
largest paid row-1 class `n = 121 (mod 512)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 326 (mod 65536): B = 375634 (mod 75497472), clock 23, endpoint 23798 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨375634, 75497472⟩, 23, [], 23⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 375634 75497472 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 440 (mod 65536): B = 506962 (mod 75497472), clock 23, endpoint 96353 + 14348907 z. -/
def route1 : Chain :=
  ⟨⟨506962, 75497472⟩, 23, [], 23⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 506962 75497472 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1007 (mod 65536): B = 1160146 (mod 75497472), clock 23, endpoint 24500 + 1594323 z. -/
def route2 : Chain :=
  ⟨⟨1160146, 75497472⟩, 23, [], 23⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160146 75497472 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1641 (mod 65536): B = 1890514 (mod 75497472), clock 23, endpoint 359309 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨1890514, 75497472⟩, 23, [], 23⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1890514 75497472 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1800 (mod 65536): B = 2073682 (mod 75497472), clock 23, endpoint 394121 + 14348907 z. -/
def route4 : Chain :=
  ⟨⟨2073682, 75497472⟩, 23, [], 23⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2073682 75497472 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1815 (mod 65536): B = 2090962 (mod 75497472), clock 23, endpoint 397406 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨2090962, 75497472⟩, 23, [], 23⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2090962 75497472 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2189 (mod 65536): B = 2521810 (mod 75497472), clock 23, endpoint 53255 + 1594323 z. -/
def route6 : Chain :=
  ⟨⟨2521810, 75497472⟩, 23, [], 23⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2521810 75497472 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2194 (mod 65536): B = 2527570 (mod 75497472), clock 23, endpoint 480386 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨2527570, 75497472⟩, 23, [], 23⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2527570 75497472 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2195 (mod 65536): B = 2528722 (mod 75497472), clock 23, endpoint 160202 + 4782969 z. -/
def route8 : Chain :=
  ⟨⟨2528722, 75497472⟩, 23, [], 23⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2528722 75497472 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2306 (mod 65536): B = 2656594 (mod 75497472), clock 23, endpoint 504908 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨2656594, 75497472⟩, 23, [], 23⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2656594 75497472 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2360 (mod 65536): B = 2718802 (mod 75497472), clock 23, endpoint 172244 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨2718802, 75497472⟩, 23, [], 23⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2718802 75497472 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2424 (mod 65536): B = 2792530 (mod 75497472), clock 23, endpoint 176915 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨2792530, 75497472⟩, 23, [], 23⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2792530 75497472 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2823 (mod 65536): B = 3252178 (mod 75497472), clock 23, endpoint 618104 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨3252178, 75497472⟩, 23, [], 23⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3252178 75497472 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3285 (mod 65536): B = 3784402 (mod 75497472), clock 23, endpoint 239753 + 4782969 z. -/
def route13 : Chain :=
  ⟨⟨3784402, 75497472⟩, 23, [], 23⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3784402 75497472 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3349 (mod 65536): B = 3858130 (mod 75497472), clock 23, endpoint 244424 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨3858130, 75497472⟩, 23, [], 23⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3858130 75497472 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3891 (mod 65536): B = 4482514 (mod 75497472), clock 23, endpoint 851939 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨4482514, 75497472⟩, 23, [], 23⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4482514 75497472 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3950 (mod 65536): B = 4550482 (mod 75497472), clock 23, endpoint 864857 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨4550482, 75497472⟩, 23, [], 23⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4550482 75497472 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4063 (mod 65536): B = 4680658 (mod 75497472), clock 23, endpoint 889598 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨4680658, 75497472⟩, 23, [], 23⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4680658 75497472 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4234 (mod 65536): B = 4877650 (mod 75497472), clock 23, endpoint 927038 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨4877650, 75497472⟩, 23, [], 23⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4877650 75497472 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4472 (mod 65536): B = 5151826 (mod 75497472), clock 23, endpoint 979148 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨5151826, 75497472⟩, 23, [], 23⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5151826 75497472 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4687 (mod 65536): B = 5399506 (mod 75497472), clock 23, endpoint 342074 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨5399506, 75497472⟩, 23, [], 23⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5399506 75497472 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4999 (mod 65536): B = 5758930 (mod 75497472), clock 23, endpoint 3283598 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨5758930, 75497472⟩, 23, [], 23⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5758930 75497472 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5246 (mod 65536): B = 6043474 (mod 75497472), clock 23, endpoint 382871 + 4782969 z. -/
def route22 : Chain :=
  ⟨⟨6043474, 75497472⟩, 23, [], 23⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6043474 75497472 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5874 (mod 65536): B = 6766930 (mod 75497472), clock 23, endpoint 1286111 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨6766930, 75497472⟩, 23, [], 23⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6766930 75497472 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5983 (mod 65536): B = 6892498 (mod 75497472), clock 23, endpoint 1309976 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨6892498, 75497472⟩, 23, [], 23⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6892498 75497472 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6391 (mod 65536): B = 7362514 (mod 75497472), clock 23, endpoint 466436 + 4782969 z. -/
def route25 : Chain :=
  ⟨⟨7362514, 75497472⟩, 23, [], 23⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7362514 75497472 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6489 (mod 65536): B = 7475410 (mod 75497472), clock 23, endpoint 473588 + 4782969 z. -/
def route26 : Chain :=
  ⟨⟨7475410, 75497472⟩, 23, [], 23⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7475410 75497472 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6494 (mod 65536): B = 7481170 (mod 75497472), clock 23, endpoint 1421858 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨7481170, 75497472⟩, 23, [], 23⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7481170 75497472 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6735 (mod 65536): B = 7758802 (mod 75497472), clock 23, endpoint 1474625 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨7758802, 75497472⟩, 23, [], 23⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7758802 75497472 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 8297 (mod 65536): B = 9558226 (mod 75497472), clock 23, endpoint 605540 + 4782969 z. -/
def route29 : Chain :=
  ⟨⟨9558226, 75497472⟩, 23, [], 23⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9558226 75497472 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 8439 (mod 65536): B = 9721810 (mod 75497472), clock 23, endpoint 1847711 + 14348907 z. -/
def route30 : Chain :=
  ⟨⟨9721810, 75497472⟩, 23, [], 23⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9721810 75497472 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 8471 (mod 65536): B = 9758674 (mod 75497472), clock 23, endpoint 618239 + 4782969 z. -/
def route31 : Chain :=
  ⟨⟨9758674, 75497472⟩, 23, [], 23⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9758674 75497472 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 8535 (mod 65536): B = 9832402 (mod 75497472), clock 23, endpoint 622910 + 4782969 z. -/
def route32 : Chain :=
  ⟨⟨9832402, 75497472⟩, 23, [], 23⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9832402 75497472 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8877 (mod 65536): B = 10226386 (mod 75497472), clock 23, endpoint 215957 + 1594323 z. -/
def route33 : Chain :=
  ⟨⟨10226386, 75497472⟩, 23, [], 23⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10226386 75497472 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 9134 (mod 65536): B = 10522450 (mod 75497472), clock 23, endpoint 5999633 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨10522450, 75497472⟩, 23, [], 23⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10522450 75497472 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 9543 (mod 65536): B = 10993618 (mod 75497472), clock 23, endpoint 696476 + 4782969 z. -/
def route35 : Chain :=
  ⟨⟨10993618, 75497472⟩, 23, [], 23⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10993618 75497472 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 9607 (mod 65536): B = 11067346 (mod 75497472), clock 23, endpoint 701147 + 4782969 z. -/
def route36 : Chain :=
  ⟨⟨11067346, 75497472⟩, 23, [], 23⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11067346 75497472 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 9938 (mod 65536): B = 11448658 (mod 75497472), clock 23, endpoint 2175911 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨11448658, 75497472⟩, 23, [], 23⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11448658 75497472 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 10791 (mod 65536): B = 12431314 (mod 75497472), clock 23, endpoint 2362673 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨12431314, 75497472⟩, 23, [], 23⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12431314 75497472 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 11027 (mod 65536): B = 12703186 (mod 75497472), clock 23, endpoint 804782 + 4782969 z. -/
def route39 : Chain :=
  ⟨⟨12703186, 75497472⟩, 23, [], 23⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12703186 75497472 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 11091 (mod 65536): B = 12776914 (mod 75497472), clock 23, endpoint 809453 + 4782969 z. -/
def route40 : Chain :=
  ⟨⟨12776914, 75497472⟩, 23, [], 23⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12776914 75497472 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 11655 (mod 65536): B = 13426642 (mod 75497472), clock 23, endpoint 2551844 + 14348907 z. -/
def route41 : Chain :=
  ⟨⟨13426642, 75497472⟩, 23, [], 23⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13426642 75497472 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 12947 (mod 65536): B = 14915026 (mod 75497472), clock 23, endpoint 2834723 + 14348907 z. -/
def route42 : Chain :=
  ⟨⟨14915026, 75497472⟩, 23, [], 23⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14915026 75497472 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 13112 (mod 65536): B = 15105106 (mod 75497472), clock 23, endpoint 2870849 + 14348907 z. -/
def route43 : Chain :=
  ⟨⟨15105106, 75497472⟩, 23, [], 23⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15105106 75497472 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 13189 (mod 65536): B = 15193810 (mod 75497472), clock 23, endpoint 962570 + 4782969 z. -/
def route44 : Chain :=
  ⟨⟨15193810, 75497472⟩, 23, [], 23⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15193810 75497472 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 13735 (mod 65536): B = 15822802 (mod 75497472), clock 23, endpoint 3007253 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨15822802, 75497472⟩, 23, [], 23⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15822802 75497472 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 13954 (mod 65536): B = 16075090 (mod 75497472), clock 23, endpoint 3055202 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨16075090, 75497472⟩, 23, [], 23⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16075090 75497472 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 14142 (mod 65536): B = 16291666 (mod 75497472), clock 23, endpoint 1032122 + 4782969 z. -/
def route47 : Chain :=
  ⟨⟨16291666, 75497472⟩, 23, [], 23⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16291666 75497472 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 14463 (mod 65536): B = 16661458 (mod 75497472), clock 23, endpoint 1055549 + 4782969 z. -/
def route48 : Chain :=
  ⟨⟨16661458, 75497472⟩, 23, [], 23⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16661458 75497472 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 14814 (mod 65536): B = 17065810 (mod 75497472), clock 23, endpoint 360389 + 1594323 z. -/
def route49 : Chain :=
  ⟨⟨17065810, 75497472⟩, 23, [], 23⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17065810 75497472 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 15021 (mod 65536): B = 17304274 (mod 75497472), clock 23, endpoint 1096274 + 4782969 z. -/
def route50 : Chain :=
  ⟨⟨17304274, 75497472⟩, 23, [], 23⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17304274 75497472 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 15315 (mod 65536): B = 17642962 (mod 75497472), clock 23, endpoint 1117730 + 4782969 z. -/
def route51 : Chain :=
  ⟨⟨17642962, 75497472⟩, 23, [], 23⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17642962 75497472 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 15480 (mod 65536): B = 17833042 (mod 75497472), clock 23, endpoint 1129772 + 4782969 z. -/
def route52 : Chain :=
  ⟨⟨17833042, 75497472⟩, 23, [], 23⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17833042 75497472 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 15762 (mod 65536): B = 18157906 (mod 75497472), clock 23, endpoint 3451058 + 14348907 z. -/
def route53 : Chain :=
  ⟨⟨18157906, 75497472⟩, 23, [], 23⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18157906 75497472 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 15874 (mod 65536): B = 18286930 (mod 75497472), clock 23, endpoint 1158527 + 4782969 z. -/
def route54 : Chain :=
  ⟨⟨18286930, 75497472⟩, 23, [], 23⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18286930 75497472 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 15998 (mod 65536): B = 18429778 (mod 75497472), clock 23, endpoint 3502730 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨18429778, 75497472⟩, 23, [], 23⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18429778 75497472 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 16782 (mod 65536): B = 19332946 (mod 75497472), clock 23, endpoint 3674384 + 14348907 z. -/
def route56 : Chain :=
  ⟨⟨19332946, 75497472⟩, 23, [], 23⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19332946 75497472 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 17011 (mod 65536): B = 19596754 (mod 75497472), clock 23, endpoint 3724523 + 14348907 z. -/
def route57 : Chain :=
  ⟨⟨19596754, 75497472⟩, 23, [], 23⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19596754 75497472 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 17363 (mod 65536): B = 20002258 (mod 75497472), clock 23, endpoint 3801593 + 14348907 z. -/
def route58 : Chain :=
  ⟨⟨20002258, 75497472⟩, 23, [], 23⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20002258 75497472 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 17491 (mod 65536): B = 20149714 (mod 75497472), clock 23, endpoint 3829619 + 14348907 z. -/
def route59 : Chain :=
  ⟨⟨20149714, 75497472⟩, 23, [], 23⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20149714 75497472 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 17743 (mod 65536): B = 20440018 (mod 75497472), clock 23, endpoint 1294931 + 4782969 z. -/
def route60 : Chain :=
  ⟨⟨20440018, 75497472⟩, 23, [], 23⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20440018 75497472 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 18487 (mod 65536): B = 21297106 (mod 75497472), clock 23, endpoint 4047689 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨21297106, 75497472⟩, 23, [], 23⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21297106 75497472 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 19666 (mod 65536): B = 22655314 (mod 75497472), clock 23, endpoint 4305827 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨22655314, 75497472⟩, 23, [], 23⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22655314 75497472 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 19759 (mod 65536): B = 22762450 (mod 75497472), clock 23, endpoint 12978569 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨22762450, 75497472⟩, 23, [], 23⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22762450 75497472 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 20006 (mod 65536): B = 23046994 (mod 75497472), clock 23, endpoint 1460090 + 4782969 z. -/
def route64 : Chain :=
  ⟨⟨23046994, 75497472⟩, 23, [], 23⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23046994 75497472 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 20229 (mod 65536): B = 23303890 (mod 75497472), clock 23, endpoint 492122 + 1594323 z. -/
def route65 : Chain :=
  ⟨⟨23303890, 75497472⟩, 23, [], 23⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23303890 75497472 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 20318 (mod 65536): B = 23406418 (mod 75497472), clock 23, endpoint 13345742 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨23406418, 75497472⟩, 23, [], 23⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23406418 75497472 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 20631 (mod 65536): B = 23766994 (mod 75497472), clock 23, endpoint 4517111 + 14348907 z. -/
def route67 : Chain :=
  ⟨⟨23766994, 75497472⟩, 23, [], 23⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23766994 75497472 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 20805 (mod 65536): B = 23967442 (mod 75497472), clock 23, endpoint 506135 + 1594323 z. -/
def route68 : Chain :=
  ⟨⟨23967442, 75497472⟩, 23, [], 23⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23967442 75497472 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 21987 (mod 65536): B = 25329106 (mod 75497472), clock 23, endpoint 534890 + 1594323 z. -/
def route69 : Chain :=
  ⟨⟨25329106, 75497472⟩, 23, [], 23⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25329106 75497472 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 22054 (mod 65536): B = 25406290 (mod 75497472), clock 23, endpoint 4828673 + 14348907 z. -/
def route70 : Chain :=
  ⟨⟨25406290, 75497472⟩, 23, [], 23⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25406290 75497472 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 22342 (mod 65536): B = 25738066 (mod 75497472), clock 23, endpoint 1630577 + 4782969 z. -/
def route71 : Chain :=
  ⟨⟨25738066, 75497472⟩, 23, [], 23⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25738066 75497472 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 22663 (mod 65536): B = 26107858 (mod 75497472), clock 23, endpoint 1654004 + 4782969 z. -/
def route72 : Chain :=
  ⟨⟨26107858, 75497472⟩, 23, [], 23⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26107858 75497472 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 23280 (mod 65536): B = 26818642 (mod 75497472), clock 23, endpoint 566345 + 1594323 z. -/
def route73 : Chain :=
  ⟨⟨26818642, 75497472⟩, 23, [], 23⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26818642 75497472 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 23423 (mod 65536): B = 26983378 (mod 75497472), clock 23, endpoint 1709471 + 4782969 z. -/
def route74 : Chain :=
  ⟨⟨26983378, 75497472⟩, 23, [], 23⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26983378 75497472 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 23575 (mod 65536): B = 27158482 (mod 75497472), clock 23, endpoint 5161691 + 14348907 z. -/
def route75 : Chain :=
  ⟨⟨27158482, 75497472⟩, 23, [], 23⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27158482 75497472 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 23790 (mod 65536): B = 27406162 (mod 75497472), clock 23, endpoint 1736255 + 4782969 z. -/
def route76 : Chain :=
  ⟨⟨27406162, 75497472⟩, 23, [], 23⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27406162 75497472 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 23909 (mod 65536): B = 27543250 (mod 75497472), clock 23, endpoint 1744940 + 4782969 z. -/
def route77 : Chain :=
  ⟨⟨27543250, 75497472⟩, 23, [], 23⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27543250 75497472 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 23911 (mod 65536): B = 27545554 (mod 75497472), clock 23, endpoint 5235257 + 14348907 z. -/
def route78 : Chain :=
  ⟨⟨27545554, 75497472⟩, 23, [], 23⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27545554 75497472 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 24303 (mod 65536): B = 27997138 (mod 75497472), clock 23, endpoint 1773695 + 4782969 z. -/
def route79 : Chain :=
  ⟨⟨27997138, 75497472⟩, 23, [], 23⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27997138 75497472 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 24367 (mod 65536): B = 28070866 (mod 75497472), clock 23, endpoint 1778366 + 4782969 z. -/
def route80 : Chain :=
  ⟨⟨28070866, 75497472⟩, 23, [], 23⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28070866 75497472 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 25006 (mod 65536): B = 28806994 (mod 75497472), clock 23, endpoint 16425011 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨28806994, 75497472⟩, 23, [], 23⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28806994 75497472 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 26232 (mod 65536): B = 30219346 (mod 75497472), clock 23, endpoint 5743433 + 14348907 z. -/
def route82 : Chain :=
  ⟨⟨30219346, 75497472⟩, 23, [], 23⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30219346 75497472 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 26415 (mod 65536): B = 30430162 (mod 75497472), clock 23, endpoint 5783501 + 14348907 z. -/
def route83 : Chain :=
  ⟨⟨30430162, 75497472⟩, 23, [], 23⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30430162 75497472 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 26566 (mod 65536): B = 30604114 (mod 75497472), clock 23, endpoint 1938854 + 4782969 z. -/
def route84 : Chain :=
  ⟨⟨30604114, 75497472⟩, 23, [], 23⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30604114 75497472 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 26622 (mod 65536): B = 30668626 (mod 75497472), clock 23, endpoint 5828822 + 14348907 z. -/
def route85 : Chain :=
  ⟨⟨30668626, 75497472⟩, 23, [], 23⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30668626 75497472 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 26626 (mod 65536): B = 30673234 (mod 75497472), clock 23, endpoint 5829698 + 14348907 z. -/
def route86 : Chain :=
  ⟨⟨30673234, 75497472⟩, 23, [], 23⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30673234 75497472 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 26739 (mod 65536): B = 30803410 (mod 75497472), clock 23, endpoint 5854439 + 14348907 z. -/
def route87 : Chain :=
  ⟨⟨30803410, 75497472⟩, 23, [], 23⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30803410 75497472 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 26846 (mod 65536): B = 30926674 (mod 75497472), clock 23, endpoint 52900796 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨30926674, 75497472⟩, 23, [], 23⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30926674 75497472 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 27311 (mod 65536): B = 31462354 (mod 75497472), clock 23, endpoint 664409 + 1594323 z. -/
def route89 : Chain :=
  ⟨⟨31462354, 75497472⟩, 23, [], 23⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31462354 75497472 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 27694 (mod 65536): B = 31903570 (mod 75497472), clock 23, endpoint 6063533 + 14348907 z. -/
def route90 : Chain :=
  ⟨⟨31903570, 75497472⟩, 23, [], 23⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31903570 75497472 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 27863 (mod 65536): B = 32098258 (mod 75497472), clock 23, endpoint 54904817 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨32098258, 75497472⟩, 23, [], 23⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32098258 75497472 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 28211 (mod 65536): B = 32499154 (mod 75497472), clock 23, endpoint 6176729 + 14348907 z. -/
def route92 : Chain :=
  ⟨⟨32499154, 75497472⟩, 23, [], 23⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32499154 75497472 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 28539 (mod 65536): B = 32877010 (mod 75497472), clock 23, endpoint 231428 + 531441 z. -/
def route93 : Chain :=
  ⟨⟨32877010, 75497472⟩, 23, [], 23⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32877010 75497472 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 29279 (mod 65536): B = 33729490 (mod 75497472), clock 23, endpoint 6410564 + 14348907 z. -/
def route94 : Chain :=
  ⟨⟨33729490, 75497472⟩, 23, [], 23⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33729490 75497472 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 30135 (mod 65536): B = 34715602 (mod 75497472), clock 23, endpoint 6597983 + 14348907 z. -/
def route95 : Chain :=
  ⟨⟨34715602, 75497472⟩, 23, [], 23⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34715602 75497472 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 30199 (mod 65536): B = 34789330 (mod 75497472), clock 23, endpoint 6611996 + 14348907 z. -/
def route96 : Chain :=
  ⟨⟨34789330, 75497472⟩, 23, [], 23⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34789330 75497472 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 30296 (mod 65536): B = 34901074 (mod 75497472), clock 23, endpoint 6633233 + 14348907 z. -/
def route97 : Chain :=
  ⟨⟨34901074, 75497472⟩, 23, [], 23⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34901074 75497472 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 30350 (mod 65536): B = 34963282 (mod 75497472), clock 23, endpoint 2215019 + 4782969 z. -/
def route98 : Chain :=
  ⟨⟨34963282, 75497472⟩, 23, [], 23⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34963282 75497472 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 31028 (mod 65536): B = 35744338 (mod 75497472), clock 23, endpoint 2264501 + 4782969 z. -/
def route99 : Chain :=
  ⟨⟨35744338, 75497472⟩, 23, [], 23⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35744338 75497472 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 31315 (mod 65536): B = 36074962 (mod 75497472), clock 23, endpoint 761816 + 1594323 z. -/
def route100 : Chain :=
  ⟨⟨36074962, 75497472⟩, 23, [], 23⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36074962 75497472 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 31542 (mod 65536): B = 36336466 (mod 75497472), clock 23, endpoint 6906041 + 14348907 z. -/
def route101 : Chain :=
  ⟨⟨36336466, 75497472⟩, 23, [], 23⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36336466 75497472 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 31559 (mod 65536): B = 36356050 (mod 75497472), clock 23, endpoint 2303255 + 4782969 z. -/
def route102 : Chain :=
  ⟨⟨36356050, 75497472⟩, 23, [], 23⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36356050 75497472 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 32231 (mod 65536): B = 37130194 (mod 75497472), clock 23, endpoint 784100 + 1594323 z. -/
def route103 : Chain :=
  ⟨⟨37130194, 75497472⟩, 23, [], 23⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37130194 75497472 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 32302 (mod 65536): B = 37211986 (mod 75497472), clock 23, endpoint 21217322 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨37211986, 75497472⟩, 23, [], 23⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37211986 75497472 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 32645 (mod 65536): B = 37607122 (mod 75497472), clock 23, endpoint 7147541 + 14348907 z. -/
def route105 : Chain :=
  ⟨⟨37607122, 75497472⟩, 23, [], 23⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37607122 75497472 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 32837 (mod 65536): B = 37828306 (mod 75497472), clock 23, endpoint 7189580 + 14348907 z. -/
def route106 : Chain :=
  ⟨⟨37828306, 75497472⟩, 23, [], 23⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37828306 75497472 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 33263 (mod 65536): B = 38319058 (mod 75497472), clock 23, endpoint 2427617 + 4782969 z. -/
def route107 : Chain :=
  ⟨⟨38319058, 75497472⟩, 23, [], 23⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38319058 75497472 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 33415 (mod 65536): B = 38494162 (mod 75497472), clock 23, endpoint 7316129 + 14348907 z. -/
def route108 : Chain :=
  ⟨⟨38494162, 75497472⟩, 23, [], 23⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38494162 75497472 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 33477 (mod 65536): B = 38565586 (mod 75497472), clock 23, endpoint 814412 + 1594323 z. -/
def route109 : Chain :=
  ⟨⟨38565586, 75497472⟩, 23, [], 23⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38565586 75497472 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 33751 (mod 65536): B = 38881234 (mod 75497472), clock 23, endpoint 7389695 + 14348907 z. -/
def route110 : Chain :=
  ⟨⟨38881234, 75497472⟩, 23, [], 23⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38881234 75497472 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 34254 (mod 65536): B = 39460690 (mod 75497472), clock 23, endpoint 7499825 + 14348907 z. -/
def route111 : Chain :=
  ⟨⟨39460690, 75497472⟩, 23, [], 23⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39460690 75497472 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 34258 (mod 65536): B = 39465298 (mod 75497472), clock 23, endpoint 7500701 + 14348907 z. -/
def route112 : Chain :=
  ⟨⟨39465298, 75497472⟩, 23, [], 23⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39465298 75497472 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 34455 (mod 65536): B = 39692242 (mod 75497472), clock 23, endpoint 22631501 + 43046721 z. -/
def route113 : Chain :=
  ⟨⟨39692242, 75497472⟩, 23, [], 23⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39692242 75497472 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 34522 (mod 65536): B = 39769426 (mod 75497472), clock 23, endpoint 22675508 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨39769426, 75497472⟩, 23, [], 23⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39769426 75497472 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 34846 (mod 65536): B = 40142674 (mod 75497472), clock 23, endpoint 22888325 + 43046721 z. -/
def route115 : Chain :=
  ⟨⟨40142674, 75497472⟩, 23, [], 23⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40142674 75497472 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 35678 (mod 65536): B = 41101138 (mod 75497472), clock 23, endpoint 7811606 + 14348907 z. -/
def route116 : Chain :=
  ⟨⟨41101138, 75497472⟩, 23, [], 23⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41101138 75497472 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 36479 (mod 65536): B = 42023890 (mod 75497472), clock 23, endpoint 2662328 + 4782969 z. -/
def route117 : Chain :=
  ⟨⟨42023890, 75497472⟩, 23, [], 23⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42023890 75497472 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 36570 (mod 65536): B = 42128722 (mod 75497472), clock 23, endpoint 8006906 + 14348907 z. -/
def route118 : Chain :=
  ⟨⟨42128722, 75497472⟩, 23, [], 23⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42128722 75497472 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 36629 (mod 65536): B = 42196690 (mod 75497472), clock 23, endpoint 891092 + 1594323 z. -/
def route119 : Chain :=
  ⟨⟨42196690, 75497472⟩, 23, [], 23⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42196690 75497472 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 36695 (mod 65536): B = 42272722 (mod 75497472), clock 23, endpoint 8034275 + 14348907 z. -/
def route120 : Chain :=
  ⟨⟨42272722, 75497472⟩, 23, [], 23⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42272722 75497472 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 36856 (mod 65536): B = 42458194 (mod 75497472), clock 23, endpoint 8069525 + 14348907 z. -/
def route121 : Chain :=
  ⟨⟨42458194, 75497472⟩, 23, [], 23⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42458194 75497472 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 37422 (mod 65536): B = 43110226 (mod 75497472), clock 23, endpoint 8193449 + 14348907 z. -/
def route122 : Chain :=
  ⟨⟨43110226, 75497472⟩, 23, [], 23⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43110226 75497472 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 37423 (mod 65536): B = 43111378 (mod 75497472), clock 23, endpoint 2731223 + 4782969 z. -/
def route123 : Chain :=
  ⟨⟨43111378, 75497472⟩, 23, [], 23⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43111378 75497472 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 37534 (mod 65536): B = 43239250 (mod 75497472), clock 23, endpoint 8217971 + 14348907 z. -/
def route124 : Chain :=
  ⟨⟨43239250, 75497472⟩, 23, [], 23⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43239250 75497472 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 37735 (mod 65536): B = 43470802 (mod 75497472), clock 23, endpoint 24785939 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨43470802, 75497472⟩, 23, [], 23⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43470802 75497472 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 39091 (mod 65536): B = 45032914 (mod 75497472), clock 23, endpoint 25676615 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨45032914, 75497472⟩, 23, [], 23⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45032914 75497472 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 39365 (mod 65536): B = 45348562 (mod 75497472), clock 23, endpoint 2872955 + 4782969 z. -/
def route127 : Chain :=
  ⟨⟨45348562, 75497472⟩, 23, [], 23⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45348562 75497472 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 39442 (mod 65536): B = 45437266 (mod 75497472), clock 23, endpoint 25907165 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨45437266, 75497472⟩, 23, [], 23⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45437266 75497472 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 39621 (mod 65536): B = 45643474 (mod 75497472), clock 23, endpoint 2891639 + 4782969 z. -/
def route129 : Chain :=
  ⟨⟨45643474, 75497472⟩, 23, [], 23⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45643474 75497472 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 39759 (mod 65536): B = 45802450 (mod 75497472), clock 23, endpoint 2901710 + 4782969 z. -/
def route130 : Chain :=
  ⟨⟨45802450, 75497472⟩, 23, [], 23⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45802450 75497472 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 40190 (mod 65536): B = 46298962 (mod 75497472), clock 23, endpoint 2933165 + 4782969 z. -/
def route131 : Chain :=
  ⟨⟨46298962, 75497472⟩, 23, [], 23⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46298962 75497472 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 40703 (mod 65536): B = 46889938 (mod 75497472), clock 23, endpoint 2970605 + 4782969 z. -/
def route132 : Chain :=
  ⟨⟨46889938, 75497472⟩, 23, [], 23⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46889938 75497472 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 41102 (mod 65536): B = 47349586 (mod 75497472), clock 23, endpoint 8999174 + 14348907 z. -/
def route133 : Chain :=
  ⟨⟨47349586, 75497472⟩, 23, [], 23⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47349586 75497472 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 41270 (mod 65536): B = 47543122 (mod 75497472), clock 23, endpoint 9035957 + 14348907 z. -/
def route134 : Chain :=
  ⟨⟨47543122, 75497472⟩, 23, [], 23⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47543122 75497472 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 41381 (mod 65536): B = 47670994 (mod 75497472), clock 23, endpoint 3020087 + 4782969 z. -/
def route135 : Chain :=
  ⟨⟨47670994, 75497472⟩, 23, [], 23⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47670994 75497472 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 41944 (mod 65536): B = 48319570 (mod 75497472), clock 23, endpoint 9183527 + 14348907 z. -/
def route136 : Chain :=
  ⟨⟨48319570, 75497472⟩, 23, [], 23⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48319570 75497472 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 41957 (mod 65536): B = 48334546 (mod 75497472), clock 23, endpoint 9186374 + 14348907 z. -/
def route137 : Chain :=
  ⟨⟨48334546, 75497472⟩, 23, [], 23⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48334546 75497472 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 42142 (mod 65536): B = 48547666 (mod 75497472), clock 23, endpoint 27680636 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨48547666, 75497472⟩, 23, [], 23⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48547666 75497472 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 42563 (mod 65536): B = 49032658 (mod 75497472), clock 23, endpoint 3106352 + 4782969 z. -/
def route139 : Chain :=
  ⟨⟨49032658, 75497472⟩, 23, [], 23⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49032658 75497472 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 42737 (mod 65536): B = 49233106 (mod 75497472), clock 23, endpoint 3119051 + 4782969 z. -/
def route140 : Chain :=
  ⟨⟨49233106, 75497472⟩, 23, [], 23⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49233106 75497472 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 42751 (mod 65536): B = 49249234 (mod 75497472), clock 23, endpoint 9360218 + 14348907 z. -/
def route141 : Chain :=
  ⟨⟨49249234, 75497472⟩, 23, [], 23⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49249234 75497472 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 42879 (mod 65536): B = 49396690 (mod 75497472), clock 23, endpoint 9388244 + 14348907 z. -/
def route142 : Chain :=
  ⟨⟨49396690, 75497472⟩, 23, [], 23⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49396690 75497472 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 43864 (mod 65536): B = 50531410 (mod 75497472), clock 23, endpoint 3201302 + 4782969 z. -/
def route143 : Chain :=
  ⟨⟨50531410, 75497472⟩, 23, [], 23⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50531410 75497472 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 43983 (mod 65536): B = 50668498 (mod 75497472), clock 23, endpoint 3209987 + 4782969 z. -/
def route144 : Chain :=
  ⟨⟨50668498, 75497472⟩, 23, [], 23⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50668498 75497472 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 44039 (mod 65536): B = 50733010 (mod 75497472), clock 23, endpoint 9642221 + 14348907 z. -/
def route145 : Chain :=
  ⟨⟨50733010, 75497472⟩, 23, [], 23⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50733010 75497472 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 44211 (mod 65536): B = 50931154 (mod 75497472), clock 23, endpoint 9679880 + 14348907 z. -/
def route146 : Chain :=
  ⟨⟨50931154, 75497472⟩, 23, [], 23⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50931154 75497472 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 44263 (mod 65536): B = 50991058 (mod 75497472), clock 23, endpoint 87221387 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨50991058, 75497472⟩, 23, [], 23⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50991058 75497472 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 44785 (mod 65536): B = 51592402 (mod 75497472), clock 23, endpoint 9805556 + 14348907 z. -/
def route148 : Chain :=
  ⟨⟨51592402, 75497472⟩, 23, [], 23⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51592402 75497472 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 45166 (mod 65536): B = 52031314 (mod 75497472), clock 23, endpoint 9888974 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨52031314, 75497472⟩, 23, [], 23⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52031314 75497472 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 45450 (mod 65536): B = 52358482 (mod 75497472), clock 23, endpoint 9951155 + 14348907 z. -/
def route150 : Chain :=
  ⟨⟨52358482, 75497472⟩, 23, [], 23⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52358482 75497472 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 46131 (mod 65536): B = 53142994 (mod 75497472), clock 23, endpoint 10100258 + 14348907 z. -/
def route151 : Chain :=
  ⟨⟨53142994, 75497472⟩, 23, [], 23⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53142994 75497472 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 46255 (mod 65536): B = 53285842 (mod 75497472), clock 23, endpoint 3375803 + 4782969 z. -/
def route152 : Chain :=
  ⟨⟨53285842, 75497472⟩, 23, [], 23⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53285842 75497472 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 46319 (mod 65536): B = 53359570 (mod 75497472), clock 23, endpoint 3380474 + 4782969 z. -/
def route153 : Chain :=
  ⟨⟨53359570, 75497472⟩, 23, [], 23⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53359570 75497472 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 46661 (mod 65536): B = 53753554 (mod 75497472), clock 23, endpoint 1135145 + 1594323 z. -/
def route154 : Chain :=
  ⟨⟨53753554, 75497472⟩, 23, [], 23⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53753554 75497472 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 46696 (mod 65536): B = 53793874 (mod 75497472), clock 23, endpoint 10223963 + 14348907 z. -/
def route155 : Chain :=
  ⟨⟨53793874, 75497472⟩, 23, [], 23⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53793874 75497472 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 47090 (mod 65536): B = 54247762 (mod 75497472), clock 23, endpoint 10310228 + 14348907 z. -/
def route156 : Chain :=
  ⟨⟨54247762, 75497472⟩, 23, [], 23⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54247762 75497472 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 47262 (mod 65536): B = 54445906 (mod 75497472), clock 23, endpoint 10347887 + 14348907 z. -/
def route157 : Chain :=
  ⟨⟨54445906, 75497472⟩, 23, [], 23⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54445906 75497472 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 47671 (mod 65536): B = 54917074 (mod 75497472), clock 23, endpoint 10437437 + 14348907 z. -/
def route158 : Chain :=
  ⟨⟨54917074, 75497472⟩, 23, [], 23⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54917074 75497472 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 47768 (mod 65536): B = 55028818 (mod 75497472), clock 23, endpoint 10458674 + 14348907 z. -/
def route159 : Chain :=
  ⟨⟨55028818, 75497472⟩, 23, [], 23⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55028818 75497472 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 48051 (mod 65536): B = 55354834 (mod 75497472), clock 23, endpoint 3506879 + 4782969 z. -/
def route160 : Chain :=
  ⟨⟨55354834, 75497472⟩, 23, [], 23⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55354834 75497472 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 48175 (mod 65536): B = 55497682 (mod 75497472), clock 23, endpoint 10547786 + 14348907 z. -/
def route161 : Chain :=
  ⟨⟨55497682, 75497472⟩, 23, [], 23⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55497682 75497472 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 48959 (mod 65536): B = 56400850 (mod 75497472), clock 23, endpoint 10719440 + 14348907 z. -/
def route162 : Chain :=
  ⟨⟨56400850, 75497472⟩, 23, [], 23⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56400850 75497472 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 49815 (mod 65536): B = 57386962 (mod 75497472), clock 23, endpoint 10906859 + 14348907 z. -/
def route163 : Chain :=
  ⟨⟨57386962, 75497472⟩, 23, [], 23⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57386962 75497472 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 50067 (mod 65536): B = 57677266 (mod 75497472), clock 23, endpoint 32886101 + 43046721 z. -/
def route164 : Chain :=
  ⟨⟨57677266, 75497472⟩, 23, [], 23⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57677266 75497472 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 50424 (mod 65536): B = 58088530 (mod 75497472), clock 23, endpoint 3680066 + 4782969 z. -/
def route165 : Chain :=
  ⟨⟨58088530, 75497472⟩, 23, [], 23⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58088530 75497472 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 50543 (mod 65536): B = 58225618 (mod 75497472), clock 23, endpoint 3688751 + 4782969 z. -/
def route166 : Chain :=
  ⟨⟨58225618, 75497472⟩, 23, [], 23⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58225618 75497472 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 50942 (mod 65536): B = 58685266 (mod 75497472), clock 23, endpoint 11153612 + 14348907 z. -/
def route167 : Chain :=
  ⟨⟨58685266, 75497472⟩, 23, [], 23⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58685266 75497472 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 50990 (mod 65536): B = 58740562 (mod 75497472), clock 23, endpoint 11164121 + 14348907 z. -/
def route168 : Chain :=
  ⟨⟨58740562, 75497472⟩, 23, [], 23⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58740562 75497472 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 52182 (mod 65536): B = 60113746 (mod 75497472), clock 23, endpoint 11425106 + 14348907 z. -/
def route169 : Chain :=
  ⟨⟨60113746, 75497472⟩, 23, [], 23⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60113746 75497472 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 52263 (mod 65536): B = 60207058 (mod 75497472), clock 23, endpoint 34328522 + 43046721 z. -/
def route170 : Chain :=
  ⟨⟨60207058, 75497472⟩, 23, [], 23⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60207058 75497472 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 52571 (mod 65536): B = 60561874 (mod 75497472), clock 23, endpoint 1278920 + 1594323 z. -/
def route171 : Chain :=
  ⟨⟨60561874, 75497472⟩, 23, [], 23⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60561874 75497472 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 52591 (mod 65536): B = 60584914 (mod 75497472), clock 23, endpoint 11514656 + 14348907 z. -/
def route172 : Chain :=
  ⟨⟨60584914, 75497472⟩, 23, [], 23⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60584914 75497472 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 52719 (mod 65536): B = 60732370 (mod 75497472), clock 23, endpoint 11542682 + 14348907 z. -/
def route173 : Chain :=
  ⟨⟨60732370, 75497472⟩, 23, [], 23⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60732370 75497472 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 52805 (mod 65536): B = 60831442 (mod 75497472), clock 23, endpoint 3853838 + 4782969 z. -/
def route174 : Chain :=
  ⟨⟨60831442, 75497472⟩, 23, [], 23⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60831442 75497472 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 52806 (mod 65536): B = 60832594 (mod 75497472), clock 23, endpoint 3853910 + 4782969 z. -/
def route175 : Chain :=
  ⟨⟨60832594, 75497472⟩, 23, [], 23⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60832594 75497472 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 53044 (mod 65536): B = 61106770 (mod 75497472), clock 23, endpoint 3871280 + 4782969 z. -/
def route176 : Chain :=
  ⟨⟨61106770, 75497472⟩, 23, [], 23⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61106770 75497472 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 53095 (mod 65536): B = 61165522 (mod 75497472), clock 23, endpoint 11625005 + 14348907 z. -/
def route177 : Chain :=
  ⟨⟨61165522, 75497472⟩, 23, [], 23⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61165522 75497472 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 53118 (mod 65536): B = 61192018 (mod 75497472), clock 23, endpoint 34890122 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨61192018, 75497472⟩, 23, [], 23⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61192018 75497472 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 53136 (mod 65536): B = 61212754 (mod 75497472), clock 23, endpoint 3877994 + 4782969 z. -/
def route179 : Chain :=
  ⟨⟨61212754, 75497472⟩, 23, [], 23⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61212754 75497472 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 53599 (mod 65536): B = 61746130 (mod 75497472), clock 23, endpoint 11735354 + 14348907 z. -/
def route180 : Chain :=
  ⟨⟨61746130, 75497472⟩, 23, [], 23⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61746130 75497472 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 54098 (mod 65536): B = 62320978 (mod 75497472), clock 23, endpoint 3948203 + 4782969 z. -/
def route181 : Chain :=
  ⟨⟨62320978, 75497472⟩, 23, [], 23⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62320978 75497472 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 54328 (mod 65536): B = 62585938 (mod 75497472), clock 23, endpoint 11894966 + 14348907 z. -/
def route182 : Chain :=
  ⟨⟨62585938, 75497472⟩, 23, [], 23⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62585938 75497472 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 54611 (mod 65536): B = 62911954 (mod 75497472), clock 23, endpoint 3985643 + 4782969 z. -/
def route183 : Chain :=
  ⟨⟨62911954, 75497472⟩, 23, [], 23⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62911954 75497472 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 54616 (mod 65536): B = 62917714 (mod 75497472), clock 23, endpoint 11958023 + 14348907 z. -/
def route184 : Chain :=
  ⟨⟨62917714, 75497472⟩, 23, [], 23⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62917714 75497472 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 54675 (mod 65536): B = 62985682 (mod 75497472), clock 23, endpoint 3990314 + 4782969 z. -/
def route185 : Chain :=
  ⟨⟨62985682, 75497472⟩, 23, [], 23⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62985682 75497472 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 54854 (mod 65536): B = 63191890 (mod 75497472), clock 23, endpoint 12010133 + 14348907 z. -/
def route186 : Chain :=
  ⟨⟨63191890, 75497472⟩, 23, [], 23⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63191890 75497472 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 54894 (mod 65536): B = 63237970 (mod 75497472), clock 23, endpoint 12018890 + 14348907 z. -/
def route187 : Chain :=
  ⟨⟨63237970, 75497472⟩, 23, [], 23⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63237970 75497472 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 54951 (mod 65536): B = 63303634 (mod 75497472), clock 23, endpoint 12031370 + 14348907 z. -/
def route188 : Chain :=
  ⟨⟨63303634, 75497472⟩, 23, [], 23⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63303634 75497472 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 55314 (mod 65536): B = 63721810 (mod 75497472), clock 23, endpoint 36332543 + 43046721 z. -/
def route189 : Chain :=
  ⟨⟨63721810, 75497472⟩, 23, [], 23⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63721810 75497472 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 56279 (mod 65536): B = 64833490 (mod 75497472), clock 23, endpoint 36966395 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨64833490, 75497472⟩, 23, [], 23⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64833490 75497472 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 56424 (mod 65536): B = 65000530 (mod 75497472), clock 23, endpoint 12353879 + 14348907 z. -/
def route191 : Chain :=
  ⟨⟨65000530, 75497472⟩, 23, [], 23⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65000530 75497472 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 56549 (mod 65536): B = 65144530 (mod 75497472), clock 23, endpoint 12381248 + 14348907 z. -/
def route192 : Chain :=
  ⟨⟨65144530, 75497472⟩, 23, [], 23⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65144530 75497472 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 56703 (mod 65536): B = 65321938 (mod 75497472), clock 23, endpoint 1379441 + 1594323 z. -/
def route193 : Chain :=
  ⟨⟨65321938, 75497472⟩, 23, [], 23⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65321938 75497472 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 56709 (mod 65536): B = 65328850 (mod 75497472), clock 23, endpoint 4138760 + 4782969 z. -/
def route194 : Chain :=
  ⟨⟨65328850, 75497472⟩, 23, [], 23⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65328850 75497472 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 56723 (mod 65536): B = 65344978 (mod 75497472), clock 23, endpoint 12419345 + 14348907 z. -/
def route195 : Chain :=
  ⟨⟨65344978, 75497472⟩, 23, [], 23⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65344978 75497472 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 57607 (mod 65536): B = 66363346 (mod 75497472), clock 23, endpoint 4204298 + 4782969 z. -/
def route196 : Chain :=
  ⟨⟨66363346, 75497472⟩, 23, [], 23⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66363346 75497472 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 57619 (mod 65536): B = 66377170 (mod 75497472), clock 23, endpoint 1401725 + 1594323 z. -/
def route197 : Chain :=
  ⟨⟨66377170, 75497472⟩, 23, [], 23⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66377170 75497472 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 57662 (mod 65536): B = 66426706 (mod 75497472), clock 23, endpoint 4208312 + 4782969 z. -/
def route198 : Chain :=
  ⟨⟨66426706, 75497472⟩, 23, [], 23⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66426706 75497472 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 57726 (mod 65536): B = 66500434 (mod 75497472), clock 23, endpoint 4212983 + 4782969 z. -/
def route199 : Chain :=
  ⟨⟨66500434, 75497472⟩, 23, [], 23⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66500434 75497472 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 58002 (mod 65536): B = 66818386 (mod 75497472), clock 23, endpoint 12699377 + 14348907 z. -/
def route200 : Chain :=
  ⟨⟨66818386, 75497472⟩, 23, [], 23⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66818386 75497472 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 58687 (mod 65536): B = 67607506 (mod 75497472), clock 23, endpoint 12849356 + 14348907 z. -/
def route201 : Chain :=
  ⟨⟨67607506, 75497472⟩, 23, [], 23⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67607506 75497472 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 58803 (mod 65536): B = 67741138 (mod 75497472), clock 23, endpoint 12874754 + 14348907 z. -/
def route202 : Chain :=
  ⟨⟨67741138, 75497472⟩, 23, [], 23⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67741138 75497472 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 58910 (mod 65536): B = 67864402 (mod 75497472), clock 23, endpoint 12898181 + 14348907 z. -/
def route203 : Chain :=
  ⟨⟨67864402, 75497472⟩, 23, [], 23⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67864402 75497472 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 59018 (mod 65536): B = 67988818 (mod 75497472), clock 23, endpoint 4307276 + 4782969 z. -/
def route204 : Chain :=
  ⟨⟨67988818, 75497472⟩, 23, [], 23⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67988818 75497472 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 59559 (mod 65536): B = 68612050 (mod 75497472), clock 23, endpoint 39120833 + 43046721 z. -/
def route205 : Chain :=
  ⟨⟨68612050, 75497472⟩, 23, [], 23⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68612050 75497472 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 59589 (mod 65536): B = 68646610 (mod 75497472), clock 23, endpoint 1449650 + 1594323 z. -/
def route206 : Chain :=
  ⟨⟨68646610, 75497472⟩, 23, [], 23⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68646610 75497472 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 59774 (mod 65536): B = 68859730 (mod 75497472), clock 23, endpoint 13087352 + 14348907 z. -/
def route207 : Chain :=
  ⟨⟨68859730, 75497472⟩, 23, [], 23⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68859730 75497472 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 60658 (mod 65536): B = 69878098 (mod 75497472), clock 23, endpoint 4426967 + 4782969 z. -/
def route208 : Chain :=
  ⟨⟨69878098, 75497472⟩, 23, [], 23⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69878098 75497472 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 60771 (mod 65536): B = 70008274 (mod 75497472), clock 23, endpoint 1478405 + 1594323 z. -/
def route209 : Chain :=
  ⟨⟨70008274, 75497472⟩, 23, [], 23⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70008274 75497472 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 61061 (mod 65536): B = 70342354 (mod 75497472), clock 23, endpoint 4456379 + 4782969 z. -/
def route210 : Chain :=
  ⟨⟨70342354, 75497472⟩, 23, [], 23⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70342354 75497472 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 61176 (mod 65536): B = 70474834 (mod 75497472), clock 23, endpoint 13394315 + 14348907 z. -/
def route211 : Chain :=
  ⟨⟨70474834, 75497472⟩, 23, [], 23⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70474834 75497472 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 61854 (mod 65536): B = 71255890 (mod 75497472), clock 23, endpoint 13542761 + 14348907 z. -/
def route212 : Chain :=
  ⟨⟨71255890, 75497472⟩, 23, [], 23⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71255890 75497472 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 62610 (mod 65536): B = 72126802 (mod 75497472), clock 23, endpoint 41124854 + 43046721 z. -/
def route213 : Chain :=
  ⟨⟨72126802, 75497472⟩, 23, [], 23⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72126802 75497472 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 62922 (mod 65536): B = 72486226 (mod 75497472), clock 23, endpoint 13776596 + 14348907 z. -/
def route214 : Chain :=
  ⟨⟨72486226, 75497472⟩, 23, [], 23⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72486226 75497472 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 63205 (mod 65536): B = 72812242 (mod 75497472), clock 23, endpoint 4612853 + 4782969 z. -/
def route215 : Chain :=
  ⟨⟨72812242, 75497472⟩, 23, [], 23⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72812242 75497472 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 63352 (mod 65536): B = 72981586 (mod 75497472), clock 23, endpoint 41612231 + 43046721 z. -/
def route216 : Chain :=
  ⟨⟨72981586, 75497472⟩, 23, [], 23⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72981586 75497472 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 63571 (mod 65536): B = 73233874 (mod 75497472), clock 23, endpoint 4639565 + 4782969 z. -/
def route217 : Chain :=
  ⟨⟨73233874, 75497472⟩, 23, [], 23⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73233874 75497472 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 64451 (mod 65536): B = 74247634 (mod 75497472), clock 23, endpoint 4703789 + 4782969 z. -/
def route218 : Chain :=
  ⟨⟨74247634, 75497472⟩, 23, [], 23⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74247634 75497472 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 64562 (mod 65536): B = 74375506 (mod 75497472), clock 23, endpoint 14135669 + 14348907 z. -/
def route219 : Chain :=
  ⟨⟨74375506, 75497472⟩, 23, [], 23⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74375506 75497472 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 64679 (mod 65536): B = 74510290 (mod 75497472), clock 23, endpoint 14161286 + 14348907 z. -/
def route220 : Chain :=
  ⟨⟨74510290, 75497472⟩, 23, [], 23⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74510290 75497472 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 65303 (mod 65536): B = 75229138 (mod 75497472), clock 23, endpoint 4765970 + 4782969 z. -/
def route221 : Chain :=
  ⟨⟨75229138, 75497472⟩, 23, [], 23⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75229138 75497472 :=
  path (face J) hinv route221 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth16
