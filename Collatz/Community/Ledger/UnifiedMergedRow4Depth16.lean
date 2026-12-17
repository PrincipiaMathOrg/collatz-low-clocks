import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 16: 367 merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow4, UnifiedMergedRow4Depth12, UnifiedMergedRow4Depth13,
UnifiedMergedRow4Depth14, UnifiedMergedRow4Depth15); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 190, 271, 445, 1050, 1339, 2017, 2137, 2189, 2297, 2477, 2528, 2685, 2735, 2847, 3205, 3457, 3777, 3796, 3881, 3922, 4261, 4393, 4394, 4958, 5053, 5070, 5185, 5447, 5469, 5493, 5523, 5733, 5776, 5889, 5945, 5947, 6182, 6228, 6473, 6825, 7202, 7529, 7787, 7841, 8065, 8067, 8126, 8352, 8404, 8414, 9013, 9225, 9594, 9714, 9874, 9990, 10054, 10361, 10809, 10821, 11008, 11034, 11047, 11067, 11093, 11279, 11354, 11374, 11458, 11745, 11769, 11925, 11970, 12319, 12648, 12687, 12762, 12933, 13045, 13466, 13522, 13785, 13821, 14050, 14101, 14402, 14464, 14825, 14916, 14993, 15106, 15418, 15642, 15663, 15805, 16361, 16493, 16533, 16781, 16802, 16832, 16927, 16949, 17171, 17381, 17569, 17839, 17938, 18386, 18389, 18679, 19131, 19322, 19346, 19892, 19925, 19945, 20061, 20112, 20157, 20225, 20271, 20421, 20564, 20704, 21362, 21865, 21891, 22005, 22041, 22263, 22317, 22319, 22379, 22402, 22430, 22570, 22601, 22718, 22773, 23205, 23277, 23509, 23568, 23681, 23843, 23938, 24020, 24296, 24633, 25145, 25146, 25285, 25429, 25710, 26049, 26221, 26445, 26589, 27111, 27285, 27513, 27522, 27577, 27679, 27689, 27802, 28121, 28125, 28197, 28254, 28651, 28951, 29166, 29214, 29329, 29442, 29618, 29631, 29725, 29844, 29894, 29921, 30089, 30178, 30400, 30995, 31258, 31541, 31561, 31993, 32031, 32045, 32158, 32210, 32329, 32382, 32722, 32785, 33045, 33149, 33259, 33439, 33513, 33626, 34444, 34685, 34917, 35040, 35090, 35154, 35266, 35698, 35944, 36906, 37497, 37498, 37666, 37977, 37982, 38379, 38773, 39109, 39138, 39570, 39617, 39621, 39677, 39872, 39906, 39997, 40362, 40845, 41090, 41129, 41355, 41542, 41768, 41909, 42053, 42166, 42757, 43241, 43279, 43408, 43805, 44125, 44257, 44397, 45074, 45554, 45640, 45672, 45733, 46041, 46443, 46688, 46773, 46782, 47194, 47347, 47631, 47769, 47845, 48413, 48441, 48706, 48780, 49006, 49089, 49673, 49792, 50053, 50221, 50244, 50334, 50653, 50729, 50818, 51155, 51209, 51219, 51367, 51383, 51496, 51589, 51693, 51739, 51834, 52267, 52625, 52795, 53136, 53229, 53415, 53533, 53618, 54265, 55173, 55220, 55343, 55346, 55366, 55573, 55593, 55851, 55905, 55967, 55999, 56018, 56158, 56509, 56613, 56666, 56813, 57093, 57213, 57250, 57369, 57630, 58149, 58306, 58336, 58619, 58733, 58734, 58786, 59009, 59166, 59348, 59567, 59583, 59776, 59789, 59976, 60071, 60096, 60202, 61109, 61504, 61597, 61615, 61661, 61733, 61842, 61881, 62208, 62353, 62453, 62750, 62805, 62917, 62935, 63069, 63170, 63463, 63482, 63848, 64160, 64384, 64557, 64670, 64846, 64946, 65161, 65172, 65387 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 26, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 367/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from mali's
largest paid row-4 class `n = 239 (mod 256)` (the two further depth-16
minimal classes n = 20207, 42223 excluded as largest subclasses). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 190 (mod 65536): B = 1757458 (mod 603979776), clock 26, endpoint 41753 + 14348907 z. -/
def route0 : Chain :=
  ⟨⟨1757458, 603979776⟩, 26, [], 26⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1757458 603979776 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 271 (mod 65536): B = 2503954 (mod 603979776), clock 26, endpoint 178463 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨2503954, 603979776⟩, 26, [], 26⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2503954 603979776 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 445 (mod 65536): B = 4107538 (mod 603979776), clock 26, endpoint 292754 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨4107538, 603979776⟩, 26, [], 26⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4107538 603979776 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1050 (mod 65536): B = 9683218 (mod 603979776), clock 26, endpoint 2070422 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨9683218, 603979776⟩, 26, [], 26⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9683218 603979776 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1339 (mod 65536): B = 12346642 (mod 603979776), clock 26, endpoint 879968 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨12346642, 603979776⟩, 26, [], 26⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12346642 603979776 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2017 (mod 65536): B = 18595090 (mod 603979776), clock 26, endpoint 1325306 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨18595090, 603979776⟩, 26, [], 26⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18595090 603979776 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2137 (mod 65536): B = 19701010 (mod 603979776), clock 26, endpoint 4212380 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨19701010, 603979776⟩, 26, [], 26⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19701010 603979776 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2189 (mod 65536): B = 20180242 (mod 603979776), clock 26, endpoint 1438283 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨20180242, 603979776⟩, 26, [], 26⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20180242 603979776 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2297 (mod 65536): B = 21175570 (mod 603979776), clock 26, endpoint 13582991 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨21175570, 603979776⟩, 26, [], 26⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21175570 603979776 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2477 (mod 65536): B = 22834450 (mod 603979776), clock 26, endpoint 4882358 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨22834450, 603979776⟩, 26, [], 26⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22834450 603979776 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2528 (mod 65536): B = 23304466 (mod 603979776), clock 26, endpoint 1660952 + 43046721 z. -/
def route10 : Chain :=
  ⟨⟨23304466, 603979776⟩, 26, [], 26⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23304466 603979776 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2685 (mod 65536): B = 24751378 (mod 603979776), clock 26, endpoint 588026 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨24751378, 603979776⟩, 26, [], 26⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24751378 603979776 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2735 (mod 65536): B = 25212178 (mod 603979776), clock 26, endpoint 199658 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨25212178, 603979776⟩, 26, [], 26⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25212178 603979776 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 2847 (mod 65536): B = 26244370 (mod 603979776), clock 26, endpoint 623495 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨26244370, 603979776⟩, 26, [], 26⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26244370 603979776 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3205 (mod 65536): B = 29543698 (mod 603979776), clock 26, endpoint 2105633 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨29543698, 603979776⟩, 26, [], 26⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29543698 603979776 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3457 (mod 65536): B = 31866130 (mod 603979776), clock 26, endpoint 6813470 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨31866130, 603979776⟩, 26, [], 26⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31866130 603979776 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3777 (mod 65536): B = 34815250 (mod 603979776), clock 26, endpoint 7444037 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨34815250, 603979776⟩, 26, [], 26⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34815250 603979776 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3796 (mod 65536): B = 34990354 (mod 603979776), clock 26, endpoint 7481477 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨34990354, 603979776⟩, 26, [], 26⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34990354 603979776 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3881 (mod 65536): B = 35773714 (mod 603979776), clock 26, endpoint 22946915 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨35773714, 603979776⟩, 26, [], 26⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35773714 603979776 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 3922 (mod 65536): B = 36151570 (mod 603979776), clock 26, endpoint 858863 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨36151570, 603979776⟩, 26, [], 26⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36151570 603979776 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4261 (mod 65536): B = 39275794 (mod 603979776), clock 26, endpoint 933086 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨39275794, 603979776⟩, 26, [], 26⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39275794 603979776 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4393 (mod 65536): B = 40492306 (mod 603979776), clock 26, endpoint 2885960 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨40492306, 603979776⟩, 26, [], 26⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40492306 603979776 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4394 (mod 65536): B = 40501522 (mod 603979776), clock 26, endpoint 2886617 + 43046721 z. -/
def route22 : Chain :=
  ⟨⟨40501522, 603979776⟩, 26, [], 26⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40501522 603979776 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4958 (mod 65536): B = 45699346 (mod 603979776), clock 26, endpoint 3257075 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨45699346, 603979776⟩, 26, [], 26⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45699346 603979776 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5053 (mod 65536): B = 46574866 (mod 603979776), clock 26, endpoint 368831 + 4782969 z. -/
def route24 : Chain :=
  ⟨⟨46574866, 603979776⟩, 26, [], 26⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46574866 603979776 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5070 (mod 65536): B = 46731538 (mod 603979776), clock 26, endpoint 3330641 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨46731538, 603979776⟩, 26, [], 26⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46731538 603979776 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5185 (mod 65536): B = 47791378 (mod 603979776), clock 26, endpoint 3406178 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨47791378, 603979776⟩, 26, [], 26⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47791378 603979776 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5447 (mod 65536): B = 50205970 (mod 603979776), clock 26, endpoint 397586 + 4782969 z. -/
def route27 : Chain :=
  ⟨⟨50205970, 603979776⟩, 26, [], 26⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50205970 603979776 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5469 (mod 65536): B = 50408722 (mod 603979776), clock 26, endpoint 3592721 + 43046721 z. -/
def route28 : Chain :=
  ⟨⟨50408722, 603979776⟩, 26, [], 26⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50408722 603979776 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5493 (mod 65536): B = 50629906 (mod 603979776), clock 26, endpoint 10825454 + 129140163 z. -/
def route29 : Chain :=
  ⟨⟨50629906, 603979776⟩, 26, [], 26⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50629906 603979776 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5523 (mod 65536): B = 50906386 (mod 603979776), clock 26, endpoint 3628190 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨50906386, 603979776⟩, 26, [], 26⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50906386 603979776 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5733 (mod 65536): B = 52841746 (mod 603979776), clock 26, endpoint 1255376 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨52841746, 603979776⟩, 26, [], 26⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52841746 603979776 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5776 (mod 65536): B = 53238034 (mod 603979776), clock 26, endpoint 11383112 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨53238034, 603979776⟩, 26, [], 26⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53238034 603979776 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5889 (mod 65536): B = 54279442 (mod 603979776), clock 26, endpoint 11605781 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨54279442, 603979776⟩, 26, [], 26⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54279442 603979776 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5945 (mod 65536): B = 54795538 (mod 603979776), clock 26, endpoint 11716130 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨54795538, 603979776⟩, 26, [], 26⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54795538 603979776 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5947 (mod 65536): B = 54813970 (mod 603979776), clock 26, endpoint 11720072 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨54813970, 603979776⟩, 26, [], 26⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54813970 603979776 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 6182 (mod 65536): B = 56979730 (mod 603979776), clock 26, endpoint 1353683 + 14348907 z. -/
def route36 : Chain :=
  ⟨⟨56979730, 603979776⟩, 26, [], 26⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56979730 603979776 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 6228 (mod 65536): B = 57403666 (mod 603979776), clock 26, endpoint 12273788 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨57403666, 603979776⟩, 26, [], 26⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57403666 603979776 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 6473 (mod 65536): B = 59661586 (mod 603979776), clock 26, endpoint 12756566 + 129140163 z. -/
def route38 : Chain :=
  ⟨⟨59661586, 603979776⟩, 26, [], 26⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59661586 603979776 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 6825 (mod 65536): B = 62905618 (mod 603979776), clock 26, endpoint 4483397 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨62905618, 603979776⟩, 26, [], 26⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62905618 603979776 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 7202 (mod 65536): B = 66380050 (mod 603979776), clock 26, endpoint 1577009 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨66380050, 603979776⟩, 26, [], 26⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66380050 603979776 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 7529 (mod 65536): B = 69393682 (mod 603979776), clock 26, endpoint 14837438 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨69393682, 603979776⟩, 26, [], 26⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69393682 603979776 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 7787 (mod 65536): B = 71771410 (mod 603979776), clock 26, endpoint 5115278 + 43046721 z. -/
def route42 : Chain :=
  ⟨⟨71771410, 603979776⟩, 26, [], 26⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71771410 603979776 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 7841 (mod 65536): B = 72269074 (mod 603979776), clock 26, endpoint 5150747 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨72269074, 603979776⟩, 26, [], 26⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72269074 603979776 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 8065 (mod 65536): B = 74333458 (mod 603979776), clock 26, endpoint 47680913 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨74333458, 603979776⟩, 26, [], 26⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74333458 603979776 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 8067 (mod 65536): B = 74351890 (mod 603979776), clock 26, endpoint 5299193 + 43046721 z. -/
def route45 : Chain :=
  ⟨⟨74351890, 603979776⟩, 26, [], 26⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74351890 603979776 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 8126 (mod 65536): B = 74895634 (mod 603979776), clock 26, endpoint 5337947 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨74895634, 603979776⟩, 26, [], 26⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74895634 603979776 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 8352 (mod 65536): B = 76978450 (mod 603979776), clock 26, endpoint 5486393 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨76978450, 603979776⟩, 26, [], 26⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76978450 603979776 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 8404 (mod 65536): B = 77457682 (mod 603979776), clock 26, endpoint 49684934 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨77457682, 603979776⟩, 26, [], 26⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77457682 603979776 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 8414 (mod 65536): B = 77549842 (mod 603979776), clock 26, endpoint 16581350 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨77549842, 603979776⟩, 26, [], 26⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77549842 603979776 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 9013 (mod 65536): B = 83070226 (mod 603979776), clock 26, endpoint 1973522 + 14348907 z. -/
def route50 : Chain :=
  ⟨⟨83070226, 603979776⟩, 26, [], 26⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83070226 603979776 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 9225 (mod 65536): B = 85024018 (mod 603979776), clock 26, endpoint 18179444 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨85024018, 603979776⟩, 26, [], 26⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85024018 603979776 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 9594 (mod 65536): B = 88424722 (mod 603979776), clock 26, endpoint 6302189 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨88424722, 603979776⟩, 26, [], 26⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88424722 603979776 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 9714 (mod 65536): B = 89530642 (mod 603979776), clock 26, endpoint 19143029 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨89530642, 603979776⟩, 26, [], 26⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89530642 603979776 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 9874 (mod 65536): B = 91005202 (mod 603979776), clock 26, endpoint 58374938 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨91005202, 603979776⟩, 26, [], 26⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91005202 603979776 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 9990 (mod 65536): B = 92074258 (mod 603979776), clock 26, endpoint 6562298 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨92074258, 603979776⟩, 26, [], 26⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92074258 603979776 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 10054 (mod 65536): B = 92664082 (mod 603979776), clock 26, endpoint 19813007 + 129140163 z. -/
def route56 : Chain :=
  ⟨⟨92664082, 603979776⟩, 26, [], 26⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92664082 603979776 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 10361 (mod 65536): B = 95493394 (mod 603979776), clock 26, endpoint 20417957 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨95493394, 603979776⟩, 26, [], 26⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95493394 603979776 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 10809 (mod 65536): B = 99622162 (mod 603979776), clock 26, endpoint 21300752 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨99622162, 603979776⟩, 26, [], 26⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99622162 603979776 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 10821 (mod 65536): B = 99732754 (mod 603979776), clock 26, endpoint 2369378 + 14348907 z. -/
def route59 : Chain :=
  ⟨⟨99732754, 603979776⟩, 26, [], 26⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99732754 603979776 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 11008 (mod 65536): B = 101456146 (mod 603979776), clock 26, endpoint 7230962 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨101456146, 603979776⟩, 26, [], 26⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101456146 603979776 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 11034 (mod 65536): B = 101695762 (mod 603979776), clock 26, endpoint 21744119 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨101695762, 603979776⟩, 26, [], 26⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101695762 603979776 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 11047 (mod 65536): B = 101815570 (mod 603979776), clock 26, endpoint 2418860 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨101815570, 603979776⟩, 26, [], 26⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101815570 603979776 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 11067 (mod 65536): B = 101999890 (mod 603979776), clock 26, endpoint 7269716 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨101999890, 603979776⟩, 26, [], 26⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101999890 603979776 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 11093 (mod 65536): B = 102239506 (mod 603979776), clock 26, endpoint 21860381 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨102239506, 603979776⟩, 26, [], 26⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102239506 603979776 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 11279 (mod 65536): B = 103953682 (mod 603979776), clock 26, endpoint 2469656 + 14348907 z. -/
def route65 : Chain :=
  ⟨⟨103953682, 603979776⟩, 26, [], 26⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103953682 603979776 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 11354 (mod 65536): B = 104644882 (mod 603979776), clock 26, endpoint 22374686 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨104644882, 603979776⟩, 26, [], 26⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104644882 603979776 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 11374 (mod 65536): B = 104829202 (mod 603979776), clock 26, endpoint 22414097 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨104829202, 603979776⟩, 26, [], 26⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104829202 603979776 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 11458 (mod 65536): B = 105603346 (mod 603979776), clock 26, endpoint 67738862 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨105603346, 603979776⟩, 26, [], 26⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105603346 603979776 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 11745 (mod 65536): B = 108248338 (mod 603979776), clock 26, endpoint 7715054 + 43046721 z. -/
def route69 : Chain :=
  ⟨⟨108248338, 603979776⟩, 26, [], 26⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108248338 603979776 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 11769 (mod 65536): B = 108469522 (mod 603979776), clock 26, endpoint 23192453 + 129140163 z. -/
def route70 : Chain :=
  ⟨⟨108469522, 603979776⟩, 26, [], 26⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108469522 603979776 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 11925 (mod 65536): B = 109907218 (mod 603979776), clock 26, endpoint 7833287 + 43046721 z. -/
def route71 : Chain :=
  ⟨⟨109907218, 603979776⟩, 26, [], 26⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109907218 603979776 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 11970 (mod 65536): B = 110321938 (mod 603979776), clock 26, endpoint 7862843 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨110321938, 603979776⟩, 26, [], 26⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110321938 603979776 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 12319 (mod 65536): B = 113538322 (mod 603979776), clock 26, endpoint 8092082 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨113538322, 603979776⟩, 26, [], 26⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113538322 603979776 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 12648 (mod 65536): B = 116570386 (mod 603979776), clock 26, endpoint 8308181 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨116570386, 603979776⟩, 26, [], 26⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116570386 603979776 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 12687 (mod 65536): B = 116929810 (mod 603979776), clock 26, endpoint 2777933 + 14348907 z. -/
def route75 : Chain :=
  ⟨⟨116929810, 603979776⟩, 26, [], 26⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116929810 603979776 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 12762 (mod 65536): B = 117621010 (mod 603979776), clock 26, endpoint 8383061 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨117621010, 603979776⟩, 26, [], 26⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117621010 603979776 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 12933 (mod 65536): B = 119196946 (mod 603979776), clock 26, endpoint 8495381 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨119196946, 603979776⟩, 26, [], 26⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119196946 603979776 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 13045 (mod 65536): B = 120229138 (mod 603979776), clock 26, endpoint 8568947 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨120229138, 603979776⟩, 26, [], 26⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120229138 603979776 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 13466 (mod 65536): B = 124109074 (mod 603979776), clock 26, endpoint 26536430 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨124109074, 603979776⟩, 26, [], 26⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124109074 603979776 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 13522 (mod 65536): B = 124625170 (mod 603979776), clock 26, endpoint 26646779 + 129140163 z. -/
def route80 : Chain :=
  ⟨⟨124625170, 603979776⟩, 26, [], 26⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124625170 603979776 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 13785 (mod 65536): B = 127048978 (mod 603979776), clock 26, endpoint 27165026 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨127048978, 603979776⟩, 26, [], 26⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127048978 603979776 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 13821 (mod 65536): B = 127380754 (mod 603979776), clock 26, endpoint 1008740 + 4782969 z. -/
def route82 : Chain :=
  ⟨⟨127380754, 603979776⟩, 26, [], 26⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127380754 603979776 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 14050 (mod 65536): B = 129491218 (mod 603979776), clock 26, endpoint 27687215 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨129491218, 603979776⟩, 26, [], 26⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129491218 603979776 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 14101 (mod 65536): B = 129961234 (mod 603979776), clock 26, endpoint 3087524 + 14348907 z. -/
def route84 : Chain :=
  ⟨⟨129961234, 603979776⟩, 26, [], 26⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129961234 603979776 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 14402 (mod 65536): B = 132735250 (mod 603979776), clock 26, endpoint 9460280 + 43046721 z. -/
def route85 : Chain :=
  ⟨⟨132735250, 603979776⟩, 26, [], 26⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132735250 603979776 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 14464 (mod 65536): B = 133306642 (mod 603979776), clock 26, endpoint 28503011 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨133306642, 603979776⟩, 26, [], 26⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133306642 603979776 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 14825 (mod 65536): B = 136633618 (mod 603979776), clock 26, endpoint 29214371 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨136633618, 603979776⟩, 26, [], 26⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136633618 603979776 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 14916 (mod 65536): B = 137472274 (mod 603979776), clock 26, endpoint 29393687 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨137472274, 603979776⟩, 26, [], 26⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137472274 603979776 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 14993 (mod 65536): B = 138181906 (mod 603979776), clock 26, endpoint 29545418 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨138181906, 603979776⟩, 26, [], 26⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138181906 603979776 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 15106 (mod 65536): B = 139223314 (mod 603979776), clock 26, endpoint 29768087 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨139223314, 603979776⟩, 26, [], 26⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139223314 603979776 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 15418 (mod 65536): B = 142098706 (mod 603979776), clock 26, endpoint 10127630 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨142098706, 603979776⟩, 26, [], 26⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142098706 603979776 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 15642 (mod 65536): B = 144163090 (mod 603979776), clock 26, endpoint 92472860 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨144163090, 603979776⟩, 26, [], 26⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144163090 603979776 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 15663 (mod 65536): B = 144356626 (mod 603979776), clock 26, endpoint 10288559 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨144356626, 603979776⟩, 26, [], 26⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144356626 603979776 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 15805 (mod 65536): B = 145665298 (mod 603979776), clock 26, endpoint 3460610 + 14348907 z. -/
def route94 : Chain :=
  ⟨⟨145665298, 603979776⟩, 26, [], 26⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145665298 603979776 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 16361 (mod 65536): B = 150789394 (mod 603979776), clock 26, endpoint 3582344 + 14348907 z. -/
def route95 : Chain :=
  ⟨⟨150789394, 603979776⟩, 26, [], 26⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150789394 603979776 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 16493 (mod 65536): B = 152005906 (mod 603979776), clock 26, endpoint 10833734 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨152005906, 603979776⟩, 26, [], 26⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152005906 603979776 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 16533 (mod 65536): B = 152374546 (mod 603979776), clock 26, endpoint 1206668 + 4782969 z. -/
def route97 : Chain :=
  ⟨⟨152374546, 603979776⟩, 26, [], 26⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152374546 603979776 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 16781 (mod 65536): B = 154660114 (mod 603979776), clock 26, endpoint 11022905 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨154660114, 603979776⟩, 26, [], 26⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154660114 603979776 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 16802 (mod 65536): B = 154853650 (mod 603979776), clock 26, endpoint 33110093 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨154853650, 603979776⟩, 26, [], 26⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154853650 603979776 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 16832 (mod 65536): B = 155130130 (mod 603979776), clock 26, endpoint 11056403 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨155130130, 603979776⟩, 26, [], 26⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155130130 603979776 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 16927 (mod 65536): B = 156005650 (mod 603979776), clock 26, endpoint 1235423 + 4782969 z. -/
def route101 : Chain :=
  ⟨⟨156005650, 603979776⟩, 26, [], 26⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156005650 603979776 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 16949 (mod 65536): B = 156208402 (mod 603979776), clock 26, endpoint 11133254 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨156208402, 603979776⟩, 26, [], 26⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 156208402 603979776 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 17171 (mod 65536): B = 158254354 (mod 603979776), clock 26, endpoint 11279072 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨158254354, 603979776⟩, 26, [], 26⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 158254354 603979776 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 17381 (mod 65536): B = 160189714 (mod 603979776), clock 26, endpoint 3805670 + 14348907 z. -/
def route104 : Chain :=
  ⟨⟨160189714, 603979776⟩, 26, [], 26⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160189714 603979776 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 17569 (mod 65536): B = 161922322 (mod 603979776), clock 26, endpoint 11540495 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨161922322, 603979776⟩, 26, [], 26⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161922322 603979776 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 17839 (mod 65536): B = 164410642 (mod 603979776), clock 26, endpoint 3905948 + 14348907 z. -/
def route106 : Chain :=
  ⟨⟨164410642, 603979776⟩, 26, [], 26⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164410642 603979776 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 17938 (mod 65536): B = 165323026 (mod 603979776), clock 26, endpoint 35348606 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨165323026, 603979776⟩, 26, [], 26⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165323026 603979776 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 18386 (mod 65536): B = 169451794 (mod 603979776), clock 26, endpoint 36231401 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨169451794, 603979776⟩, 26, [], 26⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169451794 603979776 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 18389 (mod 65536): B = 169479442 (mod 603979776), clock 26, endpoint 36237314 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨169479442, 603979776⟩, 26, [], 26⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169479442 603979776 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 18679 (mod 65536): B = 172152082 (mod 603979776), clock 26, endpoint 4089863 + 14348907 z. -/
def route110 : Chain :=
  ⟨⟨172152082, 603979776⟩, 26, [], 26⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 172152082 603979776 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 19131 (mod 65536): B = 176317714 (mod 603979776), clock 26, endpoint 4188827 + 14348907 z. -/
def route111 : Chain :=
  ⟨⟨176317714, 603979776⟩, 26, [], 26⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176317714 603979776 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 19322 (mod 65536): B = 178077970 (mod 603979776), clock 26, endpoint 12691937 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨178077970, 603979776⟩, 26, [], 26⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178077970 603979776 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 19346 (mod 65536): B = 178299154 (mod 603979776), clock 26, endpoint 38123102 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨178299154, 603979776⟩, 26, [], 26⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 178299154 603979776 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 19892 (mod 65536): B = 183331090 (mod 603979776), clock 26, endpoint 39199007 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨183331090, 603979776⟩, 26, [], 26⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183331090 603979776 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 19925 (mod 65536): B = 183635218 (mod 603979776), clock 26, endpoint 4362671 + 14348907 z. -/
def route115 : Chain :=
  ⟨⟨183635218, 603979776⟩, 26, [], 26⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183635218 603979776 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 19945 (mod 65536): B = 183819538 (mod 603979776), clock 26, endpoint 13101149 + 43046721 z. -/
def route116 : Chain :=
  ⟨⟨183819538, 603979776⟩, 26, [], 26⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 183819538 603979776 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 20061 (mod 65536): B = 184888594 (mod 603979776), clock 26, endpoint 13177343 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨184888594, 603979776⟩, 26, [], 26⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184888594 603979776 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 20112 (mod 65536): B = 185358610 (mod 603979776), clock 26, endpoint 13210841 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨185358610, 603979776⟩, 26, [], 26⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185358610 603979776 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 20157 (mod 65536): B = 185773330 (mod 603979776), clock 26, endpoint 4413467 + 14348907 z. -/
def route119 : Chain :=
  ⟨⟨185773330, 603979776⟩, 26, [], 26⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185773330 603979776 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 20225 (mod 65536): B = 186400018 (mod 603979776), clock 26, endpoint 13285064 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨186400018, 603979776⟩, 26, [], 26⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186400018 603979776 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 20271 (mod 65536): B = 186823954 (mod 603979776), clock 26, endpoint 1479476 + 4782969 z. -/
def route121 : Chain :=
  ⟨⟨186823954, 603979776⟩, 26, [], 26⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186823954 603979776 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 20421 (mod 65536): B = 188206354 (mod 603979776), clock 26, endpoint 40241414 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨188206354, 603979776⟩, 26, [], 26⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 188206354 603979776 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 20564 (mod 65536): B = 189524242 (mod 603979776), clock 26, endpoint 13507733 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨189524242, 603979776⟩, 26, [], 26⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189524242 603979776 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 20704 (mod 65536): B = 190814482 (mod 603979776), clock 26, endpoint 40799072 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨190814482, 603979776⟩, 26, [], 26⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190814482 603979776 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 21362 (mod 65536): B = 196878610 (mod 603979776), clock 26, endpoint 42095675 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨196878610, 603979776⟩, 26, [], 26⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196878610 603979776 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 21865 (mod 65536): B = 201514258 (mod 603979776), clock 26, endpoint 14362283 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨201514258, 603979776⟩, 26, [], 26⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201514258 603979776 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 21891 (mod 65536): B = 201753874 (mod 603979776), clock 26, endpoint 43138082 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨201753874, 603979776⟩, 26, [], 26⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 201753874 603979776 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 22005 (mod 65536): B = 202804498 (mod 603979776), clock 26, endpoint 43362722 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨202804498, 603979776⟩, 26, [], 26⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 202804498 603979776 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 22041 (mod 65536): B = 203136274 (mod 603979776), clock 26, endpoint 43433660 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨203136274, 603979776⟩, 26, [], 26⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 203136274 603979776 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 22263 (mod 65536): B = 205182226 (mod 603979776), clock 26, endpoint 14623706 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨205182226, 603979776⟩, 26, [], 26⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205182226 603979776 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 22317 (mod 65536): B = 205679890 (mod 603979776), clock 26, endpoint 14659175 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨205679890, 603979776⟩, 26, [], 26⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205679890 603979776 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 22319 (mod 65536): B = 205698322 (mod 603979776), clock 26, endpoint 4886831 + 14348907 z. -/
def route132 : Chain :=
  ⟨⟨205698322, 603979776⟩, 26, [], 26⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205698322 603979776 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 22379 (mod 65536): B = 206251282 (mod 603979776), clock 26, endpoint 14699900 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨206251282, 603979776⟩, 26, [], 26⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206251282 603979776 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 22402 (mod 65536): B = 206463250 (mod 603979776), clock 26, endpoint 44145020 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨206463250, 603979776⟩, 26, [], 26⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206463250 603979776 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 22430 (mod 65536): B = 206721298 (mod 603979776), clock 26, endpoint 14733398 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨206721298, 603979776⟩, 26, [], 26⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206721298 603979776 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 22570 (mod 65536): B = 208011538 (mod 603979776), clock 26, endpoint 44476067 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨208011538, 603979776⟩, 26, [], 26⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208011538 603979776 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 22601 (mod 65536): B = 208297234 (mod 603979776), clock 26, endpoint 14845718 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨208297234, 603979776⟩, 26, [], 26⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208297234 603979776 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 22718 (mod 65536): B = 209375506 (mod 603979776), clock 26, endpoint 14922569 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨209375506, 603979776⟩, 26, [], 26⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209375506 603979776 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 22773 (mod 65536): B = 209882386 (mod 603979776), clock 26, endpoint 14958695 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨209882386, 603979776⟩, 26, [], 26⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209882386 603979776 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 23205 (mod 65536): B = 213863698 (mod 603979776), clock 26, endpoint 5080817 + 14348907 z. -/
def route140 : Chain :=
  ⟨⟨213863698, 603979776⟩, 26, [], 26⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213863698 603979776 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 23277 (mod 65536): B = 214527250 (mod 603979776), clock 26, endpoint 137607680 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨214527250, 603979776⟩, 26, [], 26⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 214527250 603979776 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 23509 (mod 65536): B = 216665362 (mod 603979776), clock 26, endpoint 15442130 + 43046721 z. -/
def route142 : Chain :=
  ⟨⟨216665362, 603979776⟩, 26, [], 26⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216665362 603979776 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 23568 (mod 65536): B = 217209106 (mod 603979776), clock 26, endpoint 46442648 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨217209106, 603979776⟩, 26, [], 26⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 217209106 603979776 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 23681 (mod 65536): B = 218250514 (mod 603979776), clock 26, endpoint 46665317 + 129140163 z. -/
def route144 : Chain :=
  ⟨⟨218250514, 603979776⟩, 26, [], 26⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 218250514 603979776 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 23843 (mod 65536): B = 219743506 (mod 603979776), clock 26, endpoint 15661514 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨219743506, 603979776⟩, 26, [], 26⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219743506 603979776 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 23938 (mod 65536): B = 220619026 (mod 603979776), clock 26, endpoint 5241305 + 14348907 z. -/
def route146 : Chain :=
  ⟨⟨220619026, 603979776⟩, 26, [], 26⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220619026 603979776 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 24020 (mod 65536): B = 221374738 (mod 603979776), clock 26, endpoint 47333324 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨221374738, 603979776⟩, 26, [], 26⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221374738 603979776 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 24296 (mod 65536): B = 223918354 (mod 603979776), clock 26, endpoint 15959063 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨223918354, 603979776⟩, 26, [], 26⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223918354 603979776 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 24633 (mod 65536): B = 227024146 (mod 603979776), clock 26, endpoint 145623764 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨227024146, 603979776⟩, 26, [], 26⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227024146 603979776 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 25145 (mod 65536): B = 231742738 (mod 603979776), clock 26, endpoint 16516721 + 43046721 z. -/
def route150 : Chain :=
  ⟨⟨231742738, 603979776⟩, 26, [], 26⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231742738 603979776 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 25146 (mod 65536): B = 231751954 (mod 603979776), clock 26, endpoint 16517378 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨231751954, 603979776⟩, 26, [], 26⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 231751954 603979776 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 25285 (mod 65536): B = 233032978 (mod 603979776), clock 26, endpoint 49826036 + 129140163 z. -/
def route152 : Chain :=
  ⟨⟨233032978, 603979776⟩, 26, [], 26⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233032978 603979776 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 25429 (mod 65536): B = 234360082 (mod 603979776), clock 26, endpoint 16703264 + 43046721 z. -/
def route153 : Chain :=
  ⟨⟨234360082, 603979776⟩, 26, [], 26⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 234360082 603979776 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 25710 (mod 65536): B = 236949778 (mod 603979776), clock 26, endpoint 16887836 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨236949778, 603979776⟩, 26, [], 26⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236949778 603979776 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 26049 (mod 65536): B = 240074002 (mod 603979776), clock 26, endpoint 17110505 + 43046721 z. -/
def route155 : Chain :=
  ⟨⟨240074002, 603979776⟩, 26, [], 26⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240074002 603979776 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 26221 (mod 65536): B = 241659154 (mod 603979776), clock 26, endpoint 17223482 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨241659154, 603979776⟩, 26, [], 26⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 241659154 603979776 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 26445 (mod 65536): B = 243723538 (mod 603979776), clock 26, endpoint 17370614 + 43046721 z. -/
def route157 : Chain :=
  ⟨⟨243723538, 603979776⟩, 26, [], 26⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243723538 603979776 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 26589 (mod 65536): B = 245050642 (mod 603979776), clock 26, endpoint 52395599 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨245050642, 603979776⟩, 26, [], 26⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 245050642 603979776 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 27111 (mod 65536): B = 249861394 (mod 603979776), clock 26, endpoint 5936024 + 14348907 z. -/
def route159 : Chain :=
  ⟨⟨249861394, 603979776⟩, 26, [], 26⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249861394 603979776 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 27285 (mod 65536): B = 251464978 (mod 603979776), clock 26, endpoint 5974121 + 14348907 z. -/
def route160 : Chain :=
  ⟨⟨251464978, 603979776⟩, 26, [], 26⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 251464978 603979776 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 27513 (mod 65536): B = 253566226 (mod 603979776), clock 26, endpoint 54216359 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨253566226, 603979776⟩, 26, [], 26⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253566226 603979776 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 27522 (mod 65536): B = 253649170 (mod 603979776), clock 26, endpoint 18078032 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨253649170, 603979776⟩, 26, [], 26⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 253649170 603979776 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 27577 (mod 65536): B = 254156050 (mod 603979776), clock 26, endpoint 18114158 + 43046721 z. -/
def route163 : Chain :=
  ⟨⟨254156050, 603979776⟩, 26, [], 26⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 254156050 603979776 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 27679 (mod 65536): B = 255096082 (mod 603979776), clock 26, endpoint 6060386 + 14348907 z. -/
def route164 : Chain :=
  ⟨⟨255096082, 603979776⟩, 26, [], 26⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255096082 603979776 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 27689 (mod 65536): B = 255188242 (mod 603979776), clock 26, endpoint 18187724 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨255188242, 603979776⟩, 26, [], 26⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255188242 603979776 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 27802 (mod 65536): B = 256229650 (mod 603979776), clock 26, endpoint 18261947 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨256229650, 603979776⟩, 26, [], 26⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 256229650 603979776 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 28121 (mod 65536): B = 259169554 (mod 603979776), clock 26, endpoint 166243310 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨259169554, 603979776⟩, 26, [], 26⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259169554 603979776 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 28125 (mod 65536): B = 259206418 (mod 603979776), clock 26, endpoint 6158036 + 14348907 z. -/
def route168 : Chain :=
  ⟨⟨259206418, 603979776⟩, 26, [], 26⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259206418 603979776 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 28197 (mod 65536): B = 259869970 (mod 603979776), clock 26, endpoint 166692593 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨259869970, 603979776⟩, 26, [], 26⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259869970 603979776 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 28254 (mod 65536): B = 260395282 (mod 603979776), clock 26, endpoint 18558839 + 43046721 z. -/
def route170 : Chain :=
  ⟨⟨260395282, 603979776⟩, 26, [], 26⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260395282 603979776 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 28651 (mod 65536): B = 264054034 (mod 603979776), clock 26, endpoint 18819605 + 43046721 z. -/
def route171 : Chain :=
  ⟨⟨264054034, 603979776⟩, 26, [], 26⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 264054034 603979776 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 28951 (mod 65536): B = 266818834 (mod 603979776), clock 26, endpoint 19016657 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨266818834, 603979776⟩, 26, [], 26⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266818834 603979776 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 29166 (mod 65536): B = 268800274 (mod 603979776), clock 26, endpoint 57473633 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨268800274, 603979776⟩, 26, [], 26⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268800274 603979776 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 29214 (mod 65536): B = 269242642 (mod 603979776), clock 26, endpoint 172704656 + 387420489 z. -/
def route174 : Chain :=
  ⟨⟨269242642, 603979776⟩, 26, [], 26⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 269242642 603979776 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 29329 (mod 65536): B = 270302482 (mod 603979776), clock 26, endpoint 19264943 + 43046721 z. -/
def route175 : Chain :=
  ⟨⟨270302482, 603979776⟩, 26, [], 26⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270302482 603979776 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 29442 (mod 65536): B = 271343890 (mod 603979776), clock 26, endpoint 19339166 + 43046721 z. -/
def route176 : Chain :=
  ⟨⟨271343890, 603979776⟩, 26, [], 26⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271343890 603979776 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 29618 (mod 65536): B = 272965906 (mod 603979776), clock 26, endpoint 58364309 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨272965906, 603979776⟩, 26, [], 26⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272965906 603979776 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 29631 (mod 65536): B = 273085714 (mod 603979776), clock 26, endpoint 19463309 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨273085714, 603979776⟩, 26, [], 26⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273085714 603979776 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 29725 (mod 65536): B = 273952018 (mod 603979776), clock 26, endpoint 19525052 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨273952018, 603979776⟩, 26, [], 26⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 273952018 603979776 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 29844 (mod 65536): B = 275048722 (mod 603979776), clock 26, endpoint 58809647 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨275048722, 603979776⟩, 26, [], 26⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275048722 603979776 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 29894 (mod 65536): B = 275509522 (mod 603979776), clock 26, endpoint 19636058 + 43046721 z. -/
def route181 : Chain :=
  ⟨⟨275509522, 603979776⟩, 26, [], 26⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275509522 603979776 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 29921 (mod 65536): B = 275758354 (mod 603979776), clock 26, endpoint 58961378 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨275758354, 603979776⟩, 26, [], 26⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 275758354 603979776 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 30089 (mod 65536): B = 277306642 (mod 603979776), clock 26, endpoint 533631827 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨277306642, 603979776⟩, 26, [], 26⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277306642 603979776 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 30178 (mod 65536): B = 278126866 (mod 603979776), clock 26, endpoint 19822601 + 43046721 z. -/
def route184 : Chain :=
  ⟨⟨278126866, 603979776⟩, 26, [], 26⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 278126866 603979776 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 30400 (mod 65536): B = 280172818 (mod 603979776), clock 26, endpoint 179715773 + 387420489 z. -/
def route185 : Chain :=
  ⟨⟨280172818, 603979776⟩, 26, [], 26⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 280172818 603979776 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 30995 (mod 65536): B = 285656338 (mod 603979776), clock 26, endpoint 61077719 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨285656338, 603979776⟩, 26, [], 26⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 285656338 603979776 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 31258 (mod 65536): B = 288080146 (mod 603979776), clock 26, endpoint 61595966 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨288080146, 603979776⟩, 26, [], 26⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 288080146 603979776 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 31541 (mod 65536): B = 290688274 (mod 603979776), clock 26, endpoint 20717876 + 43046721 z. -/
def route188 : Chain :=
  ⟨⟨290688274, 603979776⟩, 26, [], 26⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290688274 603979776 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 31561 (mod 65536): B = 290872594 (mod 603979776), clock 26, endpoint 62193035 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨290872594, 603979776⟩, 26, [], 26⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290872594 603979776 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 31993 (mod 65536): B = 294853906 (mod 603979776), clock 26, endpoint 63044300 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨294853906, 603979776⟩, 26, [], 26⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 294853906 603979776 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 32031 (mod 65536): B = 295204114 (mod 603979776), clock 26, endpoint 7013243 + 14348907 z. -/
def route191 : Chain :=
  ⟨⟨295204114, 603979776⟩, 26, [], 26⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295204114 603979776 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 32045 (mod 65536): B = 295333138 (mod 603979776), clock 26, endpoint 21048923 + 43046721 z. -/
def route192 : Chain :=
  ⟨⟨295333138, 603979776⟩, 26, [], 26⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 295333138 603979776 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 32158 (mod 65536): B = 296374546 (mod 603979776), clock 26, endpoint 21123146 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨296374546, 603979776⟩, 26, [], 26⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296374546 603979776 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 32210 (mod 65536): B = 296853778 (mod 603979776), clock 26, endpoint 190415711 + 387420489 z. -/
def route194 : Chain :=
  ⟨⟨296853778, 603979776⟩, 26, [], 26⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296853778 603979776 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 32329 (mod 65536): B = 297950482 (mod 603979776), clock 26, endpoint 21235466 + 43046721 z. -/
def route195 : Chain :=
  ⟨⟨297950482, 603979776⟩, 26, [], 26⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297950482 603979776 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 32382 (mod 65536): B = 298438930 (mod 603979776), clock 26, endpoint 21270278 + 43046721 z. -/
def route196 : Chain :=
  ⟨⟨298438930, 603979776⟩, 26, [], 26⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298438930 603979776 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 32722 (mod 65536): B = 301572370 (mod 603979776), clock 26, endpoint 21493604 + 43046721 z. -/
def route197 : Chain :=
  ⟨⟨301572370, 603979776⟩, 26, [], 26⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301572370 603979776 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 32785 (mod 65536): B = 302152978 (mod 603979776), clock 26, endpoint 64604954 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨302152978, 603979776⟩, 26, [], 26⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 302152978 603979776 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 33045 (mod 65536): B = 304549138 (mod 603979776), clock 26, endpoint 7235255 + 14348907 z. -/
def route199 : Chain :=
  ⟨⟨304549138, 603979776⟩, 26, [], 26⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304549138 603979776 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 33149 (mod 65536): B = 305507602 (mod 603979776), clock 26, endpoint 65322227 + 129140163 z. -/
def route200 : Chain :=
  ⟨⟨305507602, 603979776⟩, 26, [], 26⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 305507602 603979776 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 33259 (mod 65536): B = 306521362 (mod 603979776), clock 26, endpoint 65538983 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨306521362, 603979776⟩, 26, [], 26⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 306521362 603979776 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 33439 (mod 65536): B = 308180242 (mod 603979776), clock 26, endpoint 7321520 + 14348907 z. -/
def route202 : Chain :=
  ⟨⟨308180242, 603979776⟩, 26, [], 26⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308180242 603979776 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 33513 (mod 65536): B = 308862226 (mod 603979776), clock 26, endpoint 22013165 + 43046721 z. -/
def route203 : Chain :=
  ⟨⟨308862226, 603979776⟩, 26, [], 26⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 308862226 603979776 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 33626 (mod 65536): B = 309903634 (mod 603979776), clock 26, endpoint 22087388 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨309903634, 603979776⟩, 26, [], 26⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 309903634 603979776 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 34444 (mod 65536): B = 317442322 (mod 603979776), clock 26, endpoint 67874051 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨317442322, 603979776⟩, 26, [], 26⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 317442322 603979776 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 34685 (mod 65536): B = 319663378 (mod 603979776), clock 26, endpoint 7594328 + 14348907 z. -/
def route206 : Chain :=
  ⟨⟨319663378, 603979776⟩, 26, [], 26⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 319663378 603979776 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 34917 (mod 65536): B = 321801490 (mod 603979776), clock 26, endpoint 7645124 + 14348907 z. -/
def route207 : Chain :=
  ⟨⟨321801490, 603979776⟩, 26, [], 26⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 321801490 603979776 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 35040 (mod 65536): B = 322935058 (mod 603979776), clock 26, endpoint 23016161 + 43046721 z. -/
def route208 : Chain :=
  ⟨⟨322935058, 603979776⟩, 26, [], 26⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322935058 603979776 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 35090 (mod 65536): B = 323395858 (mod 603979776), clock 26, endpoint 69147008 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨323395858, 603979776⟩, 26, [], 26⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323395858 603979776 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 35154 (mod 65536): B = 323985682 (mod 603979776), clock 26, endpoint 23091041 + 43046721 z. -/
def route210 : Chain :=
  ⟨⟨323985682, 603979776⟩, 26, [], 26⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323985682 603979776 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 35266 (mod 65536): B = 325017874 (mod 603979776), clock 26, endpoint 23164607 + 43046721 z. -/
def route211 : Chain :=
  ⟨⟨325017874, 603979776⟩, 26, [], 26⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 325017874 603979776 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 35698 (mod 65536): B = 328999186 (mod 603979776), clock 26, endpoint 211035257 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨328999186, 603979776⟩, 26, [], 26⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 328999186 603979776 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 35944 (mod 65536): B = 331266322 (mod 603979776), clock 26, endpoint 23609945 + 43046721 z. -/
def route213 : Chain :=
  ⟨⟨331266322, 603979776⟩, 26, [], 26⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 331266322 603979776 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 36906 (mod 65536): B = 340132114 (mod 603979776), clock 26, endpoint 24241826 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨340132114, 603979776⟩, 26, [], 26⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 340132114 603979776 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 37497 (mod 65536): B = 345578770 (mod 603979776), clock 26, endpoint 73890056 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨345578770, 603979776⟩, 26, [], 26⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345578770 603979776 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 37498 (mod 65536): B = 345587986 (mod 603979776), clock 26, endpoint 73892027 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨345587986, 603979776⟩, 26, [], 26⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 345587986 603979776 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 37666 (mod 65536): B = 347136274 (mod 603979776), clock 26, endpoint 668007668 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨347136274, 603979776⟩, 26, [], 26⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347136274 603979776 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 37977 (mod 65536): B = 350002450 (mod 603979776), clock 26, endpoint 224507720 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨350002450, 603979776⟩, 26, [], 26⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350002450 603979776 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 37982 (mod 65536): B = 350048530 (mod 603979776), clock 26, endpoint 24948587 + 43046721 z. -/
def route219 : Chain :=
  ⟨⟨350048530, 603979776⟩, 26, [], 26⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 350048530 603979776 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 38379 (mod 65536): B = 353707282 (mod 603979776), clock 26, endpoint 25209353 + 43046721 z. -/
def route220 : Chain :=
  ⟨⟨353707282, 603979776⟩, 26, [], 26⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 353707282 603979776 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 38773 (mod 65536): B = 357338386 (mod 603979776), clock 26, endpoint 25468148 + 43046721 z. -/
def route221 : Chain :=
  ⟨⟨357338386, 603979776⟩, 26, [], 26⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 357338386 603979776 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 39109 (mod 65536): B = 360434962 (mod 603979776), clock 26, endpoint 231199616 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨360434962, 603979776⟩, 26, [], 26⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360434962 603979776 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 39138 (mod 65536): B = 360702226 (mod 603979776), clock 26, endpoint 77123684 + 129140163 z. -/
def route223 : Chain :=
  ⟨⟨360702226, 603979776⟩, 26, [], 26⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 360702226 603979776 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 39570 (mod 65536): B = 364683538 (mod 603979776), clock 26, endpoint 77974949 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨364683538, 603979776⟩, 26, [], 26⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 364683538 603979776 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 39617 (mod 65536): B = 365116690 (mod 603979776), clock 26, endpoint 234202691 + 387420489 z. -/
def route225 : Chain :=
  ⟨⟨365116690, 603979776⟩, 26, [], 26⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365116690 603979776 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 39621 (mod 65536): B = 365153554 (mod 603979776), clock 26, endpoint 26025149 + 43046721 z. -/
def route226 : Chain :=
  ⟨⟨365153554, 603979776⟩, 26, [], 26⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365153554 603979776 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 39677 (mod 65536): B = 365669650 (mod 603979776), clock 26, endpoint 234557390 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨365669650, 603979776⟩, 26, [], 26⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 365669650 603979776 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 39872 (mod 65536): B = 367466770 (mod 603979776), clock 26, endpoint 78570047 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨367466770, 603979776⟩, 26, [], 26⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367466770 603979776 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 39906 (mod 65536): B = 367780114 (mod 603979776), clock 26, endpoint 26212349 + 43046721 z. -/
def route229 : Chain :=
  ⟨⟨367780114, 603979776⟩, 26, [], 26⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367780114 603979776 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 39997 (mod 65536): B = 368618770 (mod 603979776), clock 26, endpoint 2919125 + 4782969 z. -/
def route230 : Chain :=
  ⟨⟨368618770, 603979776⟩, 26, [], 26⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 368618770 603979776 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 40362 (mod 65536): B = 371982610 (mod 603979776), clock 26, endpoint 79535603 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨371982610, 603979776⟩, 26, [], 26⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 371982610 603979776 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 40845 (mod 65536): B = 376433938 (mod 603979776), clock 26, endpoint 8943041 + 14348907 z. -/
def route232 : Chain :=
  ⟨⟨376433938, 603979776⟩, 26, [], 26⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 376433938 603979776 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 41090 (mod 65536): B = 378691858 (mod 603979776), clock 26, endpoint 26990048 + 43046721 z. -/
def route233 : Chain :=
  ⟨⟨378691858, 603979776⟩, 26, [], 26⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 378691858 603979776 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 41129 (mod 65536): B = 379051282 (mod 603979776), clock 26, endpoint 9005222 + 14348907 z. -/
def route234 : Chain :=
  ⟨⟨379051282, 603979776⟩, 26, [], 26⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 379051282 603979776 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 41355 (mod 65536): B = 381134098 (mod 603979776), clock 26, endpoint 9054704 + 14348907 z. -/
def route235 : Chain :=
  ⟨⟨381134098, 603979776⟩, 26, [], 26⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 381134098 603979776 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 41542 (mod 65536): B = 382857490 (mod 603979776), clock 26, endpoint 27286940 + 43046721 z. -/
def route236 : Chain :=
  ⟨⟨382857490, 603979776⟩, 26, [], 26⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 382857490 603979776 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 41768 (mod 65536): B = 384940306 (mod 603979776), clock 26, endpoint 27435386 + 43046721 z. -/
def route237 : Chain :=
  ⟨⟨384940306, 603979776⟩, 26, [], 26⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384940306 603979776 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 41909 (mod 65536): B = 386239762 (mod 603979776), clock 26, endpoint 82584002 + 129140163 z. -/
def route238 : Chain :=
  ⟨⟨386239762, 603979776⟩, 26, [], 26⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 386239762 603979776 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 42053 (mod 65536): B = 387566866 (mod 603979776), clock 26, endpoint 27622586 + 43046721 z. -/
def route239 : Chain :=
  ⟨⟨387566866, 603979776⟩, 26, [], 26⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387566866 603979776 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 42166 (mod 65536): B = 388608274 (mod 603979776), clock 26, endpoint 27696809 + 43046721 z. -/
def route240 : Chain :=
  ⟨⟨388608274, 603979776⟩, 26, [], 26⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 388608274 603979776 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 42757 (mod 65536): B = 394054930 (mod 603979776), clock 26, endpoint 84255005 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨394054930, 603979776⟩, 26, [], 26⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 394054930 603979776 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 43241 (mod 65536): B = 398515474 (mod 603979776), clock 26, endpoint 28402913 + 43046721 z. -/
def route242 : Chain :=
  ⟨⟨398515474, 603979776⟩, 26, [], 26⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398515474 603979776 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 43279 (mod 65536): B = 398865682 (mod 603979776), clock 26, endpoint 9475958 + 14348907 z. -/
def route243 : Chain :=
  ⟨⟨398865682, 603979776⟩, 26, [], 26⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398865682 603979776 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 43408 (mod 65536): B = 400054546 (mod 603979776), clock 26, endpoint 28512605 + 43046721 z. -/
def route244 : Chain :=
  ⟨⟨400054546, 603979776⟩, 26, [], 26⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 400054546 603979776 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 43805 (mod 65536): B = 403713298 (mod 603979776), clock 26, endpoint 28773371 + 43046721 z. -/
def route245 : Chain :=
  ⟨⟨403713298, 603979776⟩, 26, [], 26⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 403713298 603979776 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 44125 (mod 65536): B = 406662418 (mod 603979776), clock 26, endpoint 9661187 + 14348907 z. -/
def route246 : Chain :=
  ⟨⟨406662418, 603979776⟩, 26, [], 26⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 406662418 603979776 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 44257 (mod 65536): B = 407878930 (mod 603979776), clock 26, endpoint 29070263 + 43046721 z. -/
def route247 : Chain :=
  ⟨⟨407878930, 603979776⟩, 26, [], 26⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 407878930 603979776 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 44397 (mod 65536): B = 409169170 (mod 603979776), clock 26, endpoint 87486662 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨409169170, 603979776⟩, 26, [], 26⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 409169170 603979776 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 45074 (mod 65536): B = 415408402 (mod 603979776), clock 26, endpoint 88820705 + 129140163 z. -/
def route249 : Chain :=
  ⟨⟨415408402, 603979776⟩, 26, [], 26⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 415408402 603979776 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 45554 (mod 65536): B = 419832082 (mod 603979776), clock 26, endpoint 269299667 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨419832082, 603979776⟩, 26, [], 26⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 419832082 603979776 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 45640 (mod 65536): B = 420624658 (mod 603979776), clock 26, endpoint 89936021 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨420624658, 603979776⟩, 26, [], 26⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420624658 603979776 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 45672 (mod 65536): B = 420919570 (mod 603979776), clock 26, endpoint 29999693 + 43046721 z. -/
def route252 : Chain :=
  ⟨⟨420919570, 603979776⟩, 26, [], 26⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 420919570 603979776 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 45733 (mod 65536): B = 421481746 (mod 603979776), clock 26, endpoint 30039761 + 43046721 z. -/
def route253 : Chain :=
  ⟨⟨421481746, 603979776⟩, 26, [], 26⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 421481746 603979776 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 46041 (mod 65536): B = 424320274 (mod 603979776), clock 26, endpoint 90726200 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨424320274, 603979776⟩, 26, [], 26⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 424320274 603979776 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 46443 (mod 65536): B = 428025106 (mod 603979776), clock 26, endpoint 10168706 + 14348907 z. -/
def route255 : Chain :=
  ⟨⟨428025106, 603979776⟩, 26, [], 26⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 428025106 603979776 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 46688 (mod 65536): B = 430283026 (mod 603979776), clock 26, endpoint 30667043 + 43046721 z. -/
def route256 : Chain :=
  ⟨⟨430283026, 603979776⟩, 26, [], 26⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 430283026 603979776 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 46773 (mod 65536): B = 431066386 (mod 603979776), clock 26, endpoint 92168624 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨431066386, 603979776⟩, 26, [], 26⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431066386 603979776 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 46782 (mod 65536): B = 431149330 (mod 603979776), clock 26, endpoint 10242929 + 14348907 z. -/
def route258 : Chain :=
  ⟨⟨431149330, 603979776⟩, 26, [], 26⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431149330 603979776 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 47194 (mod 65536): B = 434946322 (mod 603979776), clock 26, endpoint 278994638 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨434946322, 603979776⟩, 26, [], 26⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 434946322 603979776 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 47347 (mod 65536): B = 436356370 (mod 603979776), clock 26, endpoint 10366634 + 14348907 z. -/
def route260 : Chain :=
  ⟨⟨436356370, 603979776⟩, 26, [], 26⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 436356370 603979776 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 47631 (mod 65536): B = 438973714 (mod 603979776), clock 26, endpoint 10428815 + 14348907 z. -/
def route261 : Chain :=
  ⟨⟨438973714, 603979776⟩, 26, [], 26⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438973714 603979776 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 47769 (mod 65536): B = 440245522 (mod 603979776), clock 26, endpoint 94131263 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨440245522, 603979776⟩, 26, [], 26⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440245522 603979776 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 47845 (mod 65536): B = 440945938 (mod 603979776), clock 26, endpoint 848529209 + 1162261467 z. -/
def route263 : Chain :=
  ⟨⟨440945938, 603979776⟩, 26, [], 26⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 440945938 603979776 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 48413 (mod 65536): B = 446180626 (mod 603979776), clock 26, endpoint 95400281 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨446180626, 603979776⟩, 26, [], 26⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446180626 603979776 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 48441 (mod 65536): B = 446438674 (mod 603979776), clock 26, endpoint 31818485 + 43046721 z. -/
def route265 : Chain :=
  ⟨⟨446438674, 603979776⟩, 26, [], 26⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 446438674 603979776 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 48706 (mod 65536): B = 448880914 (mod 603979776), clock 26, endpoint 10664183 + 14348907 z. -/
def route266 : Chain :=
  ⟨⟨448880914, 603979776⟩, 26, [], 26⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 448880914 603979776 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 48780 (mod 65536): B = 449562898 (mod 603979776), clock 26, endpoint 32041154 + 43046721 z. -/
def route267 : Chain :=
  ⟨⟨449562898, 603979776⟩, 26, [], 26⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 449562898 603979776 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 49006 (mod 65536): B = 451645714 (mod 603979776), clock 26, endpoint 32189600 + 43046721 z. -/
def route268 : Chain :=
  ⟨⟨451645714, 603979776⟩, 26, [], 26⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451645714 603979776 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 49089 (mod 65536): B = 452410642 (mod 603979776), clock 26, endpoint 96732353 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨452410642, 603979776⟩, 26, [], 26⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452410642 603979776 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 49673 (mod 65536): B = 457792786 (mod 603979776), clock 26, endpoint 97883138 + 129140163 z. -/
def route270 : Chain :=
  ⟨⟨457792786, 603979776⟩, 26, [], 26⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 457792786 603979776 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 49792 (mod 65536): B = 458889490 (mod 603979776), clock 26, endpoint 98117630 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨458889490, 603979776⟩, 26, [], 26⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458889490 603979776 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 50053 (mod 65536): B = 461294866 (mod 603979776), clock 26, endpoint 98631938 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨461294866, 603979776⟩, 26, [], 26⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 461294866 603979776 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 50221 (mod 65536): B = 462843154 (mod 603979776), clock 26, endpoint 98962985 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨462843154, 603979776⟩, 26, [], 26⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 462843154 603979776 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 50244 (mod 65536): B = 463055122 (mod 603979776), clock 26, endpoint 99008306 + 129140163 z. -/
def route274 : Chain :=
  ⟨⟨463055122, 603979776⟩, 26, [], 26⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463055122 603979776 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 50334 (mod 65536): B = 463884562 (mod 603979776), clock 26, endpoint 99185654 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨463884562, 603979776⟩, 26, [], 26⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463884562 603979776 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 50653 (mod 65536): B = 466824466 (mod 603979776), clock 26, endpoint 33271418 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨466824466, 603979776⟩, 26, [], 26⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466824466 603979776 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 50729 (mod 65536): B = 467524882 (mod 603979776), clock 26, endpoint 99964010 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨467524882, 603979776⟩, 26, [], 26⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467524882 603979776 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 50818 (mod 65536): B = 468345106 (mod 603979776), clock 26, endpoint 33379796 + 43046721 z. -/
def route278 : Chain :=
  ⟨⟨468345106, 603979776⟩, 26, [], 26⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 468345106 603979776 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 51155 (mod 65536): B = 471450898 (mod 603979776), clock 26, endpoint 33601151 + 43046721 z. -/
def route279 : Chain :=
  ⟨⟨471450898, 603979776⟩, 26, [], 26⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471450898 603979776 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 51209 (mod 65536): B = 471948562 (mod 603979776), clock 26, endpoint 302729582 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨471948562, 603979776⟩, 26, [], 26⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471948562 603979776 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 51219 (mod 65536): B = 472040722 (mod 603979776), clock 26, endpoint 100929566 + 129140163 z. -/
def route281 : Chain :=
  ⟨⟨472040722, 603979776⟩, 26, [], 26⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 472040722 603979776 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 51367 (mod 65536): B = 473404690 (mod 603979776), clock 26, endpoint 3748934 + 4782969 z. -/
def route282 : Chain :=
  ⟨⟨473404690, 603979776⟩, 26, [], 26⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473404690 603979776 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 51383 (mod 65536): B = 473552146 (mod 603979776), clock 26, endpoint 33750911 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨473552146, 603979776⟩, 26, [], 26⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473552146 603979776 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 51496 (mod 65536): B = 474593554 (mod 603979776), clock 26, endpoint 33825134 + 43046721 z. -/
def route284 : Chain :=
  ⟨⟨474593554, 603979776⟩, 26, [], 26⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 474593554 603979776 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 51589 (mod 65536): B = 475450642 (mod 603979776), clock 26, endpoint 11295407 + 14348907 z. -/
def route285 : Chain :=
  ⟨⟨475450642, 603979776⟩, 26, [], 26⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 475450642 603979776 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 51693 (mod 65536): B = 476409106 (mod 603979776), clock 26, endpoint 101863595 + 129140163 z. -/
def route286 : Chain :=
  ⟨⟨476409106, 603979776⟩, 26, [], 26⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476409106 603979776 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 51739 (mod 65536): B = 476833042 (mod 603979776), clock 26, endpoint 33984746 + 43046721 z. -/
def route287 : Chain :=
  ⟨⟨476833042, 603979776⟩, 26, [], 26⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 476833042 603979776 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 51834 (mod 65536): B = 477708562 (mod 603979776), clock 26, endpoint 34047146 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨477708562, 603979776⟩, 26, [], 26⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 477708562 603979776 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 52267 (mod 65536): B = 481699090 (mod 603979776), clock 26, endpoint 11443853 + 14348907 z. -/
def route289 : Chain :=
  ⟨⟨481699090, 603979776⟩, 26, [], 26⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481699090 603979776 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 52625 (mod 65536): B = 484998418 (mod 603979776), clock 26, endpoint 34566707 + 43046721 z. -/
def route290 : Chain :=
  ⟨⟨484998418, 603979776⟩, 26, [], 26⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484998418 603979776 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 52795 (mod 65536): B = 486565138 (mod 603979776), clock 26, endpoint 34678370 + 43046721 z. -/
def route291 : Chain :=
  ⟨⟨486565138, 603979776⟩, 26, [], 26⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486565138 603979776 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 53136 (mod 65536): B = 489707794 (mod 603979776), clock 26, endpoint 34902353 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨489707794, 603979776⟩, 26, [], 26⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 489707794 603979776 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 53229 (mod 65536): B = 490564882 (mod 603979776), clock 26, endpoint 11654480 + 14348907 z. -/
def route293 : Chain :=
  ⟨⟨490564882, 603979776⟩, 26, [], 26⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 490564882 603979776 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 53415 (mod 65536): B = 492279058 (mod 603979776), clock 26, endpoint 11695205 + 14348907 z. -/
def route294 : Chain :=
  ⟨⟨492279058, 603979776⟩, 26, [], 26⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492279058 603979776 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 53533 (mod 65536): B = 493366546 (mod 603979776), clock 26, endpoint 35163119 + 43046721 z. -/
def route295 : Chain :=
  ⟨⟨493366546, 603979776⟩, 26, [], 26⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493366546 603979776 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 53618 (mod 65536): B = 494149906 (mod 603979776), clock 26, endpoint 105656849 + 129140163 z. -/
def route296 : Chain :=
  ⟨⟨494149906, 603979776⟩, 26, [], 26⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 494149906 603979776 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 54265 (mod 65536): B = 500112658 (mod 603979776), clock 26, endpoint 35643926 + 43046721 z. -/
def route297 : Chain :=
  ⟨⟨500112658, 603979776⟩, 26, [], 26⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500112658 603979776 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 55173 (mod 65536): B = 508480786 (mod 603979776), clock 26, endpoint 36240338 + 43046721 z. -/
def route298 : Chain :=
  ⟨⟨508480786, 603979776⟩, 26, [], 26⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508480786 603979776 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 55220 (mod 65536): B = 508913938 (mod 603979776), clock 26, endpoint 108813626 + 129140163 z. -/
def route299 : Chain :=
  ⟨⟨508913938, 603979776⟩, 26, [], 26⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508913938 603979776 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 55343 (mod 65536): B = 510047506 (mod 603979776), clock 26, endpoint 4039112 + 4782969 z. -/
def route300 : Chain :=
  ⟨⟨510047506, 603979776⟩, 26, [], 26⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510047506 603979776 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 55346 (mod 65536): B = 510075154 (mod 603979776), clock 26, endpoint 109061912 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨510075154, 603979776⟩, 26, [], 26⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510075154 603979776 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 55366 (mod 65536): B = 510259474 (mod 603979776), clock 26, endpoint 109101323 + 129140163 z. -/
def route302 : Chain :=
  ⟨⟨510259474, 603979776⟩, 26, [], 26⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 510259474 603979776 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 55573 (mod 65536): B = 512167186 (mod 603979776), clock 26, endpoint 36503075 + 43046721 z. -/
def route303 : Chain :=
  ⟨⟨512167186, 603979776⟩, 26, [], 26⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512167186 603979776 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 55593 (mod 65536): B = 512351506 (mod 603979776), clock 26, endpoint 109548632 + 129140163 z. -/
def route304 : Chain :=
  ⟨⟨512351506, 603979776⟩, 26, [], 26⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 512351506 603979776 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 55851 (mod 65536): B = 514729234 (mod 603979776), clock 26, endpoint 36685676 + 43046721 z. -/
def route305 : Chain :=
  ⟨⟨514729234, 603979776⟩, 26, [], 26⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514729234 603979776 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 55905 (mod 65536): B = 515226898 (mod 603979776), clock 26, endpoint 36721145 + 43046721 z. -/
def route306 : Chain :=
  ⟨⟨515226898, 603979776⟩, 26, [], 26⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515226898 603979776 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 55967 (mod 65536): B = 515798290 (mod 603979776), clock 26, endpoint 36761870 + 43046721 z. -/
def route307 : Chain :=
  ⟨⟨515798290, 603979776⟩, 26, [], 26⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 515798290 603979776 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 55999 (mod 65536): B = 516093202 (mod 603979776), clock 26, endpoint 12260963 + 14348907 z. -/
def route308 : Chain :=
  ⟨⟨516093202, 603979776⟩, 26, [], 26⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516093202 603979776 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 56018 (mod 65536): B = 516268306 (mod 603979776), clock 26, endpoint 36795368 + 43046721 z. -/
def route309 : Chain :=
  ⟨⟨516268306, 603979776⟩, 26, [], 26⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 516268306 603979776 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 56158 (mod 65536): B = 517558546 (mod 603979776), clock 26, endpoint 110661977 + 129140163 z. -/
def route310 : Chain :=
  ⟨⟨517558546, 603979776⟩, 26, [], 26⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 517558546 603979776 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 56509 (mod 65536): B = 520793362 (mod 603979776), clock 26, endpoint 12372626 + 14348907 z. -/
def route311 : Chain :=
  ⟨⟨520793362, 603979776⟩, 26, [], 26⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 520793362 603979776 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 56613 (mod 65536): B = 521751826 (mod 603979776), clock 26, endpoint 111558566 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨521751826, 603979776⟩, 26, [], 26⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 521751826 603979776 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 56666 (mod 65536): B = 522240274 (mod 603979776), clock 26, endpoint 111663002 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨522240274, 603979776⟩, 26, [], 26⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 522240274 603979776 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 56813 (mod 65536): B = 523595026 (mod 603979776), clock 26, endpoint 37317557 + 43046721 z. -/
def route314 : Chain :=
  ⟨⟨523595026, 603979776⟩, 26, [], 26⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 523595026 603979776 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 57093 (mod 65536): B = 526175506 (mod 603979776), clock 26, endpoint 37501472 + 43046721 z. -/
def route315 : Chain :=
  ⟨⟨526175506, 603979776⟩, 26, [], 26⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 526175506 603979776 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 57213 (mod 65536): B = 527281426 (mod 603979776), clock 26, endpoint 37580294 + 43046721 z. -/
def route316 : Chain :=
  ⟨⟨527281426, 603979776⟩, 26, [], 26⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527281426 603979776 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 57250 (mod 65536): B = 527622418 (mod 603979776), clock 26, endpoint 112813787 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨527622418, 603979776⟩, 26, [], 26⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527622418 603979776 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 57369 (mod 65536): B = 528719122 (mod 603979776), clock 26, endpoint 113048279 + 129140163 z. -/
def route318 : Chain :=
  ⟨⟨528719122, 603979776⟩, 26, [], 26⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 528719122 603979776 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 57630 (mod 65536): B = 531124498 (mod 603979776), clock 26, endpoint 113562587 + 129140163 z. -/
def route319 : Chain :=
  ⟨⟨531124498, 603979776⟩, 26, [], 26⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 531124498 603979776 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 58149 (mod 65536): B = 535907602 (mod 603979776), clock 26, endpoint 12731699 + 14348907 z. -/
def route320 : Chain :=
  ⟨⟨535907602, 603979776⟩, 26, [], 26⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 535907602 603979776 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 58306 (mod 65536): B = 537354514 (mod 603979776), clock 26, endpoint 114894659 + 129140163 z. -/
def route321 : Chain :=
  ⟨⟨537354514, 603979776⟩, 26, [], 26⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537354514 603979776 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 58336 (mod 65536): B = 537630994 (mod 603979776), clock 26, endpoint 38317925 + 43046721 z. -/
def route322 : Chain :=
  ⟨⟨537630994, 603979776⟩, 26, [], 26⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 537630994 603979776 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 58619 (mod 65536): B = 540239122 (mod 603979776), clock 26, endpoint 38503811 + 43046721 z. -/
def route323 : Chain :=
  ⟨⟨540239122, 603979776⟩, 26, [], 26⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 540239122 603979776 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 58733 (mod 65536): B = 541289746 (mod 603979776), clock 26, endpoint 38578691 + 43046721 z. -/
def route324 : Chain :=
  ⟨⟨541289746, 603979776⟩, 26, [], 26⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541289746 603979776 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 58734 (mod 65536): B = 541298962 (mod 603979776), clock 26, endpoint 38579348 + 43046721 z. -/
def route325 : Chain :=
  ⟨⟨541298962, 603979776⟩, 26, [], 26⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541298962 603979776 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 58786 (mod 65536): B = 541778194 (mod 603979776), clock 26, endpoint 347521529 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨541778194, 603979776⟩, 26, [], 26⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 541778194 603979776 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 59009 (mod 65536): B = 543833362 (mod 603979776), clock 26, endpoint 116279936 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨543833362, 603979776⟩, 26, [], 26⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 543833362 603979776 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 59166 (mod 65536): B = 545280274 (mod 603979776), clock 26, endpoint 12954368 + 14348907 z. -/
def route328 : Chain :=
  ⟨⟨545280274, 603979776⟩, 26, [], 26⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 545280274 603979776 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 59348 (mod 65536): B = 546957586 (mod 603979776), clock 26, endpoint 116947943 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨546957586, 603979776⟩, 26, [], 26⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 546957586 603979776 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 59567 (mod 65536): B = 548975890 (mod 603979776), clock 26, endpoint 4347389 + 4782969 z. -/
def route330 : Chain :=
  ⟨⟨548975890, 603979776⟩, 26, [], 26⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 548975890 603979776 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 59583 (mod 65536): B = 549123346 (mod 603979776), clock 26, endpoint 39137006 + 43046721 z. -/
def route331 : Chain :=
  ⟨⟨549123346, 603979776⟩, 26, [], 26⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 549123346 603979776 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 59776 (mod 65536): B = 550902034 (mod 603979776), clock 26, endpoint 117791327 + 129140163 z. -/
def route332 : Chain :=
  ⟨⟨550902034, 603979776⟩, 26, [], 26⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550902034 603979776 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 59789 (mod 65536): B = 551021842 (mod 603979776), clock 26, endpoint 13090772 + 14348907 z. -/
def route333 : Chain :=
  ⟨⟨551021842, 603979776⟩, 26, [], 26⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551021842 603979776 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 59976 (mod 65536): B = 552745234 (mod 603979776), clock 26, endpoint 39395144 + 43046721 z. -/
def route334 : Chain :=
  ⟨⟨552745234, 603979776⟩, 26, [], 26⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552745234 603979776 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 60071 (mod 65536): B = 553620754 (mod 603979776), clock 26, endpoint 4384172 + 4782969 z. -/
def route335 : Chain :=
  ⟨⟨553620754, 603979776⟩, 26, [], 26⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553620754 603979776 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 60096 (mod 65536): B = 553851154 (mod 603979776), clock 26, endpoint 118421894 + 129140163 z. -/
def route336 : Chain :=
  ⟨⟨553851154, 603979776⟩, 26, [], 26⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553851154 603979776 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 60202 (mod 65536): B = 554828050 (mod 603979776), clock 26, endpoint 39543590 + 43046721 z. -/
def route337 : Chain :=
  ⟨⟨554828050, 603979776⟩, 26, [], 26⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 554828050 603979776 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 61109 (mod 65536): B = 563186962 (mod 603979776), clock 26, endpoint 40139345 + 43046721 z. -/
def route338 : Chain :=
  ⟨⟨563186962, 603979776⟩, 26, [], 26⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 563186962 603979776 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 61504 (mod 65536): B = 566827282 (mod 603979776), clock 26, endpoint 40398797 + 43046721 z. -/
def route339 : Chain :=
  ⟨⟨566827282, 603979776⟩, 26, [], 26⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 566827282 603979776 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 61597 (mod 65536): B = 567684370 (mod 603979776), clock 26, endpoint 13486628 + 14348907 z. -/
def route340 : Chain :=
  ⟨⟨567684370, 603979776⟩, 26, [], 26⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567684370 603979776 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 61615 (mod 65536): B = 567850258 (mod 603979776), clock 26, endpoint 13490570 + 14348907 z. -/
def route341 : Chain :=
  ⟨⟨567850258, 603979776⟩, 26, [], 26⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 567850258 603979776 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 61661 (mod 65536): B = 568274194 (mod 603979776), clock 26, endpoint 13500641 + 14348907 z. -/
def route342 : Chain :=
  ⟨⟨568274194, 603979776⟩, 26, [], 26⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568274194 603979776 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 61733 (mod 65536): B = 568937746 (mod 603979776), clock 26, endpoint 40549214 + 43046721 z. -/
def route343 : Chain :=
  ⟨⟨568937746, 603979776⟩, 26, [], 26⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 568937746 603979776 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 61842 (mod 65536): B = 569942290 (mod 603979776), clock 26, endpoint 40620809 + 43046721 z. -/
def route344 : Chain :=
  ⟨⟨569942290, 603979776⟩, 26, [], 26⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569942290 603979776 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 61881 (mod 65536): B = 570301714 (mod 603979776), clock 26, endpoint 13548809 + 14348907 z. -/
def route345 : Chain :=
  ⟨⟨570301714, 603979776⟩, 26, [], 26⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 570301714 603979776 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 62208 (mod 65536): B = 573315346 (mod 603979776), clock 26, endpoint 122583638 + 129140163 z. -/
def route346 : Chain :=
  ⟨⟨573315346, 603979776⟩, 26, [], 26⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 573315346 603979776 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 62353 (mod 65536): B = 574651666 (mod 603979776), clock 26, endpoint 40956455 + 43046721 z. -/
def route347 : Chain :=
  ⟨⟨574651666, 603979776⟩, 26, [], 26⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 574651666 603979776 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 62453 (mod 65536): B = 575573266 (mod 603979776), clock 26, endpoint 123066416 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨575573266, 603979776⟩, 26, [], 26⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575573266 603979776 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 62750 (mod 65536): B = 578310418 (mod 603979776), clock 26, endpoint 41217221 + 43046721 z. -/
def route349 : Chain :=
  ⟨⟨578310418, 603979776⟩, 26, [], 26⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578310418 603979776 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 62805 (mod 65536): B = 578817298 (mod 603979776), clock 26, endpoint 41253347 + 43046721 z. -/
def route350 : Chain :=
  ⟨⟨578817298, 603979776⟩, 26, [], 26⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 578817298 603979776 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 62917 (mod 65536): B = 579849490 (mod 603979776), clock 26, endpoint 41326913 + 43046721 z. -/
def route351 : Chain :=
  ⟨⟨579849490, 603979776⟩, 26, [], 26⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 579849490 603979776 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 62935 (mod 65536): B = 580015378 (mod 603979776), clock 26, endpoint 41338736 + 43046721 z. -/
def route352 : Chain :=
  ⟨⟨580015378, 603979776⟩, 26, [], 26⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 580015378 603979776 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 63069 (mod 65536): B = 581250322 (mod 603979776), clock 26, endpoint 13808918 + 14348907 z. -/
def route353 : Chain :=
  ⟨⟨581250322, 603979776⟩, 26, [], 26⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581250322 603979776 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 63170 (mod 65536): B = 582181138 (mod 603979776), clock 26, endpoint 124479281 + 129140163 z. -/
def route354 : Chain :=
  ⟨⟨582181138, 603979776⟩, 26, [], 26⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 582181138 603979776 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 63463 (mod 65536): B = 584881426 (mod 603979776), clock 26, endpoint 13895183 + 14348907 z. -/
def route355 : Chain :=
  ⟨⟨584881426, 603979776⟩, 26, [], 26⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 584881426 603979776 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 63482 (mod 65536): B = 585056530 (mod 603979776), clock 26, endpoint 41698028 + 43046721 z. -/
def route356 : Chain :=
  ⟨⟨585056530, 603979776⟩, 26, [], 26⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 585056530 603979776 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 63848 (mod 65536): B = 588429586 (mod 603979776), clock 26, endpoint 125815295 + 129140163 z. -/
def route357 : Chain :=
  ⟨⟨588429586, 603979776⟩, 26, [], 26⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588429586 603979776 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 64160 (mod 65536): B = 591304978 (mod 603979776), clock 26, endpoint 42143366 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨591304978, 603979776⟩, 26, [], 26⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 591304978 603979776 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 64384 (mod 65536): B = 593369362 (mod 603979776), clock 26, endpoint 380614484 + 387420489 z. -/
def route359 : Chain :=
  ⟨⟨593369362, 603979776⟩, 26, [], 26⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 593369362 603979776 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 64557 (mod 65536): B = 594963730 (mod 603979776), clock 26, endpoint 42404132 + 43046721 z. -/
def route360 : Chain :=
  ⟨⟨594963730, 603979776⟩, 26, [], 26⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 594963730 603979776 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 64670 (mod 65536): B = 596005138 (mod 603979776), clock 26, endpoint 42478355 + 43046721 z. -/
def route361 : Chain :=
  ⟨⟨596005138, 603979776⟩, 26, [], 26⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596005138 603979776 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 64846 (mod 65536): B = 597627154 (mod 603979776), clock 26, endpoint 127781876 + 129140163 z. -/
def route362 : Chain :=
  ⟨⟨597627154, 603979776⟩, 26, [], 26⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 597627154 603979776 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 64946 (mod 65536): B = 598548754 (mod 603979776), clock 26, endpoint 127978928 + 129140163 z. -/
def route363 : Chain :=
  ⟨⟨598548754, 603979776⟩, 26, [], 26⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598548754 603979776 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 65161 (mod 65536): B = 600530194 (mod 603979776), clock 26, endpoint 14266955 + 14348907 z. -/
def route364 : Chain :=
  ⟨⟨600530194, 603979776⟩, 26, [], 26⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600530194 603979776 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 65172 (mod 65536): B = 600631570 (mod 603979776), clock 26, endpoint 128424266 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨600631570, 603979776⟩, 26, [], 26⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 600631570 603979776 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 65387 (mod 65536): B = 602613010 (mod 603979776), clock 26, endpoint 14316437 + 14348907 z. -/
def route366 : Chain :=
  ⟨⟨602613010, 603979776⟩, 26, [], 26⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 602613010 603979776 :=
  path (face J) hinv route366 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth16
