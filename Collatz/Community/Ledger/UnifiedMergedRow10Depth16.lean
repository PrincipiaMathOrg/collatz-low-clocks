import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10) depth 16: 445 merged classes

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow10Depth15 and earlier batches); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 50, 106, 248, 588, 596, 616, 1058, 1116, 1218, 1351, 1418, 1437, 1445, 1520, 1878, 1917, 2059, 2172, 2341, 2429, 2500, 2594, 2679, 2869, 2924, 3095, 3303, 3317, 3414, 3612, 3783, 3899, 3906, 4159, 4295, 4366, 4460, 4884, 5060, 5087, 5196, 5530, 5564, 5610, 5791, 5960, 6031, 6583, 6926, 6940, 6949, 6986, 7146, 7476, 7696, 8098, 8164, 8167, 8794, 8901, 8922, 8928, 9012, 9295, 9296, 9474, 9634, 9654, 9692, 9757, 9964, 9987, 10030, 10172, 10315, 10388, 10455, 10482, 10541, 10559, 10568, 10570, 10672, 10685, 11068, 11114, 11181, 11360, 11389, 11447, 11872, 11924, 12181, 12312, 12490, 12524, 12651, 12821, 13000, 13003, 13029, 13058, 13255, 13368, 13394, 13512, 13526, 13602, 13904, 14620, 14687, 14800, 14808, 14978, 15063, 15516, 15628, 15986, 16139, 16157, 16228, 16718, 16760, 16779, 17013, 17221, 17359, 17522, 18032, 18094, 18136, 18711, 18738, 19124, 19223, 19871, 20011, 20124, 20285, 20522, 20832, 20840, 20888, 21204, 21368, 21511, 21946, 22076, 22264, 22316, 22503, 22559, 22640, 22932, 23010, 23190, 23621, 23692, 23695, 23743, 23824, 24063, 24199, 24336, 24402, 24619, 24804, 24959, 25469, 25695, 25783, 25796, 25808, 25816, 26204, 26222, 26288, 26670, 26712, 26800, 26827, 26922, 27127, 27240, 27335, 27479, 27546, 27662, 27688, 27914, 27975, 27983, 28021, 28046, 28157, 28183, 28335, 28351, 28530, 28566, 28788, 29029, 29078, 29290, 29341, 29410, 29445, 29661, 29906, 29934, 29935, 30180, 30396, 30402, 30474, 30557, 31293, 31311, 31320, 31778, 31820, 32046, 32268, 32298, 32340, 32555, 32962, 33260, 33272, 33525, 33573, 33644, 33949, 34074, 34128, 34134, 34164, 34250, 34511, 34543, 34676, 34786, 34912, 35056, 35378, 35532, 35552, 35646, 35703, 35760, 36239, 36552, 36738, 36796, 36805, 36909, 37079, 37087, 37192, 37285, 37400, 37644, 37739, 37860, 37866, 37908, 38023, 38162, 38991, 39050, 39674, 39726, 39732, 40235, 40354, 40528, 40754, 40916, 41108, 41131, 41163, 41384, 41413, 41538, 41592, 41781, 42204, 42263, 42507, 42620, 42666, 42685, 42827, 43263, 43506, 44116, 44378, 44656, 44863, 44951, 45154, 45198, 45270, 45324, 45483, 45850, 46026, 46102, 46239, 46635, 46706, 46748, 46926, 47125, 47758, 47818, 47992, 48087, 48434, 48514, 48622, 48650, 48811, 48861, 49330, 49471, 49840, 49980, 50093, 50306, 50367, 50460, 50461, 50796, 50826, 50868, 51044, 51138, 51700, 51733, 51738, 51837, 51950, 52158, 52175, 52215, 52299, 52359, 52392, 52524, 52525, 52528, 52811, 52910, 53037, 53314, 53356, 53400, 53435, 53477, 53599, 53703, 53712, 53816, 53846, 54023, 54032, 54165, 54220, 54314, 54415, 54484, 54533, 54588, 54677, 54767, 54799, 54928, 55012, 55069, 55664, 55691, 55930, 55965, 55973, 56020, 56714, 56802, 56878, 56995, 57046, 57548, 57578, 57896, 57925, 57944, 58123, 58207, 58320, 58386, 58508, 58635, 59197, 59202, 59301, 59391, 59444, 59479, 59630, 59879, 59903, 60066, 60526, 61167, 61176, 61280, 61375, 61656, 61855, 61978, 61997, 62005, 62053, 62367, 62476, 62533, 62644, 62862, 63429, 63495, 63805, 64007, 64090, 64106, 64266, 64378, 64398, 64719, 64786, 64890, 64989, 65134, 65228, 65234, 65501 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 32, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 445/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from
mali's largest paid row-10 class `n = 1 (mod 8)` (further
depth-16 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow10Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 50 (mod 65536): B = 29880082 (mod 38654705664), clock 32, endpoint 299477 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨29880082, 38654705664⟩, 32, [], 32⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29880082 38654705664 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 106 (mod 65536): B = 62910226 (mod 38654705664), clock 32, endpoint 5674718 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨62910226, 38654705664⟩, 32, [], 32⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62910226 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 248 (mod 65536): B = 146665234 (mod 38654705664), clock 32, endpoint 4409903 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨146665234, 38654705664⟩, 32, [], 32⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146665234 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 588 (mod 65536): B = 347205394 (mod 38654705664), clock 32, endpoint 1159967 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨347205394, 38654705664⟩, 32, [], 32⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 347205394 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 596 (mod 65536): B = 351923986 (mod 38654705664), clock 32, endpoint 31744730 + 3486784401 z. -/
def route4 : Chain :=
  ⟨⟨351923986, 38654705664⟩, 32, [], 32⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 351923986 38654705664 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 616 (mod 65536): B = 363720466 (mod 38654705664), clock 32, endpoint 3645425 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨363720466, 38654705664⟩, 32, [], 32⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 363720466 38654705664 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1058 (mod 65536): B = 624422674 (mod 38654705664), clock 32, endpoint 18775010 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨624422674, 38654705664⟩, 32, [], 32⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 624422674 38654705664 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1116 (mod 65536): B = 658632466 (mod 38654705664), clock 32, endpoint 2200403 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨658632466, 38654705664⟩, 32, [], 32⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 658632466 38654705664 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1218 (mod 65536): B = 718794514 (mod 38654705664), clock 32, endpoint 64837685 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨718794514, 38654705664⟩, 32, [], 32⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 718794514 38654705664 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1351 (mod 65536): B = 797241106 (mod 38654705664), clock 32, endpoint 7990427 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨797241106, 38654705664⟩, 32, [], 32⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 797241106 38654705664 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1418 (mod 65536): B = 836759314 (mod 38654705664), clock 32, endpoint 25159502 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨836759314, 38654705664⟩, 32, [], 32⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836759314 38654705664 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1437 (mod 65536): B = 847965970 (mod 38654705664), clock 32, endpoint 2832941 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨847965970, 38654705664⟩, 32, [], 32⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 847965970 38654705664 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1445 (mod 65536): B = 852684562 (mod 38654705664), clock 32, endpoint 8546114 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨852684562, 38654705664⟩, 32, [], 32⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 852684562 38654705664 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1520 (mod 65536): B = 896921362 (mod 38654705664), clock 32, endpoint 80905331 + 3486784401 z. -/
def route13 : Chain :=
  ⟨⟨896921362, 38654705664⟩, 32, [], 32⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 896921362 38654705664 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1878 (mod 65536): B = 1108078354 (mod 38654705664), clock 32, endpoint 11105822 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨1108078354, 38654705664⟩, 32, [], 32⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1108078354 38654705664 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1917 (mod 65536): B = 1131081490 (mod 38654705664), clock 32, endpoint 11336375 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨1131081490, 38654705664⟩, 32, [], 32⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131081490 38654705664 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2059 (mod 65536): B = 1214836498 (mod 38654705664), clock 32, endpoint 4058606 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨1214836498, 38654705664⟩, 32, [], 32⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1214836498 38654705664 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2172 (mod 65536): B = 1281486610 (mod 38654705664), clock 32, endpoint 4281275 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨1281486610, 38654705664⟩, 32, [], 32⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1281486610 38654705664 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2341 (mod 65536): B = 1381166866 (mod 38654705664), clock 32, endpoint 4614293 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨1381166866, 38654705664⟩, 32, [], 32⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1381166866 38654705664 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2429 (mod 65536): B = 1433071378 (mod 38654705664), clock 32, endpoint 1595900 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨1433071378, 38654705664⟩, 32, [], 32⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1433071378 38654705664 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2500 (mod 65536): B = 1474948882 (mod 38654705664), clock 32, endpoint 14782817 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨1474948882, 38654705664⟩, 32, [], 32⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474948882 38654705664 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2594 (mod 65536): B = 1530392338 (mod 38654705664), clock 32, endpoint 138046538 + 3486784401 z. -/
def route21 : Chain :=
  ⟨⟨1530392338, 38654705664⟩, 32, [], 32⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1530392338 38654705664 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2679 (mod 65536): B = 1580527378 (mod 38654705664), clock 32, endpoint 427706669 + 10460353203 z. -/
def route22 : Chain :=
  ⟨⟨1580527378, 38654705664⟩, 32, [], 32⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1580527378 38654705664 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2869 (mod 65536): B = 1692593938 (mod 38654705664), clock 32, endpoint 5654729 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨1692593938, 38654705664⟩, 32, [], 32⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1692593938 38654705664 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2924 (mod 65536): B = 1725034258 (mod 38654705664), clock 32, endpoint 51867965 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨1725034258, 38654705664⟩, 32, [], 32⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725034258 38654705664 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3095 (mod 65536): B = 1825894162 (mod 38654705664), clock 32, endpoint 6100067 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨1825894162, 38654705664⟩, 32, [], 32⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1825894162 38654705664 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3303 (mod 65536): B = 1948577554 (mod 38654705664), clock 32, endpoint 6509936 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨1948577554, 38654705664⟩, 32, [], 32⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948577554 38654705664 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3317 (mod 65536): B = 1956835090 (mod 38654705664), clock 32, endpoint 19612568 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨1956835090, 38654705664⟩, 32, [], 32⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956835090 38654705664 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3414 (mod 65536): B = 2014048018 (mod 38654705664), clock 32, endpoint 60557969 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨2014048018, 38654705664⟩, 32, [], 32⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014048018 38654705664 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3612 (mod 65536): B = 2130833170 (mod 38654705664), clock 32, endpoint 192208322 + 3486784401 z. -/
def route29 : Chain :=
  ⟨⟨2130833170, 38654705664⟩, 32, [], 32⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2130833170 38654705664 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3783 (mod 65536): B = 2231693074 (mod 38654705664), clock 32, endpoint 22367360 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨2231693074, 38654705664⟩, 32, [], 32⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2231693074 38654705664 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3899 (mod 65536): B = 2300112658 (mod 38654705664), clock 32, endpoint 2561456 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨2300112658, 38654705664⟩, 32, [], 32⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2300112658 38654705664 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3906 (mod 65536): B = 2304241426 (mod 38654705664), clock 32, endpoint 69283442 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨2304241426, 38654705664⟩, 32, [], 32⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2304241426 38654705664 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4159 (mod 65536): B = 2453466898 (mod 38654705664), clock 32, endpoint 24590108 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨2453466898, 38654705664⟩, 32, [], 32⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2453466898 38654705664 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4295 (mod 65536): B = 2533682962 (mod 38654705664), clock 32, endpoint 2821565 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨2533682962, 38654705664⟩, 32, [], 32⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2533682962 38654705664 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4366 (mod 65536): B = 2575560466 (mod 38654705664), clock 32, endpoint 25813802 + 387420489 z. -/
def route35 : Chain :=
  ⟨⟨2575560466, 38654705664⟩, 32, [], 32⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2575560466 38654705664 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4460 (mod 65536): B = 2631003922 (mod 38654705664), clock 32, endpoint 237325403 + 3486784401 z. -/
def route36 : Chain :=
  ⟨⟨2631003922, 38654705664⟩, 32, [], 32⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2631003922 38654705664 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4884 (mod 65536): B = 2881089298 (mod 38654705664), clock 32, endpoint 779651831 + 10460353203 z. -/
def route37 : Chain :=
  ⟨⟨2881089298, 38654705664⟩, 32, [], 32⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2881089298 38654705664 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5060 (mod 65536): B = 2984898322 (mod 38654705664), clock 32, endpoint 89749289 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨2984898322, 38654705664⟩, 32, [], 32⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2984898322 38654705664 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5087 (mod 65536): B = 3000823570 (mod 38654705664), clock 32, endpoint 3341783 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨3000823570, 38654705664⟩, 32, [], 32⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000823570 38654705664 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5196 (mod 65536): B = 3065114386 (mod 38654705664), clock 32, endpoint 30720404 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨3065114386, 38654705664⟩, 32, [], 32⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3065114386 38654705664 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5530 (mod 65536): B = 3262115602 (mod 38654705664), clock 32, endpoint 294253796 + 3486784401 z. -/
def route41 : Chain :=
  ⟨⟨3262115602, 38654705664⟩, 32, [], 32⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3262115602 38654705664 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5564 (mod 65536): B = 3282169618 (mod 38654705664), clock 32, endpoint 10965287 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨3282169618, 38654705664⟩, 32, [], 32⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3282169618 38654705664 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5610 (mod 65536): B = 3309301522 (mod 38654705664), clock 32, endpoint 33167792 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨3309301522, 38654705664⟩, 32, [], 32⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3309301522 38654705664 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5791 (mod 65536): B = 3416059666 (mod 38654705664), clock 32, endpoint 11412596 + 129140163 z. -/
def route44 : Chain :=
  ⟨⟨3416059666, 38654705664⟩, 32, [], 32⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3416059666 38654705664 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5960 (mod 65536): B = 3515739922 (mod 38654705664), clock 32, endpoint 11745614 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨3515739922, 38654705664⟩, 32, [], 32⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3515739922 38654705664 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 6031 (mod 65536): B = 3557617426 (mod 38654705664), clock 32, endpoint 35656562 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨3557617426, 38654705664⟩, 32, [], 32⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3557617426 38654705664 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 6583 (mod 65536): B = 3883200274 (mod 38654705664), clock 32, endpoint 12973250 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨3883200274, 38654705664⟩, 32, [], 32⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3883200274 38654705664 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 6926 (mod 65536): B = 4085509906 (mod 38654705664), clock 32, endpoint 122842244 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨4085509906, 38654705664⟩, 32, [], 32⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4085509906 38654705664 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 6940 (mod 65536): B = 4093767442 (mod 38654705664), clock 32, endpoint 13676726 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨4093767442, 38654705664⟩, 32, [], 32⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4093767442 38654705664 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 6949 (mod 65536): B = 4099075858 (mod 38654705664), clock 32, endpoint 41083382 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨4099075858, 38654705664⟩, 32, [], 32⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4099075858 38654705664 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6986 (mod 65536): B = 4120899346 (mod 38654705664), clock 32, endpoint 41302109 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨4120899346, 38654705664⟩, 32, [], 32⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4120899346 38654705664 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 7146 (mod 65536): B = 4215271186 (mod 38654705664), clock 32, endpoint 126743879 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨4215271186, 38654705664⟩, 32, [], 32⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4215271186 38654705664 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 7476 (mod 65536): B = 4409913106 (mod 38654705664), clock 32, endpoint 44198777 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨4409913106, 38654705664⟩, 32, [], 32⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4409913106 38654705664 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 7696 (mod 65536): B = 4539674386 (mod 38654705664), clock 32, endpoint 45499322 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨4539674386, 38654705664⟩, 32, [], 32⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4539674386 38654705664 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 8098 (mod 65536): B = 4776783634 (mod 38654705664), clock 32, endpoint 47875772 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨4776783634, 38654705664⟩, 32, [], 32⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4776783634 38654705664 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 8164 (mod 65536): B = 4815712018 (mod 38654705664), clock 32, endpoint 144797807 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨4815712018, 38654705664⟩, 32, [], 32⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4815712018 38654705664 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 8167 (mod 65536): B = 4817481490 (mod 38654705664), clock 32, endpoint 16094558 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨4817481490, 38654705664⟩, 32, [], 32⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4817481490 38654705664 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 8794 (mod 65536): B = 5187301138 (mod 38654705664), clock 32, endpoint 155970668 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨5187301138, 38654705664⟩, 32, [], 32⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5187301138 38654705664 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 8901 (mod 65536): B = 5250412306 (mod 38654705664), clock 32, endpoint 17540921 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨5250412306, 38654705664⟩, 32, [], 32⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5250412306 38654705664 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 8922 (mod 65536): B = 5262798610 (mod 38654705664), clock 32, endpoint 474722129 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨5262798610, 38654705664⟩, 32, [], 32⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5262798610 38654705664 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 8928 (mod 65536): B = 5266337554 (mod 38654705664), clock 32, endpoint 52782374 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨5266337554, 38654705664⟩, 32, [], 32⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5266337554 38654705664 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 9012 (mod 65536): B = 5315882770 (mod 38654705664), clock 32, endpoint 159836834 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨5315882770, 38654705664⟩, 32, [], 32⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5315882770 38654705664 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 9295 (mod 65536): B = 5482802962 (mod 38654705664), clock 32, endpoint 164855756 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨5482802962, 38654705664⟩, 32, [], 32⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482802962 38654705664 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 9296 (mod 65536): B = 5483392786 (mod 38654705664), clock 32, endpoint 18319277 + 129140163 z. -/
def route64 : Chain :=
  ⟨⟨5483392786, 38654705664⟩, 32, [], 32⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5483392786 38654705664 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 9474 (mod 65536): B = 5588381458 (mod 38654705664), clock 32, endpoint 56010089 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨5588381458, 38654705664⟩, 32, [], 32⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5588381458 38654705664 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 9634 (mod 65536): B = 5682753298 (mod 38654705664), clock 32, endpoint 170867819 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨5682753298, 38654705664⟩, 32, [], 32⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5682753298 38654705664 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 9654 (mod 65536): B = 5694549778 (mod 38654705664), clock 32, endpoint 19024724 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨5694549778, 38654705664⟩, 32, [], 32⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5694549778 38654705664 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 9692 (mod 65536): B = 5716963090 (mod 38654705664), clock 32, endpoint 19099604 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨5716963090, 38654705664⟩, 32, [], 32⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5716963090 38654705664 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 9757 (mod 65536): B = 5755301650 (mod 38654705664), clock 32, endpoint 57683063 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨5755301650, 38654705664⟩, 32, [], 32⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5755301650 38654705664 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 9964 (mod 65536): B = 5877395218 (mod 38654705664), clock 32, endpoint 58906757 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨5877395218, 38654705664⟩, 32, [], 32⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5877395218 38654705664 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 9987 (mod 65536): B = 5890961170 (mod 38654705664), clock 32, endpoint 2186768 + 14348907 z. -/
def route71 : Chain :=
  ⟨⟨5890961170, 38654705664⟩, 32, [], 32⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5890961170 38654705664 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 10030 (mod 65536): B = 5916323602 (mod 38654705664), clock 32, endpoint 177890762 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨5916323602, 38654705664⟩, 32, [], 32⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5916323602 38654705664 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 10172 (mod 65536): B = 6000078610 (mod 38654705664), clock 32, endpoint 60136364 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨6000078610, 38654705664⟩, 32, [], 32⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000078610 38654705664 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 10315 (mod 65536): B = 6084423442 (mod 38654705664), clock 32, endpoint 20327240 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨6084423442, 38654705664⟩, 32, [], 32⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6084423442 38654705664 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 10388 (mod 65536): B = 6127480594 (mod 38654705664), clock 32, endpoint 184239785 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨6127480594, 38654705664⟩, 32, [], 32⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6127480594 38654705664 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 10455 (mod 65536): B = 6166998802 (mod 38654705664), clock 32, endpoint 61809338 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨6166998802, 38654705664⟩, 32, [], 32⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6166998802 38654705664 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 10482 (mod 65536): B = 6182924050 (mod 38654705664), clock 32, endpoint 1673161616 + 10460353203 z. -/
def route77 : Chain :=
  ⟨⟨6182924050, 38654705664⟩, 32, [], 32⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6182924050 38654705664 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 10541 (mod 65536): B = 6217723666 (mod 38654705664), clock 32, endpoint 20772578 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨6217723666, 38654705664⟩, 32, [], 32⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6217723666 38654705664 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 10559 (mod 65536): B = 6228340498 (mod 38654705664), clock 32, endpoint 20808047 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨6228340498, 38654705664⟩, 32, [], 32⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6228340498 38654705664 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 10568 (mod 65536): B = 6233648914 (mod 38654705664), clock 32, endpoint 62477345 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨6233648914, 38654705664⟩, 32, [], 32⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6233648914 38654705664 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 10570 (mod 65536): B = 6234828562 (mod 38654705664), clock 32, endpoint 187467500 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨6234828562, 38654705664⟩, 32, [], 32⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6234828562 38654705664 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 10672 (mod 65536): B = 6294990610 (mod 38654705664), clock 32, endpoint 21030716 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨6294990610, 38654705664⟩, 32, [], 32⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6294990610 38654705664 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 10685 (mod 65536): B = 6302658322 (mod 38654705664), clock 32, endpoint 7018778 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨6302658322, 38654705664⟩, 32, [], 32⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6302658322 38654705664 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 11068 (mod 65536): B = 6528560914 (mod 38654705664), clock 32, endpoint 21811043 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨6528560914, 38654705664⟩, 32, [], 32⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6528560914 38654705664 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 11114 (mod 65536): B = 6555692818 (mod 38654705664), clock 32, endpoint 65705060 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨6555692818, 38654705664⟩, 32, [], 32⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6555692818 38654705664 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 11181 (mod 65536): B = 6595211026 (mod 38654705664), clock 32, endpoint 22033712 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨6595211026, 38654705664⟩, 32, [], 32⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6595211026 38654705664 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 11360 (mod 65536): B = 6700789522 (mod 38654705664), clock 32, endpoint 67159307 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨6700789522, 38654705664⟩, 32, [], 32⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6700789522 38654705664 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 11389 (mod 65536): B = 6717894418 (mod 38654705664), clock 32, endpoint 22443581 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨6717894418, 38654705664⟩, 32, [], 32⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6717894418 38654705664 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 11447 (mod 65536): B = 6752104210 (mod 38654705664), clock 32, endpoint 22557872 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨6752104210, 38654705664⟩, 32, [], 32⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6752104210 38654705664 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 11872 (mod 65536): B = 7002779410 (mod 38654705664), clock 32, endpoint 7798448 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨7002779410, 38654705664⟩, 32, [], 32⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7002779410 38654705664 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 11924 (mod 65536): B = 7033450258 (mod 38654705664), clock 32, endpoint 634440863 + 3486784401 z. -/
def route91 : Chain :=
  ⟨⟨7033450258, 38654705664⟩, 32, [], 32⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7033450258 38654705664 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 12181 (mod 65536): B = 7185035026 (mod 38654705664), clock 32, endpoint 24004235 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨7185035026, 38654705664⟩, 32, [], 32⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7185035026 38654705664 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 12312 (mod 65536): B = 7262301970 (mod 38654705664), clock 32, endpoint 24262373 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨7262301970, 38654705664⟩, 32, [], 32⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7262301970 38654705664 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 12490 (mod 65536): B = 7367290642 (mod 38654705664), clock 32, endpoint 73839377 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨7367290642, 38654705664⟩, 32, [], 32⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7367290642 38654705664 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 12524 (mod 65536): B = 7387344658 (mod 38654705664), clock 32, endpoint 222121109 + 1162261467 z. -/
def route95 : Chain :=
  ⟨⟨7387344658, 38654705664⟩, 32, [], 32⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7387344658 38654705664 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 12651 (mod 65536): B = 7462252306 (mod 38654705664), clock 32, endpoint 24930380 + 129140163 z. -/
def route96 : Chain :=
  ⟨⟨7462252306, 38654705664⟩, 32, [], 32⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7462252306 38654705664 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 12821 (mod 65536): B = 7562522386 (mod 38654705664), clock 32, endpoint 25265369 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨7562522386, 38654705664⟩, 32, [], 32⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7562522386 38654705664 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 13000 (mod 65536): B = 7668100882 (mod 38654705664), clock 32, endpoint 76854278 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨7668100882, 38654705664⟩, 32, [], 32⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7668100882 38654705664 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 13003 (mod 65536): B = 7669870354 (mod 38654705664), clock 32, endpoint 8541335 + 43046721 z. -/
def route99 : Chain :=
  ⟨⟨7669870354, 38654705664⟩, 32, [], 32⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7669870354 38654705664 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 13029 (mod 65536): B = 7685205778 (mod 38654705664), clock 32, endpoint 25675238 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨7685205778, 38654705664⟩, 32, [], 32⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7685205778 38654705664 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 13058 (mod 65536): B = 7702310674 (mod 38654705664), clock 32, endpoint 231591440 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨7702310674, 38654705664⟩, 32, [], 32⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7702310674 38654705664 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 13255 (mod 65536): B = 7818506002 (mod 38654705664), clock 32, endpoint 26120576 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨7818506002, 38654705664⟩, 32, [], 32⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7818506002 38654705664 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 13368 (mod 65536): B = 7885156114 (mod 38654705664), clock 32, endpoint 26343245 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨7885156114, 38654705664⟩, 32, [], 32⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7885156114 38654705664 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 13394 (mod 65536): B = 7900491538 (mod 38654705664), clock 32, endpoint 6413858093 + 31381059609 z. -/
def route104 : Chain :=
  ⟨⟨7900491538, 38654705664⟩, 32, [], 32⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7900491538 38654705664 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 13512 (mod 65536): B = 7970090770 (mod 38654705664), clock 32, endpoint 8875667 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨7970090770, 38654705664⟩, 32, [], 32⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7970090770 38654705664 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 13526 (mod 65536): B = 7978348306 (mod 38654705664), clock 32, endpoint 719673842 + 3486784401 z. -/
def route106 : Chain :=
  ⟨⟨7978348306, 38654705664⟩, 32, [], 32⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7978348306 38654705664 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 13602 (mod 65536): B = 8023174930 (mod 38654705664), clock 32, endpoint 80413040 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨8023174930, 38654705664⟩, 32, [], 32⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8023174930 38654705664 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 13904 (mod 65536): B = 8201301778 (mod 38654705664), clock 32, endpoint 82198334 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨8201301778, 38654705664⟩, 32, [], 32⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8201301778 38654705664 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 14620 (mod 65536): B = 8623615762 (mod 38654705664), clock 32, endpoint 86431016 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨8623615762, 38654705664⟩, 32, [], 32⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8623615762 38654705664 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 14687 (mod 65536): B = 8663133970 (mod 38654705664), clock 32, endpoint 28942364 + 129140163 z. -/
def route110 : Chain :=
  ⟨⟨8663133970, 38654705664⟩, 32, [], 32⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8663133970 38654705664 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 14800 (mod 65536): B = 8729784082 (mod 38654705664), clock 32, endpoint 29165033 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨8729784082, 38654705664⟩, 32, [], 32⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8729784082 38654705664 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 14808 (mod 65536): B = 8734502674 (mod 38654705664), clock 32, endpoint 787881512 + 3486784401 z. -/
def route112 : Chain :=
  ⟨⟨8734502674, 38654705664⟩, 32, [], 32⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8734502674 38654705664 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 14978 (mod 65536): B = 8834772754 (mod 38654705664), clock 32, endpoint 88547357 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨8834772754, 38654705664⟩, 32, [], 32⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8834772754 38654705664 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 15063 (mod 65536): B = 8884907794 (mod 38654705664), clock 32, endpoint 267149522 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨8884907794, 38654705664⟩, 32, [], 32⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8884907794 38654705664 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 15516 (mod 65536): B = 9152098066 (mod 38654705664), clock 32, endpoint 30575927 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨9152098066, 38654705664⟩, 32, [], 32⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9152098066 38654705664 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 15628 (mod 65536): B = 9218158354 (mod 38654705664), clock 32, endpoint 277169627 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨9218158354, 38654705664⟩, 32, [], 32⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9218158354 38654705664 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 15986 (mod 65536): B = 9429315346 (mod 38654705664), clock 32, endpoint 283518650 + 1162261467 z. -/
def route117 : Chain :=
  ⟨⟨9429315346, 38654705664⟩, 32, [], 32⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9429315346 38654705664 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 16139 (mod 65536): B = 9519558418 (mod 38654705664), clock 32, endpoint 31803563 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨9519558418, 38654705664⟩, 32, [], 32⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9519558418 38654705664 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 16157 (mod 65536): B = 9530175250 (mod 38654705664), clock 32, endpoint 31839032 + 129140163 z. -/
def route119 : Chain :=
  ⟨⟨9530175250, 38654705664⟩, 32, [], 32⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9530175250 38654705664 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 16228 (mod 65536): B = 9572052754 (mod 38654705664), clock 32, endpoint 95936816 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨9572052754, 38654705664⟩, 32, [], 32⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9572052754 38654705664 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 16718 (mod 65536): B = 9861066514 (mod 38654705664), clock 32, endpoint 98833484 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨9861066514, 38654705664⟩, 32, [], 32⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9861066514 38654705664 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 16760 (mod 65536): B = 9885839122 (mod 38654705664), clock 32, endpoint 33027257 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨9885839122, 38654705664⟩, 32, [], 32⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9885839122 38654705664 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 16779 (mod 65536): B = 9897045778 (mod 38654705664), clock 32, endpoint 33064697 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨9897045778, 38654705664⟩, 32, [], 32⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9897045778 38654705664 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 17013 (mod 65536): B = 10035064594 (mod 38654705664), clock 32, endpoint 8146769096 + 31381059609 z. -/
def route124 : Chain :=
  ⟨⟨10035064594, 38654705664⟩, 32, [], 32⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10035064594 38654705664 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 17221 (mod 65536): B = 10157747986 (mod 38654705664), clock 32, endpoint 101807003 + 387420489 z. -/
def route125 : Chain :=
  ⟨⟨10157747986, 38654705664⟩, 32, [], 32⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10157747986 38654705664 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 17359 (mod 65536): B = 10239143698 (mod 38654705664), clock 32, endpoint 102622799 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨10239143698, 38654705664⟩, 32, [], 32⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10239143698 38654705664 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 17522 (mod 65536): B = 10335285010 (mod 38654705664), clock 32, endpoint 932277458 + 3486784401 z. -/
def route127 : Chain :=
  ⟨⟨10335285010, 38654705664⟩, 32, [], 32⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10335285010 38654705664 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 18032 (mod 65536): B = 10636095250 (mod 38654705664), clock 32, endpoint 106601285 + 387420489 z. -/
def route128 : Chain :=
  ⟨⟨10636095250, 38654705664⟩, 32, [], 32⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10636095250 38654705664 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 18094 (mod 65536): B = 10672664338 (mod 38654705664), clock 32, endpoint 106967801 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨10672664338, 38654705664⟩, 32, [], 32⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10672664338 38654705664 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 18136 (mod 65536): B = 10697436946 (mod 38654705664), clock 32, endpoint 35738696 + 129140163 z. -/
def route130 : Chain :=
  ⟨⟨10697436946, 38654705664⟩, 32, [], 32⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10697436946 38654705664 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 18711 (mod 65536): B = 11036585746 (mod 38654705664), clock 32, endpoint 110615240 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨11036585746, 38654705664⟩, 32, [], 32⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11036585746 38654705664 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 18738 (mod 65536): B = 11052510994 (mod 38654705664), clock 32, endpoint 332324552 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨11052510994, 38654705664⟩, 32, [], 32⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11052510994 38654705664 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 19124 (mod 65536): B = 11280183058 (mod 38654705664), clock 32, endpoint 1017510437 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨11280183058, 38654705664⟩, 32, [], 32⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11280183058 38654705664 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 19223 (mod 65536): B = 11338575634 (mod 38654705664), clock 32, endpoint 12626885 + 43046721 z. -/
def route134 : Chain :=
  ⟨⟨11338575634, 38654705664⟩, 32, [], 32⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11338575634 38654705664 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 19871 (mod 65536): B = 11720781586 (mod 38654705664), clock 32, endpoint 39157553 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨11720781586, 38654705664⟩, 32, [], 32⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11720781586 38654705664 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 20011 (mod 65536): B = 11803356946 (mod 38654705664), clock 32, endpoint 118300277 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨11803356946, 38654705664⟩, 32, [], 32⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11803356946 38654705664 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 20124 (mod 65536): B = 11870007058 (mod 38654705664), clock 32, endpoint 118968284 + 387420489 z. -/
def route137 : Chain :=
  ⟨⟨11870007058, 38654705664⟩, 32, [], 32⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11870007058 38654705664 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 20285 (mod 65536): B = 11964968722 (mod 38654705664), clock 32, endpoint 39973349 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨11964968722, 38654705664⟩, 32, [], 32⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11964968722 38654705664 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 20522 (mod 65536): B = 12104757010 (mod 38654705664), clock 32, endpoint 363963260 + 1162261467 z. -/
def route139 : Chain :=
  ⟨⟨12104757010, 38654705664⟩, 32, [], 32⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12104757010 38654705664 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 20832 (mod 65536): B = 12287602450 (mod 38654705664), clock 32, endpoint 41051225 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨12287602450, 38654705664⟩, 32, [], 32⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12287602450 38654705664 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 20840 (mod 65536): B = 12292321042 (mod 38654705664), clock 32, endpoint 123200966 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨12292321042, 38654705664⟩, 32, [], 32⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12292321042 38654705664 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 20888 (mod 65536): B = 12320632594 (mod 38654705664), clock 32, endpoint 41161574 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨12320632594, 38654705664⟩, 32, [], 32⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12320632594 38654705664 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 21204 (mod 65536): B = 12507016978 (mod 38654705664), clock 32, endpoint 125352776 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨12507016978, 38654705664⟩, 32, [], 32⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12507016978 38654705664 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 21368 (mod 65536): B = 12603748114 (mod 38654705664), clock 32, endpoint 126322274 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨12603748114, 38654705664⟩, 32, [], 32⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12603748114 38654705664 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 21511 (mod 65536): B = 12688092946 (mod 38654705664), clock 32, endpoint 42389210 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨12688092946, 38654705664⟩, 32, [], 32⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12688092946 38654705664 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 21946 (mod 65536): B = 12944666386 (mod 38654705664), clock 32, endpoint 389217476 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨12944666386, 38654705664⟩, 32, [], 32⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12944666386 38654705664 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 22076 (mod 65536): B = 13021343506 (mod 38654705664), clock 32, endpoint 43502555 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨13021343506, 38654705664⟩, 32, [], 32⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13021343506 38654705664 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 22264 (mod 65536): B = 13132230418 (mod 38654705664), clock 32, endpoint 43873013 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨13132230418, 38654705664⟩, 32, [], 32⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13132230418 38654705664 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 22316 (mod 65536): B = 13162901266 (mod 38654705664), clock 32, endpoint 131926439 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨13162901266, 38654705664⟩, 32, [], 32⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13162901266 38654705664 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 22503 (mod 65536): B = 13273198354 (mod 38654705664), clock 32, endpoint 14781323 + 43046721 z. -/
def route150 : Chain :=
  ⟨⟨13273198354, 38654705664⟩, 32, [], 32⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13273198354 38654705664 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 22559 (mod 65536): B = 13306228498 (mod 38654705664), clock 32, endpoint 14818106 + 43046721 z. -/
def route151 : Chain :=
  ⟨⟨13306228498, 38654705664⟩, 32, [], 32⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13306228498 38654705664 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 22640 (mod 65536): B = 13354004242 (mod 38654705664), clock 32, endpoint 401525363 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨13354004242, 38654705664⟩, 32, [], 32⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13354004242 38654705664 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 22932 (mod 65536): B = 13526232850 (mod 38654705664), clock 32, endpoint 135567965 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨13526232850, 38654705664⟩, 32, [], 32⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13526232850 38654705664 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 23010 (mod 65536): B = 13572239122 (mod 38654705664), clock 32, endpoint 408087200 + 1162261467 z. -/
def route154 : Chain :=
  ⟨⟨13572239122, 38654705664⟩, 32, [], 32⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13572239122 38654705664 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 23190 (mod 65536): B = 13678407442 (mod 38654705664), clock 32, endpoint 411279446 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨13678407442, 38654705664⟩, 32, [], 32⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13678407442 38654705664 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 23621 (mod 65536): B = 13932621586 (mod 38654705664), clock 32, endpoint 46547012 + 129140163 z. -/
def route156 : Chain :=
  ⟨⟨13932621586, 38654705664⟩, 32, [], 32⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13932621586 38654705664 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 23692 (mod 65536): B = 13974499090 (mod 38654705664), clock 32, endpoint 140060756 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨13974499090, 38654705664⟩, 32, [], 32⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13974499090 38654705664 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 23695 (mod 65536): B = 13976268562 (mod 38654705664), clock 32, endpoint 420235472 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨13976268562, 38654705664⟩, 32, [], 32⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13976268562 38654705664 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 23743 (mod 65536): B = 14004580114 (mod 38654705664), clock 32, endpoint 140362247 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨14004580114, 38654705664⟩, 32, [], 32⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14004580114 38654705664 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 23824 (mod 65536): B = 14052355858 (mod 38654705664), clock 32, endpoint 140841083 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨14052355858, 38654705664⟩, 32, [], 32⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14052355858 38654705664 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 24063 (mod 65536): B = 14193323794 (mod 38654705664), clock 32, endpoint 142253948 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨14193323794, 38654705664⟩, 32, [], 32⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14193323794 38654705664 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 24199 (mod 65536): B = 14273539858 (mod 38654705664), clock 32, endpoint 15895325 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨14273539858, 38654705664⟩, 32, [], 32⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14273539858 38654705664 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 24336 (mod 65536): B = 14354345746 (mod 38654705664), clock 32, endpoint 431603417 + 1162261467 z. -/
def route163 : Chain :=
  ⟨⟨14354345746, 38654705664⟩, 32, [], 32⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14354345746 38654705664 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 24402 (mod 65536): B = 14393274130 (mod 38654705664), clock 32, endpoint 144257969 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨14393274130, 38654705664⟩, 32, [], 32⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14393274130 38654705664 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 24619 (mod 65536): B = 14521265938 (mod 38654705664), clock 32, endpoint 436622339 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨14521265938, 38654705664⟩, 32, [], 32⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14521265938 38654705664 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 24804 (mod 65536): B = 14630383378 (mod 38654705664), clock 32, endpoint 146634419 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨14630383378, 38654705664⟩, 32, [], 32⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14630383378 38654705664 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 24959 (mod 65536): B = 14721806098 (mod 38654705664), clock 32, endpoint 49183571 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨14721806098, 38654705664⟩, 32, [], 32⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14721806098 38654705664 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 25469 (mod 65536): B = 15022616338 (mod 38654705664), clock 32, endpoint 50188538 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨15022616338, 38654705664⟩, 32, [], 32⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15022616338 38654705664 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 25695 (mod 65536): B = 15155916562 (mod 38654705664), clock 32, endpoint 50633876 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨15155916562, 38654705664⟩, 32, [], 32⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15155916562 38654705664 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 25783 (mod 65536): B = 15207821074 (mod 38654705664), clock 32, endpoint 16935761 + 43046721 z. -/
def route170 : Chain :=
  ⟨⟨15207821074, 38654705664⟩, 32, [], 32⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15207821074 38654705664 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 25796 (mod 65536): B = 15215488786 (mod 38654705664), clock 32, endpoint 457496081 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨15215488786, 38654705664⟩, 32, [], 32⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15215488786 38654705664 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 25808 (mod 65536): B = 15222566674 (mod 38654705664), clock 32, endpoint 50856545 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨15222566674, 38654705664⟩, 32, [], 32⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15222566674 38654705664 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 25816 (mod 65536): B = 15227285266 (mod 38654705664), clock 32, endpoint 152616926 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨15227285266, 38654705664⟩, 32, [], 32⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15227285266 38654705664 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 26204 (mod 65536): B = 15456136978 (mod 38654705664), clock 32, endpoint 51636872 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨15456136978, 38654705664⟩, 32, [], 32⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15456136978 38654705664 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 26222 (mod 65536): B = 15466753810 (mod 38654705664), clock 32, endpoint 51672341 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨15466753810, 38654705664⟩, 32, [], 32⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15466753810 38654705664 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 26288 (mod 65536): B = 15505682194 (mod 38654705664), clock 32, endpoint 155407187 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨15505682194, 38654705664⟩, 32, [], 32⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15505682194 38654705664 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 26670 (mod 65536): B = 15730994962 (mod 38654705664), clock 32, endpoint 157665404 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨15730994962, 38654705664⟩, 32, [], 32⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15730994962 38654705664 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 26712 (mod 65536): B = 15755767570 (mod 38654705664), clock 32, endpoint 52637897 + 129140163 z. -/
def route178 : Chain :=
  ⟨⟨15755767570, 38654705664⟩, 32, [], 32⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15755767570 38654705664 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 26800 (mod 65536): B = 15807672082 (mod 38654705664), clock 32, endpoint 17603768 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨15807672082, 38654705664⟩, 32, [], 32⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15807672082 38654705664 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 26827 (mod 65536): B = 15823597330 (mod 38654705664), clock 32, endpoint 52864508 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨15823597330, 38654705664⟩, 32, [], 32⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15823597330 38654705664 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 26922 (mod 65536): B = 15879630610 (mod 38654705664), clock 32, endpoint 477465356 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨15879630610, 38654705664⟩, 32, [], 32⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15879630610 38654705664 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 27127 (mod 65536): B = 16000544530 (mod 38654705664), clock 32, endpoint 53455664 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨16000544530, 38654705664⟩, 32, [], 32⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16000544530 38654705664 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 27240 (mod 65536): B = 16067194642 (mod 38654705664), clock 32, endpoint 53678333 + 129140163 z. -/
def route183 : Chain :=
  ⟨⟨16067194642, 38654705664⟩, 32, [], 32⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16067194642 38654705664 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 27335 (mod 65536): B = 16123227922 (mod 38654705664), clock 32, endpoint 53865533 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨16123227922, 38654705664⟩, 32, [], 32⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16123227922 38654705664 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 27479 (mod 65536): B = 16208162578 (mod 38654705664), clock 32, endpoint 18049763 + 43046721 z. -/
def route185 : Chain :=
  ⟨⟨16208162578, 38654705664⟩, 32, [], 32⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16208162578 38654705664 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 27546 (mod 65536): B = 16247680786 (mod 38654705664), clock 32, endpoint 4396786292 + 10460353203 z. -/
def route186 : Chain :=
  ⟨⟨16247680786, 38654705664⟩, 32, [], 32⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16247680786 38654705664 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 27662 (mod 65536): B = 16316100370 (mod 38654705664), clock 32, endpoint 490589036 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨16316100370, 38654705664⟩, 32, [], 32⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16316100370 38654705664 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 27688 (mod 65536): B = 16331435794 (mod 38654705664), clock 32, endpoint 163683380 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨16331435794, 38654705664⟩, 32, [], 32⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16331435794 38654705664 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 27914 (mod 65536): B = 16464736018 (mod 38654705664), clock 32, endpoint 165019394 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨16464736018, 38654705664⟩, 32, [], 32⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16464736018 38654705664 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 27975 (mod 65536): B = 16500715282 (mod 38654705664), clock 32, endpoint 55126667 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨16500715282, 38654705664⟩, 32, [], 32⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16500715282 38654705664 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 27983 (mod 65536): B = 16505433874 (mod 38654705664), clock 32, endpoint 1488845630 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨16505433874, 38654705664⟩, 32, [], 32⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16505433874 38654705664 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 28021 (mod 65536): B = 16527847186 (mod 38654705664), clock 32, endpoint 165651932 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨16527847186, 38654705664⟩, 32, [], 32⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16527847186 38654705664 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 28046 (mod 65536): B = 16542592786 (mod 38654705664), clock 32, endpoint 165799721 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨16542592786, 38654705664⟩, 32, [], 32⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16542592786 38654705664 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 28157 (mod 65536): B = 16608063250 (mod 38654705664), clock 32, endpoint 18495101 + 43046721 z. -/
def route194 : Chain :=
  ⟨⟨16608063250, 38654705664⟩, 32, [], 32⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16608063250 38654705664 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 28183 (mod 65536): B = 16623398674 (mod 38654705664), clock 32, endpoint 55536536 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨16623398674, 38654705664⟩, 32, [], 32⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16623398674 38654705664 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 28335 (mod 65536): B = 16713051922 (mod 38654705664), clock 32, endpoint 167508164 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨16713051922, 38654705664⟩, 32, [], 32⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16713051922 38654705664 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 28351 (mod 65536): B = 16722489106 (mod 38654705664), clock 32, endpoint 502808249 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨16722489106, 38654705664⟩, 32, [], 32⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16722489106 38654705664 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 28530 (mod 65536): B = 16828067602 (mod 38654705664), clock 32, endpoint 168660920 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨16828067602, 38654705664⟩, 32, [], 32⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16828067602 38654705664 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 28566 (mod 65536): B = 16849301266 (mod 38654705664), clock 32, endpoint 506621207 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨16849301266, 38654705664⟩, 32, [], 32⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16849301266 38654705664 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 28788 (mod 65536): B = 16980242194 (mod 38654705664), clock 32, endpoint 510558311 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨16980242194, 38654705664⟩, 32, [], 32⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16980242194 38654705664 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 29029 (mod 65536): B = 17122389778 (mod 38654705664), clock 32, endpoint 4633491377 + 10460353203 z. -/
def route201 : Chain :=
  ⟨⟨17122389778, 38654705664⟩, 32, [], 32⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17122389778 38654705664 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 29078 (mod 65536): B = 17151291154 (mod 38654705664), clock 32, endpoint 1547104124 + 3486784401 z. -/
def route202 : Chain :=
  ⟨⟨17151291154, 38654705664⟩, 32, [], 32⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17151291154 38654705664 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 29290 (mod 65536): B = 17276333842 (mod 38654705664), clock 32, endpoint 173153711 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨17276333842, 38654705664⟩, 32, [], 32⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17276333842 38654705664 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 29341 (mod 65536): B = 17306414866 (mod 38654705664), clock 32, endpoint 173455202 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨17306414866, 38654705664⟩, 32, [], 32⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17306414866 38654705664 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 29410 (mod 65536): B = 17347112722 (mod 38654705664), clock 32, endpoint 521589296 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨17347112722, 38654705664⟩, 32, [], 32⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17347112722 38654705664 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 29445 (mod 65536): B = 17367756562 (mod 38654705664), clock 32, endpoint 58023335 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨17367756562, 38654705664⟩, 32, [], 32⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17367756562 38654705664 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 29661 (mod 65536): B = 17495158546 (mod 38654705664), clock 32, endpoint 175346903 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨17495158546, 38654705664⟩, 32, [], 32⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17495158546 38654705664 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 29906 (mod 65536): B = 17639665426 (mod 38654705664), clock 32, endpoint 176795237 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨17639665426, 38654705664⟩, 32, [], 32⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17639665426 38654705664 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 29934 (mod 65536): B = 17656180498 (mod 38654705664), clock 32, endpoint 530882282 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨17656180498, 38654705664⟩, 32, [], 32⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17656180498 38654705664 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 29935 (mod 65536): B = 17656770322 (mod 38654705664), clock 32, endpoint 58988891 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨17656770322, 38654705664⟩, 32, [], 32⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17656770322 38654705664 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 30180 (mod 65536): B = 17801277202 (mod 38654705664), clock 32, endpoint 59471669 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨17801277202, 38654705664⟩, 32, [], 32⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17801277202 38654705664 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 30396 (mod 65536): B = 17928679186 (mod 38654705664), clock 32, endpoint 179691905 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨17928679186, 38654705664⟩, 32, [], 32⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17928679186 38654705664 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 30402 (mod 65536): B = 17932218130 (mod 38654705664), clock 32, endpoint 179727374 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨17932218130, 38654705664⟩, 32, [], 32⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17932218130 38654705664 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 30474 (mod 65536): B = 17974685458 (mod 38654705664), clock 32, endpoint 540459020 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨17974685458, 38654705664⟩, 32, [], 32⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17974685458 38654705664 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 30557 (mod 65536): B = 18023640850 (mod 38654705664), clock 32, endpoint 60214556 + 129140163 z. -/
def route215 : Chain :=
  ⟨⟨18023640850, 38654705664⟩, 32, [], 32⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18023640850 38654705664 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 31293 (mod 65536): B = 18457751314 (mod 38654705664), clock 32, endpoint 61664861 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨18457751314, 38654705664⟩, 32, [], 32⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18457751314 38654705664 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 31311 (mod 65536): B = 18468368146 (mod 38654705664), clock 32, endpoint 61700330 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨18468368146, 38654705664⟩, 32, [], 32⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18468368146 38654705664 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 31320 (mod 65536): B = 18473676562 (mod 38654705664), clock 32, endpoint 185154194 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨18473676562, 38654705664⟩, 32, [], 32⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18473676562 38654705664 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 31778 (mod 65536): B = 18743815954 (mod 38654705664), clock 32, endpoint 187861691 + 387420489 z. -/
def route219 : Chain :=
  ⟨⟨18743815954, 38654705664⟩, 32, [], 32⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18743815954 38654705664 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 31820 (mod 65536): B = 18768588562 (mod 38654705664), clock 32, endpoint 62703326 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨18768588562, 38654705664⟩, 32, [], 32⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18768588562 38654705664 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 32046 (mod 65536): B = 18901888786 (mod 38654705664), clock 32, endpoint 63148664 + 129140163 z. -/
def route221 : Chain :=
  ⟨⟨18901888786, 38654705664⟩, 32, [], 32⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18901888786 38654705664 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 32268 (mod 65536): B = 19032829714 (mod 38654705664), clock 32, endpoint 190758359 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨19032829714, 38654705664⟩, 32, [], 32⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19032829714 38654705664 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 32298 (mod 65536): B = 19050524434 (mod 38654705664), clock 32, endpoint 572807117 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨19050524434, 38654705664⟩, 32, [], 32⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19050524434 38654705664 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 32340 (mod 65536): B = 19075297042 (mod 38654705664), clock 32, endpoint 573551975 + 1162261467 z. -/
def route224 : Chain :=
  ⟨⟨19075297042, 38654705664⟩, 32, [], 32⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19075297042 38654705664 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 32555 (mod 65536): B = 19202109202 (mod 38654705664), clock 32, endpoint 64151660 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨19202109202, 38654705664⟩, 32, [], 32⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19202109202 38654705664 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 32962 (mod 65536): B = 19442167570 (mod 38654705664), clock 32, endpoint 584582960 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨19442167570, 38654705664⟩, 32, [], 32⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19442167570 38654705664 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 33260 (mod 65536): B = 19617935122 (mod 38654705664), clock 32, endpoint 589867901 + 1162261467 z. -/
def route227 : Chain :=
  ⟨⟨19617935122, 38654705664⟩, 32, [], 32⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19617935122 38654705664 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 33272 (mod 65536): B = 19625013010 (mod 38654705664), clock 32, endpoint 65564525 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨19625013010, 38654705664⟩, 32, [], 32⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19625013010 38654705664 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 33525 (mod 65536): B = 19774238482 (mod 38654705664), clock 32, endpoint 198189200 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨19774238482, 38654705664⟩, 32, [], 32⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19774238482 38654705664 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 33573 (mod 65536): B = 19802550034 (mod 38654705664), clock 32, endpoint 66157652 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨19802550034, 38654705664⟩, 32, [], 32⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19802550034 38654705664 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 33644 (mod 65536): B = 19844427538 (mod 38654705664), clock 32, endpoint 198892676 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨19844427538, 38654705664⟩, 32, [], 32⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19844427538 38654705664 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 33949 (mod 65536): B = 20024323858 (mod 38654705664), clock 32, endpoint 602087114 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨20024323858, 38654705664⟩, 32, [], 32⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20024323858 38654705664 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 34074 (mod 65536): B = 20098051858 (mod 38654705664), clock 32, endpoint 604303949 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨20098051858, 38654705664⟩, 32, [], 32⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20098051858 38654705664 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 34128 (mod 65536): B = 20129902354 (mod 38654705664), clock 32, endpoint 201753875 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨20129902354, 38654705664⟩, 32, [], 32⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20129902354 38654705664 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 34134 (mod 65536): B = 20133441298 (mod 38654705664), clock 32, endpoint 201789344 + 387420489 z. -/
def route235 : Chain :=
  ⟨⟨20133441298, 38654705664⟩, 32, [], 32⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20133441298 38654705664 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 34164 (mod 65536): B = 20151136018 (mod 38654705664), clock 32, endpoint 605900072 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨20151136018, 38654705664⟩, 32, [], 32⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20151136018 38654705664 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 34250 (mod 65536): B = 20201860882 (mod 38654705664), clock 32, endpoint 607425257 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨20201860882, 38654705664⟩, 32, [], 32⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20201860882 38654705664 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 34511 (mod 65536): B = 20355804946 (mod 38654705664), clock 32, endpoint 204018005 + 387420489 z. -/
def route238 : Chain :=
  ⟨⟨20355804946, 38654705664⟩, 32, [], 32⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20355804946 38654705664 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 34543 (mod 65536): B = 20374679314 (mod 38654705664), clock 32, endpoint 204207176 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨20374679314, 38654705664⟩, 32, [], 32⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20374679314 38654705664 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 34676 (mod 65536): B = 20453125906 (mod 38654705664), clock 32, endpoint 1844940719 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨20453125906, 38654705664⟩, 32, [], 32⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20453125906 38654705664 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 34786 (mod 65536): B = 20518006546 (mod 38654705664), clock 32, endpoint 616931057 + 1162261467 z. -/
def route241 : Chain :=
  ⟨⟨20518006546, 38654705664⟩, 32, [], 32⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20518006546 38654705664 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 34912 (mod 65536): B = 20592324370 (mod 38654705664), clock 32, endpoint 68796182 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨20592324370, 38654705664⟩, 32, [], 32⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20592324370 38654705664 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 35056 (mod 65536): B = 20677259026 (mod 38654705664), clock 32, endpoint 23026646 + 43046721 z. -/
def route243 : Chain :=
  ⟨⟨20677259026, 38654705664⟩, 32, [], 32⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20677259026 38654705664 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 35378 (mod 65536): B = 20867182354 (mod 38654705664), clock 32, endpoint 209143334 + 387420489 z. -/
def route244 : Chain :=
  ⟨⟨20867182354, 38654705664⟩, 32, [], 32⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20867182354 38654705664 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 35532 (mod 65536): B = 20958015250 (mod 38654705664), clock 32, endpoint 630161147 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨20958015250, 38654705664⟩, 32, [], 32⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20958015250 38654705664 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 35552 (mod 65536): B = 20969811730 (mod 38654705664), clock 32, endpoint 70057316 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨20969811730, 38654705664⟩, 32, [], 32⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20969811730 38654705664 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 35646 (mod 65536): B = 21025255186 (mod 38654705664), clock 32, endpoint 70242545 + 129140163 z. -/
def route247 : Chain :=
  ⟨⟨21025255186, 38654705664⟩, 32, [], 32⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21025255186 38654705664 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 35703 (mod 65536): B = 21058875154 (mod 38654705664), clock 32, endpoint 70354865 + 129140163 z. -/
def route248 : Chain :=
  ⟨⟨21058875154, 38654705664⟩, 32, [], 32⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21058875154 38654705664 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 35760 (mod 65536): B = 21092495122 (mod 38654705664), clock 32, endpoint 70467185 + 129140163 z. -/
def route249 : Chain :=
  ⟨⟨21092495122, 38654705664⟩, 32, [], 32⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21092495122 38654705664 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 36239 (mod 65536): B = 21375020818 (mod 38654705664), clock 32, endpoint 214233194 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨21375020818, 38654705664⟩, 32, [], 32⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21375020818 38654705664 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 36552 (mod 65536): B = 21559635730 (mod 38654705664), clock 32, endpoint 72027839 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨21559635730, 38654705664⟩, 32, [], 32⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21559635730 38654705664 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 36738 (mod 65536): B = 21669342994 (mod 38654705664), clock 32, endpoint 651549197 + 1162261467 z. -/
def route252 : Chain :=
  ⟨⟨21669342994, 38654705664⟩, 32, [], 32⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21669342994 38654705664 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 36796 (mod 65536): B = 21703552786 (mod 38654705664), clock 32, endpoint 72508646 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨21703552786, 38654705664⟩, 32, [], 32⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21703552786 38654705664 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 36805 (mod 65536): B = 21708861202 (mod 38654705664), clock 32, endpoint 217579142 + 387420489 z. -/
def route254 : Chain :=
  ⟨⟨21708861202, 38654705664⟩, 32, [], 32⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21708861202 38654705664 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 36909 (mod 65536): B = 21770202898 (mod 38654705664), clock 32, endpoint 72731315 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨21770202898, 38654705664⟩, 32, [], 32⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21770202898 38654705664 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 37079 (mod 65536): B = 21870472978 (mod 38654705664), clock 32, endpoint 73066304 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨21870472978, 38654705664⟩, 32, [], 32⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21870472978 38654705664 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 37087 (mod 65536): B = 21875191570 (mod 38654705664), clock 32, endpoint 1973215829 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨21875191570, 38654705664⟩, 32, [], 32⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21875191570 38654705664 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 37192 (mod 65536): B = 21937123090 (mod 38654705664), clock 32, endpoint 73288973 + 129140163 z. -/
def route258 : Chain :=
  ⟨⟨21937123090, 38654705664⟩, 32, [], 32⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21937123090 38654705664 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 37285 (mod 65536): B = 21991976722 (mod 38654705664), clock 32, endpoint 661250081 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨21991976722, 38654705664⟩, 32, [], 32⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21991976722 38654705664 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 37400 (mod 65536): B = 22059806482 (mod 38654705664), clock 32, endpoint 73698842 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨22059806482, 38654705664⟩, 32, [], 32⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22059806482 38654705664 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 37644 (mod 65536): B = 22203723538 (mod 38654705664), clock 32, endpoint 74179649 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨22203723538, 38654705664⟩, 32, [], 32⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22203723538 38654705664 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 37739 (mod 65536): B = 22259756818 (mod 38654705664), clock 32, endpoint 74366849 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨22259756818, 38654705664⟩, 32, [], 32⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22259756818 38654705664 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 37860 (mod 65536): B = 22331125522 (mod 38654705664), clock 32, endpoint 223815845 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨22331125522, 38654705664⟩, 32, [], 32⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22331125522 38654705664 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 37866 (mod 65536): B = 22334664466 (mod 38654705664), clock 32, endpoint 223851314 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨22334664466, 38654705664⟩, 32, [], 32⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22334664466 38654705664 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 37908 (mod 65536): B = 22359437074 (mod 38654705664), clock 32, endpoint 74699867 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨22359437074, 38654705664⟩, 32, [], 32⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22359437074 38654705664 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 38023 (mod 65536): B = 22427266834 (mod 38654705664), clock 32, endpoint 74926478 + 129140163 z. -/
def route266 : Chain :=
  ⟨⟨22427266834, 38654705664⟩, 32, [], 32⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22427266834 38654705664 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 38162 (mod 65536): B = 22509252370 (mod 38654705664), clock 32, endpoint 225601139 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨22509252370, 38654705664⟩, 32, [], 32⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22509252370 38654705664 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 38991 (mod 65536): B = 22998216466 (mod 38654705664), clock 32, endpoint 230501828 + 387420489 z. -/
def route268 : Chain :=
  ⟨⟨22998216466, 38654705664⟩, 32, [], 32⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22998216466 38654705664 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 39050 (mod 65536): B = 23033016082 (mod 38654705664), clock 32, endpoint 692551829 + 1162261467 z. -/
def route269 : Chain :=
  ⟨⟨23033016082, 38654705664⟩, 32, [], 32⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23033016082 38654705664 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 39674 (mod 65536): B = 23401066258 (mod 38654705664), clock 32, endpoint 703618283 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨23401066258, 38654705664⟩, 32, [], 32⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23401066258 38654705664 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 39726 (mod 65536): B = 23431737106 (mod 38654705664), clock 32, endpoint 234846830 + 387420489 z. -/
def route271 : Chain :=
  ⟨⟨23431737106, 38654705664⟩, 32, [], 32⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23431737106 38654705664 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 39732 (mod 65536): B = 23435276050 (mod 38654705664), clock 32, endpoint 234882299 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨23435276050, 38654705664⟩, 32, [], 32⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23435276050 38654705664 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 40235 (mod 65536): B = 23731957522 (mod 38654705664), clock 32, endpoint 237855818 + 387420489 z. -/
def route273 : Chain :=
  ⟨⟨23731957522, 38654705664⟩, 32, [], 32⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23731957522 38654705664 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 40354 (mod 65536): B = 23802146578 (mod 38654705664), clock 32, endpoint 238559294 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨23802146578, 38654705664⟩, 32, [], 32⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23802146578 38654705664 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 40528 (mod 65536): B = 23904775954 (mod 38654705664), clock 32, endpoint 79862636 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨23904775954, 38654705664⟩, 32, [], 32⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23904775954 38654705664 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 40754 (mod 65536): B = 24038076178 (mod 38654705664), clock 32, endpoint 80307974 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨24038076178, 38654705664⟩, 32, [], 32⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24038076178 38654705664 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 40916 (mod 65536): B = 24133627666 (mod 38654705664), clock 32, endpoint 725644784 + 1162261467 z. -/
def route277 : Chain :=
  ⟨⟨24133627666, 38654705664⟩, 32, [], 32⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24133627666 38654705664 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 41108 (mod 65536): B = 24246873874 (mod 38654705664), clock 32, endpoint 243016616 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨24246873874, 38654705664⟩, 32, [], 32⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24246873874 38654705664 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 41131 (mod 65536): B = 24260439826 (mod 38654705664), clock 32, endpoint 81050861 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨24260439826, 38654705664⟩, 32, [], 32⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24260439826 38654705664 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 41163 (mod 65536): B = 24279314194 (mod 38654705664), clock 32, endpoint 27037973 + 43046721 z. -/
def route280 : Chain :=
  ⟨⟨24279314194, 38654705664⟩, 32, [], 32⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24279314194 38654705664 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 41384 (mod 65536): B = 24409665298 (mod 38654705664), clock 32, endpoint 19816504868 + 31381059609 z. -/
def route281 : Chain :=
  ⟨⟨24409665298, 38654705664⟩, 32, [], 32⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24409665298 38654705664 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 41413 (mod 65536): B = 24426770194 (mod 38654705664), clock 32, endpoint 734458934 + 1162261467 z. -/
def route282 : Chain :=
  ⟨⟨24426770194, 38654705664⟩, 32, [], 32⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24426770194 38654705664 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 41538 (mod 65536): B = 24500498194 (mod 38654705664), clock 32, endpoint 736675769 + 1162261467 z. -/
def route283 : Chain :=
  ⟨⟨24500498194, 38654705664⟩, 32, [], 32⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24500498194 38654705664 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 41592 (mod 65536): B = 24532348690 (mod 38654705664), clock 32, endpoint 245877815 + 387420489 z. -/
def route284 : Chain :=
  ⟨⟨24532348690, 38654705664⟩, 32, [], 32⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24532348690 38654705664 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 41781 (mod 65536): B = 24643825426 (mod 38654705664), clock 32, endpoint 246995102 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨24643825426, 38654705664⟩, 32, [], 32⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24643825426 38654705664 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 42204 (mod 65536): B = 24893320978 (mod 38654705664), clock 32, endpoint 6736383731 + 10460353203 z. -/
def route286 : Chain :=
  ⟨⟨24893320978, 38654705664⟩, 32, [], 32⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24893320978 38654705664 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 42263 (mod 65536): B = 24928120594 (mod 38654705664), clock 32, endpoint 83281493 + 129140163 z. -/
def route287 : Chain :=
  ⟨⟨24928120594, 38654705664⟩, 32, [], 32⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24928120594 38654705664 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 42507 (mod 65536): B = 25072037650 (mod 38654705664), clock 32, endpoint 83762300 + 129140163 z. -/
def route288 : Chain :=
  ⟨⟨25072037650, 38654705664⟩, 32, [], 32⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25072037650 38654705664 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 42620 (mod 65536): B = 25138687762 (mod 38654705664), clock 32, endpoint 83984969 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨25138687762, 38654705664⟩, 32, [], 32⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25138687762 38654705664 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 42666 (mod 65536): B = 25165819666 (mod 38654705664), clock 32, endpoint 252226838 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨25165819666, 38654705664⟩, 32, [], 32⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25165819666 38654705664 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 42685 (mod 65536): B = 25177026322 (mod 38654705664), clock 32, endpoint 2271052424 + 3486784401 z. -/
def route291 : Chain :=
  ⟨⟨25177026322, 38654705664⟩, 32, [], 32⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25177026322 38654705664 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 42827 (mod 65536): B = 25260781330 (mod 38654705664), clock 32, endpoint 759535805 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨25260781330, 38654705664⟩, 32, [], 32⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25260781330 38654705664 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 43263 (mod 65536): B = 25517944594 (mod 38654705664), clock 32, endpoint 255756044 + 387420489 z. -/
def route293 : Chain :=
  ⟨⟨25517944594, 38654705664⟩, 32, [], 32⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25517944594 38654705664 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 43506 (mod 65536): B = 25661271826 (mod 38654705664), clock 32, endpoint 85730852 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨25661271826, 38654705664⟩, 32, [], 32⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25661271826 38654705664 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 44116 (mod 65536): B = 26021064466 (mod 38654705664), clock 32, endpoint 782395832 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨26021064466, 38654705664⟩, 32, [], 32⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26021064466 38654705664 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 44378 (mod 65536): B = 26175598354 (mod 38654705664), clock 32, endpoint 2361126971 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨26175598354, 38654705664⟩, 32, [], 32⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26175598354 38654705664 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 44656 (mod 65536): B = 26339569426 (mod 38654705664), clock 32, endpoint 87996953 + 129140163 z. -/
def route297 : Chain :=
  ⟨⟨26339569426, 38654705664⟩, 32, [], 32⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26339569426 38654705664 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 44863 (mod 65536): B = 26461662994 (mod 38654705664), clock 32, endpoint 88404851 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨26461662994, 38654705664⟩, 32, [], 32⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26461662994 38654705664 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 44951 (mod 65536): B = 26513567506 (mod 38654705664), clock 32, endpoint 29526086 + 43046721 z. -/
def route299 : Chain :=
  ⟨⟨26513567506, 38654705664⟩, 32, [], 32⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26513567506 38654705664 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 45154 (mod 65536): B = 26633301778 (mod 38654705664), clock 32, endpoint 266934818 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨26633301778, 38654705664⟩, 32, [], 32⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26633301778 38654705664 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 45198 (mod 65536): B = 26659254034 (mod 38654705664), clock 32, endpoint 267194927 + 387420489 z. -/
def route301 : Chain :=
  ⟨⟨26659254034, 38654705664⟩, 32, [], 32⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26659254034 38654705664 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 45270 (mod 65536): B = 26701721362 (mod 38654705664), clock 32, endpoint 802861679 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨26701721362, 38654705664⟩, 32, [], 32⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26701721362 38654705664 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 45324 (mod 65536): B = 26733571858 (mod 38654705664), clock 32, endpoint 267939785 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨26733571858, 38654705664⟩, 32, [], 32⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26733571858 38654705664 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 45483 (mod 65536): B = 26827353874 (mod 38654705664), clock 32, endpoint 268879724 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨26827353874, 38654705664⟩, 32, [], 32⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26827353874 38654705664 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 45850 (mod 65536): B = 27043819282 (mod 38654705664), clock 32, endpoint 813147806 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨27043819282, 38654705664⟩, 32, [], 32⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27043819282 38654705664 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 46026 (mod 65536): B = 27147628306 (mod 38654705664), clock 32, endpoint 816269114 + 1162261467 z. -/
def route306 : Chain :=
  ⟨⟨27147628306, 38654705664⟩, 32, [], 32⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27147628306 38654705664 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 46102 (mod 65536): B = 27192454930 (mod 38654705664), clock 32, endpoint 817616951 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨27192454930, 38654705664⟩, 32, [], 32⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27192454930 38654705664 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 46239 (mod 65536): B = 27273260818 (mod 38654705664), clock 32, endpoint 91116290 + 129140163 z. -/
def route308 : Chain :=
  ⟨⟨27273260818, 38654705664⟩, 32, [], 32⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27273260818 38654705664 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 46635 (mod 65536): B = 27506831122 (mod 38654705664), clock 32, endpoint 91896617 + 129140163 z. -/
def route309 : Chain :=
  ⟨⟨27506831122, 38654705664⟩, 32, [], 32⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27506831122 38654705664 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 46706 (mod 65536): B = 27548708626 (mod 38654705664), clock 32, endpoint 276109571 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨27548708626, 38654705664⟩, 32, [], 32⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27548708626 38654705664 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 46748 (mod 65536): B = 27573481234 (mod 38654705664), clock 32, endpoint 92119286 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨27573481234, 38654705664⟩, 32, [], 32⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27573481234 38654705664 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 46926 (mod 65536): B = 27678469906 (mod 38654705664), clock 32, endpoint 277410116 + 387420489 z. -/
def route312 : Chain :=
  ⟨⟨27678469906, 38654705664⟩, 32, [], 32⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27678469906 38654705664 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 47125 (mod 65536): B = 27795844882 (mod 38654705664), clock 32, endpoint 92862173 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨27795844882, 38654705664⟩, 32, [], 32⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27795844882 38654705664 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 47758 (mod 65536): B = 28169203474 (mod 38654705664), clock 32, endpoint 846985619 + 1162261467 z. -/
def route314 : Chain :=
  ⟨⟨28169203474, 38654705664⟩, 32, [], 32⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28169203474 38654705664 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 47818 (mod 65536): B = 28204592914 (mod 38654705664), clock 32, endpoint 282683234 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨28204592914, 38654705664⟩, 32, [], 32⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28204592914 38654705664 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 47992 (mod 65536): B = 28307222290 (mod 38654705664), clock 32, endpoint 94570616 + 129140163 z. -/
def route316 : Chain :=
  ⟨⟨28307222290, 38654705664⟩, 32, [], 32⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28307222290 38654705664 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 48087 (mod 65536): B = 28363255570 (mod 38654705664), clock 32, endpoint 94757816 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨28363255570, 38654705664⟩, 32, [], 32⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28363255570 38654705664 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 48434 (mod 65536): B = 28567924498 (mod 38654705664), clock 32, endpoint 286324760 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨28567924498, 38654705664⟩, 32, [], 32⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28567924498 38654705664 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 48514 (mod 65536): B = 28615110418 (mod 38654705664), clock 32, endpoint 860393054 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨28615110418, 38654705664⟩, 32, [], 32⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28615110418 38654705664 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 48622 (mod 65536): B = 28678811410 (mod 38654705664), clock 32, endpoint 2586925208 + 3486784401 z. -/
def route320 : Chain :=
  ⟨⟨28678811410, 38654705664⟩, 32, [], 32⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28678811410 38654705664 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 48650 (mod 65536): B = 28695326482 (mod 38654705664), clock 32, endpoint 7765244759 + 10460353203 z. -/
def route321 : Chain :=
  ⟨⟨28695326482, 38654705664⟩, 32, [], 32⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28695326482 38654705664 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 48811 (mod 65536): B = 28790288146 (mod 38654705664), clock 32, endpoint 288553421 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨28790288146, 38654705664⟩, 32, [], 32⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28790288146 38654705664 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 48861 (mod 65536): B = 28819779346 (mod 38654705664), clock 32, endpoint 288848999 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨28819779346, 38654705664⟩, 32, [], 32⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28819779346 38654705664 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 49330 (mod 65536): B = 29096406802 (mod 38654705664), clock 32, endpoint 97207175 + 129140163 z. -/
def route324 : Chain :=
  ⟨⟨29096406802, 38654705664⟩, 32, [], 32⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29096406802 38654705664 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 49471 (mod 65536): B = 29179571986 (mod 38654705664), clock 32, endpoint 292455056 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨29179571986, 38654705664⟩, 32, [], 32⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29179571986 38654705664 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 49840 (mod 65536): B = 29397217042 (mod 38654705664), clock 32, endpoint 98212142 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨29397217042, 38654705664⟩, 32, [], 32⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29397217042 38654705664 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 49980 (mod 65536): B = 29479792402 (mod 38654705664), clock 32, endpoint 295464044 + 387420489 z. -/
def route327 : Chain :=
  ⟨⟨29479792402, 38654705664⟩, 32, [], 32⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29479792402 38654705664 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 50093 (mod 65536): B = 29546442514 (mod 38654705664), clock 32, endpoint 296132051 + 387420489 z. -/
def route328 : Chain :=
  ⟨⟨29546442514, 38654705664⟩, 32, [], 32⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29546442514 38654705664 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 50306 (mod 65536): B = 29672075026 (mod 38654705664), clock 32, endpoint 297391214 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨29672075026, 38654705664⟩, 32, [], 32⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29672075026 38654705664 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 50367 (mod 65536): B = 29708054290 (mod 38654705664), clock 32, endpoint 99250607 + 129140163 z. -/
def route330 : Chain :=
  ⟨⟨29708054290, 38654705664⟩, 32, [], 32⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29708054290 38654705664 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 50460 (mod 65536): B = 29762907922 (mod 38654705664), clock 32, endpoint 894904787 + 1162261467 z. -/
def route331 : Chain :=
  ⟨⟨29762907922, 38654705664⟩, 32, [], 32⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29762907922 38654705664 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 50461 (mod 65536): B = 29763497746 (mod 38654705664), clock 32, endpoint 99435836 + 129140163 z. -/
def route332 : Chain :=
  ⟨⟨29763497746, 38654705664⟩, 32, [], 32⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29763497746 38654705664 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 50796 (mod 65536): B = 29961088786 (mod 38654705664), clock 32, endpoint 300287882 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨29961088786, 38654705664⟩, 32, [], 32⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29961088786 38654705664 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 50826 (mod 65536): B = 29978783506 (mod 38654705664), clock 32, endpoint 901395686 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨29978783506, 38654705664⟩, 32, [], 32⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29978783506 38654705664 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 50868 (mod 65536): B = 30003556114 (mod 38654705664), clock 32, endpoint 902140544 + 1162261467 z. -/
def route335 : Chain :=
  ⟨⟨30003556114, 38654705664⟩, 32, [], 32⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30003556114 38654705664 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 51044 (mod 65536): B = 30107365138 (mod 38654705664), clock 32, endpoint 905261852 + 1162261467 z. -/
def route336 : Chain :=
  ⟨⟨30107365138, 38654705664⟩, 32, [], 32⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30107365138 38654705664 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 51138 (mod 65536): B = 30162808594 (mod 38654705664), clock 32, endpoint 8162360219 + 10460353203 z. -/
def route337 : Chain :=
  ⟨⟨30162808594, 38654705664⟩, 32, [], 32⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30162808594 38654705664 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 51700 (mod 65536): B = 30494289682 (mod 38654705664), clock 32, endpoint 916895816 + 1162261467 z. -/
def route338 : Chain :=
  ⟨⟨30494289682, 38654705664⟩, 32, [], 32⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30494289682 38654705664 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 51733 (mod 65536): B = 30513753874 (mod 38654705664), clock 32, endpoint 305827022 + 387420489 z. -/
def route339 : Chain :=
  ⟨⟨30513753874, 38654705664⟩, 32, [], 32⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30513753874 38654705664 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 51738 (mod 65536): B = 30516702994 (mod 38654705664), clock 32, endpoint 2752709204 + 3486784401 z. -/
def route340 : Chain :=
  ⟨⟨30516702994, 38654705664⟩, 32, [], 32⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30516702994 38654705664 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 51837 (mod 65536): B = 30575095570 (mod 38654705664), clock 32, endpoint 102147275 + 129140163 z. -/
def route341 : Chain :=
  ⟨⟨30575095570, 38654705664⟩, 32, [], 32⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30575095570 38654705664 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 51950 (mod 65536): B = 30641745682 (mod 38654705664), clock 32, endpoint 102369944 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨30641745682, 38654705664⟩, 32, [], 32⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30641745682 38654705664 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 52158 (mod 65536): B = 30764429074 (mod 38654705664), clock 32, endpoint 102779813 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨30764429074, 38654705664⟩, 32, [], 32⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30764429074 38654705664 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 52175 (mod 65536): B = 30774456082 (mod 38654705664), clock 32, endpoint 925319801 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨30774456082, 38654705664⟩, 32, [], 32⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30774456082 38654705664 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 52215 (mod 65536): B = 30798049042 (mod 38654705664), clock 32, endpoint 102892133 + 129140163 z. -/
def route345 : Chain :=
  ⟨⟨30798049042, 38654705664⟩, 32, [], 32⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30798049042 38654705664 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 52299 (mod 65536): B = 30847594258 (mod 38654705664), clock 32, endpoint 309172970 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨30847594258, 38654705664⟩, 32, [], 32⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30847594258 38654705664 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 52359 (mod 65536): B = 30882983698 (mod 38654705664), clock 32, endpoint 34391963 + 43046721 z. -/
def route347 : Chain :=
  ⟨⟨30882983698, 38654705664⟩, 32, [], 32⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30882983698 38654705664 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 52392 (mod 65536): B = 30902447890 (mod 38654705664), clock 32, endpoint 309722744 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨30902447890, 38654705664⟩, 32, [], 32⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30902447890 38654705664 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 52524 (mod 65536): B = 30980304658 (mod 38654705664), clock 32, endpoint 310503071 + 387420489 z. -/
def route349 : Chain :=
  ⟨⟨30980304658, 38654705664⟩, 32, [], 32⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30980304658 38654705664 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 52525 (mod 65536): B = 30980894482 (mod 38654705664), clock 32, endpoint 310508984 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨30980894482, 38654705664⟩, 32, [], 32⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30980894482 38654705664 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 52528 (mod 65536): B = 30982663954 (mod 38654705664), clock 32, endpoint 34502969 + 43046721 z. -/
def route351 : Chain :=
  ⟨⟨30982663954, 38654705664⟩, 32, [], 32⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30982663954 38654705664 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 52811 (mod 65536): B = 31149584146 (mod 38654705664), clock 32, endpoint 34688855 + 43046721 z. -/
def route352 : Chain :=
  ⟨⟨31149584146, 38654705664⟩, 32, [], 32⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31149584146 38654705664 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 52910 (mod 65536): B = 31207976722 (mod 38654705664), clock 32, endpoint 938354807 + 1162261467 z. -/
def route353 : Chain :=
  ⟨⟨31207976722, 38654705664⟩, 32, [], 32⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31207976722 38654705664 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 53037 (mod 65536): B = 31282884370 (mod 38654705664), clock 32, endpoint 34837301 + 43046721 z. -/
def route354 : Chain :=
  ⟨⟨31282884370, 38654705664⟩, 32, [], 32⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31282884370 38654705664 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 53314 (mod 65536): B = 31446265618 (mod 38654705664), clock 32, endpoint 945519626 + 1162261467 z. -/
def route355 : Chain :=
  ⟨⟨31446265618, 38654705664⟩, 32, [], 32⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31446265618 38654705664 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 53356 (mod 65536): B = 31471038226 (mod 38654705664), clock 32, endpoint 946264484 + 1162261467 z. -/
def route356 : Chain :=
  ⟨⟨31471038226, 38654705664⟩, 32, [], 32⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31471038226 38654705664 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 53400 (mod 65536): B = 31496990482 (mod 38654705664), clock 32, endpoint 8523403301 + 10460353203 z. -/
def route357 : Chain :=
  ⟨⟨31496990482, 38654705664⟩, 32, [], 32⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31496990482 38654705664 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 53435 (mod 65536): B = 31517634322 (mod 38654705664), clock 32, endpoint 35098724 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨31517634322, 38654705664⟩, 32, [], 32⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31517634322 38654705664 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 53477 (mod 65536): B = 31542406930 (mod 38654705664), clock 32, endpoint 105378932 + 129140163 z. -/
def route359 : Chain :=
  ⟨⟨31542406930, 38654705664⟩, 32, [], 32⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31542406930 38654705664 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 53599 (mod 65536): B = 31614365458 (mod 38654705664), clock 32, endpoint 316858007 + 387420489 z. -/
def route360 : Chain :=
  ⟨⟨31614365458, 38654705664⟩, 32, [], 32⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31614365458 38654705664 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 53703 (mod 65536): B = 31675707154 (mod 38654705664), clock 32, endpoint 105824270 + 129140163 z. -/
def route361 : Chain :=
  ⟨⟨31675707154, 38654705664⟩, 32, [], 32⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31675707154 38654705664 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 53712 (mod 65536): B = 31681015570 (mod 38654705664), clock 32, endpoint 317526014 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨31681015570, 38654705664⟩, 32, [], 32⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31681015570 38654705664 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 53816 (mod 65536): B = 31742357266 (mod 38654705664), clock 32, endpoint 106046939 + 129140163 z. -/
def route363 : Chain :=
  ⟨⟨31742357266, 38654705664⟩, 32, [], 32⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31742357266 38654705664 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 53846 (mod 65536): B = 31760051986 (mod 38654705664), clock 32, endpoint 954954488 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨31760051986, 38654705664⟩, 32, [], 32⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31760051986 38654705664 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 54023 (mod 65536): B = 31864450834 (mod 38654705664), clock 32, endpoint 958093535 + 1162261467 z. -/
def route365 : Chain :=
  ⟨⟨31864450834, 38654705664⟩, 32, [], 32⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31864450834 38654705664 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 54032 (mod 65536): B = 31869759250 (mod 38654705664), clock 32, endpoint 319417715 + 387420489 z. -/
def route366 : Chain :=
  ⟨⟨31869759250, 38654705664⟩, 32, [], 32⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31869759250 38654705664 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 54165 (mod 65536): B = 31948205842 (mod 38654705664), clock 32, endpoint 320203955 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨31948205842, 38654705664⟩, 32, [], 32⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31948205842 38654705664 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 54220 (mod 65536): B = 31980646162 (mod 38654705664), clock 32, endpoint 2884761803 + 3486784401 z. -/
def route368 : Chain :=
  ⟨⟨31980646162, 38654705664⟩, 32, [], 32⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31980646162 38654705664 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 54314 (mod 65536): B = 32036089618 (mod 38654705664), clock 32, endpoint 2889762986 + 3486784401 z. -/
def route369 : Chain :=
  ⟨⟨32036089618, 38654705664⟩, 32, [], 32⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32036089618 38654705664 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 54415 (mod 65536): B = 32095661842 (mod 38654705664), clock 32, endpoint 321681845 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨32095661842, 38654705664⟩, 32, [], 32⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32095661842 38654705664 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 54484 (mod 65536): B = 32136359698 (mod 38654705664), clock 32, endpoint 322089743 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨32136359698, 38654705664⟩, 32, [], 32⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32136359698 38654705664 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 54533 (mod 65536): B = 32165261074 (mod 38654705664), clock 32, endpoint 107459804 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨32165261074, 38654705664⟩, 32, [], 32⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32165261074 38654705664 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 54588 (mod 65536): B = 32197701394 (mod 38654705664), clock 32, endpoint 968113640 + 1162261467 z. -/
def route373 : Chain :=
  ⟨⟨32197701394, 38654705664⟩, 32, [], 32⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32197701394 38654705664 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 54677 (mod 65536): B = 32250195730 (mod 38654705664), clock 32, endpoint 35914520 + 43046721 z. -/
def route374 : Chain :=
  ⟨⟨32250195730, 38654705664⟩, 32, [], 32⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32250195730 38654705664 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 54767 (mod 65536): B = 32303279890 (mod 38654705664), clock 32, endpoint 323762717 + 387420489 z. -/
def route375 : Chain :=
  ⟨⟨32303279890, 38654705664⟩, 32, [], 32⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32303279890 38654705664 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 54799 (mod 65536): B = 32322154258 (mod 38654705664), clock 32, endpoint 971855660 + 1162261467 z. -/
def route376 : Chain :=
  ⟨⟨32322154258, 38654705664⟩, 32, [], 32⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32322154258 38654705664 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 54928 (mod 65536): B = 32398241554 (mod 38654705664), clock 32, endpoint 108238160 + 129140163 z. -/
def route377 : Chain :=
  ⟨⟨32398241554, 38654705664⟩, 32, [], 32⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32398241554 38654705664 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 55012 (mod 65536): B = 32447786770 (mod 38654705664), clock 32, endpoint 325211051 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨32447786770, 38654705664⟩, 32, [], 32⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32447786770 38654705664 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 55069 (mod 65536): B = 32481406738 (mod 38654705664), clock 32, endpoint 325548011 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨32481406738, 38654705664⟩, 32, [], 32⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32481406738 38654705664 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 55664 (mod 65536): B = 32832352018 (mod 38654705664), clock 32, endpoint 109688465 + 129140163 z. -/
def route380 : Chain :=
  ⟨⟨32832352018, 38654705664⟩, 32, [], 32⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32832352018 38654705664 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 55691 (mod 65536): B = 32848277266 (mod 38654705664), clock 32, endpoint 329225006 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨32848277266, 38654705664⟩, 32, [], 32⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32848277266 38654705664 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 55930 (mod 65536): B = 32989245202 (mod 38654705664), clock 32, endpoint 2975740823 + 3486784401 z. -/
def route382 : Chain :=
  ⟨⟨32989245202, 38654705664⟩, 32, [], 32⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32989245202 38654705664 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 55965 (mod 65536): B = 33009889042 (mod 38654705664), clock 32, endpoint 110281592 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨33009889042, 38654705664⟩, 32, [], 32⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33009889042 38654705664 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 55973 (mod 65536): B = 33014607634 (mod 38654705664), clock 32, endpoint 2978028605 + 3486784401 z. -/
def route384 : Chain :=
  ⟨⟨33014607634, 38654705664⟩, 32, [], 32⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33014607634 38654705664 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 56020 (mod 65536): B = 33042329362 (mod 38654705664), clock 32, endpoint 993509732 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨33042329362, 38654705664⟩, 32, [], 32⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33042329362 38654705664 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 56714 (mod 65536): B = 33451667218 (mod 38654705664), clock 32, endpoint 3017452844 + 3486784401 z. -/
def route386 : Chain :=
  ⟨⟨33451667218, 38654705664⟩, 32, [], 32⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33451667218 38654705664 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 56802 (mod 65536): B = 33503571730 (mod 38654705664), clock 32, endpoint 3022134806 + 3486784401 z. -/
def route387 : Chain :=
  ⟨⟨33503571730, 38654705664⟩, 32, [], 32⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33503571730 38654705664 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 56878 (mod 65536): B = 33548398354 (mod 38654705664), clock 32, endpoint 336242036 + 387420489 z. -/
def route388 : Chain :=
  ⟨⟨33548398354, 38654705664⟩, 32, [], 32⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33548398354 38654705664 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 56995 (mod 65536): B = 33617407762 (mod 38654705664), clock 32, endpoint 37437077 + 43046721 z. -/
def route389 : Chain :=
  ⟨⟨33617407762, 38654705664⟩, 32, [], 32⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33617407762 38654705664 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 57046 (mod 65536): B = 33647488786 (mod 38654705664), clock 32, endpoint 1011705536 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨33647488786, 38654705664⟩, 32, [], 32⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33647488786 38654705664 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 57548 (mod 65536): B = 33943580434 (mod 38654705664), clock 32, endpoint 113400929 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨33943580434, 38654705664⟩, 32, [], 32⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33943580434 38654705664 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 57578 (mod 65536): B = 33961275154 (mod 38654705664), clock 32, endpoint 1021140398 + 1162261467 z. -/
def route392 : Chain :=
  ⟨⟨33961275154, 38654705664⟩, 32, [], 32⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33961275154 38654705664 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 57896 (mod 65536): B = 34148839186 (mod 38654705664), clock 32, endpoint 342260012 + 387420489 z. -/
def route393 : Chain :=
  ⟨⟨34148839186, 38654705664⟩, 32, [], 32⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34148839186 38654705664 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 57925 (mod 65536): B = 34165944082 (mod 38654705664), clock 32, endpoint 114143816 + 129140163 z. -/
def route394 : Chain :=
  ⟨⟨34165944082, 38654705664⟩, 32, [], 32⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34165944082 38654705664 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 57944 (mod 65536): B = 34177150738 (mod 38654705664), clock 32, endpoint 114181256 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨34177150738, 38654705664⟩, 32, [], 32⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34177150738 38654705664 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 58123 (mod 65536): B = 34282729234 (mod 38654705664), clock 32, endpoint 343601939 + 387420489 z. -/
def route396 : Chain :=
  ⟨⟨34282729234, 38654705664⟩, 32, [], 32⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34282729234 38654705664 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 58207 (mod 65536): B = 34332274450 (mod 38654705664), clock 32, endpoint 1032295529 + 1162261467 z. -/
def route397 : Chain :=
  ⟨⟨34332274450, 38654705664⟩, 32, [], 32⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34332274450 38654705664 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 58320 (mod 65536): B = 34398924562 (mod 38654705664), clock 32, endpoint 1034299550 + 1162261467 z. -/
def route398 : Chain :=
  ⟨⟨34398924562, 38654705664⟩, 32, [], 32⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34398924562 38654705664 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 58386 (mod 65536): B = 34437852946 (mod 38654705664), clock 32, endpoint 345156680 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨34437852946, 38654705664⟩, 32, [], 32⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34437852946 38654705664 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 58508 (mod 65536): B = 34509811474 (mod 38654705664), clock 32, endpoint 1037633672 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨34509811474, 38654705664⟩, 32, [], 32⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34509811474 38654705664 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 58635 (mod 65536): B = 34584719122 (mod 38654705664), clock 32, endpoint 38514296 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨34584719122, 38654705664⟩, 32, [], 32⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34584719122 38654705664 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 59197 (mod 65536): B = 34916200210 (mod 38654705664), clock 32, endpoint 349950962 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨34916200210, 38654705664⟩, 32, [], 32⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34916200210 38654705664 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 59202 (mod 65536): B = 34919149330 (mod 38654705664), clock 32, endpoint 3149824664 + 3486784401 z. -/
def route403 : Chain :=
  ⟨⟨34919149330, 38654705664⟩, 32, [], 32⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34919149330 38654705664 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 59301 (mod 65536): B = 34977541906 (mod 38654705664), clock 32, endpoint 116855255 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨34977541906, 38654705664⟩, 32, [], 32⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34977541906 38654705664 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 59391 (mod 65536): B = 35030626066 (mod 38654705664), clock 32, endpoint 351097805 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨35030626066, 38654705664⟩, 32, [], 32⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35030626066 38654705664 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 59444 (mod 65536): B = 35061886738 (mod 38654705664), clock 32, endpoint 1054233353 + 1162261467 z. -/
def route406 : Chain :=
  ⟨⟨35061886738, 38654705664⟩, 32, [], 32⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35061886738 38654705664 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 59479 (mod 65536): B = 35082530578 (mod 38654705664), clock 32, endpoint 3164562209 + 3486784401 z. -/
def route407 : Chain :=
  ⟨⟨35082530578, 38654705664⟩, 32, [], 32⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35082530578 38654705664 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 59630 (mod 65536): B = 35171594002 (mod 38654705664), clock 32, endpoint 352510670 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨35171594002, 38654705664⟩, 32, [], 32⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35171594002 38654705664 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 59879 (mod 65536): B = 35318460178 (mod 38654705664), clock 32, endpoint 39331406 + 43046721 z. -/
def route409 : Chain :=
  ⟨⟨35318460178, 38654705664⟩, 32, [], 32⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35318460178 38654705664 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 59903 (mod 65536): B = 35332615954 (mod 38654705664), clock 32, endpoint 1062373583 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨35332615954, 38654705664⟩, 32, [], 32⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35332615954 38654705664 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 60066 (mod 65536): B = 35428757266 (mod 38654705664), clock 32, endpoint 1065264338 + 1162261467 z. -/
def route411 : Chain :=
  ⟨⟨35428757266, 38654705664⟩, 32, [], 32⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35428757266 38654705664 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 60526 (mod 65536): B = 35700076306 (mod 38654705664), clock 32, endpoint 119269145 + 129140163 z. -/
def route412 : Chain :=
  ⟨⟨35700076306, 38654705664⟩, 32, [], 32⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35700076306 38654705664 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 61167 (mod 65536): B = 36078153490 (mod 38654705664), clock 32, endpoint 120532250 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨36078153490, 38654705664⟩, 32, [], 32⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36078153490 38654705664 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 61176 (mod 65536): B = 36083461906 (mod 38654705664), clock 32, endpoint 361649954 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨36083461906, 38654705664⟩, 32, [], 32⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36083461906 38654705664 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 61280 (mod 65536): B = 36144803602 (mod 38654705664), clock 32, endpoint 120754919 + 129140163 z. -/
def route415 : Chain :=
  ⟨⟨36144803602, 38654705664⟩, 32, [], 32⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36144803602 38654705664 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 61375 (mod 65536): B = 36200836882 (mod 38654705664), clock 32, endpoint 120942119 + 129140163 z. -/
def route416 : Chain :=
  ⟨⟨36200836882, 38654705664⟩, 32, [], 32⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36200836882 38654705664 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 61656 (mod 65536): B = 36366577426 (mod 38654705664), clock 32, endpoint 1093462517 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨36366577426, 38654705664⟩, 32, [], 32⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36366577426 38654705664 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 61855 (mod 65536): B = 36483952402 (mod 38654705664), clock 32, endpoint 365663909 + 387420489 z. -/
def route418 : Chain :=
  ⟨⟨36483952402, 38654705664⟩, 32, [], 32⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36483952402 38654705664 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 61978 (mod 65536): B = 36556500754 (mod 38654705664), clock 32, endpoint 1099173089 + 1162261467 z. -/
def route419 : Chain :=
  ⟨⟨36556500754, 38654705664⟩, 32, [], 32⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36556500754 38654705664 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 61997 (mod 65536): B = 36567707410 (mod 38654705664), clock 32, endpoint 122167784 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨36567707410, 38654705664⟩, 32, [], 32⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36567707410 38654705664 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 62005 (mod 65536): B = 36572426002 (mod 38654705664), clock 32, endpoint 366550643 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨36572426002, 38654705664⟩, 32, [], 32⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36572426002 38654705664 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 62053 (mod 65536): B = 36600737554 (mod 38654705664), clock 32, endpoint 122278133 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨36600737554, 38654705664⟩, 32, [], 32⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36600737554 38654705664 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 62367 (mod 65536): B = 36785942290 (mod 38654705664), clock 32, endpoint 40965626 + 43046721 z. -/
def route423 : Chain :=
  ⟨⟨36785942290, 38654705664⟩, 32, [], 32⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36785942290 38654705664 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 62476 (mod 65536): B = 36850233106 (mod 38654705664), clock 32, endpoint 369334991 + 387420489 z. -/
def route424 : Chain :=
  ⟨⟨36850233106, 38654705664⟩, 32, [], 32⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36850233106 38654705664 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 62533 (mod 65536): B = 36883853074 (mod 38654705664), clock 32, endpoint 369671951 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨36883853074, 38654705664⟩, 32, [], 32⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36883853074 38654705664 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 62644 (mod 65536): B = 36949323538 (mod 38654705664), clock 32, endpoint 1110984401 + 1162261467 z. -/
def route426 : Chain :=
  ⟨⟨36949323538, 38654705664⟩, 32, [], 32⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36949323538 38654705664 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 62862 (mod 65536): B = 37077905170 (mod 38654705664), clock 32, endpoint 1114850567 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨37077905170, 38654705664⟩, 32, [], 32⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37077905170 38654705664 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 63429 (mod 65536): B = 37412335378 (mod 38654705664), clock 32, endpoint 124989572 + 129140163 z. -/
def route428 : Chain :=
  ⟨⟨37412335378, 38654705664⟩, 32, [], 32⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37412335378 38654705664 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 63495 (mod 65536): B = 37451263762 (mod 38654705664), clock 32, endpoint 375358880 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨37451263762, 38654705664⟩, 32, [], 32⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37451263762 38654705664 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 63805 (mod 65536): B = 37634109202 (mod 38654705664), clock 32, endpoint 1131574394 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨37634109202, 38654705664⟩, 32, [], 32⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37634109202 38654705664 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 64007 (mod 65536): B = 37753253650 (mod 38654705664), clock 32, endpoint 42042845 + 43046721 z. -/
def route431 : Chain :=
  ⟨⟨37753253650, 38654705664⟩, 32, [], 32⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37753253650 38654705664 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 64090 (mod 65536): B = 37802209042 (mod 38654705664), clock 32, endpoint 3409886342 + 3486784401 z. -/
def route432 : Chain :=
  ⟨⟨37802209042, 38654705664⟩, 32, [], 32⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37802209042 38654705664 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 64106 (mod 65536): B = 37811646226 (mod 38654705664), clock 32, endpoint 1136912537 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨37811646226, 38654705664⟩, 32, [], 32⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37811646226 38654705664 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 64266 (mod 65536): B = 37906018066 (mod 38654705664), clock 32, endpoint 3419250266 + 3486784401 z. -/
def route434 : Chain :=
  ⟨⟨37906018066, 38654705664⟩, 32, [], 32⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37906018066 38654705664 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 64378 (mod 65536): B = 37972078354 (mod 38654705664), clock 32, endpoint 1141736375 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨37972078354, 38654705664⟩, 32, [], 32⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37972078354 38654705664 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 64398 (mod 65536): B = 37983874834 (mod 38654705664), clock 32, endpoint 3426273209 + 3486784401 z. -/
def route436 : Chain :=
  ⟨⟨37983874834, 38654705664⟩, 32, [], 32⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37983874834 38654705664 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 64719 (mod 65536): B = 38173208338 (mod 38654705664), clock 32, endpoint 382594637 + 387420489 z. -/
def route437 : Chain :=
  ⟨⟨38173208338, 38654705664⟩, 32, [], 32⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38173208338 38654705664 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 64786 (mod 65536): B = 38212726546 (mod 38654705664), clock 32, endpoint 127663571 + 129140163 z. -/
def route438 : Chain :=
  ⟨⟨38212726546, 38654705664⟩, 32, [], 32⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38212726546 38654705664 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 64890 (mod 65536): B = 38274068242 (mod 38654705664), clock 32, endpoint 3452449628 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨38274068242, 38654705664⟩, 32, [], 32⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38274068242 38654705664 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 64989 (mod 65536): B = 38332460818 (mod 38654705664), clock 32, endpoint 384190760 + 387420489 z. -/
def route440 : Chain :=
  ⟨⟨38332460818, 38654705664⟩, 32, [], 32⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38332460818 38654705664 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 65134 (mod 65536): B = 38417985298 (mod 38654705664), clock 32, endpoint 385047938 + 387420489 z. -/
def route441 : Chain :=
  ⟨⟨38417985298, 38654705664⟩, 32, [], 32⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38417985298 38654705664 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 65228 (mod 65536): B = 38473428754 (mod 38654705664), clock 32, endpoint 385603625 + 387420489 z. -/
def route442 : Chain :=
  ⟨⟨38473428754, 38654705664⟩, 32, [], 32⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38473428754 38654705664 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 65234 (mod 65536): B = 38476967698 (mod 38654705664), clock 32, endpoint 385639094 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨38476967698, 38654705664⟩, 32, [], 32⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38476967698 38654705664 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 65501 (mod 65536): B = 38634450706 (mod 38654705664), clock 32, endpoint 1161652448 + 1162261467 z. -/
def route444 : Chain :=
  ⟨⟨38634450706, 38654705664⟩, 32, [], 32⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38634450706 38654705664 :=
  path (face J) hinv route444 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10Depth16
