import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,6) depth 16: 569 merged classes

Row (2,6) is `B = 1810 + 36864 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(through UnifiedMergedRow6Depth15); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 50, 194, 304, 577, 690, 816, 841, 898, 953, 1086, 1350, 1420, 1475, 1641, 1829, 2047, 2056, 2225, 2263, 2443, 2518, 2550, 2621, 2622, 2753, 2961, 3159, 3274, 3293, 3394, 3669, 3796, 4026, 4039, 4196, 4322, 4412, 4488, 5000, 5004, 5005, 5024, 5422, 5423, 5450, 5648, 5869, 5962, 5986, 6062, 6175, 6237, 6241, 6391, 6414, 6753, 7038, 7239, 7288, 7405, 7541, 7627, 7767, 7861, 8226, 8267, 8478, 8493, 8533, 8757, 8772, 8928, 9017, 9042, 9072, 9172, 9633, 9735, 9794, 9981, 10014, 10118, 10512, 10757, 10812, 11159, 11160, 11359, 11480, 11654, 11700, 11753, 11876, 11989, 11999, 12012, 12065, 12149, 12152, 12376, 12577, 12605, 12660, 12688, 12791, 13063, 13068, 13200, 13239, 13245, 13365, 13398, 13572, 13598, 13792, 13960, 14300, 14865, 14934, 14957, 14978, 15005, 15231, 15238, 15335, 15348, 15458, 15608, 15618, 15768, 15916, 15970, 16173, 16466, 16505, 16532, 16619, 16636, 16852, 16984, 16988, 17069, 17070, 17145, 17156, 17353, 17445, 17522, 17610, 17748, 18106, 18238, 18309, 18389, 18518, 18589, 18661, 18737, 18821, 18837, 19057, 19076, 19258, 19421, 19729, 19817, 19953, 20349, 20957, 21140, 21494, 21537, 21662, 21740, 22008, 22216, 22456, 22569, 22663, 22695, 22799, 22869, 22969, 23038, 23185, 23302, 23345, 23373, 23524, 23574, 23856, 23996, 24043, 24146, 24199, 24213, 24226, 24552, 24561, 24565, 24848, 24904, 25060, 25061, 25070, 25099, 25214, 25524, 25775, 26036, 26053, 26174, 26267, 26418, 26488, 26544, 26582, 26775, 26885, 27166, 27303, 27332, 27421, 27558, 27775, 27813, 27832, 27945, 27991, 28040, 28128, 28184, 28261, 28421, 28484, 28604, 28680, 28773, 28806, 28831, 28862, 29103, 29114, 29394, 29430, 29472, 29585, 29793, 29824, 30033, 30441, 30649, 30812, 30870, 31070, 31101, 31334, 31723, 31751, 31912, 31916, 31998, 32012, 32129, 32397, 32406, 32450, 32481, 32676, 32710, 32722, 32789, 33034, 33353, 33589, 33769, 33778, 33995, 34004, 34065, 34092, 34165, 34391, 34570, 34782, 34885, 35239, 35366, 35409, 35617, 35761, 35983, 35990, 36039, 36257, 36408, 36422, 36520, 36521, 36749, 36862, 36894, 36969, 36971, 37004, 37143, 37208, 37257, 37284, 37522, 37591, 37614, 37727, 37784, 37910, 37934, 37943, 38048, 38103, 38386, 38415, 38534, 38565, 38728, 38927, 38986, 38990, 39010, 39028, 39038, 39270, 39489, 39550, 39602, 39716, 39989, 40228, 40299, 40368, 40423, 40701, 40836, 40876, 41072, 41346, 41355, 41449, 41698, 41724, 41855, 41903, 42034, 42121, 42297, 42320, 42546, 42567, 42834, 42919, 43079, 43156, 43189, 43447, 43541, 43588, 43608, 43648, 43701, 43790, 43815, 43833, 43855, 43985, 44022, 44097, 44456, 44785, 44923, 44974, 45087, 45094, 45099, 45116, 45148, 45173, 45361, 45522, 45526, 45661, 45740, 45963, 46224, 46305, 46322, 46701, 46808, 46812, 47160, 47179, 47273, 47320, 47406, 47556, 47716, 47887, 47895, 47916, 47918, 48165, 48167, 48428, 48483, 48517, 48525, 48669, 48706, 48792, 48880, 48923, 49045, 49246, 49298, 49301, 49319, 49558, 49611, 49640, 49695, 49724, 50123, 50186, 50411, 50518, 50620, 50802, 50886, 50911, 50944, 51013, 51185, 51198, 51449, 51495, 51506, 51694, 51703, 52033, 52048, 52136, 52480, 52612, 52664, 52692, 52750, 52777, 52846, 52863, 52920, 53032, 53033, 53064, 53099, 53314, 53343, 53437, 53855, 53862, 53899, 53956, 54002, 54164, 54385, 54404, 54408, 54530, 54540, 54560, 54633, 54644, 54704, 54728, 54737, 54897, 54986, 55156, 55522, 55631, 55780, 56057, 56064, 56226, 56284, 56368, 56369, 56457, 56565, 56796, 56875, 56962, 57018, 57162, 57217, 57301, 57384, 57474, 57495, 57518, 57614, 57631, 57801, 57984, 58122, 58379, 58469, 58477, 58489, 58536, 58608, 59001, 59060, 59083, 59286, 59365, 59434, 59713, 59901, 60076, 60184, 60241, 60402, 60497, 60609, 60641, 60712, 60810, 60920, 60923, 61094, 61250, 61579, 61628, 61805, 61967, 61985, 62111, 62224, 62305, 62607, 62702, 62815, 63070, 63268, 63495, 63582, 63908, 63946, 63973, 64034, 64116, 64200, 64400, 64710, 64712, 64961, 65222, 65246, 65311, 65420, 65477 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 28, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 569/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from mali's
largest paid row-6 class `n = 106 (mod 128)` (no depth-16
minimal class is a largest subclass, none excluded). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow6Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 50 (mod 65536): B = 1845010 (mod 2415919104), clock 28, endpoint 98624 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨1845010, 2415919104⟩, 28, [], 28⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1845010 2415919104 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 194 (mod 65536): B = 7153426 (mod 2415919104), clock 28, endpoint 127460 + 43046721 z. -/
def route1 : Chain :=
  ⟨⟨7153426, 2415919104⟩, 28, [], 28⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7153426 2415919104 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 304 (mod 65536): B = 11208466 (mod 2415919104), clock 28, endpoint 1797410 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨11208466, 2415919104⟩, 28, [], 28⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11208466 2415919104 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 577 (mod 65536): B = 21272338 (mod 2415919104), clock 28, endpoint 1137089 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨21272338, 2415919104⟩, 28, [], 28⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21272338 2415919104 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 690 (mod 65536): B = 25437970 (mod 2415919104), clock 28, endpoint 1359758 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨25437970, 2415919104⟩, 28, [], 28⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25437970 2415919104 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 816 (mod 65536): B = 30082834 (mod 2415919104), clock 28, endpoint 536015 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨30082834, 2415919104⟩, 28, [], 28⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30082834 2415919104 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 841 (mod 65536): B = 31004434 (mod 2415919104), clock 28, endpoint 1657307 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨31004434, 2415919104⟩, 28, [], 28⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31004434 2415919104 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 898 (mod 65536): B = 33105682 (mod 2415919104), clock 28, endpoint 1769627 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨33105682, 2415919104⟩, 28, [], 28⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33105682 2415919104 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 953 (mod 65536): B = 35133202 (mod 2415919104), clock 28, endpoint 16902047 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨35133202, 2415919104⟩, 28, [], 28⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35133202 2415919104 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1086 (mod 65536): B = 40036114 (mod 2415919104), clock 28, endpoint 2140085 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨40036114, 2415919104⟩, 28, [], 28⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 40036114 2415919104 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1350 (mod 65536): B = 49768210 (mod 2415919104), clock 28, endpoint 23942729 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨49768210, 2415919104⟩, 28, [], 28⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49768210 2415919104 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1420 (mod 65536): B = 52348690 (mod 2415919104), clock 28, endpoint 310916 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨52348690, 2415919104⟩, 28, [], 28⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52348690 2415919104 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1475 (mod 65536): B = 54376210 (mod 2415919104), clock 28, endpoint 322958 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨54376210, 2415919104⟩, 28, [], 28⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54376210 2415919104 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1641 (mod 65536): B = 60495634 (mod 2415919104), clock 28, endpoint 9701174 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨60495634, 2415919104⟩, 28, [], 28⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60495634 2415919104 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1829 (mod 65536): B = 67426066 (mod 2415919104), clock 28, endpoint 97312934 + 3486784401 z. -/
def route14 : Chain :=
  ⟨⟨67426066, 2415919104⟩, 28, [], 28⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67426066 2415919104 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 2047 (mod 65536): B = 75462418 (mod 2415919104), clock 28, endpoint 4033757 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨75462418, 2415919104⟩, 28, [], 28⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75462418 2415919104 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 2056 (mod 65536): B = 75794194 (mod 2415919104), clock 28, endpoint 12154475 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨75794194, 2415919104⟩, 28, [], 28⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75794194 2415919104 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2225 (mod 65536): B = 82024210 (mod 2415919104), clock 28, endpoint 118381763 + 3486784401 z. -/
def route17 : Chain :=
  ⟨⟨82024210, 2415919104⟩, 28, [], 28⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82024210 2415919104 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2263 (mod 65536): B = 83425042 (mod 2415919104), clock 28, endpoint 13378169 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨83425042, 2415919104⟩, 28, [], 28⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83425042 2415919104 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2443 (mod 65536): B = 90060562 (mod 2415919104), clock 28, endpoint 4814084 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨90060562, 2415919104⟩, 28, [], 28⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90060562 2415919104 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2518 (mod 65536): B = 92825362 (mod 2415919104), clock 28, endpoint 1653959 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨92825362, 2415919104⟩, 28, [], 28⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92825362 2415919104 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2550 (mod 65536): B = 94005010 (mod 2415919104), clock 28, endpoint 558326 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨94005010, 2415919104⟩, 28, [], 28⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94005010 2415919104 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2621 (mod 65536): B = 96622354 (mod 2415919104), clock 28, endpoint 15494510 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨96622354, 2415919104⟩, 28, [], 28⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96622354 2415919104 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2622 (mod 65536): B = 96659218 (mod 2415919104), clock 28, endpoint 15500423 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨96659218, 2415919104⟩, 28, [], 28⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96659218 2415919104 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2753 (mod 65536): B = 101488402 (mod 2415919104), clock 28, endpoint 16274837 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨101488402, 2415919104⟩, 28, [], 28⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101488402 2415919104 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2961 (mod 65536): B = 109156114 (mod 2415919104), clock 28, endpoint 17504444 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨109156114, 2415919104⟩, 28, [], 28⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109156114 2415919104 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3159 (mod 65536): B = 116455186 (mod 2415919104), clock 28, endpoint 6224978 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨116455186, 2415919104⟩, 28, [], 28⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116455186 2415919104 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3274 (mod 65536): B = 120694546 (mod 2415919104), clock 28, endpoint 6451589 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨120694546, 2415919104⟩, 28, [], 28⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120694546 2415919104 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3293 (mod 65536): B = 121394962 (mod 2415919104), clock 28, endpoint 19467083 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨121394962, 2415919104⟩, 28, [], 28⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121394962 2415919104 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3394 (mod 65536): B = 125118226 (mod 2415919104), clock 28, endpoint 20064152 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨125118226, 2415919104⟩, 28, [], 28⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125118226 2415919104 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3669 (mod 65536): B = 135255826 (mod 2415919104), clock 28, endpoint 7229945 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨135255826, 2415919104⟩, 28, [], 28⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135255826 2415919104 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3796 (mod 65536): B = 139937554 (mod 2415919104), clock 28, endpoint 22440602 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨139937554, 2415919104⟩, 28, [], 28⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139937554 2415919104 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4026 (mod 65536): B = 148416274 (mod 2415919104), clock 28, endpoint 7933421 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨148416274, 2415919104⟩, 28, [], 28⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148416274 2415919104 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4039 (mod 65536): B = 148895506 (mod 2415919104), clock 28, endpoint 2653013 + 43046721 z. -/
def route33 : Chain :=
  ⟨⟨148895506, 2415919104⟩, 28, [], 28⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148895506 2415919104 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4196 (mod 65536): B = 154683154 (mod 2415919104), clock 28, endpoint 8268410 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨154683154, 2415919104⟩, 28, [], 28⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154683154 2415919104 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4322 (mod 65536): B = 159328018 (mod 2415919104), clock 28, endpoint 2838899 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨159328018, 2415919104⟩, 28, [], 28⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 159328018 2415919104 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4412 (mod 65536): B = 162645778 (mod 2415919104), clock 28, endpoint 26082128 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨162645778, 2415919104⟩, 28, [], 28⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162645778 2415919104 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4488 (mod 65536): B = 165447442 (mod 2415919104), clock 28, endpoint 26531408 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨165447442, 2415919104⟩, 28, [], 28⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165447442 2415919104 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5000 (mod 65536): B = 184321810 (mod 2415919104), clock 28, endpoint 3284237 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨184321810, 2415919104⟩, 28, [], 28⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184321810 2415919104 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5004 (mod 65536): B = 184469266 (mod 2415919104), clock 28, endpoint 3286865 + 43046721 z. -/
def route39 : Chain :=
  ⟨⟨184469266, 2415919104⟩, 28, [], 28⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184469266 2415919104 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5005 (mod 65536): B = 184506130 (mod 2415919104), clock 28, endpoint 88763060 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨184506130, 2415919104⟩, 28, [], 28⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184506130 2415919104 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5024 (mod 65536): B = 185206546 (mod 2415919104), clock 28, endpoint 801900182 + 10460353203 z. -/
def route41 : Chain :=
  ⟨⟨185206546, 2415919104⟩, 28, [], 28⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185206546 2415919104 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5422 (mod 65536): B = 199878418 (mod 2415919104), clock 28, endpoint 10684271 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨199878418, 2415919104⟩, 28, [], 28⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199878418 2415919104 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5423 (mod 65536): B = 199915282 (mod 2415919104), clock 28, endpoint 32058722 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨199915282, 2415919104⟩, 28, [], 28⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199915282 2415919104 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5450 (mod 65536): B = 200910610 (mod 2415919104), clock 28, endpoint 32218337 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨200910610, 2415919104⟩, 28, [], 28⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200910610 2415919104 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5648 (mod 65536): B = 208209682 (mod 2415919104), clock 28, endpoint 11129609 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨208209682, 2415919104⟩, 28, [], 28⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 208209682 2415919104 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5869 (mod 65536): B = 216356626 (mod 2415919104), clock 28, endpoint 34695281 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨216356626, 2415919104⟩, 28, [], 28⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216356626 2415919104 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5962 (mod 65536): B = 219784978 (mod 2415919104), clock 28, endpoint 3916118 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨219784978, 2415919104⟩, 28, [], 28⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 219784978 2415919104 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5986 (mod 65536): B = 220669714 (mod 2415919104), clock 28, endpoint 106160807 + 1162261467 z. -/
def route48 : Chain :=
  ⟨⟨220669714, 2415919104⟩, 28, [], 28⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 220669714 2415919104 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 6062 (mod 65536): B = 223471378 (mod 2415919104), clock 28, endpoint 11945405 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨223471378, 2415919104⟩, 28, [], 28⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223471378 2415919104 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 6175 (mod 65536): B = 227637010 (mod 2415919104), clock 28, endpoint 12168074 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨227637010, 2415919104⟩, 28, [], 28⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 227637010 2415919104 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 6237 (mod 65536): B = 229922578 (mod 2415919104), clock 28, endpoint 110612213 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨229922578, 2415919104⟩, 28, [], 28⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 229922578 2415919104 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 6241 (mod 65536): B = 230070034 (mod 2415919104), clock 28, endpoint 36894386 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨230070034, 2415919104⟩, 28, [], 28⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230070034 2415919104 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 6391 (mod 65536): B = 235599634 (mod 2415919104), clock 28, endpoint 37781120 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨235599634, 2415919104⟩, 28, [], 28⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 235599634 2415919104 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6414 (mod 65536): B = 236447506 (mod 2415919104), clock 28, endpoint 4213010 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨236447506, 2415919104⟩, 28, [], 28⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 236447506 2415919104 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6753 (mod 65536): B = 248944402 (mod 2415919104), clock 28, endpoint 4435679 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨248944402, 2415919104⟩, 28, [], 28⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 248944402 2415919104 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 7038 (mod 65536): B = 259450642 (mod 2415919104), clock 28, endpoint 4622879 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨259450642, 2415919104⟩, 28, [], 28⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259450642 2415919104 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 7239 (mod 65536): B = 266860306 (mod 2415919104), clock 28, endpoint 42794129 + 387420489 z. -/
def route57 : Chain :=
  ⟨⟨266860306, 2415919104⟩, 28, [], 28⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266860306 2415919104 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 7288 (mod 65536): B = 268666642 (mod 2415919104), clock 28, endpoint 14361266 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨268666642, 2415919104⟩, 28, [], 28⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268666642 2415919104 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 7405 (mod 65536): B = 272979730 (mod 2415919104), clock 28, endpoint 131326346 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨272979730, 2415919104⟩, 28, [], 28⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272979730 2415919104 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 7541 (mod 65536): B = 277993234 (mod 2415919104), clock 28, endpoint 44579423 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨277993234, 2415919104⟩, 28, [], 28⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 277993234 2415919104 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 7627 (mod 65536): B = 281163538 (mod 2415919104), clock 28, endpoint 15029273 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨281163538, 2415919104⟩, 28, [], 28⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281163538 2415919104 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 7767 (mod 65536): B = 286324498 (mod 2415919104), clock 28, endpoint 45915437 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨286324498, 2415919104⟩, 28, [], 28⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286324498 2415919104 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 7861 (mod 65536): B = 289789714 (mod 2415919104), clock 28, endpoint 46471124 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨289789714, 2415919104⟩, 28, [], 28⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 289789714 2415919104 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 8226 (mod 65536): B = 303245074 (mod 2415919104), clock 28, endpoint 5403206 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨303245074, 2415919104⟩, 28, [], 28⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 303245074 2415919104 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 8267 (mod 65536): B = 304756498 (mod 2415919104), clock 28, endpoint 16290407 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨304756498, 2415919104⟩, 28, [], 28⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 304756498 2415919104 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 8478 (mod 65536): B = 312534802 (mod 2415919104), clock 28, endpoint 16706189 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨312534802, 2415919104⟩, 28, [], 28⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 312534802 2415919104 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 8493 (mod 65536): B = 313087762 (mod 2415919104), clock 28, endpoint 16735745 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨313087762, 2415919104⟩, 28, [], 28⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 313087762 2415919104 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 8533 (mod 65536): B = 314562322 (mod 2415919104), clock 28, endpoint 16814567 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨314562322, 2415919104⟩, 28, [], 28⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 314562322 2415919104 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 8757 (mod 65536): B = 322819858 (mod 2415919104), clock 28, endpoint 17255963 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨322819858, 2415919104⟩, 28, [], 28⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322819858 2415919104 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 8772 (mod 65536): B = 323372818 (mod 2415919104), clock 28, endpoint 51856562 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨323372818, 2415919104⟩, 28, [], 28⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 323372818 2415919104 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 8928 (mod 65536): B = 329123602 (mod 2415919104), clock 28, endpoint 17592923 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨329123602, 2415919104⟩, 28, [], 28⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 329123602 2415919104 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 9017 (mod 65536): B = 332404498 (mod 2415919104), clock 28, endpoint 53304896 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨332404498, 2415919104⟩, 28, [], 28⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332404498 2415919104 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 9042 (mod 65536): B = 333326098 (mod 2415919104), clock 28, endpoint 53452685 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨333326098, 2415919104⟩, 28, [], 28⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 333326098 2415919104 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 9072 (mod 65536): B = 334432018 (mod 2415919104), clock 28, endpoint 5958893 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨334432018, 2415919104⟩, 28, [], 28⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 334432018 2415919104 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 9172 (mod 65536): B = 338118418 (mod 2415919104), clock 28, endpoint 18073730 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨338118418, 2415919104⟩, 28, [], 28⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 338118418 2415919104 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 9633 (mod 65536): B = 355112722 (mod 2415919104), clock 28, endpoint 56946422 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨355112722, 2415919104⟩, 28, [], 28⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 355112722 2415919104 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 9735 (mod 65536): B = 358872850 (mod 2415919104), clock 28, endpoint 57549401 + 387420489 z. -/
def route77 : Chain :=
  ⟨⟨358872850, 2415919104⟩, 28, [], 28⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 358872850 2415919104 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 9794 (mod 65536): B = 361047826 (mod 2415919104), clock 28, endpoint 19299395 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨361047826, 2415919104⟩, 28, [], 28⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 361047826 2415919104 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 9981 (mod 65536): B = 367941394 (mod 2415919104), clock 28, endpoint 177010940 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨367941394, 2415919104⟩, 28, [], 28⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 367941394 2415919104 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 10014 (mod 65536): B = 369157906 (mod 2415919104), clock 28, endpoint 2192546 + 14348907 z. -/
def route80 : Chain :=
  ⟨⟨369157906, 2415919104⟩, 28, [], 28⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369157906 2415919104 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 10118 (mod 65536): B = 372991762 (mod 2415919104), clock 28, endpoint 19937846 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨372991762, 2415919104⟩, 28, [], 28⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 372991762 2415919104 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 10512 (mod 65536): B = 387516178 (mod 2415919104), clock 28, endpoint 20714231 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨387516178, 2415919104⟩, 28, [], 28⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 387516178 2415919104 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 10757 (mod 65536): B = 396547858 (mod 2415919104), clock 28, endpoint 63591023 + 387420489 z. -/
def route83 : Chain :=
  ⟨⟨396547858, 2415919104⟩, 28, [], 28⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 396547858 2415919104 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 10812 (mod 65536): B = 398575378 (mod 2415919104), clock 28, endpoint 21305387 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨398575378, 2415919104⟩, 28, [], 28⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 398575378 2415919104 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 11159 (mod 65536): B = 411367186 (mod 2415919104), clock 28, endpoint 593707259 + 3486784401 z. -/
def route85 : Chain :=
  ⟨⟨411367186, 2415919104⟩, 28, [], 28⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411367186 2415919104 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 11160 (mod 65536): B = 411404050 (mod 2415919104), clock 28, endpoint 65973386 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨411404050, 2415919104⟩, 28, [], 28⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 411404050 2415919104 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 11359 (mod 65536): B = 418739986 (mod 2415919104), clock 28, endpoint 22383263 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨418739986, 2415919104⟩, 28, [], 28⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 418739986 2415919104 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 11480 (mod 65536): B = 423200530 (mod 2415919104), clock 28, endpoint 67865087 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨423200530, 2415919104⟩, 28, [], 28⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 423200530 2415919104 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 11654 (mod 65536): B = 429614866 (mod 2415919104), clock 28, endpoint 2551619 + 14348907 z. -/
def route89 : Chain :=
  ⟨⟨429614866, 2415919104⟩, 28, [], 28⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429614866 2415919104 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 11700 (mod 65536): B = 431310610 (mod 2415919104), clock 28, endpoint 23055212 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨431310610, 2415919104⟩, 28, [], 28⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 431310610 2415919104 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 11753 (mod 65536): B = 433264402 (mod 2415919104), clock 28, endpoint 208436834 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨433264402, 2415919104⟩, 28, [], 28⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 433264402 2415919104 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 11876 (mod 65536): B = 437798674 (mod 2415919104), clock 28, endpoint 70206068 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨437798674, 2415919104⟩, 28, [], 28⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 437798674 2415919104 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 11989 (mod 65536): B = 441964306 (mod 2415919104), clock 28, endpoint 70874075 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨441964306, 2415919104⟩, 28, [], 28⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 441964306 2415919104 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 11999 (mod 65536): B = 442332946 (mod 2415919104), clock 28, endpoint 23644397 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨442332946, 2415919104⟩, 28, [], 28⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442332946 2415919104 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 12012 (mod 65536): B = 442812178 (mod 2415919104), clock 28, endpoint 7890005 + 43046721 z. -/
def route95 : Chain :=
  ⟨⟨442812178, 2415919104⟩, 28, [], 28⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 442812178 2415919104 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 12065 (mod 65536): B = 444765970 (mod 2415919104), clock 28, endpoint 71323355 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨444765970, 2415919104⟩, 28, [], 28⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444765970 2415919104 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 12149 (mod 65536): B = 447862546 (mod 2415919104), clock 28, endpoint 215459777 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨447862546, 2415919104⟩, 28, [], 28⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447862546 2415919104 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 12152 (mod 65536): B = 447973138 (mod 2415919104), clock 28, endpoint 23945888 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨447973138, 2415919104⟩, 28, [], 28⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 447973138 2415919104 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 12376 (mod 65536): B = 456230674 (mod 2415919104), clock 28, endpoint 24387284 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨456230674, 2415919104⟩, 28, [], 28⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 456230674 2415919104 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 12577 (mod 65536): B = 463640338 (mod 2415919104), clock 28, endpoint 8261120 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨463640338, 2415919104⟩, 28, [], 28⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 463640338 2415919104 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 12605 (mod 65536): B = 464672530 (mod 2415919104), clock 28, endpoint 223546799 + 1162261467 z. -/
def route101 : Chain :=
  ⟨⟨464672530, 2415919104⟩, 28, [], 28⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 464672530 2415919104 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 12660 (mod 65536): B = 466700050 (mod 2415919104), clock 28, endpoint 24946913 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨466700050, 2415919104⟩, 28, [], 28⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 466700050 2415919104 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 12688 (mod 65536): B = 467732242 (mod 2415919104), clock 28, endpoint 75006263 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨467732242, 2415919104⟩, 28, [], 28⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 467732242 2415919104 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 12791 (mod 65536): B = 471529234 (mod 2415919104), clock 28, endpoint 25205051 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨471529234, 2415919104⟩, 28, [], 28⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 471529234 2415919104 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 13063 (mod 65536): B = 481556242 (mod 2415919104), clock 28, endpoint 77223098 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨481556242, 2415919104⟩, 28, [], 28⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481556242 2415919104 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 13068 (mod 65536): B = 481740562 (mod 2415919104), clock 28, endpoint 2861210 + 14348907 z. -/
def route106 : Chain :=
  ⟨⟨481740562, 2415919104⟩, 28, [], 28⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 481740562 2415919104 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 13200 (mod 65536): B = 486606610 (mod 2415919104), clock 28, endpoint 8670332 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨486606610, 2415919104⟩, 28, [], 28⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 486606610 2415919104 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 13239 (mod 65536): B = 488044306 (mod 2415919104), clock 28, endpoint 78263534 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨488044306, 2415919104⟩, 28, [], 28⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488044306 2415919104 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 13245 (mod 65536): B = 488265490 (mod 2415919104), clock 28, endpoint 78299003 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨488265490, 2415919104⟩, 28, [], 28⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 488265490 2415919104 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 13365 (mod 65536): B = 492689170 (mod 2415919104), clock 28, endpoint 79008392 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨492689170, 2415919104⟩, 28, [], 28⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 492689170 2415919104 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 13398 (mod 65536): B = 493905682 (mod 2415919104), clock 28, endpoint 26401160 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨493905682, 2415919104⟩, 28, [], 28⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 493905682 2415919104 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 13572 (mod 65536): B = 500320018 (mod 2415919104), clock 28, endpoint 80232086 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨500320018, 2415919104⟩, 28, [], 28⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 500320018 2415919104 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 13598 (mod 65536): B = 501278482 (mod 2415919104), clock 28, endpoint 8931755 + 43046721 z. -/
def route113 : Chain :=
  ⟨⟨501278482, 2415919104⟩, 28, [], 28⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 501278482 2415919104 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 13792 (mod 65536): B = 508430098 (mod 2415919104), clock 28, endpoint 27177545 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨508430098, 2415919104⟩, 28, [], 28⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 508430098 2415919104 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 13960 (mod 65536): B = 514623250 (mod 2415919104), clock 28, endpoint 27508592 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨514623250, 2415919104⟩, 28, [], 28⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 514623250 2415919104 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 14300 (mod 65536): B = 527157010 (mod 2415919104), clock 28, endpoint 28178570 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨527157010, 2415919104⟩, 28, [], 28⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 527157010 2415919104 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 14865 (mod 65536): B = 547985170 (mod 2415919104), clock 28, endpoint 29291915 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨547985170, 2415919104⟩, 28, [], 28⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 547985170 2415919104 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 14934 (mod 65536): B = 550528786 (mod 2415919104), clock 28, endpoint 3269765 + 14348907 z. -/
def route118 : Chain :=
  ⟨⟨550528786, 2415919104⟩, 28, [], 28⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 550528786 2415919104 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 14957 (mod 65536): B = 551376658 (mod 2415919104), clock 28, endpoint 265258820 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨551376658, 2415919104⟩, 28, [], 28⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 551376658 2415919104 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 14978 (mod 65536): B = 552150802 (mod 2415919104), clock 28, endpoint 29514584 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨552150802, 2415919104⟩, 28, [], 28⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 552150802 2415919104 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 15005 (mod 65536): B = 553146130 (mod 2415919104), clock 28, endpoint 266110085 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨553146130, 2415919104⟩, 28, [], 28⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 553146130 2415919104 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 15231 (mod 65536): B = 561477394 (mod 2415919104), clock 28, endpoint 90039377 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨561477394, 2415919104⟩, 28, [], 28⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561477394 2415919104 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 15238 (mod 65536): B = 561735442 (mod 2415919104), clock 28, endpoint 10008974 + 43046721 z. -/
def route123 : Chain :=
  ⟨⟨561735442, 2415919104⟩, 28, [], 28⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 561735442 2415919104 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 15335 (mod 65536): B = 565311250 (mod 2415919104), clock 28, endpoint 30218060 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨565311250, 2415919104⟩, 28, [], 28⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565311250 2415919104 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 15348 (mod 65536): B = 565790482 (mod 2415919104), clock 28, endpoint 10081226 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨565790482, 2415919104⟩, 28, [], 28⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 565790482 2415919104 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 15458 (mod 65536): B = 569845522 (mod 2415919104), clock 28, endpoint 91381304 + 387420489 z. -/
def route126 : Chain :=
  ⟨⟨569845522, 2415919104⟩, 28, [], 28⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 569845522 2415919104 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 15608 (mod 65536): B = 575375122 (mod 2415919104), clock 28, endpoint 92268038 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨575375122, 2415919104⟩, 28, [], 28⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575375122 2415919104 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 15618 (mod 65536): B = 575743762 (mod 2415919104), clock 28, endpoint 30775718 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨575743762, 2415919104⟩, 28, [], 28⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 575743762 2415919104 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 15768 (mod 65536): B = 581273362 (mod 2415919104), clock 28, endpoint 279641666 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨581273362, 2415919104⟩, 28, [], 28⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 581273362 2415919104 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 15916 (mod 65536): B = 586729234 (mod 2415919104), clock 28, endpoint 10454312 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨586729234, 2415919104⟩, 28, [], 28⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 586729234 2415919104 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 15970 (mod 65536): B = 588719890 (mod 2415919104), clock 28, endpoint 10489781 + 43046721 z. -/
def route131 : Chain :=
  ⟨⟨588719890, 2415919104⟩, 28, [], 28⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 588719890 2415919104 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 16173 (mod 65536): B = 596203282 (mod 2415919104), clock 28, endpoint 95608073 + 387420489 z. -/
def route132 : Chain :=
  ⟨⟨596203282, 2415919104⟩, 28, [], 28⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 596203282 2415919104 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 16466 (mod 65536): B = 607004434 (mod 2415919104), clock 28, endpoint 32446721 + 129140163 z. -/
def route133 : Chain :=
  ⟨⟨607004434, 2415919104⟩, 28, [], 28⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 607004434 2415919104 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 16505 (mod 65536): B = 608442130 (mod 2415919104), clock 28, endpoint 32523572 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨608442130, 2415919104⟩, 28, [], 28⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 608442130 2415919104 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 16532 (mod 65536): B = 609437458 (mod 2415919104), clock 28, endpoint 97730327 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨609437458, 2415919104⟩, 28, [], 28⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 609437458 2415919104 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 16619 (mod 65536): B = 612644626 (mod 2415919104), clock 28, endpoint 98244632 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨612644626, 2415919104⟩, 28, [], 28⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612644626 2415919104 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 16636 (mod 65536): B = 613271314 (mod 2415919104), clock 28, endpoint 32781710 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨613271314, 2415919104⟩, 28, [], 28⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 613271314 2415919104 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 16852 (mod 65536): B = 621233938 (mod 2415919104), clock 28, endpoint 99622028 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨621233938, 2415919104⟩, 28, [], 28⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 621233938 2415919104 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 16984 (mod 65536): B = 626099986 (mod 2415919104), clock 28, endpoint 100402355 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨626099986, 2415919104⟩, 28, [], 28⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626099986 2415919104 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 16988 (mod 65536): B = 626247442 (mod 2415919104), clock 28, endpoint 11158445 + 43046721 z. -/
def route140 : Chain :=
  ⟨⟨626247442, 2415919104⟩, 28, [], 28⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 626247442 2415919104 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 17069 (mod 65536): B = 629233426 (mod 2415919104), clock 28, endpoint 33634946 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨629233426, 2415919104⟩, 28, [], 28⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629233426 2415919104 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 17070 (mod 65536): B = 629270290 (mod 2415919104), clock 28, endpoint 33636917 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨629270290, 2415919104⟩, 28, [], 28⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629270290 2415919104 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 17145 (mod 65536): B = 632035090 (mod 2415919104), clock 28, endpoint 33784706 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨632035090, 2415919104⟩, 28, [], 28⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632035090 2415919104 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 17156 (mod 65536): B = 632440594 (mod 2415919104), clock 28, endpoint 304257431 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨632440594, 2415919104⟩, 28, [], 28⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 632440594 2415919104 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 17353 (mod 65536): B = 639702802 (mod 2415919104), clock 28, endpoint 34194575 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨639702802, 2415919104⟩, 28, [], 28⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 639702802 2415919104 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 17445 (mod 65536): B = 643094290 (mod 2415919104), clock 28, endpoint 309382760 + 1162261467 z. -/
def route146 : Chain :=
  ⟨⟨643094290, 2415919104⟩, 28, [], 28⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 643094290 2415919104 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 17522 (mod 65536): B = 645932818 (mod 2415919104), clock 28, endpoint 34527593 + 129140163 z. -/
def route147 : Chain :=
  ⟨⟨645932818, 2415919104⟩, 28, [], 28⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 645932818 2415919104 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 17610 (mod 65536): B = 649176850 (mod 2415919104), clock 28, endpoint 11567000 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨649176850, 2415919104⟩, 28, [], 28⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 649176850 2415919104 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 17748 (mod 65536): B = 654264082 (mod 2415919104), clock 28, endpoint 34972931 + 129140163 z. -/
def route149 : Chain :=
  ⟨⟨654264082, 2415919104⟩, 28, [], 28⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 654264082 2415919104 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 18106 (mod 65536): B = 667461394 (mod 2415919104), clock 28, endpoint 35678378 + 129140163 z. -/
def route150 : Chain :=
  ⟨⟨667461394, 2415919104⟩, 28, [], 28⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 667461394 2415919104 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 18238 (mod 65536): B = 672327442 (mod 2415919104), clock 28, endpoint 35938487 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨672327442, 2415919104⟩, 28, [], 28⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 672327442 2415919104 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 18309 (mod 65536): B = 674944786 (mod 2415919104), clock 28, endpoint 108235181 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨674944786, 2415919104⟩, 28, [], 28⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 674944786 2415919104 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 18389 (mod 65536): B = 677893906 (mod 2415919104), clock 28, endpoint 36236036 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨677893906, 2415919104⟩, 28, [], 28⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 677893906 2415919104 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 18518 (mod 65536): B = 682649362 (mod 2415919104), clock 28, endpoint 12163412 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨682649362, 2415919104⟩, 28, [], 28⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 682649362 2415919104 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 18589 (mod 65536): B = 685266706 (mod 2415919104), clock 28, endpoint 329671259 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨685266706, 2415919104⟩, 28, [], 28⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 685266706 2415919104 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 18661 (mod 65536): B = 687920914 (mod 2415919104), clock 28, endpoint 110316053 + 387420489 z. -/
def route156 : Chain :=
  ⟨⟨687920914, 2415919104⟩, 28, [], 28⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 687920914 2415919104 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 18737 (mod 65536): B = 690722578 (mod 2415919104), clock 28, endpoint 110765333 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨690722578, 2415919104⟩, 28, [], 28⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 690722578 2415919104 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 18821 (mod 65536): B = 693819154 (mod 2415919104), clock 28, endpoint 333785711 + 1162261467 z. -/
def route158 : Chain :=
  ⟨⟨693819154, 2415919104⟩, 28, [], 28⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 693819154 2415919104 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 18837 (mod 65536): B = 694408978 (mod 2415919104), clock 28, endpoint 111356489 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨694408978, 2415919104⟩, 28, [], 28⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 694408978 2415919104 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 19057 (mod 65536): B = 702519058 (mod 2415919104), clock 28, endpoint 112657034 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨702519058, 2415919104⟩, 28, [], 28⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 702519058 2415919104 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 19076 (mod 65536): B = 703219474 (mod 2415919104), clock 28, endpoint 112769354 + 387420489 z. -/
def route161 : Chain :=
  ⟨⟨703219474, 2415919104⟩, 28, [], 28⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 703219474 2415919104 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 19258 (mod 65536): B = 709928722 (mod 2415919104), clock 28, endpoint 113845259 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨709928722, 2415919104⟩, 28, [], 28⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 709928722 2415919104 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 19421 (mod 65536): B = 715937554 (mod 2415919104), clock 28, endpoint 114808844 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨715937554, 2415919104⟩, 28, [], 28⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 715937554 2415919104 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 19729 (mod 65536): B = 727291666 (mod 2415919104), clock 28, endpoint 38876537 + 129140163 z. -/
def route164 : Chain :=
  ⟨⟨727291666, 2415919104⟩, 28, [], 28⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 727291666 2415919104 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 19817 (mod 65536): B = 730535698 (mod 2415919104), clock 28, endpoint 117149825 + 387420489 z. -/
def route165 : Chain :=
  ⟨⟨730535698, 2415919104⟩, 28, [], 28⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 730535698 2415919104 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 19953 (mod 65536): B = 735549202 (mod 2415919104), clock 28, endpoint 39317933 + 129140163 z. -/
def route166 : Chain :=
  ⟨⟨735549202, 2415919104⟩, 28, [], 28⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 735549202 2415919104 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 20349 (mod 65536): B = 750147346 (mod 2415919104), clock 28, endpoint 40098260 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨750147346, 2415919104⟩, 28, [], 28⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 750147346 2415919104 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 20957 (mod 65536): B = 772560658 (mod 2415919104), clock 28, endpoint 371667035 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨772560658, 2415919104⟩, 28, [], 28⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 772560658 2415919104 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 21140 (mod 65536): B = 779306770 (mod 2415919104), clock 28, endpoint 374912489 + 1162261467 z. -/
def route169 : Chain :=
  ⟨⟨779306770, 2415919104⟩, 28, [], 28⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 779306770 2415919104 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 21494 (mod 65536): B = 792356626 (mod 2415919104), clock 28, endpoint 4706057 + 14348907 z. -/
def route170 : Chain :=
  ⟨⟨792356626, 2415919104⟩, 28, [], 28⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792356626 2415919104 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 21537 (mod 65536): B = 793941778 (mod 2415919104), clock 28, endpoint 42439241 + 129140163 z. -/
def route171 : Chain :=
  ⟨⟨793941778, 2415919104⟩, 28, [], 28⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 793941778 2415919104 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 21662 (mod 65536): B = 798549778 (mod 2415919104), clock 28, endpoint 4742840 + 14348907 z. -/
def route172 : Chain :=
  ⟨⟨798549778, 2415919104⟩, 28, [], 28⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 798549778 2415919104 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 21740 (mod 65536): B = 801425170 (mod 2415919104), clock 28, endpoint 14279753 + 43046721 z. -/
def route173 : Chain :=
  ⟨⟨801425170, 2415919104⟩, 28, [], 28⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801425170 2415919104 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 22008 (mod 65536): B = 811304722 (mod 2415919104), clock 28, endpoint 43367357 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨811304722, 2415919104⟩, 28, [], 28⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 811304722 2415919104 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 22216 (mod 65536): B = 818972434 (mod 2415919104), clock 28, endpoint 43777226 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨818972434, 2415919104⟩, 28, [], 28⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 818972434 2415919104 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 22456 (mod 65536): B = 827819794 (mod 2415919104), clock 28, endpoint 132750452 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨827819794, 2415919104⟩, 28, [], 28⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827819794 2415919104 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 22569 (mod 65536): B = 831985426 (mod 2415919104), clock 28, endpoint 133418459 + 387420489 z. -/
def route177 : Chain :=
  ⟨⟨831985426, 2415919104⟩, 28, [], 28⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 831985426 2415919104 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 22663 (mod 65536): B = 835450642 (mod 2415919104), clock 28, endpoint 133974146 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨835450642, 2415919104⟩, 28, [], 28⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 835450642 2415919104 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 22695 (mod 65536): B = 836630290 (mod 2415919104), clock 28, endpoint 134163317 + 387420489 z. -/
def route179 : Chain :=
  ⟨⟨836630290, 2415919104⟩, 28, [], 28⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 836630290 2415919104 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 22799 (mod 65536): B = 840464146 (mod 2415919104), clock 28, endpoint 44926040 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨840464146, 2415919104⟩, 28, [], 28⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 840464146 2415919104 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 22869 (mod 65536): B = 843044626 (mod 2415919104), clock 28, endpoint 15021326 + 43046721 z. -/
def route181 : Chain :=
  ⟨⟨843044626, 2415919104⟩, 28, [], 28⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 843044626 2415919104 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 22969 (mod 65536): B = 846731026 (mod 2415919104), clock 28, endpoint 45261029 + 129140163 z. -/
def route182 : Chain :=
  ⟨⟨846731026, 2415919104⟩, 28, [], 28⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 846731026 2415919104 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 23038 (mod 65536): B = 849274642 (mod 2415919104), clock 28, endpoint 15132332 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨849274642, 2415919104⟩, 28, [], 28⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 849274642 2415919104 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 23185 (mod 65536): B = 854693650 (mod 2415919104), clock 28, endpoint 137059985 + 387420489 z. -/
def route184 : Chain :=
  ⟨⟨854693650, 2415919104⟩, 28, [], 28⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 854693650 2415919104 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 23302 (mod 65536): B = 859006738 (mod 2415919104), clock 28, endpoint 5101913 + 14348907 z. -/
def route185 : Chain :=
  ⟨⟨859006738, 2415919104⟩, 28, [], 28⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 859006738 2415919104 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 23345 (mod 65536): B = 860591890 (mod 2415919104), clock 28, endpoint 414017507 + 1162261467 z. -/
def route186 : Chain :=
  ⟨⟨860591890, 2415919104⟩, 28, [], 28⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 860591890 2415919104 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 23373 (mod 65536): B = 861624082 (mod 2415919104), clock 28, endpoint 138171359 + 387420489 z. -/
def route187 : Chain :=
  ⟨⟨861624082, 2415919104⟩, 28, [], 28⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 861624082 2415919104 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 23524 (mod 65536): B = 867190546 (mod 2415919104), clock 28, endpoint 139064006 + 387420489 z. -/
def route188 : Chain :=
  ⟨⟨867190546, 2415919104⟩, 28, [], 28⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867190546 2415919104 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 23574 (mod 65536): B = 869033746 (mod 2415919104), clock 28, endpoint 46453196 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨869033746, 2415919104⟩, 28, [], 28⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869033746 2415919104 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 23856 (mod 65536): B = 879429394 (mod 2415919104), clock 28, endpoint 47008883 + 129140163 z. -/
def route190 : Chain :=
  ⟨⟨879429394, 2415919104⟩, 28, [], 28⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 879429394 2415919104 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 23996 (mod 65536): B = 884590354 (mod 2415919104), clock 28, endpoint 141854267 + 387420489 z. -/
def route191 : Chain :=
  ⟨⟨884590354, 2415919104⟩, 28, [], 28⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 884590354 2415919104 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 24043 (mod 65536): B = 886322962 (mod 2415919104), clock 28, endpoint 47377370 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨886322962, 2415919104⟩, 28, [], 28⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 886322962 2415919104 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 24146 (mod 65536): B = 890119954 (mod 2415919104), clock 28, endpoint 142741001 + 387420489 z. -/
def route193 : Chain :=
  ⟨⟨890119954, 2415919104⟩, 28, [], 28⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 890119954 2415919104 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 24199 (mod 65536): B = 892073746 (mod 2415919104), clock 28, endpoint 429162941 + 1162261467 z. -/
def route194 : Chain :=
  ⟨⟨892073746, 2415919104⟩, 28, [], 28⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892073746 2415919104 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 24213 (mod 65536): B = 892589842 (mod 2415919104), clock 28, endpoint 47712359 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨892589842, 2415919104⟩, 28, [], 28⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 892589842 2415919104 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 24226 (mod 65536): B = 893069074 (mod 2415919104), clock 28, endpoint 15912659 + 43046721 z. -/
def route196 : Chain :=
  ⟨⟨893069074, 2415919104⟩, 28, [], 28⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 893069074 2415919104 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 24552 (mod 65536): B = 905086738 (mod 2415919104), clock 28, endpoint 48380366 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨905086738, 2415919104⟩, 28, [], 28⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905086738 2415919104 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 24561 (mod 65536): B = 905418514 (mod 2415919104), clock 28, endpoint 145194302 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨905418514, 2415919104⟩, 28, [], 28⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905418514 2415919104 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 24565 (mod 65536): B = 905565970 (mod 2415919104), clock 28, endpoint 16135328 + 43046721 z. -/
def route199 : Chain :=
  ⟨⟨905565970, 2415919104⟩, 28, [], 28⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 905565970 2415919104 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 24848 (mod 65536): B = 915998482 (mod 2415919104), clock 28, endpoint 16321214 + 43046721 z. -/
def route200 : Chain :=
  ⟨⟨915998482, 2415919104⟩, 28, [], 28⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 915998482 2415919104 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 24904 (mod 65536): B = 918062866 (mod 2415919104), clock 28, endpoint 16357997 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨918062866, 2415919104⟩, 28, [], 28⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 918062866 2415919104 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 25060 (mod 65536): B = 923813650 (mod 2415919104), clock 28, endpoint 444432521 + 1162261467 z. -/
def route202 : Chain :=
  ⟨⟨923813650, 2415919104⟩, 28, [], 28⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 923813650 2415919104 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 25061 (mod 65536): B = 923850514 (mod 2415919104), clock 28, endpoint 49383362 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨923850514, 2415919104⟩, 28, [], 28⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 923850514 2415919104 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 25070 (mod 65536): B = 924182290 (mod 2415919104), clock 28, endpoint 148203290 + 387420489 z. -/
def route204 : Chain :=
  ⟨⟨924182290, 2415919104⟩, 28, [], 28⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 924182290 2415919104 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 25099 (mod 65536): B = 925251346 (mod 2415919104), clock 28, endpoint 49458242 + 129140163 z. -/
def route205 : Chain :=
  ⟨⟨925251346, 2415919104⟩, 28, [], 28⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 925251346 2415919104 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 25214 (mod 65536): B = 929490706 (mod 2415919104), clock 28, endpoint 49684853 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨929490706, 2415919104⟩, 28, [], 28⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 929490706 2415919104 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 25524 (mod 65536): B = 940918546 (mod 2415919104), clock 28, endpoint 150887144 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨940918546, 2415919104⟩, 28, [], 28⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 940918546 2415919104 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 25775 (mod 65536): B = 950171410 (mod 2415919104), clock 28, endpoint 152370944 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨950171410, 2415919104⟩, 28, [], 28⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 950171410 2415919104 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 26036 (mod 65536): B = 959792914 (mod 2415919104), clock 28, endpoint 17101541 + 43046721 z. -/
def route209 : Chain :=
  ⟨⟨959792914, 2415919104⟩, 28, [], 28⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 959792914 2415919104 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 26053 (mod 65536): B = 960419602 (mod 2415919104), clock 28, endpoint 462043079 + 1162261467 z. -/
def route210 : Chain :=
  ⟨⟨960419602, 2415919104⟩, 28, [], 28⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 960419602 2415919104 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 26174 (mod 65536): B = 964880146 (mod 2415919104), clock 28, endpoint 51576554 + 129140163 z. -/
def route211 : Chain :=
  ⟨⟨964880146, 2415919104⟩, 28, [], 28⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 964880146 2415919104 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 26267 (mod 65536): B = 968308498 (mod 2415919104), clock 28, endpoint 51759812 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨968308498, 2415919104⟩, 28, [], 28⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 968308498 2415919104 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 26418 (mod 65536): B = 973874962 (mod 2415919104), clock 28, endpoint 52057361 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨973874962, 2415919104⟩, 28, [], 28⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 973874962 2415919104 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 26488 (mod 65536): B = 976455442 (mod 2415919104), clock 28, endpoint 17398433 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨976455442, 2415919104⟩, 28, [], 28⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976455442 2415919104 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 26544 (mod 65536): B = 978519826 (mod 2415919104), clock 28, endpoint 17435216 + 43046721 z. -/
def route215 : Chain :=
  ⟨⟨978519826, 2415919104⟩, 28, [], 28⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 978519826 2415919104 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 26582 (mod 65536): B = 979920658 (mod 2415919104), clock 28, endpoint 5820059 + 14348907 z. -/
def route216 : Chain :=
  ⟨⟨979920658, 2415919104⟩, 28, [], 28⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 979920658 2415919104 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 26775 (mod 65536): B = 987035410 (mod 2415919104), clock 28, endpoint 474847535 + 1162261467 z. -/
def route217 : Chain :=
  ⟨⟨987035410, 2415919104⟩, 28, [], 28⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 987035410 2415919104 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 26885 (mod 65536): B = 991090450 (mod 2415919104), clock 28, endpoint 158932784 + 387420489 z. -/
def route218 : Chain :=
  ⟨⟨991090450, 2415919104⟩, 28, [], 28⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 991090450 2415919104 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 27166 (mod 65536): B = 1001449234 (mod 2415919104), clock 28, endpoint 17843771 + 43046721 z. -/
def route219 : Chain :=
  ⟨⟨1001449234, 2415919104⟩, 28, [], 28⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1001449234 2415919104 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 27303 (mod 65536): B = 1006499602 (mod 2415919104), clock 28, endpoint 484211459 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨1006499602, 2415919104⟩, 28, [], 28⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1006499602 2415919104 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 27332 (mod 65536): B = 1007568658 (mod 2415919104), clock 28, endpoint 161575256 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨1007568658, 2415919104⟩, 28, [], 28⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1007568658 2415919104 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 27421 (mod 65536): B = 1010849554 (mod 2415919104), clock 28, endpoint 162101384 + 387420489 z. -/
def route222 : Chain :=
  ⟨⟨1010849554, 2415919104⟩, 28, [], 28⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1010849554 2415919104 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 27558 (mod 65536): B = 1015899922 (mod 2415919104), clock 28, endpoint 1466201432 + 3486784401 z. -/
def route223 : Chain :=
  ⟨⟨1015899922, 2415919104⟩, 28, [], 28⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1015899922 2415919104 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 27775 (mod 65536): B = 1023899410 (mod 2415919104), clock 28, endpoint 54731360 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨1023899410, 2415919104⟩, 28, [], 28⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023899410 2415919104 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 27813 (mod 65536): B = 1025300242 (mod 2415919104), clock 28, endpoint 54806240 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨1025300242, 2415919104⟩, 28, [], 28⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1025300242 2415919104 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 27832 (mod 65536): B = 1026000658 (mod 2415919104), clock 28, endpoint 54843680 + 129140163 z. -/
def route226 : Chain :=
  ⟨⟨1026000658, 2415919104⟩, 28, [], 28⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1026000658 2415919104 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 27945 (mod 65536): B = 1030166290 (mod 2415919104), clock 28, endpoint 55066349 + 129140163 z. -/
def route227 : Chain :=
  ⟨⟨1030166290, 2415919104⟩, 28, [], 28⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1030166290 2415919104 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 27991 (mod 65536): B = 1031862034 (mod 2415919104), clock 28, endpoint 165470978 + 387420489 z. -/
def route228 : Chain :=
  ⟨⟨1031862034, 2415919104⟩, 28, [], 28⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1031862034 2415919104 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 28040 (mod 65536): B = 1033668370 (mod 2415919104), clock 28, endpoint 55253549 + 129140163 z. -/
def route229 : Chain :=
  ⟨⟨1033668370, 2415919104⟩, 28, [], 28⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1033668370 2415919104 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 28128 (mod 65536): B = 1036912402 (mod 2415919104), clock 28, endpoint 18475652 + 43046721 z. -/
def route230 : Chain :=
  ⟨⟨1036912402, 2415919104⟩, 28, [], 28⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1036912402 2415919104 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 28184 (mod 65536): B = 1038976786 (mod 2415919104), clock 28, endpoint 18512435 + 43046721 z. -/
def route231 : Chain :=
  ⟨⟨1038976786, 2415919104⟩, 28, [], 28⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1038976786 2415919104 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 28261 (mod 65536): B = 1041815314 (mod 2415919104), clock 28, endpoint 167067101 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨1041815314, 2415919104⟩, 28, [], 28⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1041815314 2415919104 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 28421 (mod 65536): B = 1047713554 (mod 2415919104), clock 28, endpoint 504038855 + 1162261467 z. -/
def route233 : Chain :=
  ⟨⟨1047713554, 2415919104⟩, 28, [], 28⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1047713554 2415919104 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 28484 (mod 65536): B = 1050035986 (mod 2415919104), clock 28, endpoint 505156142 + 1162261467 z. -/
def route234 : Chain :=
  ⟨⟨1050035986, 2415919104⟩, 28, [], 28⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1050035986 2415919104 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 28604 (mod 65536): B = 1054459666 (mod 2415919104), clock 28, endpoint 507284309 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨1054459666, 2415919104⟩, 28, [], 28⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1054459666 2415919104 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 28680 (mod 65536): B = 1057261330 (mod 2415919104), clock 28, endpoint 56514683 + 129140163 z. -/
def route236 : Chain :=
  ⟨⟨1057261330, 2415919104⟩, 28, [], 28⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1057261330 2415919104 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 28773 (mod 65536): B = 1060689682 (mod 2415919104), clock 28, endpoint 510281471 + 1162261467 z. -/
def route237 : Chain :=
  ⟨⟨1060689682, 2415919104⟩, 28, [], 28⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1060689682 2415919104 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 28806 (mod 65536): B = 1061906194 (mod 2415919104), clock 28, endpoint 18920990 + 43046721 z. -/
def route238 : Chain :=
  ⟨⟨1061906194, 2415919104⟩, 28, [], 28⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1061906194 2415919104 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 28831 (mod 65536): B = 1062827794 (mod 2415919104), clock 28, endpoint 56812232 + 129140163 z. -/
def route239 : Chain :=
  ⟨⟨1062827794, 2415919104⟩, 28, [], 28⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1062827794 2415919104 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 28862 (mod 65536): B = 1063970578 (mod 2415919104), clock 28, endpoint 18957773 + 43046721 z. -/
def route240 : Chain :=
  ⟨⟨1063970578, 2415919104⟩, 28, [], 28⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1063970578 2415919104 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 29103 (mod 65536): B = 1072854802 (mod 2415919104), clock 28, endpoint 172044641 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨1072854802, 2415919104⟩, 28, [], 28⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1072854802 2415919104 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 29114 (mod 65536): B = 1073260306 (mod 2415919104), clock 28, endpoint 57369890 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨1073260306, 2415919104⟩, 28, [], 28⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1073260306 2415919104 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 29394 (mod 65536): B = 1083582226 (mod 2415919104), clock 28, endpoint 173764907 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨1083582226, 2415919104⟩, 28, [], 28⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1083582226 2415919104 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 29430 (mod 65536): B = 1084909330 (mod 2415919104), clock 28, endpoint 19330859 + 43046721 z. -/
def route244 : Chain :=
  ⟨⟨1084909330, 2415919104⟩, 28, [], 28⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084909330 2415919104 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 29472 (mod 65536): B = 1086457618 (mod 2415919104), clock 28, endpoint 58075337 + 129140163 z. -/
def route245 : Chain :=
  ⟨⟨1086457618, 2415919104⟩, 28, [], 28⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1086457618 2415919104 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 29585 (mod 65536): B = 1090623250 (mod 2415919104), clock 28, endpoint 58298006 + 129140163 z. -/
def route246 : Chain :=
  ⟨⟨1090623250, 2415919104⟩, 28, [], 28⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1090623250 2415919104 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 29793 (mod 65536): B = 1098290962 (mod 2415919104), clock 28, endpoint 58707875 + 129140163 z. -/
def route247 : Chain :=
  ⟨⟨1098290962, 2415919104⟩, 28, [], 28⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1098290962 2415919104 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 29824 (mod 65536): B = 1099433746 (mod 2415919104), clock 28, endpoint 19589654 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨1099433746, 2415919104⟩, 28, [], 28⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1099433746 2415919104 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 30033 (mod 65536): B = 1107138322 (mod 2415919104), clock 28, endpoint 177542399 + 387420489 z. -/
def route249 : Chain :=
  ⟨⟨1107138322, 2415919104⟩, 28, [], 28⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1107138322 2415919104 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 30441 (mod 65536): B = 1122178834 (mod 2415919104), clock 28, endpoint 1619588864 + 3486784401 z. -/
def route250 : Chain :=
  ⟨⟨1122178834, 2415919104⟩, 28, [], 28⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1122178834 2415919104 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 30649 (mod 65536): B = 1129846546 (mod 2415919104), clock 28, endpoint 181183925 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨1129846546, 2415919104⟩, 28, [], 28⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1129846546 2415919104 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 30812 (mod 65536): B = 1135855378 (mod 2415919104), clock 28, endpoint 60715838 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨1135855378, 2415919104⟩, 28, [], 28⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1135855378 2415919104 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 30870 (mod 65536): B = 1137993490 (mod 2415919104), clock 28, endpoint 60830129 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨1137993490, 2415919104⟩, 28, [], 28⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1137993490 2415919104 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 31070 (mod 65536): B = 1145366290 (mod 2415919104), clock 28, endpoint 20408078 + 43046721 z. -/
def route254 : Chain :=
  ⟨⟨1145366290, 2415919104⟩, 28, [], 28⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1145366290 2415919104 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 31101 (mod 65536): B = 1146509074 (mod 2415919104), clock 28, endpoint 183855953 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨1146509074, 2415919104⟩, 28, [], 28⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1146509074 2415919104 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 31334 (mod 65536): B = 1155098386 (mod 2415919104), clock 28, endpoint 6860495 + 14348907 z. -/
def route256 : Chain :=
  ⟨⟨1155098386, 2415919104⟩, 28, [], 28⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1155098386 2415919104 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 31723 (mod 65536): B = 1169438482 (mod 2415919104), clock 28, endpoint 187532948 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨1169438482, 2415919104⟩, 28, [], 28⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1169438482 2415919104 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 31751 (mod 65536): B = 1170470674 (mod 2415919104), clock 28, endpoint 563095415 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨1170470674, 2415919104⟩, 28, [], 28⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1170470674 2415919104 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 31912 (mod 65536): B = 1176405778 (mod 2415919104), clock 28, endpoint 188650235 + 387420489 z. -/
def route259 : Chain :=
  ⟨⟨1176405778, 2415919104⟩, 28, [], 28⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1176405778 2415919104 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 31916 (mod 65536): B = 1176553234 (mod 2415919104), clock 28, endpoint 20963765 + 43046721 z. -/
def route260 : Chain :=
  ⟨⟨1176553234, 2415919104⟩, 28, [], 28⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1176553234 2415919104 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 31998 (mod 65536): B = 1179576082 (mod 2415919104), clock 28, endpoint 63052877 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨1179576082, 2415919104⟩, 28, [], 28⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1179576082 2415919104 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 32012 (mod 65536): B = 1180092178 (mod 2415919104), clock 28, endpoint 7008941 + 14348907 z. -/
def route262 : Chain :=
  ⟨⟨1180092178, 2415919104⟩, 28, [], 28⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1180092178 2415919104 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 32129 (mod 65536): B = 1184405266 (mod 2415919104), clock 28, endpoint 63311015 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨1184405266, 2415919104⟩, 28, [], 28⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1184405266 2415919104 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 32397 (mod 65536): B = 1194284818 (mod 2415919104), clock 28, endpoint 191517344 + 387420489 z. -/
def route264 : Chain :=
  ⟨⟨1194284818, 2415919104⟩, 28, [], 28⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194284818 2415919104 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 32406 (mod 65536): B = 1194616594 (mod 2415919104), clock 28, endpoint 7095206 + 14348907 z. -/
def route265 : Chain :=
  ⟨⟨1194616594, 2415919104⟩, 28, [], 28⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1194616594 2415919104 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 32450 (mod 65536): B = 1196238610 (mod 2415919104), clock 28, endpoint 63943553 + 129140163 z. -/
def route266 : Chain :=
  ⟨⟨1196238610, 2415919104⟩, 28, [], 28⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1196238610 2415919104 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 32481 (mod 65536): B = 1197381394 (mod 2415919104), clock 28, endpoint 21334880 + 43046721 z. -/
def route267 : Chain :=
  ⟨⟨1197381394, 2415919104⟩, 28, [], 28⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1197381394 2415919104 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 32676 (mod 65536): B = 1204569874 (mod 2415919104), clock 28, endpoint 64388891 + 129140163 z. -/
def route268 : Chain :=
  ⟨⟨1204569874, 2415919104⟩, 28, [], 28⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1204569874 2415919104 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 32710 (mod 65536): B = 1205823250 (mod 2415919104), clock 28, endpoint 21485297 + 43046721 z. -/
def route269 : Chain :=
  ⟨⟨1205823250, 2415919104⟩, 28, [], 28⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1205823250 2415919104 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 32722 (mod 65536): B = 1206265618 (mod 2415919104), clock 28, endpoint 193438604 + 387420489 z. -/
def route270 : Chain :=
  ⟨⟨1206265618, 2415919104⟩, 28, [], 28⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1206265618 2415919104 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 32789 (mod 65536): B = 1208735506 (mod 2415919104), clock 28, endpoint 64611560 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨1208735506, 2415919104⟩, 28, [], 28⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1208735506 2415919104 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 33034 (mod 65536): B = 1217767186 (mod 2415919104), clock 28, endpoint 65094338 + 129140163 z. -/
def route272 : Chain :=
  ⟨⟨1217767186, 2415919104⟩, 28, [], 28⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1217767186 2415919104 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 33353 (mod 65536): B = 1229526802 (mod 2415919104), clock 28, endpoint 5323557674 + 10460353203 z. -/
def route273 : Chain :=
  ⟨⟨1229526802, 2415919104⟩, 28, [], 28⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1229526802 2415919104 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 33589 (mod 65536): B = 1238226706 (mod 2415919104), clock 28, endpoint 198563933 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨1238226706, 2415919104⟩, 28, [], 28⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1238226706 2415919104 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 33769 (mod 65536): B = 1244862226 (mod 2415919104), clock 28, endpoint 66542672 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨1244862226, 2415919104⟩, 28, [], 28⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1244862226 2415919104 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 33778 (mod 65536): B = 1245194002 (mod 2415919104), clock 28, endpoint 199681220 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨1245194002, 2415919104⟩, 28, [], 28⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1245194002 2415919104 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 33995 (mod 65536): B = 1253193490 (mod 2415919104), clock 28, endpoint 66988010 + 129140163 z. -/
def route277 : Chain :=
  ⟨⟨1253193490, 2415919104⟩, 28, [], 28⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1253193490 2415919104 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 34004 (mod 65536): B = 1253525266 (mod 2415919104), clock 28, endpoint 201017234 + 387420489 z. -/
def route278 : Chain :=
  ⟨⟨1253525266, 2415919104⟩, 28, [], 28⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1253525266 2415919104 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 34065 (mod 65536): B = 1255773970 (mod 2415919104), clock 28, endpoint 22375316 + 43046721 z. -/
def route279 : Chain :=
  ⟨⟨1255773970, 2415919104⟩, 28, [], 28⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1255773970 2415919104 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 34092 (mod 65536): B = 1256769298 (mod 2415919104), clock 28, endpoint 67179152 + 129140163 z. -/
def route280 : Chain :=
  ⟨⟨1256769298, 2415919104⟩, 28, [], 28⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1256769298 2415919104 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 34165 (mod 65536): B = 1259460370 (mod 2415919104), clock 28, endpoint 67322999 + 129140163 z. -/
def route281 : Chain :=
  ⟨⟨1259460370, 2415919104⟩, 28, [], 28⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1259460370 2415919104 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 34391 (mod 65536): B = 1267791634 (mod 2415919104), clock 28, endpoint 67768337 + 129140163 z. -/
def route282 : Chain :=
  ⟨⟨1267791634, 2415919104⟩, 28, [], 28⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1267791634 2415919104 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 34570 (mod 65536): B = 1274390290 (mod 2415919104), clock 28, endpoint 204363182 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨1274390290, 2415919104⟩, 28, [], 28⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1274390290 2415919104 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 34782 (mod 65536): B = 1282205458 (mod 2415919104), clock 28, endpoint 7615424 + 14348907 z. -/
def route284 : Chain :=
  ⟨⟨1282205458, 2415919104⟩, 28, [], 28⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1282205458 2415919104 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 34885 (mod 65536): B = 1286002450 (mod 2415919104), clock 28, endpoint 206225324 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨1286002450, 2415919104⟩, 28, [], 28⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1286002450 2415919104 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 35239 (mod 65536): B = 1299052306 (mod 2415919104), clock 28, endpoint 69439340 + 129140163 z. -/
def route286 : Chain :=
  ⟨⟨1299052306, 2415919104⟩, 28, [], 28⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1299052306 2415919104 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 35366 (mod 65536): B = 1303734034 (mod 2415919104), clock 28, endpoint 23229866 + 43046721 z. -/
def route287 : Chain :=
  ⟨⟨1303734034, 2415919104⟩, 28, [], 28⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303734034 2415919104 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 35409 (mod 65536): B = 1305319186 (mod 2415919104), clock 28, endpoint 69774329 + 129140163 z. -/
def route288 : Chain :=
  ⟨⟨1305319186, 2415919104⟩, 28, [], 28⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1305319186 2415919104 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 35617 (mod 65536): B = 1312986898 (mod 2415919104), clock 28, endpoint 70184198 + 129140163 z. -/
def route289 : Chain :=
  ⟨⟨1312986898, 2415919104⟩, 28, [], 28⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312986898 2415919104 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 35761 (mod 65536): B = 1318295314 (mod 2415919104), clock 28, endpoint 23489318 + 43046721 z. -/
def route290 : Chain :=
  ⟨⟨1318295314, 2415919104⟩, 28, [], 28⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1318295314 2415919104 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 35983 (mod 65536): B = 1326479122 (mod 2415919104), clock 28, endpoint 212716226 + 387420489 z. -/
def route291 : Chain :=
  ⟨⟨1326479122, 2415919104⟩, 28, [], 28⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326479122 2415919104 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 35990 (mod 65536): B = 1326737170 (mod 2415919104), clock 28, endpoint 23639735 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨1326737170, 2415919104⟩, 28, [], 28⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1326737170 2415919104 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 36039 (mod 65536): B = 1328543506 (mod 2415919104), clock 28, endpoint 1917425459 + 3486784401 z. -/
def route293 : Chain :=
  ⟨⟨1328543506, 2415919104⟩, 28, [], 28⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1328543506 2415919104 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 36257 (mod 65536): B = 1336579858 (mod 2415919104), clock 28, endpoint 71445332 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨1336579858, 2415919104⟩, 28, [], 28⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1336579858 2415919104 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 36408 (mod 65536): B = 1342146322 (mod 2415919104), clock 28, endpoint 71742881 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨1342146322, 2415919104⟩, 28, [], 28⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1342146322 2415919104 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 36422 (mod 65536): B = 1342662418 (mod 2415919104), clock 28, endpoint 7974497 + 14348907 z. -/
def route296 : Chain :=
  ⟨⟨1342662418, 2415919104⟩, 28, [], 28⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1342662418 2415919104 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 36520 (mod 65536): B = 1346275090 (mod 2415919104), clock 28, endpoint 647672213 + 1162261467 z. -/
def route297 : Chain :=
  ⟨⟨1346275090, 2415919104⟩, 28, [], 28⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346275090 2415919104 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 36521 (mod 65536): B = 1346311954 (mod 2415919104), clock 28, endpoint 71965550 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨1346311954, 2415919104⟩, 28, [], 28⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346311954 2415919104 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 36749 (mod 65536): B = 1354716946 (mod 2415919104), clock 28, endpoint 217244486 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨1354716946, 2415919104⟩, 28, [], 28⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354716946 2415919104 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 36862 (mod 65536): B = 1358882578 (mod 2415919104), clock 28, endpoint 72637499 + 129140163 z. -/
def route300 : Chain :=
  ⟨⟨1358882578, 2415919104⟩, 28, [], 28⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1358882578 2415919104 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 36894 (mod 65536): B = 1360062226 (mod 2415919104), clock 28, endpoint 24233519 + 43046721 z. -/
def route301 : Chain :=
  ⟨⟨1360062226, 2415919104⟩, 28, [], 28⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1360062226 2415919104 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 36969 (mod 65536): B = 1362827026 (mod 2415919104), clock 28, endpoint 218545031 + 387420489 z. -/
def route302 : Chain :=
  ⟨⟨1362827026, 2415919104⟩, 28, [], 28⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362827026 2415919104 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 36971 (mod 65536): B = 1362900754 (mod 2415919104), clock 28, endpoint 218556854 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨1362900754, 2415919104⟩, 28, [], 28⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362900754 2415919104 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 37004 (mod 65536): B = 1364117266 (mod 2415919104), clock 28, endpoint 218751941 + 387420489 z. -/
def route304 : Chain :=
  ⟨⟨1364117266, 2415919104⟩, 28, [], 28⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1364117266 2415919104 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 37143 (mod 65536): B = 1369241362 (mod 2415919104), clock 28, endpoint 73191215 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨1369241362, 2415919104⟩, 28, [], 28⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1369241362 2415919104 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 37208 (mod 65536): B = 1371637522 (mod 2415919104), clock 28, endpoint 219957896 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨1371637522, 2415919104⟩, 28, [], 28⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1371637522 2415919104 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 37257 (mod 65536): B = 1373443858 (mod 2415919104), clock 28, endpoint 73415855 + 129140163 z. -/
def route307 : Chain :=
  ⟨⟨1373443858, 2415919104⟩, 28, [], 28⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1373443858 2415919104 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 37284 (mod 65536): B = 1374439186 (mod 2415919104), clock 28, endpoint 220407176 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨1374439186, 2415919104⟩, 28, [], 28⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1374439186 2415919104 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 37522 (mod 65536): B = 1383212818 (mod 2415919104), clock 28, endpoint 221814128 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨1383212818, 2415919104⟩, 28, [], 28⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1383212818 2415919104 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 37591 (mod 65536): B = 1385756434 (mod 2415919104), clock 28, endpoint 222222026 + 387420489 z. -/
def route310 : Chain :=
  ⟨⟨1385756434, 2415919104⟩, 28, [], 28⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1385756434 2415919104 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 37614 (mod 65536): B = 1386604306 (mod 2415919104), clock 28, endpoint 74119331 + 129140163 z. -/
def route311 : Chain :=
  ⟨⟨1386604306, 2415919104⟩, 28, [], 28⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386604306 2415919104 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 37727 (mod 65536): B = 1390769938 (mod 2415919104), clock 28, endpoint 74342000 + 129140163 z. -/
def route312 : Chain :=
  ⟨⟨1390769938, 2415919104⟩, 28, [], 28⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1390769938 2415919104 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 37784 (mod 65536): B = 1392871186 (mod 2415919104), clock 28, endpoint 74454320 + 129140163 z. -/
def route313 : Chain :=
  ⟨⟨1392871186, 2415919104⟩, 28, [], 28⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1392871186 2415919104 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 37910 (mod 65536): B = 1397516050 (mod 2415919104), clock 28, endpoint 24900869 + 43046721 z. -/
def route314 : Chain :=
  ⟨⟨1397516050, 2415919104⟩, 28, [], 28⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1397516050 2415919104 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 37934 (mod 65536): B = 1398400786 (mod 2415919104), clock 28, endpoint 672749084 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨1398400786, 2415919104⟩, 28, [], 28⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1398400786 2415919104 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 37943 (mod 65536): B = 1398732562 (mod 2415919104), clock 28, endpoint 224302898 + 387420489 z. -/
def route316 : Chain :=
  ⟨⟨1398732562, 2415919104⟩, 28, [], 28⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1398732562 2415919104 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 38048 (mod 65536): B = 1402603282 (mod 2415919104), clock 28, endpoint 74974538 + 129140163 z. -/
def route317 : Chain :=
  ⟨⟨1402603282, 2415919104⟩, 28, [], 28⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1402603282 2415919104 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 38103 (mod 65536): B = 1404630802 (mod 2415919104), clock 28, endpoint 675746246 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨1404630802, 2415919104⟩, 28, [], 28⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1404630802 2415919104 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 38386 (mod 65536): B = 1415063314 (mod 2415919104), clock 28, endpoint 680765168 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨1415063314, 2415919104⟩, 28, [], 28⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1415063314 2415919104 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 38415 (mod 65536): B = 1416132370 (mod 2415919104), clock 28, endpoint 227093159 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨1416132370, 2415919104⟩, 28, [], 28⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416132370 2415919104 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 38534 (mod 65536): B = 1420519186 (mod 2415919104), clock 28, endpoint 25310738 + 43046721 z. -/
def route321 : Chain :=
  ⟨⟨1420519186, 2415919104⟩, 28, [], 28⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1420519186 2415919104 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 38565 (mod 65536): B = 1421661970 (mod 2415919104), clock 28, endpoint 227979893 + 387420489 z. -/
def route322 : Chain :=
  ⟨⟨1421661970, 2415919104⟩, 28, [], 28⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1421661970 2415919104 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 38728 (mod 65536): B = 1427670802 (mod 2415919104), clock 28, endpoint 76314494 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨1427670802, 2415919104⟩, 28, [], 28⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1427670802 2415919104 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 38927 (mod 65536): B = 1435006738 (mod 2415919104), clock 28, endpoint 25568876 + 43046721 z. -/
def route324 : Chain :=
  ⟨⟨1435006738, 2415919104⟩, 28, [], 28⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1435006738 2415919104 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 38986 (mod 65536): B = 1437181714 (mod 2415919104), clock 28, endpoint 25607630 + 43046721 z. -/
def route325 : Chain :=
  ⟨⟨1437181714, 2415919104⟩, 28, [], 28⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1437181714 2415919104 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 38990 (mod 65536): B = 1437329170 (mod 2415919104), clock 28, endpoint 76830770 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨1437329170, 2415919104⟩, 28, [], 28⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1437329170 2415919104 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 39010 (mod 65536): B = 1438066450 (mod 2415919104), clock 28, endpoint 76870181 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨1438066450, 2415919104⟩, 28, [], 28⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438066450 2415919104 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 39028 (mod 65536): B = 1438730002 (mod 2415919104), clock 28, endpoint 76905650 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨1438730002, 2415919104⟩, 28, [], 28⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1438730002 2415919104 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 39038 (mod 65536): B = 1439098642 (mod 2415919104), clock 28, endpoint 230776067 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨1439098642, 2415919104⟩, 28, [], 28⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1439098642 2415919104 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 39270 (mod 65536): B = 1447651090 (mod 2415919104), clock 28, endpoint 25794173 + 43046721 z. -/
def route330 : Chain :=
  ⟨⟨1447651090, 2415919104⟩, 28, [], 28⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1447651090 2415919104 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 39489 (mod 65536): B = 1455724306 (mod 2415919104), clock 28, endpoint 233442182 + 387420489 z. -/
def route331 : Chain :=
  ⟨⟨1455724306, 2415919104⟩, 28, [], 28⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1455724306 2415919104 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 39550 (mod 65536): B = 1457973010 (mod 2415919104), clock 28, endpoint 25978088 + 43046721 z. -/
def route332 : Chain :=
  ⟨⟨1457973010, 2415919104⟩, 28, [], 28⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1457973010 2415919104 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 39602 (mod 65536): B = 1459889938 (mod 2415919104), clock 28, endpoint 234110189 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨1459889938, 2415919104⟩, 28, [], 28⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459889938 2415919104 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 39716 (mod 65536): B = 1464092434 (mod 2415919104), clock 28, endpoint 234784109 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨1464092434, 2415919104⟩, 28, [], 28⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1464092434 2415919104 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 39989 (mod 65536): B = 1474156306 (mod 2415919104), clock 28, endpoint 78799322 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨1474156306, 2415919104⟩, 28, [], 28⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1474156306 2415919104 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 40228 (mod 65536): B = 1482966802 (mod 2415919104), clock 28, endpoint 26423426 + 43046721 z. -/
def route336 : Chain :=
  ⟨⟨1482966802, 2415919104⟩, 28, [], 28⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1482966802 2415919104 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 40299 (mod 65536): B = 1485584146 (mod 2415919104), clock 28, endpoint 238230551 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨1485584146, 2415919104⟩, 28, [], 28⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1485584146 2415919104 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 40368 (mod 65536): B = 1488127762 (mod 2415919104), clock 28, endpoint 79546151 + 129140163 z. -/
def route338 : Chain :=
  ⟨⟨1488127762, 2415919104⟩, 28, [], 28⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1488127762 2415919104 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 40423 (mod 65536): B = 1490155282 (mod 2415919104), clock 28, endpoint 79654529 + 129140163 z. -/
def route339 : Chain :=
  ⟨⟨1490155282, 2415919104⟩, 28, [], 28⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490155282 2415919104 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 40701 (mod 65536): B = 1500403474 (mod 2415919104), clock 28, endpoint 240607001 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨1500403474, 2415919104⟩, 28, [], 28⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1500403474 2415919104 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 40836 (mod 65536): B = 1505380114 (mod 2415919104), clock 28, endpoint 724215188 + 1162261467 z. -/
def route341 : Chain :=
  ⟨⟨1505380114, 2415919104⟩, 28, [], 28⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1505380114 2415919104 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 40876 (mod 65536): B = 1506854674 (mod 2415919104), clock 28, endpoint 80547176 + 129140163 z. -/
def route342 : Chain :=
  ⟨⟨1506854674, 2415919104⟩, 28, [], 28⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1506854674 2415919104 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 41072 (mod 65536): B = 1514080018 (mod 2415919104), clock 28, endpoint 2185201739 + 3486784401 z. -/
def route343 : Chain :=
  ⟨⟨1514080018, 2415919104⟩, 28, [], 28⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1514080018 2415919104 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 41346 (mod 65536): B = 1524180754 (mod 2415919104), clock 28, endpoint 81473321 + 129140163 z. -/
def route344 : Chain :=
  ⟨⟨1524180754, 2415919104⟩, 28, [], 28⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524180754 2415919104 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 41355 (mod 65536): B = 1524512530 (mod 2415919104), clock 28, endpoint 244473167 + 387420489 z. -/
def route345 : Chain :=
  ⟨⟨1524512530, 2415919104⟩, 28, [], 28⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1524512530 2415919104 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 41449 (mod 65536): B = 1527977746 (mod 2415919104), clock 28, endpoint 245028854 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨1527977746, 2415919104⟩, 28, [], 28⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1527977746 2415919104 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 41698 (mod 65536): B = 1537156882 (mod 2415919104), clock 28, endpoint 27388982 + 43046721 z. -/
def route347 : Chain :=
  ⟨⟨1537156882, 2415919104⟩, 28, [], 28⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1537156882 2415919104 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 41724 (mod 65536): B = 1538115346 (mod 2415919104), clock 28, endpoint 82218179 + 129140163 z. -/
def route348 : Chain :=
  ⟨⟨1538115346, 2415919104⟩, 28, [], 28⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1538115346 2415919104 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 41855 (mod 65536): B = 1542944530 (mod 2415919104), clock 28, endpoint 82476317 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨1542944530, 2415919104⟩, 28, [], 28⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542944530 2415919104 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 41903 (mod 65536): B = 1544714002 (mod 2415919104), clock 28, endpoint 247712705 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨1544714002, 2415919104⟩, 28, [], 28⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1544714002 2415919104 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 42034 (mod 65536): B = 1549543186 (mod 2415919104), clock 28, endpoint 248487122 + 387420489 z. -/
def route351 : Chain :=
  ⟨⟨1549543186, 2415919104⟩, 28, [], 28⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1549543186 2415919104 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 42121 (mod 65536): B = 1552750354 (mod 2415919104), clock 28, endpoint 83000477 + 129140163 z. -/
def route352 : Chain :=
  ⟨⟨1552750354, 2415919104⟩, 28, [], 28⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1552750354 2415919104 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 42297 (mod 65536): B = 1559238418 (mod 2415919104), clock 28, endpoint 250041863 + 387420489 z. -/
def route353 : Chain :=
  ⟨⟨1559238418, 2415919104⟩, 28, [], 28⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1559238418 2415919104 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 42320 (mod 65536): B = 1560086290 (mod 2415919104), clock 28, endpoint 27797537 + 43046721 z. -/
def route354 : Chain :=
  ⟨⟨1560086290, 2415919104⟩, 28, [], 28⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1560086290 2415919104 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 42546 (mod 65536): B = 1568417554 (mod 2415919104), clock 28, endpoint 27945983 + 43046721 z. -/
def route355 : Chain :=
  ⟨⟨1568417554, 2415919104⟩, 28, [], 28⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1568417554 2415919104 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 42567 (mod 65536): B = 1569191698 (mod 2415919104), clock 28, endpoint 251637986 + 387420489 z. -/
def route356 : Chain :=
  ⟨⟨1569191698, 2415919104⟩, 28, [], 28⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1569191698 2415919104 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 42834 (mod 65536): B = 1579034386 (mod 2415919104), clock 28, endpoint 759649124 + 1162261467 z. -/
def route357 : Chain :=
  ⟨⟨1579034386, 2415919104⟩, 28, [], 28⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1579034386 2415919104 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 42919 (mod 65536): B = 1582167826 (mod 2415919104), clock 28, endpoint 253718858 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨1582167826, 2415919104⟩, 28, [], 28⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1582167826 2415919104 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 43079 (mod 65536): B = 1588066066 (mod 2415919104), clock 28, endpoint 763994126 + 1162261467 z. -/
def route359 : Chain :=
  ⟨⟨1588066066, 2415919104⟩, 28, [], 28⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1588066066 2415919104 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 43156 (mod 65536): B = 1590904594 (mod 2415919104), clock 28, endpoint 85039967 + 129140163 z. -/
def route360 : Chain :=
  ⟨⟨1590904594, 2415919104⟩, 28, [], 28⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590904594 2415919104 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 43189 (mod 65536): B = 1592121106 (mod 2415919104), clock 28, endpoint 255314981 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨1592121106, 2415919104⟩, 28, [], 28⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1592121106 2415919104 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 43447 (mod 65536): B = 1601632018 (mod 2415919104), clock 28, endpoint 256840166 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨1601632018, 2415919104⟩, 28, [], 28⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1601632018 2415919104 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 43541 (mod 65536): B = 1605097234 (mod 2415919104), clock 28, endpoint 257395853 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨1605097234, 2415919104⟩, 28, [], 28⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1605097234 2415919104 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 43588 (mod 65536): B = 1606829842 (mod 2415919104), clock 28, endpoint 773021090 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨1606829842, 2415919104⟩, 28, [], 28⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1606829842 2415919104 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 43608 (mod 65536): B = 1607567122 (mod 2415919104), clock 28, endpoint 85930643 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨1607567122, 2415919104⟩, 28, [], 28⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1607567122 2415919104 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 43648 (mod 65536): B = 1609041682 (mod 2415919104), clock 28, endpoint 86009465 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨1609041682, 2415919104⟩, 28, [], 28⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1609041682 2415919104 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 43701 (mod 65536): B = 1610995474 (mod 2415919104), clock 28, endpoint 775025111 + 1162261467 z. -/
def route367 : Chain :=
  ⟨⟨1610995474, 2415919104⟩, 28, [], 28⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1610995474 2415919104 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 43790 (mod 65536): B = 1614276370 (mod 2415919104), clock 28, endpoint 28763093 + 43046721 z. -/
def route368 : Chain :=
  ⟨⟨1614276370, 2415919104⟩, 28, [], 28⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1614276370 2415919104 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 43815 (mod 65536): B = 1615197970 (mod 2415919104), clock 28, endpoint 86338541 + 129140163 z. -/
def route369 : Chain :=
  ⟨⟨1615197970, 2415919104⟩, 28, [], 28⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615197970 2415919104 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 43833 (mod 65536): B = 1615861522 (mod 2415919104), clock 28, endpoint 777366092 + 1162261467 z. -/
def route370 : Chain :=
  ⟨⟨1615861522, 2415919104⟩, 28, [], 28⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615861522 2415919104 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 43855 (mod 65536): B = 1616672530 (mod 2415919104), clock 28, endpoint 259252085 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨1616672530, 2415919104⟩, 28, [], 28⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1616672530 2415919104 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 43985 (mod 65536): B = 1621464850 (mod 2415919104), clock 28, endpoint 86673530 + 129140163 z. -/
def route372 : Chain :=
  ⟨⟨1621464850, 2415919104⟩, 28, [], 28⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1621464850 2415919104 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 44022 (mod 65536): B = 1622828818 (mod 2415919104), clock 28, endpoint 28915481 + 43046721 z. -/
def route373 : Chain :=
  ⟨⟨1622828818, 2415919104⟩, 28, [], 28⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1622828818 2415919104 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 44097 (mod 65536): B = 1625593618 (mod 2415919104), clock 28, endpoint 782048054 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨1625593618, 2415919104⟩, 28, [], 28⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1625593618 2415919104 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 44456 (mod 65536): B = 1638827794 (mod 2415919104), clock 28, endpoint 87601646 + 129140163 z. -/
def route375 : Chain :=
  ⟨⟨1638827794, 2415919104⟩, 28, [], 28⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1638827794 2415919104 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 44785 (mod 65536): B = 1650956050 (mod 2415919104), clock 28, endpoint 264749843 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨1650956050, 2415919104⟩, 28, [], 28⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1650956050 2415919104 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 44923 (mod 65536): B = 1656043282 (mod 2415919104), clock 28, endpoint 29507294 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨1656043282, 2415919104⟩, 28, [], 28⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1656043282 2415919104 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 44974 (mod 65536): B = 1657923346 (mod 2415919104), clock 28, endpoint 265867130 + 387420489 z. -/
def route378 : Chain :=
  ⟨⟨1657923346, 2415919104⟩, 28, [], 28⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1657923346 2415919104 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 45087 (mod 65536): B = 1662088978 (mod 2415919104), clock 28, endpoint 266535137 + 387420489 z. -/
def route379 : Chain :=
  ⟨⟨1662088978, 2415919104⟩, 28, [], 28⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662088978 2415919104 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 45094 (mod 65536): B = 1662347026 (mod 2415919104), clock 28, endpoint 29619614 + 43046721 z. -/
def route380 : Chain :=
  ⟨⟨1662347026, 2415919104⟩, 28, [], 28⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662347026 2415919104 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 45099 (mod 65536): B = 1662531346 (mod 2415919104), clock 28, endpoint 266606075 + 387420489 z. -/
def route381 : Chain :=
  ⟨⟨1662531346, 2415919104⟩, 28, [], 28⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1662531346 2415919104 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 45116 (mod 65536): B = 1663158034 (mod 2415919104), clock 28, endpoint 88902191 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨1663158034, 2415919104⟩, 28, [], 28⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1663158034 2415919104 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 45148 (mod 65536): B = 1664337682 (mod 2415919104), clock 28, endpoint 29655083 + 43046721 z. -/
def route383 : Chain :=
  ⟨⟨1664337682, 2415919104⟩, 28, [], 28⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1664337682 2415919104 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 45173 (mod 65536): B = 1665259282 (mod 2415919104), clock 28, endpoint 89014511 + 129140163 z. -/
def route384 : Chain :=
  ⟨⟨1665259282, 2415919104⟩, 28, [], 28⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1665259282 2415919104 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 45361 (mod 65536): B = 1672189714 (mod 2415919104), clock 28, endpoint 89384969 + 129140163 z. -/
def route385 : Chain :=
  ⟨⟨1672189714, 2415919104⟩, 28, [], 28⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1672189714 2415919104 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 45522 (mod 65536): B = 1678124818 (mod 2415919104), clock 28, endpoint 269106668 + 387420489 z. -/
def route386 : Chain :=
  ⟨⟨1678124818, 2415919104⟩, 28, [], 28⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1678124818 2415919104 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 45526 (mod 65536): B = 1678272274 (mod 2415919104), clock 28, endpoint 9967790 + 14348907 z. -/
def route387 : Chain :=
  ⟨⟨1678272274, 2415919104⟩, 28, [], 28⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1678272274 2415919104 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 45661 (mod 65536): B = 1683248914 (mod 2415919104), clock 28, endpoint 809785127 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨1683248914, 2415919104⟩, 28, [], 28⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1683248914 2415919104 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 45740 (mod 65536): B = 1686161170 (mod 2415919104), clock 28, endpoint 90131798 + 129140163 z. -/
def route389 : Chain :=
  ⟨⟨1686161170, 2415919104⟩, 28, [], 28⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1686161170 2415919104 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 45963 (mod 65536): B = 1694381842 (mod 2415919104), clock 28, endpoint 815141009 + 1162261467 z. -/
def route390 : Chain :=
  ⟨⟨1694381842, 2415919104⟩, 28, [], 28⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1694381842 2415919104 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 46224 (mod 65536): B = 1704003346 (mod 2415919104), clock 28, endpoint 30361844 + 43046721 z. -/
def route391 : Chain :=
  ⟨⟨1704003346, 2415919104⟩, 28, [], 28⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1704003346 2415919104 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 46305 (mod 65536): B = 1706989330 (mod 2415919104), clock 28, endpoint 91245143 + 129140163 z. -/
def route392 : Chain :=
  ⟨⟨1706989330, 2415919104⟩, 28, [], 28⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1706989330 2415919104 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 46322 (mod 65536): B = 1707616018 (mod 2415919104), clock 28, endpoint 91278641 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨1707616018, 2415919104⟩, 28, [], 28⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1707616018 2415919104 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 46701 (mod 65536): B = 1721587474 (mod 2415919104), clock 28, endpoint 276076406 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨1721587474, 2415919104⟩, 28, [], 28⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1721587474 2415919104 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 46808 (mod 65536): B = 1725531922 (mod 2415919104), clock 28, endpoint 276708944 + 387420489 z. -/
def route395 : Chain :=
  ⟨⟨1725531922, 2415919104⟩, 28, [], 28⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725531922 2415919104 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 46812 (mod 65536): B = 1725679378 (mod 2415919104), clock 28, endpoint 830197775 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨1725679378, 2415919104⟩, 28, [], 28⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1725679378 2415919104 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 47160 (mod 65536): B = 1738508050 (mod 2415919104), clock 28, endpoint 278789816 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨1738508050, 2415919104⟩, 28, [], 28⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1738508050 2415919104 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 47179 (mod 65536): B = 1739208466 (mod 2415919104), clock 28, endpoint 278902136 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨1739208466, 2415919104⟩, 28, [], 28⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1739208466 2415919104 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 47273 (mod 65536): B = 1742673682 (mod 2415919104), clock 28, endpoint 279457823 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨1742673682, 2415919104⟩, 28, [], 28⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1742673682 2415919104 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 47320 (mod 65536): B = 1744406290 (mod 2415919104), clock 28, endpoint 839207000 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨1744406290, 2415919104⟩, 28, [], 28⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1744406290 2415919104 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 47406 (mod 65536): B = 1747576594 (mod 2415919104), clock 28, endpoint 280244063 + 387420489 z. -/
def route401 : Chain :=
  ⟨⟨1747576594, 2415919104⟩, 28, [], 28⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1747576594 2415919104 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 47556 (mod 65536): B = 1753106194 (mod 2415919104), clock 28, endpoint 281130797 + 387420489 z. -/
def route402 : Chain :=
  ⟨⟨1753106194, 2415919104⟩, 28, [], 28⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1753106194 2415919104 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 47716 (mod 65536): B = 1759004434 (mod 2415919104), clock 28, endpoint 846229943 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨1759004434, 2415919104⟩, 28, [], 28⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1759004434 2415919104 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 47887 (mod 65536): B = 1765308178 (mod 2415919104), clock 28, endpoint 94362509 + 129140163 z. -/
def route404 : Chain :=
  ⟨⟨1765308178, 2415919104⟩, 28, [], 28⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765308178 2415919104 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 47895 (mod 65536): B = 1765603090 (mod 2415919104), clock 28, endpoint 283134818 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨1765603090, 2415919104⟩, 28, [], 28⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1765603090 2415919104 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 47916 (mod 65536): B = 1766377234 (mod 2415919104), clock 28, endpoint 283258964 + 387420489 z. -/
def route406 : Chain :=
  ⟨⟨1766377234, 2415919104⟩, 28, [], 28⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766377234 2415919104 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 47918 (mod 65536): B = 1766450962 (mod 2415919104), clock 28, endpoint 31474532 + 43046721 z. -/
def route407 : Chain :=
  ⟨⟨1766450962, 2415919104⟩, 28, [], 28⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1766450962 2415919104 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 48165 (mod 65536): B = 1775556370 (mod 2415919104), clock 28, endpoint 284730941 + 387420489 z. -/
def route408 : Chain :=
  ⟨⟨1775556370, 2415919104⟩, 28, [], 28⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1775556370 2415919104 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 48167 (mod 65536): B = 1775630098 (mod 2415919104), clock 28, endpoint 284742764 + 387420489 z. -/
def route409 : Chain :=
  ⟨⟨1775630098, 2415919104⟩, 28, [], 28⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1775630098 2415919104 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 48428 (mod 65536): B = 1785251602 (mod 2415919104), clock 28, endpoint 31809521 + 43046721 z. -/
def route410 : Chain :=
  ⟨⟨1785251602, 2415919104⟩, 28, [], 28⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1785251602 2415919104 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 48483 (mod 65536): B = 1787279122 (mod 2415919104), clock 28, endpoint 31845647 + 43046721 z. -/
def route411 : Chain :=
  ⟨⟨1787279122, 2415919104⟩, 28, [], 28⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1787279122 2415919104 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 48517 (mod 65536): B = 1788532498 (mod 2415919104), clock 28, endpoint 286811813 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨1788532498, 2415919104⟩, 28, [], 28⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788532498 2415919104 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 48525 (mod 65536): B = 1788827410 (mod 2415919104), clock 28, endpoint 286859105 + 387420489 z. -/
def route413 : Chain :=
  ⟨⟨1788827410, 2415919104⟩, 28, [], 28⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1788827410 2415919104 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 48669 (mod 65536): B = 1794135826 (mod 2415919104), clock 28, endpoint 863131112 + 1162261467 z. -/
def route414 : Chain :=
  ⟨⟨1794135826, 2415919104⟩, 28, [], 28⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1794135826 2415919104 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 48706 (mod 65536): B = 1795499794 (mod 2415919104), clock 28, endpoint 287929100 + 387420489 z. -/
def route415 : Chain :=
  ⟨⟨1795499794, 2415919104⟩, 28, [], 28⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795499794 2415919104 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 48792 (mod 65536): B = 1798670098 (mod 2415919104), clock 28, endpoint 96145832 + 129140163 z. -/
def route416 : Chain :=
  ⟨⟨1798670098, 2415919104⟩, 28, [], 28⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1798670098 2415919104 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 48880 (mod 65536): B = 1801914130 (mod 2415919104), clock 28, endpoint 32106413 + 43046721 z. -/
def route417 : Chain :=
  ⟨⟨1801914130, 2415919104⟩, 28, [], 28⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1801914130 2415919104 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 48923 (mod 65536): B = 1803499282 (mod 2415919104), clock 28, endpoint 96403970 + 129140163 z. -/
def route418 : Chain :=
  ⟨⟨1803499282, 2415919104⟩, 28, [], 28⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1803499282 2415919104 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 49045 (mod 65536): B = 1807996690 (mod 2415919104), clock 28, endpoint 289933121 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨1807996690, 2415919104⟩, 28, [], 28⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1807996690 2415919104 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 49246 (mod 65536): B = 1815406354 (mod 2415919104), clock 28, endpoint 97040450 + 129140163 z. -/
def route420 : Chain :=
  ⟨⟨1815406354, 2415919104⟩, 28, [], 28⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1815406354 2415919104 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 49298 (mod 65536): B = 1817323282 (mod 2415919104), clock 28, endpoint 291428747 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨1817323282, 2415919104⟩, 28, [], 28⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817323282 2415919104 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 49301 (mod 65536): B = 1817433874 (mod 2415919104), clock 28, endpoint 97148828 + 129140163 z. -/
def route422 : Chain :=
  ⟨⟨1817433874, 2415919104⟩, 28, [], 28⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1817433874 2415919104 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 49319 (mod 65536): B = 1818097426 (mod 2415919104), clock 28, endpoint 97184297 + 129140163 z. -/
def route423 : Chain :=
  ⟨⟨1818097426, 2415919104⟩, 28, [], 28⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1818097426 2415919104 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 49558 (mod 65536): B = 1826907922 (mod 2415919104), clock 28, endpoint 32551751 + 43046721 z. -/
def route424 : Chain :=
  ⟨⟨1826907922, 2415919104⟩, 28, [], 28⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1826907922 2415919104 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 49611 (mod 65536): B = 1828861714 (mod 2415919104), clock 28, endpoint 293279069 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨1828861714, 2415919104⟩, 28, [], 28⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1828861714 2415919104 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 49640 (mod 65536): B = 1829930770 (mod 2415919104), clock 28, endpoint 97816835 + 129140163 z. -/
def route426 : Chain :=
  ⟨⟨1829930770, 2415919104⟩, 28, [], 28⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1829930770 2415919104 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 49695 (mod 65536): B = 1831958290 (mod 2415919104), clock 28, endpoint 881326919 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨1831958290, 2415919104⟩, 28, [], 28⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1831958290 2415919104 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 49724 (mod 65536): B = 1833027346 (mod 2415919104), clock 28, endpoint 293947076 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨1833027346, 2415919104⟩, 28, [], 28⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1833027346 2415919104 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 50123 (mod 65536): B = 1847736082 (mod 2415919104), clock 28, endpoint 32922866 + 43046721 z. -/
def route429 : Chain :=
  ⟨⟨1847736082, 2415919104⟩, 28, [], 28⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1847736082 2415919104 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 50186 (mod 65536): B = 1850058514 (mod 2415919104), clock 28, endpoint 98892740 + 129140163 z. -/
def route430 : Chain :=
  ⟨⟨1850058514, 2415919104⟩, 28, [], 28⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1850058514 2415919104 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 50411 (mod 65536): B = 1858352914 (mod 2415919104), clock 28, endpoint 894024965 + 1162261467 z. -/
def route431 : Chain :=
  ⟨⟨1858352914, 2415919104⟩, 28, [], 28⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1858352914 2415919104 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 50518 (mod 65536): B = 1862297362 (mod 2415919104), clock 28, endpoint 298640864 + 387420489 z. -/
def route432 : Chain :=
  ⟨⟨1862297362, 2415919104⟩, 28, [], 28⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1862297362 2415919104 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 50620 (mod 65536): B = 1866057490 (mod 2415919104), clock 28, endpoint 99747947 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨1866057490, 2415919104⟩, 28, [], 28⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1866057490 2415919104 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 50802 (mod 65536): B = 1872766738 (mod 2415919104), clock 28, endpoint 33368861 + 43046721 z. -/
def route434 : Chain :=
  ⟨⟨1872766738, 2415919104⟩, 28, [], 28⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1872766738 2415919104 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 50886 (mod 65536): B = 1875863314 (mod 2415919104), clock 28, endpoint 100272107 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨1875863314, 2415919104⟩, 28, [], 28⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1875863314 2415919104 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 50911 (mod 65536): B = 1876784914 (mod 2415919104), clock 28, endpoint 300964106 + 387420489 z. -/
def route436 : Chain :=
  ⟨⟨1876784914, 2415919104⟩, 28, [], 28⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1876784914 2415919104 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 50944 (mod 65536): B = 1878001426 (mod 2415919104), clock 28, endpoint 100386398 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨1878001426, 2415919104⟩, 28, [], 28⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878001426 2415919104 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 51013 (mod 65536): B = 1880545042 (mod 2415919104), clock 28, endpoint 301567085 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨1880545042, 2415919104⟩, 28, [], 28⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1880545042 2415919104 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 51185 (mod 65536): B = 1886885650 (mod 2415919104), clock 28, endpoint 100861292 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨1886885650, 2415919104⟩, 28, [], 28⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1886885650 2415919104 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 51198 (mod 65536): B = 1887364882 (mod 2415919104), clock 28, endpoint 33628970 + 43046721 z. -/
def route440 : Chain :=
  ⟨⟨1887364882, 2415919104⟩, 28, [], 28⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887364882 2415919104 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 51449 (mod 65536): B = 1896617746 (mod 2415919104), clock 28, endpoint 101381510 + 129140163 z. -/
def route441 : Chain :=
  ⟨⟨1896617746, 2415919104⟩, 28, [], 28⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1896617746 2415919104 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 51495 (mod 65536): B = 1898313490 (mod 2415919104), clock 28, endpoint 304416461 + 387420489 z. -/
def route442 : Chain :=
  ⟨⟨1898313490, 2415919104⟩, 28, [], 28⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898313490 2415919104 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 51506 (mod 65536): B = 1898718994 (mod 2415919104), clock 28, endpoint 101493830 + 129140163 z. -/
def route443 : Chain :=
  ⟨⟨1898718994, 2415919104⟩, 28, [], 28⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1898718994 2415919104 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 51694 (mod 65536): B = 1905649426 (mod 2415919104), clock 28, endpoint 101864288 + 129140163 z. -/
def route444 : Chain :=
  ⟨⟨1905649426, 2415919104⟩, 28, [], 28⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905649426 2415919104 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 51703 (mod 65536): B = 1905981202 (mod 2415919104), clock 28, endpoint 305646068 + 387420489 z. -/
def route445 : Chain :=
  ⟨⟨1905981202, 2415919104⟩, 28, [], 28⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1905981202 2415919104 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 52033 (mod 65536): B = 1918146322 (mod 2415919104), clock 28, endpoint 102532295 + 129140163 z. -/
def route446 : Chain :=
  ⟨⟨1918146322, 2415919104⟩, 28, [], 28⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1918146322 2415919104 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 52048 (mod 65536): B = 1918699282 (mod 2415919104), clock 28, endpoint 34187285 + 43046721 z. -/
def route447 : Chain :=
  ⟨⟨1918699282, 2415919104⟩, 28, [], 28⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1918699282 2415919104 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 52136 (mod 65536): B = 1921943314 (mod 2415919104), clock 28, endpoint 308205776 + 387420489 z. -/
def route448 : Chain :=
  ⟨⟨1921943314, 2415919104⟩, 28, [], 28⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1921943314 2415919104 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 52480 (mod 65536): B = 1934624530 (mod 2415919104), clock 28, endpoint 11490347 + 14348907 z. -/
def route449 : Chain :=
  ⟨⟨1934624530, 2415919104⟩, 28, [], 28⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1934624530 2415919104 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 52612 (mod 65536): B = 1939490578 (mod 2415919104), clock 28, endpoint 933059045 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨1939490578, 2415919104⟩, 28, [], 28⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1939490578 2415919104 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 52664 (mod 65536): B = 1941407506 (mod 2415919104), clock 28, endpoint 311327084 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨1941407506, 2415919104⟩, 28, [], 28⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1941407506 2415919104 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 52692 (mod 65536): B = 1942439698 (mod 2415919104), clock 28, endpoint 934477823 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨1942439698, 2415919104⟩, 28, [], 28⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942439698 2415919104 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 52750 (mod 65536): B = 1944577810 (mod 2415919104), clock 28, endpoint 103945160 + 129140163 z. -/
def route453 : Chain :=
  ⟨⟨1944577810, 2415919104⟩, 28, [], 28⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1944577810 2415919104 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 52777 (mod 65536): B = 1945573138 (mod 2415919104), clock 28, endpoint 311995091 + 387420489 z. -/
def route454 : Chain :=
  ⟨⟨1945573138, 2415919104⟩, 28, [], 28⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1945573138 2415919104 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 52846 (mod 65536): B = 1948116754 (mod 2415919104), clock 28, endpoint 312402989 + 387420489 z. -/
def route455 : Chain :=
  ⟨⟨1948116754, 2415919104⟩, 28, [], 28⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948116754 2415919104 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 52863 (mod 65536): B = 1948743442 (mod 2415919104), clock 28, endpoint 104167829 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨1948743442, 2415919104⟩, 28, [], 28⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1948743442 2415919104 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 52920 (mod 65536): B = 1950844690 (mod 2415919104), clock 28, endpoint 104280149 + 129140163 z. -/
def route457 : Chain :=
  ⟨⟨1950844690, 2415919104⟩, 28, [], 28⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1950844690 2415919104 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 53032 (mod 65536): B = 1954973458 (mod 2415919104), clock 28, endpoint 104500847 + 129140163 z. -/
def route458 : Chain :=
  ⟨⟨1954973458, 2415919104⟩, 28, [], 28⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1954973458 2415919104 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 53033 (mod 65536): B = 1955010322 (mod 2415919104), clock 28, endpoint 104502818 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨1955010322, 2415919104⟩, 28, [], 28⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1955010322 2415919104 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 53064 (mod 65536): B = 1956153106 (mod 2415919104), clock 28, endpoint 34854635 + 43046721 z. -/
def route460 : Chain :=
  ⟨⟨1956153106, 2415919104⟩, 28, [], 28⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1956153106 2415919104 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 53099 (mod 65536): B = 1957443346 (mod 2415919104), clock 28, endpoint 313898615 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨1957443346, 2415919104⟩, 28, [], 28⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1957443346 2415919104 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 53314 (mod 65536): B = 1965369106 (mod 2415919104), clock 28, endpoint 945508808 + 1162261467 z. -/
def route462 : Chain :=
  ⟨⟨1965369106, 2415919104⟩, 28, [], 28⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1965369106 2415919104 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 53343 (mod 65536): B = 1966438162 (mod 2415919104), clock 28, endpoint 315341039 + 387420489 z. -/
def route463 : Chain :=
  ⟨⟨1966438162, 2415919104⟩, 28, [], 28⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966438162 2415919104 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 53437 (mod 65536): B = 1969903378 (mod 2415919104), clock 28, endpoint 947690174 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨1969903378, 2415919104⟩, 28, [], 28⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1969903378 2415919104 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 53855 (mod 65536): B = 1985312530 (mod 2415919104), clock 28, endpoint 35374196 + 43046721 z. -/
def route465 : Chain :=
  ⟨⟨1985312530, 2415919104⟩, 28, [], 28⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1985312530 2415919104 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 53862 (mod 65536): B = 1985570578 (mod 2415919104), clock 28, endpoint 35378795 + 43046721 z. -/
def route466 : Chain :=
  ⟨⟨1985570578, 2415919104⟩, 28, [], 28⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1985570578 2415919104 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 53899 (mod 65536): B = 1986934546 (mod 2415919104), clock 28, endpoint 106209290 + 129140163 z. -/
def route467 : Chain :=
  ⟨⟨1986934546, 2415919104⟩, 28, [], 28⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1986934546 2415919104 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 53956 (mod 65536): B = 1989035794 (mod 2415919104), clock 28, endpoint 106321610 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨1989035794, 2415919104⟩, 28, [], 28⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1989035794 2415919104 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 54002 (mod 65536): B = 1990731538 (mod 2415919104), clock 28, endpoint 319236761 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨1990731538, 2415919104⟩, 28, [], 28⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1990731538 2415919104 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 54164 (mod 65536): B = 1996703506 (mod 2415919104), clock 28, endpoint 106731479 + 129140163 z. -/
def route470 : Chain :=
  ⟨⟨1996703506, 2415919104⟩, 28, [], 28⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1996703506 2415919104 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 54385 (mod 65536): B = 2004850450 (mod 2415919104), clock 28, endpoint 321500891 + 387420489 z. -/
def route471 : Chain :=
  ⟨⟨2004850450, 2415919104⟩, 28, [], 28⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004850450 2415919104 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 54404 (mod 65536): B = 2005550866 (mod 2415919104), clock 28, endpoint 321613211 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨2005550866, 2415919104⟩, 28, [], 28⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005550866 2415919104 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 54408 (mod 65536): B = 2005698322 (mod 2415919104), clock 28, endpoint 107212286 + 129140163 z. -/
def route473 : Chain :=
  ⟨⟨2005698322, 2415919104⟩, 28, [], 28⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2005698322 2415919104 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 54530 (mod 65536): B = 2010195730 (mod 2415919104), clock 28, endpoint 322358069 + 387420489 z. -/
def route474 : Chain :=
  ⟨⟨2010195730, 2415919104⟩, 28, [], 28⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010195730 2415919104 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 54540 (mod 65536): B = 2010564370 (mod 2415919104), clock 28, endpoint 35824133 + 43046721 z. -/
def route475 : Chain :=
  ⟨⟨2010564370, 2415919104⟩, 28, [], 28⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010564370 2415919104 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 54560 (mod 65536): B = 2011301650 (mod 2415919104), clock 28, endpoint 107511806 + 129140163 z. -/
def route476 : Chain :=
  ⟨⟨2011301650, 2415919104⟩, 28, [], 28⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011301650 2415919104 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 54633 (mod 65536): B = 2013992722 (mod 2415919104), clock 28, endpoint 968900879 + 1162261467 z. -/
def route477 : Chain :=
  ⟨⟨2013992722, 2415919104⟩, 28, [], 28⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2013992722 2415919104 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 54644 (mod 65536): B = 2014398226 (mod 2415919104), clock 28, endpoint 323031989 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨2014398226, 2415919104⟩, 28, [], 28⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2014398226 2415919104 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 54704 (mod 65536): B = 2016610066 (mod 2415919104), clock 28, endpoint 35931854 + 43046721 z. -/
def route479 : Chain :=
  ⟨⟨2016610066, 2415919104⟩, 28, [], 28⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2016610066 2415919104 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 54728 (mod 65536): B = 2017494802 (mod 2415919104), clock 28, endpoint 970585679 + 1162261467 z. -/
def route480 : Chain :=
  ⟨⟨2017494802, 2415919104⟩, 28, [], 28⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017494802 2415919104 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 54737 (mod 65536): B = 2017826578 (mod 2415919104), clock 28, endpoint 323581763 + 387420489 z. -/
def route481 : Chain :=
  ⟨⟨2017826578, 2415919104⟩, 28, [], 28⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2017826578 2415919104 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 54897 (mod 65536): B = 2023724818 (mod 2415919104), clock 28, endpoint 973582841 + 1162261467 z. -/
def route482 : Chain :=
  ⟨⟨2023724818, 2415919104⟩, 28, [], 28⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2023724818 2415919104 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 54986 (mod 65536): B = 2027005714 (mod 2415919104), clock 28, endpoint 36117083 + 43046721 z. -/
def route483 : Chain :=
  ⟨⟨2027005714, 2415919104⟩, 28, [], 28⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2027005714 2415919104 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 55156 (mod 65536): B = 2033272594 (mod 2415919104), clock 28, endpoint 36228746 + 43046721 z. -/
def route484 : Chain :=
  ⟨⟨2033272594, 2415919104⟩, 28, [], 28⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2033272594 2415919104 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 55522 (mod 65536): B = 2046764818 (mod 2415919104), clock 28, endpoint 109407449 + 129140163 z. -/
def route485 : Chain :=
  ⟨⟨2046764818, 2415919104⟩, 28, [], 28⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2046764818 2415919104 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 55631 (mod 65536): B = 2050782994 (mod 2415919104), clock 28, endpoint 328866704 + 387420489 z. -/
def route486 : Chain :=
  ⟨⟨2050782994, 2415919104⟩, 28, [], 28⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2050782994 2415919104 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 55780 (mod 65536): B = 2056275730 (mod 2415919104), clock 28, endpoint 329747528 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨2056275730, 2415919104⟩, 28, [], 28⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2056275730 2415919104 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 56057 (mod 65536): B = 2066487058 (mod 2415919104), clock 28, endpoint 331385033 + 387420489 z. -/
def route488 : Chain :=
  ⟨⟨2066487058, 2415919104⟩, 28, [], 28⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2066487058 2415919104 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 56064 (mod 65536): B = 2066745106 (mod 2415919104), clock 28, endpoint 36825158 + 43046721 z. -/
def route489 : Chain :=
  ⟨⟨2066745106, 2415919104⟩, 28, [], 28⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2066745106 2415919104 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 56226 (mod 65536): B = 2072717074 (mod 2415919104), clock 28, endpoint 2991456785 + 3486784401 z. -/
def route490 : Chain :=
  ⟨⟨2072717074, 2415919104⟩, 28, [], 28⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2072717074 2415919104 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 56284 (mod 65536): B = 2074855186 (mod 2415919104), clock 28, endpoint 332726960 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨2074855186, 2415919104⟩, 28, [], 28⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2074855186 2415919104 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 56368 (mod 65536): B = 2077951762 (mod 2415919104), clock 28, endpoint 999670592 + 1162261467 z. -/
def route492 : Chain :=
  ⟨⟨2077951762, 2415919104⟩, 28, [], 28⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077951762 2415919104 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 56369 (mod 65536): B = 2077988626 (mod 2415919104), clock 28, endpoint 111076481 + 129140163 z. -/
def route493 : Chain :=
  ⟨⟨2077988626, 2415919104⟩, 28, [], 28⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2077988626 2415919104 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 56457 (mod 65536): B = 2081232658 (mod 2415919104), clock 28, endpoint 37083296 + 43046721 z. -/
def route494 : Chain :=
  ⟨⟨2081232658, 2415919104⟩, 28, [], 28⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2081232658 2415919104 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 56565 (mod 65536): B = 2085213970 (mod 2415919104), clock 28, endpoint 3009492974 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨2085213970, 2415919104⟩, 28, [], 28⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2085213970 2415919104 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 56796 (mod 65536): B = 2093729554 (mod 2415919104), clock 28, endpoint 37305965 + 43046721 z. -/
def route496 : Chain :=
  ⟨⟨2093729554, 2415919104⟩, 28, [], 28⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2093729554 2415919104 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 56875 (mod 65536): B = 2096641810 (mod 2415919104), clock 28, endpoint 336220694 + 387420489 z. -/
def route497 : Chain :=
  ⟨⟨2096641810, 2415919104⟩, 28, [], 28⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2096641810 2415919104 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 56962 (mod 65536): B = 2099848978 (mod 2415919104), clock 28, endpoint 336735002 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨2099848978, 2415919104⟩, 28, [], 28⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2099848978 2415919104 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 57018 (mod 65536): B = 2101913362 (mod 2415919104), clock 28, endpoint 337066049 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨2101913362, 2415919104⟩, 28, [], 28⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2101913362 2415919104 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 57162 (mod 65536): B = 2107221778 (mod 2415919104), clock 28, endpoint 112639106 + 129140163 z. -/
def route500 : Chain :=
  ⟨⟨2107221778, 2415919104⟩, 28, [], 28⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2107221778 2415919104 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 57217 (mod 65536): B = 2109249298 (mod 2415919104), clock 28, endpoint 112747484 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨2109249298, 2415919104⟩, 28, [], 28⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2109249298 2415919104 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 57301 (mod 65536): B = 2112345874 (mod 2415919104), clock 28, endpoint 338739023 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨2112345874, 2415919104⟩, 28, [], 28⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2112345874 2415919104 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 57384 (mod 65536): B = 2115405586 (mod 2415919104), clock 28, endpoint 339229682 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨2115405586, 2415919104⟩, 28, [], 28⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2115405586 2415919104 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 57474 (mod 65536): B = 2118723346 (mod 2415919104), clock 28, endpoint 37751303 + 43046721 z. -/
def route504 : Chain :=
  ⟨⟨2118723346, 2415919104⟩, 28, [], 28⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2118723346 2415919104 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 57495 (mod 65536): B = 2119497490 (mod 2415919104), clock 28, endpoint 339885866 + 387420489 z. -/
def route505 : Chain :=
  ⟨⟨2119497490, 2415919104⟩, 28, [], 28⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2119497490 2415919104 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 57518 (mod 65536): B = 2120345362 (mod 2415919104), clock 28, endpoint 113340611 + 129140163 z. -/
def route506 : Chain :=
  ⟨⟨2120345362, 2415919104⟩, 28, [], 28⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2120345362 2415919104 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 57614 (mod 65536): B = 2123884306 (mod 2415919104), clock 28, endpoint 113529782 + 129140163 z. -/
def route507 : Chain :=
  ⟨⟨2123884306, 2415919104⟩, 28, [], 28⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2123884306 2415919104 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 57631 (mod 65536): B = 2124510994 (mod 2415919104), clock 28, endpoint 113563280 + 129140163 z. -/
def route508 : Chain :=
  ⟨⟨2124510994, 2415919104⟩, 28, [], 28⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2124510994 2415919104 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 57801 (mod 65536): B = 2130777874 (mod 2415919104), clock 28, endpoint 113898269 + 129140163 z. -/
def route509 : Chain :=
  ⟨⟨2130777874, 2415919104⟩, 28, [], 28⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2130777874 2415919104 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 57984 (mod 65536): B = 2137523986 (mod 2415919104), clock 28, endpoint 38086292 + 43046721 z. -/
def route510 : Chain :=
  ⟨⟨2137523986, 2415919104⟩, 28, [], 28⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2137523986 2415919104 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 58122 (mod 65536): B = 2142611218 (mod 2415919104), clock 28, endpoint 114530807 + 129140163 z. -/
def route511 : Chain :=
  ⟨⟨2142611218, 2415919104⟩, 28, [], 28⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2142611218 2415919104 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 58379 (mod 65536): B = 2152085266 (mod 2415919104), clock 28, endpoint 38345744 + 43046721 z. -/
def route512 : Chain :=
  ⟨⟨2152085266, 2415919104⟩, 28, [], 28⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2152085266 2415919104 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 58469 (mod 65536): B = 2155403026 (mod 2415919104), clock 28, endpoint 345643733 + 387420489 z. -/
def route513 : Chain :=
  ⟨⟨2155403026, 2415919104⟩, 28, [], 28⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155403026 2415919104 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 58477 (mod 65536): B = 2155697938 (mod 2415919104), clock 28, endpoint 345691025 + 387420489 z. -/
def route514 : Chain :=
  ⟨⟨2155697938, 2415919104⟩, 28, [], 28⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2155697938 2415919104 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 58489 (mod 65536): B = 2156140306 (mod 2415919104), clock 28, endpoint 345761966 + 387420489 z. -/
def route515 : Chain :=
  ⟨⟨2156140306, 2415919104⟩, 28, [], 28⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2156140306 2415919104 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 58536 (mod 65536): B = 2157872914 (mod 2415919104), clock 28, endpoint 115346603 + 129140163 z. -/
def route516 : Chain :=
  ⟨⟨2157872914, 2415919104⟩, 28, [], 28⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2157872914 2415919104 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 58608 (mod 65536): B = 2160527122 (mod 2415919104), clock 28, endpoint 38496161 + 43046721 z. -/
def route517 : Chain :=
  ⟨⟨2160527122, 2415919104⟩, 28, [], 28⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2160527122 2415919104 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 59001 (mod 65536): B = 2175014674 (mod 2415919104), clock 28, endpoint 38754299 + 43046721 z. -/
def route518 : Chain :=
  ⟨⟨2175014674, 2415919104⟩, 28, [], 28⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2175014674 2415919104 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 59060 (mod 65536): B = 2177189650 (mod 2415919104), clock 28, endpoint 38793053 + 43046721 z. -/
def route519 : Chain :=
  ⟨⟨2177189650, 2415919104⟩, 28, [], 28⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2177189650 2415919104 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 59083 (mod 65536): B = 2178037522 (mod 2415919104), clock 28, endpoint 116424479 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨2178037522, 2415919104⟩, 28, [], 28⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2178037522 2415919104 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 59286 (mod 65536): B = 2185520914 (mod 2415919104), clock 28, endpoint 38941499 + 43046721 z. -/
def route521 : Chain :=
  ⟨⟨2185520914, 2415919104⟩, 28, [], 28⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2185520914 2415919104 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 59365 (mod 65536): B = 2188433170 (mod 2415919104), clock 28, endpoint 116980166 + 129140163 z. -/
def route522 : Chain :=
  ⟨⟨2188433170, 2415919104⟩, 28, [], 28⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2188433170 2415919104 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 59434 (mod 65536): B = 2190976786 (mod 2415919104), clock 28, endpoint 13012904 + 14348907 z. -/
def route523 : Chain :=
  ⟨⟨2190976786, 2415919104⟩, 28, [], 28⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2190976786 2415919104 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 59713 (mod 65536): B = 2201261842 (mod 2415919104), clock 28, endpoint 352997723 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨2201261842, 2415919104⟩, 28, [], 28⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2201261842 2415919104 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 59901 (mod 65536): B = 2208192274 (mod 2415919104), clock 28, endpoint 3186981875 + 3486784401 z. -/
def route525 : Chain :=
  ⟨⟨2208192274, 2415919104⟩, 28, [], 28⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2208192274 2415919104 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 60076 (mod 65536): B = 2214643474 (mod 2415919104), clock 28, endpoint 39460403 + 43046721 z. -/
def route526 : Chain :=
  ⟨⟨2214643474, 2415919104⟩, 28, [], 28⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2214643474 2415919104 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 60184 (mod 65536): B = 2218624786 (mod 2415919104), clock 28, endpoint 3202038641 + 3486784401 z. -/
def route527 : Chain :=
  ⟨⟨2218624786, 2415919104⟩, 28, [], 28⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2218624786 2415919104 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 60241 (mod 65536): B = 2220726034 (mod 2415919104), clock 28, endpoint 356119031 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨2220726034, 2415919104⟩, 28, [], 28⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2220726034 2415919104 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 60402 (mod 65536): B = 2226661138 (mod 2415919104), clock 28, endpoint 119023598 + 129140163 z. -/
def route529 : Chain :=
  ⟨⟨2226661138, 2415919104⟩, 28, [], 28⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2226661138 2415919104 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 60497 (mod 65536): B = 2230163218 (mod 2415919104), clock 28, endpoint 119210798 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨2230163218, 2415919104⟩, 28, [], 28⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2230163218 2415919104 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 60609 (mod 65536): B = 2234291986 (mod 2415919104), clock 28, endpoint 119431496 + 129140163 z. -/
def route531 : Chain :=
  ⟨⟨2234291986, 2415919104⟩, 28, [], 28⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2234291986 2415919104 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 60641 (mod 65536): B = 2235471634 (mod 2415919104), clock 28, endpoint 39831518 + 43046721 z. -/
def route532 : Chain :=
  ⟨⟨2235471634, 2415919104⟩, 28, [], 28⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2235471634 2415919104 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 60712 (mod 65536): B = 2238088978 (mod 2415919104), clock 28, endpoint 358903379 + 387420489 z. -/
def route533 : Chain :=
  ⟨⟨2238088978, 2415919104⟩, 28, [], 28⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2238088978 2415919104 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 60810 (mod 65536): B = 2241701650 (mod 2415919104), clock 28, endpoint 39942524 + 43046721 z. -/
def route534 : Chain :=
  ⟨⟨2241701650, 2415919104⟩, 28, [], 28⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2241701650 2415919104 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 60920 (mod 65536): B = 2245756690 (mod 2415919104), clock 28, endpoint 360132986 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨2245756690, 2415919104⟩, 28, [], 28⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245756690 2415919104 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 60923 (mod 65536): B = 2245867282 (mod 2415919104), clock 28, endpoint 40016747 + 43046721 z. -/
def route536 : Chain :=
  ⟨⟨2245867282, 2415919104⟩, 28, [], 28⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2245867282 2415919104 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 61094 (mod 65536): B = 2252171026 (mod 2415919104), clock 28, endpoint 40129067 + 43046721 z. -/
def route537 : Chain :=
  ⟨⟨2252171026, 2415919104⟩, 28, [], 28⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252171026 2415919104 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 61250 (mod 65536): B = 2257921810 (mod 2415919104), clock 28, endpoint 120694601 + 129140163 z. -/
def route538 : Chain :=
  ⟨⟨2257921810, 2415919104⟩, 28, [], 28⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2257921810 2415919104 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 61579 (mod 65536): B = 2270050066 (mod 2415919104), clock 28, endpoint 364028708 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨2270050066, 2415919104⟩, 28, [], 28⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2270050066 2415919104 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 61628 (mod 65536): B = 2271856402 (mod 2415919104), clock 28, endpoint 121439459 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨2271856402, 2415919104⟩, 28, [], 28⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2271856402 2415919104 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 61805 (mod 65536): B = 2278381330 (mod 2415919104), clock 28, endpoint 365364722 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨2278381330, 2415919104⟩, 28, [], 28⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2278381330 2415919104 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 61967 (mod 65536): B = 2284353298 (mod 2415919104), clock 28, endpoint 122107466 + 129140163 z. -/
def route542 : Chain :=
  ⟨⟨2284353298, 2415919104⟩, 28, [], 28⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2284353298 2415919104 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 61985 (mod 65536): B = 2285016850 (mod 2415919104), clock 28, endpoint 122142935 + 129140163 z. -/
def route543 : Chain :=
  ⟨⟨2285016850, 2415919104⟩, 28, [], 28⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2285016850 2415919104 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 62111 (mod 65536): B = 2289661714 (mod 2415919104), clock 28, endpoint 40797074 + 43046721 z. -/
def route544 : Chain :=
  ⟨⟨2289661714, 2415919104⟩, 28, [], 28⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2289661714 2415919104 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 62224 (mod 65536): B = 2293827346 (mod 2415919104), clock 28, endpoint 40871297 + 43046721 z. -/
def route545 : Chain :=
  ⟨⟨2293827346, 2415919104⟩, 28, [], 28⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2293827346 2415919104 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 62305 (mod 65536): B = 2296813330 (mod 2415919104), clock 28, endpoint 1104961520 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨2296813330, 2415919104⟩, 28, [], 28⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2296813330 2415919104 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 62607 (mod 65536): B = 2307946258 (mod 2415919104), clock 28, endpoint 123368600 + 129140163 z. -/
def route547 : Chain :=
  ⟨⟨2307946258, 2415919104⟩, 28, [], 28⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2307946258 2415919104 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 62702 (mod 65536): B = 2311448338 (mod 2415919104), clock 28, endpoint 123555800 + 129140163 z. -/
def route548 : Chain :=
  ⟨⟨2311448338, 2415919104⟩, 28, [], 28⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2311448338 2415919104 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 62815 (mod 65536): B = 2315613970 (mod 2415919104), clock 28, endpoint 123778469 + 129140163 z. -/
def route549 : Chain :=
  ⟨⟨2315613970, 2415919104⟩, 28, [], 28⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2315613970 2415919104 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 63070 (mod 65536): B = 2325014290 (mod 2415919104), clock 28, endpoint 372842858 + 387420489 z. -/
def route550 : Chain :=
  ⟨⟨2325014290, 2415919104⟩, 28, [], 28⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2325014290 2415919104 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 63268 (mod 65536): B = 2332313362 (mod 2415919104), clock 28, endpoint 124671116 + 129140163 z. -/
def route551 : Chain :=
  ⟨⟨2332313362, 2415919104⟩, 28, [], 28⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2332313362 2415919104 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 63495 (mod 65536): B = 2340681490 (mod 2415919104), clock 28, endpoint 375355271 + 387420489 z. -/
def route552 : Chain :=
  ⟨⟨2340681490, 2415919104⟩, 28, [], 28⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2340681490 2415919104 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 63582 (mod 65536): B = 2343888658 (mod 2415919104), clock 28, endpoint 41763287 + 43046721 z. -/
def route553 : Chain :=
  ⟨⟨2343888658, 2415919104⟩, 28, [], 28⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2343888658 2415919104 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 63908 (mod 65536): B = 2355906322 (mod 2415919104), clock 28, endpoint 125932250 + 129140163 z. -/
def route554 : Chain :=
  ⟨⟨2355906322, 2415919104⟩, 28, [], 28⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2355906322 2415919104 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 63946 (mod 65536): B = 2357307154 (mod 2415919104), clock 28, endpoint 126007130 + 129140163 z. -/
def route555 : Chain :=
  ⟨⟨2357307154, 2415919104⟩, 28, [], 28⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2357307154 2415919104 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 63973 (mod 65536): B = 2358302482 (mod 2415919104), clock 28, endpoint 378181001 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨2358302482, 2415919104⟩, 28, [], 28⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2358302482 2415919104 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 64034 (mod 65536): B = 2360551186 (mod 2415919104), clock 28, endpoint 42060179 + 43046721 z. -/
def route557 : Chain :=
  ⟨⟨2360551186, 2415919104⟩, 28, [], 28⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2360551186 2415919104 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 64116 (mod 65536): B = 2363574034 (mod 2415919104), clock 28, endpoint 126342119 + 129140163 z. -/
def route558 : Chain :=
  ⟨⟨2363574034, 2415919104⟩, 28, [], 28⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363574034 2415919104 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 64200 (mod 65536): B = 2366670610 (mod 2415919104), clock 28, endpoint 379522928 + 387420489 z. -/
def route559 : Chain :=
  ⟨⟨2366670610, 2415919104⟩, 28, [], 28⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2366670610 2415919104 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 64400 (mod 65536): B = 2374043410 (mod 2415919104), clock 28, endpoint 126901748 + 129140163 z. -/
def route560 : Chain :=
  ⟨⟨2374043410, 2415919104⟩, 28, [], 28⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2374043410 2415919104 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 64710 (mod 65536): B = 2385471250 (mod 2415919104), clock 28, endpoint 382537829 + 387420489 z. -/
def route561 : Chain :=
  ⟨⟨2385471250, 2415919104⟩, 28, [], 28⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385471250 2415919104 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 64712 (mod 65536): B = 2385544978 (mod 2415919104), clock 28, endpoint 42505517 + 43046721 z. -/
def route562 : Chain :=
  ⟨⟨2385544978, 2415919104⟩, 28, [], 28⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2385544978 2415919104 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 64961 (mod 65536): B = 2394724114 (mod 2415919104), clock 28, endpoint 384021629 + 387420489 z. -/
def route563 : Chain :=
  ⟨⟨2394724114, 2415919104⟩, 28, [], 28⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2394724114 2415919104 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 65222 (mod 65536): B = 2404345618 (mod 2415919104), clock 28, endpoint 42840506 + 43046721 z. -/
def route564 : Chain :=
  ⟨⟨2404345618, 2415919104⟩, 28, [], 28⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2404345618 2415919104 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 65246 (mod 65536): B = 2405230354 (mod 2415919104), clock 28, endpoint 1157119283 + 1162261467 z. -/
def route565 : Chain :=
  ⟨⟨2405230354, 2415919104⟩, 28, [], 28⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2405230354 2415919104 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 65311 (mod 65536): B = 2407626514 (mod 2415919104), clock 28, endpoint 386090678 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨2407626514, 2415919104⟩, 28, [], 28⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2407626514 2415919104 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 65420 (mod 65536): B = 2411644690 (mod 2415919104), clock 28, endpoint 128911682 + 129140163 z. -/
def route567 : Chain :=
  ⟨⟨2411644690, 2415919104⟩, 28, [], 28⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2411644690 2415919104 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 65477 (mod 65536): B = 2413745938 (mod 2415919104), clock 28, endpoint 1161215993 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨2413745938, 2415919104⟩, 28, [], 28⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2413745938 2415919104 :=
  path (face J) hinv route568 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow6Depth16
